import gleam/option.{None, Some}
import tazuna.{type CommandContext}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Caller {
  User
}

pub type Phase {
  Idle
  Waiting
  Pinging
}

fn send() -> tazuna.ExternalCommand(Int, Nil, Nil) {
  tazuna.external_command(name: "send")
}

fn tick() -> tazuna.Source(Int) {
  tazuna.source(name: "tick")
}

pub type R1 {
  R1(items: Table(Int, Instant), total: Int)
}

pub type E1 {
  Put1(key: Int, value: Instant)
  Del1(key: Int)
  Bumped1(amount: Int)
  Ping1
}

fn apply1(ctx: tazuna.ApplyContext(R1), e: E1) -> R1 {
  let r = ctx.records
  case e {
    Put1(k, v) -> R1(items: table.insert(r.items, k, v), total: r.total)
    Del1(k) -> R1(items: table.remove(r.items, k), total: r.total)
    Bumped1(n) -> R1(items: r.items, total: r.total + n)
    Ping1 -> r
  }
}

fn put1() -> tazuna.Command(R1, E1, Caller, Int, Nil) {
  tazuna.command(
    name: "put1",
    callers: [tazuna.Outside(User)],
    accepts: fn(k: Int) { [#("small key", k < 10)] },
    decide: fn(c: CommandContext(R1, Caller, Int)) {
      Ok([Put1(c.input, instant.add(c.now, duration.milliseconds(10)))])
    },
    ensures: fn(c: CommandContext(R1, Caller, Int), r: R1) {
      [
        #(
          "kept",
          table.get(r.items, c.input)
            == Some(instant.add(c.now, duration.milliseconds(10))),
        ),
      ]
    },
  )
}

fn del1() -> tazuna.Command(R1, E1, Caller, Int, Nil) {
  tazuna.command(
    name: "del1",
    callers: [tazuna.Outside(User)],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: CommandContext(R1, Caller, Int)) { Ok([Del1(c.input)]) },
    ensures: fn(_c, _r) { [] },
  )
}

fn bump1() -> tazuna.Command(R1, E1, Caller, Int, Nil) {
  tazuna.command(
    name: "bump1",
    callers: [tazuna.Outside(User), tazuna.Own],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(R1, Caller, Int)) { Ok([Bumped1(c.input)]) },
    ensures: fn(c: CommandContext(R1, Caller, Int), r: R1) {
      [#("grows", r.total > c.records.total)]
    },
  )
}

fn watch1() -> tazuna.Machine(R1, E1, Int, Phase) {
  tazuna.machine(
    name: "watch1",
    instances: fn(r: R1) { table.keys(r.items) },
    initial: Idle,
    on: fn(c: tazuna.MachineContext(R1, Int, Phase), e: E1) {
      case c.state, e {
        Idle, Put1(k, _) if k == c.key -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timer: tazuna.timer(
      due: fn(c: tazuna.TimerContext(R1, Int, Phase)) {
        case c.state, table.get(c.records.items, c.key) {
          Waiting, Some(at) -> Some(tazuna.Timer(at: at, enter: Pinging))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(c: tazuna.MachineContext(R1, Int, Phase)) {
      case c.state {
        Pinging ->
          Some(
            tazuna.request_command(
              command: send(),
              input: c.key,
              on_answer: fn(a) {
                case a {
                  Ok(Nil) -> [Ping1]
                  Error(_) -> []
                }
              },
            ),
          )
        _ -> None
      }
    },
    invariants: fn(c: tazuna.MachineContext(R1, Int, Phase)) {
      [#("key is small", c.key < 10)]
    },
  )
}

fn again1() -> tazuna.Reaction(R1, E1) {
  tazuna.reaction(
    name: "again1",
    react: fn(_c: tazuna.ReactionContext(R1), e: E1) {
      case e {
        Put1(k, _) -> [
          tazuna.send_command(command: bump1(), input: k, on_answer: fn(_a) {
            []
          }),
        ]
        _ -> []
      }
    },
  )
}

fn s1() -> tazuna.Service(R1) {
  tazuna.service(
    name: "s1",
    init: R1(items: table.new(), total: 0),
    apply: apply1,
    subscribes: [
      tazuna.subscribe(to: tick(), wrap: fn(t: Int) { Bumped1(t) }),
    ],
    declares: [
      tazuna.declare_command(put1()),
      tazuna.declare_command(del1()),
      tazuna.declare_command(bump1()),
    ],
    machines: [tazuna.erase_machine(watch1())],
    reactions: [again1()],
    invariants: fn(r: R1) {
      [
        #("total not negative", r.total >= 0),
        #("few items", table.size(r.items) <= 2),
      ]
    },
    responses: [
      tazuna.response(
        name: "a put is pinged",
        after: fn(e: E1) {
          case e {
            Put1(_, _) -> True
            _ -> False
          }
        },
        then: fn(_trigger: E1, e: E1) {
          case e {
            Ping1 -> True
            _ -> False
          }
        },
        within: duration.milliseconds(20),
        deadline: fn(r: R1, trigger: E1) {
          case trigger {
            Put1(k, _) -> table.get(r.items, k)
            _ -> None
          }
        },
      ),
      tazuna.response(
        name: "a positive put is bumped",
        after: fn(e: E1) {
          case e {
            Put1(k, _) -> k > 0
            _ -> False
          }
        },
        then: fn(_trigger: E1, e: E1) {
          case e {
            Bumped1(_) -> True
            _ -> False
          }
        },
        within: duration.milliseconds(0),
        deadline: fn(_r: R1, _trigger: E1) { None },
      ),
    ],
    cascade: 2,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(s1())], externals: [
    tazuna.external(name: "mail", declares: [
      tazuna.declare_external_command(send()),
      tazuna.declare_source(tick()),
    ]),
  ])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: s1(),
      creates: [tazuna.create(table: fn(r: R1) { r.items }, at_most: 2)],
      others_at_most: 2,
      steps: 5,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
  ])
}
