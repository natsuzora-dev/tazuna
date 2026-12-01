import gleam/option.{None, Some}
import tazuna.{type ApplyContext, type TimerContext}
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

pub type R1 {
  R1(items: Table(Int, Instant), total: Int)
}

pub type E1 {
  Put1(key: Int, value: Instant)
  Del1(key: Int)
  Bumped1(amount: Int)
  Ping1
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(s1())], externals: [mail()])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [scope1()])
}

fn s1() -> tazuna.Service(R1) {
  tazuna.service(
    name: "s1",
    init: R1(items: table.new(), total: 0),
    apply: apply1,
    subscribes: [tazuna.subscribe(to: tick(), wrap: Bumped1)],
    declares: [
      tazuna.declare_command(put1()),
      tazuna.declare_command(del1()),
      tazuna.declare_command(bump1()),
    ],
    machines: [tazuna.erase_machine(watch1())],
    reactions: [again1()],
    invariants: invariants1,
    responses: [a_put_is_pinged1(), a_positive_put_is_bumped1()],
    cascade: 2,
    scenarios: [],
  )
}

fn apply1(ctx: ApplyContext(R1), event: E1) -> R1 {
  let records = ctx.records
  case event {
    Put1(key, value) ->
      R1(items: table.insert(records.items, key, value), total: records.total)
    Del1(key) ->
      R1(items: table.remove(records.items, key), total: records.total)
    Bumped1(amount) -> R1(items: records.items, total: records.total + amount)
    Ping1 -> records
  }
}

fn put1() -> tazuna.Command(R1, E1, Caller, Int, Nil) {
  tazuna.command(
    name: "put1",
    callers: [tazuna.Outside(User)],
    accepts: fn(key) { [#("small key", key < 10)] },
    decide: fn(ctx) {
      Ok([Put1(ctx.input, instant.add(ctx.now, duration.milliseconds(10)))])
    },
    ensures: fn(ctx, after: R1) {
      [
        #(
          "kept",
          table.get(after.items, ctx.input)
            == Some(instant.add(ctx.now, duration.milliseconds(10))),
        ),
      ]
    },
  )
}

fn del1() -> tazuna.Command(R1, E1, Caller, Int, Nil) {
  tazuna.command(
    name: "del1",
    callers: [tazuna.Outside(User)],
    accepts: fn(_key) { [] },
    decide: fn(ctx) { Ok([Del1(ctx.input)]) },
    ensures: fn(_ctx, _after) { [] },
  )
}

fn bump1() -> tazuna.Command(R1, E1, Caller, Int, Nil) {
  tazuna.command(
    name: "bump1",
    callers: [tazuna.Outside(User), tazuna.Own],
    accepts: fn(amount) { [#("positive", amount > 0)] },
    decide: fn(ctx) { Ok([Bumped1(ctx.input)]) },
    ensures: fn(ctx, after: R1) {
      [#("grows", after.total > ctx.records.total)]
    },
  )
}

fn watch1() -> tazuna.Machine(R1, E1, Int, Phase) {
  tazuna.machine(
    name: "watch1",
    instances: fn(records: R1) { table.keys(records.items) },
    initial: Idle,
    on: fn(ctx, event) {
      case ctx.state, event {
        Idle, Put1(key, _) if key == ctx.key -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timer: tazuna.timer(
      due: fn(ctx: TimerContext(R1, Int, Phase)) {
        case ctx.state, table.get(ctx.records.items, ctx.key) {
          Waiting, Some(at) -> Some(tazuna.Timer(at: at, enter: Pinging))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Pinging ->
          Some(
            tazuna.request_command(
              command: send(),
              input: ctx.key,
              on_answer: fn(answer) {
                case answer {
                  Ok(Nil) -> [Ping1]
                  Error(_) -> []
                }
              },
            ),
          )
        _ -> None
      }
    },
    invariants: fn(ctx) { [#("key is small", ctx.key < 10)] },
  )
}

fn again1() -> tazuna.Reaction(R1, E1) {
  tazuna.reaction(name: "again1", react: fn(_ctx, event) {
    case event {
      Put1(key, _) -> [
        tazuna.send_command(
          command: bump1(),
          input: key,
          on_answer: fn(_answer) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn invariants1(records: R1) -> tazuna.Rules {
  [
    #("total not negative", records.total >= 0),
    #("few items", table.size(records.items) <= 2),
  ]
}

fn a_put_is_pinged1() -> tazuna.Response(R1, E1) {
  tazuna.response(
    name: "a put is pinged",
    after: fn(event) {
      case event {
        Put1(_, _) -> True
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Ping1 -> True
        _ -> False
      }
    },
    within: duration.milliseconds(20),
    deadline: fn(records: R1, trigger) {
      case trigger {
        Put1(key, _) -> table.get(records.items, key)
        _ -> None
      }
    },
  )
}

fn a_positive_put_is_bumped1() -> tazuna.Response(R1, E1) {
  tazuna.response(
    name: "a positive put is bumped",
    after: fn(event) {
      case event {
        Put1(key, _) -> key > 0
        _ -> False
      }
    },
    then: fn(_trigger, event) {
      case event {
        Bumped1(_) -> True
        _ -> False
      }
    },
    within: duration.milliseconds(0),
    deadline: fn(_records, _trigger) { None },
  )
}

fn scope1() -> tazuna.Scope {
  tazuna.scope(
    service: s1(),
    creates: [
      tazuna.create(table: fn(records: R1) { records.items }, at_most: 2),
    ],
    others_at_most: 2,
    steps: 5,
    explore_depth: 0,
    explore_states: 1,
    waits: [],
    values: [],
  )
}

fn mail() -> tazuna.External {
  tazuna.external(name: "mail", declares: [
    tazuna.declare_external_command(send()),
    tazuna.declare_source(tick()),
  ])
}

fn send() -> tazuna.ExternalCommand(Int, Nil, Nil) {
  tazuna.external_command(name: "send")
}

fn tick() -> tazuna.Source(Int) {
  tazuna.source(name: "tick")
}
