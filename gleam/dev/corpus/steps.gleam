//// The services whose step questions smt-check builds and sizes
//// (lean/SmtCheck/Fixtures.lean). The engine encodes only a spec check
//// passed, so smt-check reads these through the same check the engine runs.

import gleam/option
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant
import tazuna/table

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(write()),
      tazuna.any_service(twice_service()),
      tazuna.any_service(clock()),
      tazuna.any_service(cascade("cascade1", put1(), once1(), 1)),
      tazuna.any_service(cascade("cascade2", put2(), once2(), 2)),
      tazuna.any_service(cascade("cascade4", put4(), once4(), 4)),
      tazuna.any_service(cascade("cascade8", put8(), once8(), 8)),
      tazuna.any_service(cascade("cascade16", put16(), once16(), 16)),
      tazuna.any_service(tick_service()),
      tazuna.any_service(sum()),
      tazuna.any_service(pairs_service("calm", [calm()], [small()])),
      tazuna.any_service(pairs_service("open", [], [])),
      tazuna.any_service(own_service()),
      tazuna.any_service(dispatch()),
      tazuna.any_service(unsent()),
      tazuna.any_service(per_send()),
    ],
    externals: [
      tazuna.external(name: "mail", declarations: [
        tazuna.declare_external_command(send()),
        tazuna.declare_external_command(ping()),
      ]),
      tazuna.external(name: "feed", declarations: [
        tazuna.declare_topic(set()),
        tazuna.declare_topic(pairs()),
        tazuna.declare_topic(moved()),
      ]),
    ],
  )
}

pub type Refused {
  Refused
}

pub fn send() -> tazuna.ExternalCommand(Int, Nil, Refused) {
  tazuna.external_command()
}

pub fn ping() -> tazuna.ExternalCommand(String, Int, Refused) {
  tazuna.external_command()
}

pub fn set() -> tazuna.Topic(Int) {
  tazuna.topic()
}

pub fn pairs() -> tazuna.Topic(#(Int, Int)) {
  tazuna.topic()
}

pub fn moved() -> tazuna.Topic(Int) {
  tazuna.topic()
}

fn small() -> tazuna.Rule(table.Table(Int, Int)) {
  tazuna.rule("small", fn(rows: table.Table(Int, Int)) { table.size(rows) < 3 })
}

fn positive() -> tazuna.Rule(Int) {
  tazuna.rule("positive", fn(n: Int) { n > 0 })
}

fn rows_service(
  name: String,
  declarations: List(tazuna.Declared(table.Table(Int, Int), Int, String)),
  machines: List(tazuna.Machine(table.Table(Int, Int), Int)),
  reactions: List(tazuna.Reaction(table.Table(Int, Int), Int)),
  cascade_limit: Int,
) -> tazuna.Service(table.Table(Int, Int)) {
  tazuna.service(
    name: name,
    initial: table.new(),
    apply: fn(ctx: tazuna.ApplyContext(table.Table(Int, Int)), n: Int) {
      table.insert(ctx.data, n, n)
    },
    declarations: declarations,
    subscriptions: [tazuna.subscribe(to: set(), wrap: fn(n) { n })],
    machines: machines,
    reactions: reactions,
    invariants: [small()],
    deadlines: [],
    cascade_limit: cascade_limit,
  )
}

/// An event service whose machine, on entry, sends a request that waits as
/// pending.
fn write() -> tazuna.Service(table.Table(Int, Int)) {
  rows_service("write", [], [start()], [], 0)
}

fn twice_service() -> tazuna.Service(table.Table(Int, Int)) {
  rows_service("twice", [tazuna.declare_command(twice())], [start()], [], 0)
}

fn clock() -> tazuna.Service(table.Table(Int, Int)) {
  rows_service("clock", [], [due()], [], 2)
}

/// A reaction that requests the own command `put`, at the cascade limit
/// `cascade_limit`. A service owns each own command it declares, so each such
/// service has a `put` and a reaction of its own.
fn cascade(
  name: String,
  put: tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused),
  once: tazuna.Reaction(table.Table(Int, Int), Int),
  cascade_limit: Int,
) -> tazuna.Service(table.Table(Int, Int)) {
  rows_service(
    name,
    [tazuna.declare_own_command(put)],
    [start()],
    [once],
    cascade_limit,
  )
}

/// A machine whose timers start own commands.
fn tick_service() -> tazuna.Service(table.Table(Int, Int)) {
  rows_service(
    "tick",
    [tazuna.declare_own_command(put_tick())],
    [tick()],
    [],
    2,
  )
}

fn started(key: Int) -> tazuna.Request(Int) {
  tazuna.request_external_command(
    command: send(),
    payload: key + 1,
    on_response: fn(_r) { [key] },
  )
}

pub fn start() -> tazuna.Machine(table.Table(Int, Int), Int) {
  tazuna.machine(
    instances: table.keys,
    initial: 0,
    on: fn(ctx: tazuna.MachineContext(table.Table(Int, Int), Int, Int), _n: Int) {
      case ctx.state == 0 {
        True -> tazuna.Enter(1)
        False -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(_ctx) { option.None },
      lateness: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    entry: fn(ctx: tazuna.MachineContext(table.Table(Int, Int), Int, Int)) {
      [started(ctx.key)]
    },
    invariants: [
      tazuna.rule(
        "one",
        fn(ctx: tazuna.MachineContext(table.Table(Int, Int), Int, Int)) {
          !{ ctx.key == 1 } || ctx.state < 5
        },
      ),
      tazuna.rule(
        "other",
        fn(ctx: tazuna.MachineContext(table.Table(Int, Int), Int, Int)) {
          ctx.key == 1 || ctx.state < 5
        },
      ),
    ],
  )
}

fn due_timers() -> tazuna.Timers(
  table.Table(Int, Int),
  Int,
  option.Option(instant.Instant),
) {
  tazuna.timers(
    due: fn(
      ctx: tazuna.TimerContext(
        table.Table(Int, Int),
        Int,
        option.Option(instant.Instant),
      ),
    ) {
      case ctx.state {
        option.Some(at) ->
          option.Some(tazuna.Timer(
            at: at,
            enter: option.Some(instant.add(at, duration.milliseconds(1000))),
          ))
        option.None -> option.None
      }
    },
    lateness: tazuna.late_by_at_most(duration.milliseconds(20)),
  )
}

pub fn due() -> tazuna.Machine(table.Table(Int, Int), Int) {
  tazuna.machine(
    instances: table.keys,
    initial: option.None,
    on: fn(_ctx, _n) { tazuna.Stay },
    timers: due_timers(),
    entry: fn(
      ctx: tazuna.MachineContext(
        table.Table(Int, Int),
        Int,
        option.Option(instant.Instant),
      ),
    ) {
      [started(ctx.key)]
    },
    invariants: [],
  )
}

pub fn tick() -> tazuna.Machine(table.Table(Int, Int), Int) {
  tazuna.machine(
    instances: table.keys,
    initial: option.None,
    on: fn(_ctx, _n) { tazuna.Stay },
    timers: due_timers(),
    entry: fn(
      ctx: tazuna.MachineContext(
        table.Table(Int, Int),
        Int,
        option.Option(instant.Instant),
      ),
    ) {
      case ctx.key < 10 {
        True -> [put_request(put_tick(), ctx.key + 10)]
        False -> []
      }
    },
    invariants: [],
  )
}

pub fn twice() -> tazuna.Command(
  table.Table(Int, Int),
  Int,
  String,
  Int,
  Refused,
) {
  tazuna.command(
    callers: tazuna.outside("alice", []),
    validates: [positive()],
    decide: fn(ctx: tazuna.CommandContext(table.Table(Int, Int), String, Int)) {
      Ok([ctx.payload, ctx.payload])
    },
    ensures: [],
  )
}

fn doubled(
  ctx: tazuna.OwnCommandContext(table.Table(Int, Int), Int),
) -> Result(List(Int), Refused) {
  Ok([ctx.payload, ctx.payload])
}

pub fn put1() -> tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

pub fn put2() -> tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

pub fn put4() -> tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

pub fn put8() -> tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

pub fn put16() -> tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

pub fn put_tick() -> tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

fn put_request(
  put: tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused),
  payload: Int,
) -> tazuna.Request(Int) {
  tazuna.request_command(command: put, payload: payload, on_response: fn(_r) {
    []
  })
}

fn below_five(
  put: tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused),
  n: Int,
) -> List(tazuna.Request(Int)) {
  case n < 5 {
    True -> [put_request(put, n + 10)]
    False -> []
  }
}

pub fn once1() -> tazuna.Reaction(table.Table(Int, Int), Int) {
  tazuna.reaction(react: fn(_ctx, n: Int) { below_five(put1(), n) })
}

pub fn once2() -> tazuna.Reaction(table.Table(Int, Int), Int) {
  tazuna.reaction(react: fn(_ctx, n: Int) { below_five(put2(), n) })
}

pub fn once4() -> tazuna.Reaction(table.Table(Int, Int), Int) {
  tazuna.reaction(react: fn(_ctx, n: Int) { below_five(put4(), n) })
}

pub fn once8() -> tazuna.Reaction(table.Table(Int, Int), Int) {
  tazuna.reaction(react: fn(_ctx, n: Int) { below_five(put8(), n) })
}

pub fn once16() -> tazuna.Reaction(table.Table(Int, Int), Int) {
  tazuna.reaction(react: fn(_ctx, n: Int) { below_five(put16(), n) })
}

/// A reaction requests the own command `put_own`, whose response gives back
/// the number the reaction captured.
fn own_service() -> tazuna.Service(table.Table(Int, Int)) {
  rows_service(
    "own",
    [tazuna.declare_own_command(put_own())],
    [start()],
    [requests_own()],
    0,
  )
}

pub fn put_own() -> tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

pub fn requests_own() -> tazuna.Reaction(table.Table(Int, Int), Int) {
  tazuna.reaction(react: fn(_ctx, n: Int) {
    case n < 5 {
      True -> [
        tazuna.request_command(
          command: put_own(),
          payload: n + 10,
          on_response: fn(_r) { [n] },
        ),
      ]
      False -> []
    }
  })
}

/// A reaction requests an own command and an own query: an own request of
/// two kinds.
fn dispatch() -> tazuna.Service(table.Table(Int, Int)) {
  rows_service(
    "dispatch",
    [
      tazuna.declare_own_command(put_dispatch()),
      tazuna.declare_own_query(next()),
    ],
    [start()],
    [requests_both()],
    0,
  )
}

pub fn put_dispatch() -> tazuna.OwnCommand(
  table.Table(Int, Int),
  Int,
  Int,
  Refused,
) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

pub fn next() -> tazuna.OwnQuery(table.Table(Int, Int), Int, Int) {
  tazuna.own_query(
    validates: [positive()],
    resolve: fn(ctx: tazuna.OwnQueryContext(table.Table(Int, Int), Int)) {
      ctx.payload + 1
    },
  )
}

pub fn requests_both() -> tazuna.Reaction(table.Table(Int, Int), Int) {
  tazuna.reaction(react: fn(_ctx, n: Int) {
    case n < 5 {
      True -> [
        tazuna.request_command(
          command: put_dispatch(),
          payload: n + 10,
          on_response: fn(_r) { [n] },
        ),
        tazuna.request_query(query: next(), payload: n, on_response: fn(m) {
          [m]
        }),
      ]
      False -> []
    }
  })
}

/// Of its two own commands a reaction requests only `put_sent`.
fn unsent() -> tazuna.Service(table.Table(Int, Int)) {
  rows_service(
    "unsent",
    [
      tazuna.declare_own_command(put_sent()),
      tazuna.declare_own_command(put_unsent()),
    ],
    [start()],
    [requests_sent()],
    1,
  )
}

pub fn put_sent() -> tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

pub fn put_unsent() -> tazuna.OwnCommand(
  table.Table(Int, Int),
  Int,
  Int,
  Refused,
) {
  tazuna.own_command(validates: [positive()], decide: doubled, ensures: [])
}

pub fn requests_sent() -> tazuna.Reaction(table.Table(Int, Int), Int) {
  tazuna.reaction(react: fn(_ctx, n: Int) { below_five(put_sent(), n) })
}

/// A reaction requests two own commands of one type, each at its own place.
fn per_send() -> tazuna.Service(table.Table(Int, Int)) {
  rows_service(
    "per_send",
    [
      tazuna.declare_own_command(double()),
      tazuna.declare_own_command(increment()),
    ],
    [start()],
    [requests_each()],
    1,
  )
}

pub fn double() -> tazuna.OwnCommand(table.Table(Int, Int), Int, Int, Refused) {
  tazuna.own_command(validates: [], decide: nothing, ensures: [])
}

pub fn increment() -> tazuna.OwnCommand(
  table.Table(Int, Int),
  Int,
  Int,
  Refused,
) {
  tazuna.own_command(validates: [], decide: nothing, ensures: [])
}

fn nothing(
  _ctx: tazuna.OwnCommandContext(table.Table(Int, Int), Int),
) -> Result(List(Int), Refused) {
  Ok([])
}

fn send_double() -> tazuna.Request(Int) {
  tazuna.request_command(command: double(), payload: 1, on_response: fn(_r) {
    []
  })
}

fn send_increment() -> tazuna.Request(Int) {
  tazuna.request_command(command: increment(), payload: 1, on_response: fn(_r) {
    []
  })
}

pub fn requests_each() -> tazuna.Reaction(table.Table(Int, Int), Int) {
  tazuna.reaction(react: fn(_ctx, _n: Int) { [send_double(), send_increment()] })
}

/// Events of two numbers, a row each.
fn pairs_service(
  name: String,
  machines: List(tazuna.Machine(table.Table(Int, Int), #(Int, Int))),
  invariants: List(tazuna.Rule(table.Table(Int, Int))),
) -> tazuna.Service(table.Table(Int, Int)) {
  tazuna.service(
    name: name,
    initial: table.new(),
    apply: fn(ctx: tazuna.ApplyContext(table.Table(Int, Int)), e: #(Int, Int)) {
      table.insert(ctx.data, e.0, e.1)
    },
    declarations: [],
    subscriptions: [tazuna.subscribe(to: pairs(), wrap: fn(e) { e })],
    machines: machines,
    reactions: [],
    invariants: invariants,
    deadlines: [],
    cascade_limit: 0,
  )
}

pub fn calm() -> tazuna.Machine(table.Table(Int, Int), #(Int, Int)) {
  tazuna.machine(
    instances: table.keys,
    initial: 0,
    on: fn(ctx: tazuna.MachineContext(table.Table(Int, Int), Int, Int), _e) {
      case ctx.state == 0 {
        True -> tazuna.Enter(1)
        False -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(_ctx) { option.None },
      lateness: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    entry: fn(_ctx) { [] },
    invariants: [
      tazuna.rule(
        "calm",
        fn(ctx: tazuna.MachineContext(table.Table(Int, Int), Int, Int)) {
          ctx.state < 1
        },
      ),
    ],
  )
}

/// A running sum, with a machine whose timer and entry ping an external.
fn sum() -> tazuna.Service(Int) {
  tazuna.service(
    name: "sum",
    initial: 0,
    apply: fn(ctx: tazuna.ApplyContext(Int), n: Int) { ctx.data + n },
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_query(total()),
    ],
    subscriptions: [tazuna.subscribe(to: moved(), wrap: fn(n) { n })],
    machines: [watch()],
    reactions: [],
    invariants: [tazuna.rule("under_50", fn(n: Int) { n < 50 })],
    deadlines: [],
    cascade_limit: 2,
  )
}

pub fn watch() -> tazuna.Machine(Int, Int) {
  tazuna.machine(
    instances: fn(n: Int) {
      bag.from_list(case 0 < n {
        True -> [0]
        False -> []
      })
    },
    initial: #(0, option.None),
    on: fn(
      ctx: tazuna.MachineContext(
        Int,
        Int,
        #(Int, option.Option(instant.Instant)),
      ),
      _n,
    ) {
      tazuna.Enter(#(
        ctx.state.0 + 1,
        option.Some(instant.add(ctx.now, duration.milliseconds(10))),
      ))
    },
    timers: tazuna.timers(
      due: fn(
        ctx: tazuna.TimerContext(
          Int,
          Int,
          #(Int, option.Option(instant.Instant)),
        ),
      ) {
        case ctx.state.0 == 1 {
          True ->
            case ctx.state.1 {
              option.Some(at) ->
                option.Some(tazuna.Timer(at: at, enter: #(5, option.Some(at))))
              option.None -> option.None
            }
          False -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.milliseconds(2)),
    ),
    entry: fn(
      ctx: tazuna.MachineContext(
        Int,
        Int,
        #(Int, option.Option(instant.Instant)),
      ),
    ) {
      case ctx.state.0 == 5 {
        True -> [
          tazuna.request_external_command(
            command: ping(),
            payload: "hi",
            on_response: fn(r) {
              case r {
                Ok(_) -> [1]
                Error(_) -> []
              }
            },
          ),
        ]
        False -> []
      }
    },
    invariants: [],
  )
}

pub fn add() -> tazuna.Command(Int, Int, Int, Int, Refused) {
  tazuna.command(
    callers: tazuna.outside(1, []),
    validates: [tazuna.rule("small", fn(n: Int) { n < 100 })],
    decide: fn(ctx: tazuna.CommandContext(Int, Int, Int)) {
      use <- tazuna.require(0 < ctx.payload, or: Refused)
      Ok([ctx.payload])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Int, Int, Int)) {
        after.ctx.data <= after.data
      }),
    ],
  )
}

pub fn total() -> tazuna.Query(Int, Int, Int, Int) {
  tazuna.query(
    callers: tazuna.outside(1, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(Int, Int, Int)) { ctx.data },
  )
}
