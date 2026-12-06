import gleam/option.{type Option, None, Some}
import tazuna.{type CommandContext, type TimerContext}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type AlarmRecords {
  AlarmRecords(opened: Table(Int, Instant), armed: Table(Int, Instant))
}

pub type AlarmEvent {
  Opened(key: Int)
  Armed(key: Int)
}

pub type AlarmCaller {
  Opener
}

pub type Phase {
  Waiting
  Rang
}

pub type LedgerRecords {
  LedgerRecords(last: Int)
}

pub type LedgerEvent {
  Put(amount: Int)
  Written(amount: Int)
}

pub type LedgerCaller {
  Clerk
}

pub type ReplyRecords {
  ReplyRecords(asked: Table(Int, Instant))
}

pub type ReplyEvent {
  Asked(key: Int)
  Replied(key: Int)
}

pub type ReplyCaller {
  Asker
}

pub type Reply {
  Pending
  Replying
}

pub type GateRecords {
  GateRecords(open: Bool, last: Int)
}

pub type GateEvent {
  Started(n: Int)
  Closed(n: Int)
  Fanned(n: Int)
  Set(n: Int)
}

pub type GateCaller {
  Starter
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(counter()),
      tazuna.any_service(alarms()),
      tazuna.any_service(ledger()),
      tazuna.any_service(replies()),
      tazuna.any_service(gate()),
    ],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: replies(),
      bounds: tazuna.bounds(at_most: 1, except: [
        tazuna.bound(
          of: tazuna.table_field(fn(records: ReplyRecords) { records.asked }),
          at_most: 1,
        ),
      ]),
      explore: tazuna.explore(
        depth: 3,
        states: 100,
        items_at_most: 1,
        waits: [duration.milliseconds(5)],
        values: [
          tazuna.values(of: tazuna.command_input(ask()), try: [tazuna.ints([1])]),
        ],
      ),
      search: tazuna.search(steps: 3),
    ),
    tazuna.scope(
      service: counter(),
      bounds: tazuna.bounds(at_most: 1, except: []),
      explore: tazuna.explore(
        depth: 3,
        states: 100,
        items_at_most: 1,
        waits: [duration.milliseconds(5)],
        values: [
          tazuna.values(of: tazuna.command_input(add()), try: [tazuna.ints([1])]),
        ],
      ),
      search: tazuna.search(steps: 3),
    ),
    tazuna.scope(
      service: alarms(),
      bounds: tazuna.bounds(at_most: 1, except: [
        tazuna.bound(
          of: tazuna.table_field(fn(records: AlarmRecords) { records.opened }),
          at_most: 1,
        ),
        tazuna.bound(
          of: tazuna.table_field(fn(records: AlarmRecords) { records.armed }),
          at_most: 1,
        ),
      ]),
      explore: tazuna.explore(
        depth: 6,
        states: 1000,
        items_at_most: 1,
        waits: [duration.milliseconds(60)],
        values: [
          tazuna.values(of: tazuna.command_input(open()), try: [
            tazuna.ints([1]),
          ]),
          tazuna.values(of: tazuna.command_input(arm()), try: [tazuna.ints([1])]),
        ],
      ),
      search: tazuna.search(steps: 5),
    ),
    tazuna.scope(
      service: gate(),
      bounds: tazuna.bounds(at_most: 1, except: []),
      explore: tazuna.explore(
        depth: 1,
        states: 10,
        items_at_most: 1,
        waits: [],
        values: [
          tazuna.values(of: tazuna.command_input(start()), try: [
            tazuna.ints([1]),
          ]),
        ],
      ),
      search: tazuna.search(steps: 2),
    ),
    tazuna.scope(
      service: ledger(),
      bounds: tazuna.bounds(at_most: 1, except: []),
      explore: tazuna.explore(
        depth: 1,
        states: 10,
        items_at_most: 1,
        waits: [],
        values: [
          tazuna.values(of: tazuna.command_input(put()), try: [tazuna.ints([1])]),
        ],
      ),
      search: tazuna.search(steps: 2),
    ),
  ])
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(records: Records) { [#("below three", records.total < 3)] },
    responses: [
      tazuna.response(
        name: "acknowledged",
        after: fn(_event: Event) { True },
        then: fn(_t: Event, _event: Event) { False },
        within: duration.milliseconds(1),
        deadline: fn(_records: Records, _event: Event) { None },
      ),
    ],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Added(n) -> Records(total: ctx.records.total + n)
  }
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside([User]),
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: fn(ctx: CommandContext(Records, Caller, Int), records: Records) {
      [#("grows", records.total > ctx.records.total)]
    },
  )
}

fn alarms() -> tazuna.Service(AlarmRecords) {
  tazuna.service(
    name: "alarms",
    initial: AlarmRecords(opened: table.new(), armed: table.new()),
    apply: alarm_apply,
    declarations: [
      tazuna.declare_command(open()),
      tazuna.declare_command(arm()),
    ],
    subscriptions: [],
    machines: [tazuna.any_machine(alarm())],
    reactions: [],
    invariants: fn(_records: AlarmRecords) { [] },
    responses: [
      tazuna.response(
        name: "nothing answers an arming",
        after: fn(event: AlarmEvent) {
          case event {
            Armed(_) -> True
            Opened(_) -> False
          }
        },
        then: fn(_t: AlarmEvent, _event: AlarmEvent) { False },
        within: duration.milliseconds(10),
        deadline: arming_deadline,
      ),
    ],
    cascade: 1,
    scenarios: [],
  )
}

fn alarm_apply(
  ctx: tazuna.ApplyContext(AlarmRecords),
  event: AlarmEvent,
) -> AlarmRecords {
  let records = ctx.records
  case event {
    Opened(k) ->
      AlarmRecords(..records, opened: table.insert(records.opened, k, ctx.now))
    Armed(k) ->
      AlarmRecords(
        ..records,
        armed: table.insert(
          records.armed,
          k,
          instant.add(ctx.now, duration.milliseconds(10)),
        ),
      )
  }
}

fn open() -> tazuna.Command(
  AlarmRecords,
  AlarmEvent,
  AlarmCaller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "open",
    callers: tazuna.outside([Opener]),
    accepts: fn(_k: Int) { [] },
    decide: fn(ctx: CommandContext(AlarmRecords, AlarmCaller, Int)) {
      case table.get(ctx.records.opened, ctx.input) {
        Ok(_) -> Ok([])
        Error(Nil) -> Ok([Opened(ctx.input)])
      }
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

/// Arms an opened key more than 50 ms after it was opened, so its alarm, due
/// 50 ms after the opening, is already overdue when it starts waiting.
fn arm() -> tazuna.Command(
  AlarmRecords,
  AlarmEvent,
  AlarmCaller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "arm",
    callers: tazuna.outside([Opener]),
    accepts: fn(_k: Int) { [] },
    decide: fn(ctx: CommandContext(AlarmRecords, AlarmCaller, Int)) {
      case
        table.get(ctx.records.opened, ctx.input),
        table.get(ctx.records.armed, ctx.input)
      {
        Ok(at), Error(Nil) ->
          case
            instant.is_after(
              ctx.now,
              instant.add(at, duration.milliseconds(50)),
            )
          {
            True -> Ok([Armed(ctx.input)])
            False -> Ok([])
          }
        _, _ -> Ok([])
      }
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn alarm() -> tazuna.Machine(AlarmRecords, AlarmEvent, Int, Phase) {
  tazuna.machine(
    name: "alarm",
    instances: fn(records: AlarmRecords) { table.keys(records.armed) },
    initial: Waiting,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: TimerContext(AlarmRecords, Int, Phase)) {
        case ctx.state, table.get(ctx.records.opened, ctx.key) {
          Waiting, Ok(at) ->
            Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(50)),
              enter: Rang,
            ))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(_ctx) { [] },
    invariants: fn(_ctx) { [] },
  )
}

fn arming_deadline(
  records: AlarmRecords,
  trigger: AlarmEvent,
) -> Option(Instant) {
  case trigger {
    Armed(k) ->
      case table.get(records.armed, k) {
        Ok(at) -> Some(at)
        Error(Nil) -> None
      }
    Opened(_) -> None
  }
}

fn ledger() -> tazuna.Service(LedgerRecords) {
  tazuna.service(
    name: "ledger",
    initial: LedgerRecords(last: 0),
    apply: ledger_apply,
    declarations: [
      tazuna.declare_command(put()),
      tazuna.declare_command(write()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [copy()],
    invariants: fn(_records: LedgerRecords) { [] },
    responses: [],
    cascade: 2,
    scenarios: [],
  )
}

fn ledger_apply(
  _ctx: tazuna.ApplyContext(LedgerRecords),
  event: LedgerEvent,
) -> LedgerRecords {
  case event {
    Put(_) -> LedgerRecords(last: 0)
    Written(n) -> LedgerRecords(last: n)
  }
}

fn put() -> tazuna.Command(
  LedgerRecords,
  LedgerEvent,
  LedgerCaller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "put",
    callers: tazuna.outside([Clerk]),
    accepts: fn(_n: Int) { [] },
    decide: fn(ctx: CommandContext(LedgerRecords, LedgerCaller, Int)) {
      Ok([Put(ctx.input)])
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn write() -> tazuna.Command(
  LedgerRecords,
  LedgerEvent,
  LedgerCaller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "write",
    callers: tazuna.own(),
    accepts: fn(_n: Int) { [] },
    decide: fn(ctx: CommandContext(LedgerRecords, LedgerCaller, Int)) {
      Ok([Written(ctx.input)])
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn copy() -> tazuna.Reaction(LedgerRecords, LedgerEvent) {
  tazuna.reaction(
    name: "copy",
    react: fn(_ctx: tazuna.ReactionContext(LedgerRecords), event: LedgerEvent) {
      case event {
        Put(n) -> [
          tazuna.send_command(
            command: write(),
            input: n,
            on_answer: fn(_answer) { [] },
          ),
          tazuna.send_command(
            command: write(),
            input: n + 1,
            on_answer: fn(_answer) { [] },
          ),
        ]
        Written(_) -> []
      }
    },
  )
}

fn replies() -> tazuna.Service(ReplyRecords) {
  tazuna.service(
    name: "replies",
    initial: ReplyRecords(asked: table.new()),
    apply: reply_apply,
    declarations: [
      tazuna.declare_command(ask()),
      tazuna.declare_command(reply()),
    ],
    subscriptions: [],
    machines: [tazuna.any_machine(replier())],
    reactions: [],
    invariants: fn(_records: ReplyRecords) { [] },
    responses: [
      tazuna.response(
        name: "an ask is replied to",
        after: fn(event: ReplyEvent) {
          case event {
            Asked(_) -> True
            Replied(_) -> False
          }
        },
        then: fn(t: ReplyEvent, event: ReplyEvent) {
          case t, event {
            Asked(k), Replied(j) -> k == j
            _, _ -> False
          }
        },
        within: duration.milliseconds(10),
        deadline: fn(records: ReplyRecords, t: ReplyEvent) {
          case t {
            Asked(k) ->
              case table.get(records.asked, k) {
                Ok(at) -> Some(instant.add(at, duration.milliseconds(10)))
                Error(Nil) -> None
              }
            Replied(_) -> None
          }
        },
      ),
    ],
    cascade: 1,
    scenarios: [],
  )
}

fn reply_apply(
  ctx: tazuna.ApplyContext(ReplyRecords),
  event: ReplyEvent,
) -> ReplyRecords {
  case event {
    Asked(k) -> ReplyRecords(asked: table.insert(ctx.records.asked, k, ctx.now))
    Replied(k) -> ReplyRecords(asked: table.delete(ctx.records.asked, k))
  }
}

fn ask() -> tazuna.Command(
  ReplyRecords,
  ReplyEvent,
  ReplyCaller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "ask",
    callers: tazuna.outside([Asker]),
    accepts: fn(_k: Int) { [] },
    decide: fn(ctx: CommandContext(ReplyRecords, ReplyCaller, Int)) {
      case table.get(ctx.records.asked, ctx.input) {
        Ok(_) -> Ok([])
        Error(Nil) -> Ok([Asked(ctx.input)])
      }
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn reply() -> tazuna.Command(
  ReplyRecords,
  ReplyEvent,
  ReplyCaller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "reply",
    callers: tazuna.own(),
    accepts: fn(_k: Int) { [] },
    decide: fn(ctx: CommandContext(ReplyRecords, ReplyCaller, Int)) {
      Ok([Replied(ctx.input)])
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

/// Replies 10 ms after an ask, but says nothing of how late its timer may
/// fire, so nothing keeps the clock from passing the reply's deadline.
fn replier() -> tazuna.Machine(ReplyRecords, ReplyEvent, Int, Reply) {
  tazuna.machine(
    name: "replier",
    instances: fn(records: ReplyRecords) { table.keys(records.asked) },
    initial: Pending,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: TimerContext(ReplyRecords, Int, Reply)) {
        case ctx.state, table.get(ctx.records.asked, ctx.key) {
          Pending, Ok(at) ->
            Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(10)),
              enter: Replying,
            ))
          _, _ -> None
        }
      },
      firing: tazuna.no_bound(),
    ),
    effect: fn(ctx: tazuna.MachineContext(ReplyRecords, Int, Reply)) {
      case ctx.state {
        Replying -> [
          tazuna.send_command(
            command: reply(),
            input: ctx.key,
            on_answer: fn(_answer) { [] },
          ),
        ]
        Pending -> []
      }
    },
    invariants: fn(_ctx) { [] },
  )
}

/// `start` queues `close` and then `fan`. Run first, `fan` finds the gate open and queues two `set`s, which do not
/// commute. The engine runs `close` first, so the two `set`s wait together only in the other order.
fn gate() -> tazuna.Service(GateRecords) {
  tazuna.service(
    name: "gate",
    initial: GateRecords(open: True, last: 0),
    apply: gate_apply,
    declarations: [
      tazuna.declare_command(start()),
      tazuna.declare_command(close()),
      tazuna.declare_command(fan()),
      tazuna.declare_command(set()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [gate_reaction()],
    invariants: fn(_records: GateRecords) { [] },
    responses: [],
    cascade: 4,
    scenarios: [],
  )
}

fn gate_apply(
  ctx: tazuna.ApplyContext(GateRecords),
  event: GateEvent,
) -> GateRecords {
  case event {
    Closed(_) -> GateRecords(open: False, last: ctx.records.last)
    Set(n) -> GateRecords(open: ctx.records.open, last: n)
    Started(_) | Fanned(_) -> ctx.records
  }
}

fn start() -> tazuna.Command(
  GateRecords,
  GateEvent,
  GateCaller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "start",
    callers: tazuna.outside([Starter]),
    accepts: fn(_n: Int) { [] },
    decide: fn(ctx: CommandContext(GateRecords, GateCaller, Int)) {
      Ok([Started(ctx.input)])
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn close() -> tazuna.Command(
  GateRecords,
  GateEvent,
  GateCaller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "close",
    callers: tazuna.own(),
    accepts: fn(_n: Int) { [] },
    decide: fn(ctx: CommandContext(GateRecords, GateCaller, Int)) {
      Ok([Closed(ctx.input)])
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn fan() -> tazuna.Command(
  GateRecords,
  GateEvent,
  GateCaller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "fan",
    callers: tazuna.own(),
    accepts: fn(_n: Int) { [] },
    decide: fn(ctx: CommandContext(GateRecords, GateCaller, Int)) {
      case ctx.records.open {
        True -> Ok([Fanned(ctx.input)])
        False -> Ok([])
      }
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn set() -> tazuna.Command(
  GateRecords,
  GateEvent,
  GateCaller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "set",
    callers: tazuna.own(),
    accepts: fn(_n: Int) { [] },
    decide: fn(ctx: CommandContext(GateRecords, GateCaller, Int)) {
      Ok([Set(ctx.input)])
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn gate_reaction() -> tazuna.Reaction(GateRecords, GateEvent) {
  tazuna.reaction(
    name: "gate",
    react: fn(_ctx: tazuna.ReactionContext(GateRecords), event: GateEvent) {
      case event {
        Started(n) -> [
          tazuna.send_command(
            command: close(),
            input: n,
            on_answer: fn(_answer) { [] },
          ),
          tazuna.send_command(command: fan(), input: n, on_answer: fn(_answer) {
            []
          }),
        ]
        Fanned(n) -> [
          tazuna.send_command(command: set(), input: n, on_answer: fn(_answer) {
            []
          }),
          tazuna.send_command(
            command: set(),
            input: n + 1,
            on_answer: fn(_answer) { [] },
          ),
        ]
        Closed(_) | Set(_) -> []
      }
    },
  )
}
