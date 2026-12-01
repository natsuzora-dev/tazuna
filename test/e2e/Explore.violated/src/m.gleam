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

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  case e {
    Added(n) -> Records(total: ctx.records.total + n)
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Int, Caller)) { Ok([Added(c.input)]) },
    ensures: fn(c: CommandContext(Records, Int, Caller), r: Records) {
      [#("grows", r.total > c.records.total)]
    },
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    init: Records(total: 0),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(add())],
    machines: [],
    reactions: [],
    invariants: fn(r: Records) { [#("below three", r.total < 3)] },
    responses: [
      tazuna.response(
        name: "acknowledged",
        after: fn(_e: Event) { True },
        then: fn(_t: Event, _e: Event) { False },
        within: duration.milliseconds(1),
        deadline: fn(_r: Records, _e: Event) { None },
      ),
    ],
    cascade: 1,
    scenarios: [],
  )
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

fn alarm_apply(
  ctx: tazuna.ApplyContext(AlarmRecords),
  e: AlarmEvent,
) -> AlarmRecords {
  let r = ctx.records
  case e {
    Opened(k) -> AlarmRecords(..r, opened: table.insert(r.opened, k, ctx.now))
    Armed(k) ->
      AlarmRecords(
        ..r,
        armed: table.insert(
          r.armed,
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
) {
  tazuna.command(
    name: "open",
    callers: [tazuna.Outside(Opener)],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: CommandContext(AlarmRecords, Int, AlarmCaller)) {
      case table.get(c.records.opened, c.input) {
        Some(_) -> Ok([])
        None -> Ok([Opened(c.input)])
      }
    },
    ensures: fn(_c, _r) { [] },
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
) {
  tazuna.command(
    name: "arm",
    callers: [tazuna.Outside(Opener)],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: CommandContext(AlarmRecords, Int, AlarmCaller)) {
      case
        table.get(c.records.opened, c.input),
        table.get(c.records.armed, c.input)
      {
        Some(at), None ->
          case
            instant.is_after(c.now, instant.add(at, duration.milliseconds(50)))
          {
            True -> Ok([Armed(c.input)])
            False -> Ok([])
          }
        _, _ -> Ok([])
      }
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn alarm() -> tazuna.Machine(AlarmRecords, AlarmEvent, Int, Phase) {
  tazuna.machine(
    name: "alarm",
    instances: fn(r: AlarmRecords) { table.keys(r.armed) },
    initial: Waiting,
    on: fn(_c, _e) { tazuna.Stay },
    timer: tazuna.timer(
      due: fn(c: TimerContext(Int, Phase, AlarmRecords)) {
        case c.state, table.get(c.records.opened, c.key) {
          Waiting, Some(at) ->
            Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(50)),
              enter: Rang,
            ))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(_c) { None },
    invariants: fn(_c) { [] },
  )
}

fn arming_deadline(r: AlarmRecords, trigger: AlarmEvent) -> Option(Instant) {
  case trigger {
    Armed(k) -> table.get(r.armed, k)
    Opened(_) -> None
  }
}

fn alarms() -> tazuna.Service(AlarmRecords) {
  tazuna.service(
    name: "alarms",
    init: AlarmRecords(opened: table.new(), armed: table.new()),
    apply: alarm_apply,
    subscribes: [],
    declares: [tazuna.declare_command(open()), tazuna.declare_command(arm())],
    machines: [tazuna.erase_machine(alarm())],
    reactions: [],
    invariants: fn(_r: AlarmRecords) { [] },
    responses: [
      tazuna.response(
        name: "nothing answers an arming",
        after: fn(e: AlarmEvent) {
          case e {
            Armed(_) -> True
            Opened(_) -> False
          }
        },
        then: fn(_t: AlarmEvent, _e: AlarmEvent) { False },
        within: duration.milliseconds(10),
        deadline: arming_deadline,
      ),
    ],
    cascade: 1,
    scenarios: [],
  )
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

fn ledger_apply(
  _ctx: tazuna.ApplyContext(LedgerRecords),
  e: LedgerEvent,
) -> LedgerRecords {
  case e {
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
) {
  tazuna.command(
    name: "put",
    callers: [tazuna.Outside(Clerk)],
    accepts: fn(_n: Int) { [] },
    decide: fn(c: CommandContext(LedgerRecords, Int, LedgerCaller)) {
      Ok([Put(c.input)])
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn write() -> tazuna.Command(
  LedgerRecords,
  LedgerEvent,
  LedgerCaller,
  Int,
  tazuna.Never,
) {
  tazuna.command(
    name: "write",
    callers: [tazuna.Own],
    accepts: fn(_n: Int) { [] },
    decide: fn(c: CommandContext(LedgerRecords, Int, LedgerCaller)) {
      Ok([Written(c.input)])
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn copy() -> tazuna.Reaction(LedgerRecords, LedgerEvent) {
  tazuna.reaction(
    name: "copy",
    react: fn(_c: tazuna.ReactionContext(LedgerRecords), e: LedgerEvent) {
      case e {
        Put(n) -> [
          tazuna.send_command(command: write(), input: n, on_answer: fn(_a) {
            []
          }),
          tazuna.send_command(command: write(), input: n + 1, on_answer: fn(_a) {
            []
          }),
        ]
        Written(_) -> []
      }
    },
  )
}

fn ledger() -> tazuna.Service(LedgerRecords) {
  tazuna.service(
    name: "ledger",
    init: LedgerRecords(last: 0),
    apply: ledger_apply,
    subscribes: [],
    declares: [tazuna.declare_command(put()), tazuna.declare_command(write())],
    machines: [],
    reactions: [copy()],
    invariants: fn(_r: LedgerRecords) { [] },
    responses: [],
    cascade: 2,
    scenarios: [],
  )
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

fn reply_apply(
  ctx: tazuna.ApplyContext(ReplyRecords),
  e: ReplyEvent,
) -> ReplyRecords {
  case e {
    Asked(k) -> ReplyRecords(asked: table.insert(ctx.records.asked, k, ctx.now))
    Replied(k) -> ReplyRecords(asked: table.remove(ctx.records.asked, k))
  }
}

fn ask() -> tazuna.Command(
  ReplyRecords,
  ReplyEvent,
  ReplyCaller,
  Int,
  tazuna.Never,
) {
  tazuna.command(
    name: "ask",
    callers: [tazuna.Outside(Asker)],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: CommandContext(ReplyRecords, Int, ReplyCaller)) {
      case table.get(c.records.asked, c.input) {
        Some(_) -> Ok([])
        None -> Ok([Asked(c.input)])
      }
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn reply() -> tazuna.Command(
  ReplyRecords,
  ReplyEvent,
  ReplyCaller,
  Int,
  tazuna.Never,
) {
  tazuna.command(
    name: "reply",
    callers: [tazuna.Own],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: CommandContext(ReplyRecords, Int, ReplyCaller)) {
      Ok([Replied(c.input)])
    },
    ensures: fn(_c, _r) { [] },
  )
}

/// Replies 10 ms after an ask, but says nothing of how late its timer may
/// fire, so nothing keeps the clock from passing the reply's deadline.
fn replier() -> tazuna.Machine(ReplyRecords, ReplyEvent, Int, Reply) {
  tazuna.machine(
    name: "replier",
    instances: fn(r: ReplyRecords) { table.keys(r.asked) },
    initial: Pending,
    on: fn(_c, _e) { tazuna.Stay },
    timer: tazuna.timer(
      due: fn(c: TimerContext(Int, Reply, ReplyRecords)) {
        case c.state, table.get(c.records.asked, c.key) {
          Pending, Some(at) ->
            Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(10)),
              enter: Replying,
            ))
          _, _ -> None
        }
      },
      firing: tazuna.no_bound(),
    ),
    effect: fn(c: tazuna.MachineContext(Int, Reply, ReplyRecords)) {
      case c.state {
        Replying ->
          Some(
            tazuna.send_command(
              command: reply(),
              input: c.key,
              on_answer: fn(_a) { [] },
            ),
          )
        Pending -> None
      }
    },
    invariants: fn(_c) { [] },
  )
}

fn replies() -> tazuna.Service(ReplyRecords) {
  tazuna.service(
    name: "replies",
    init: ReplyRecords(asked: table.new()),
    apply: reply_apply,
    subscribes: [],
    declares: [tazuna.declare_command(ask()), tazuna.declare_command(reply())],
    machines: [tazuna.erase_machine(replier())],
    reactions: [],
    invariants: fn(_r: ReplyRecords) { [] },
    responses: [
      tazuna.response(
        name: "an ask is replied to",
        after: fn(e: ReplyEvent) {
          case e {
            Asked(_) -> True
            Replied(_) -> False
          }
        },
        then: fn(t: ReplyEvent, e: ReplyEvent) {
          case t, e {
            Asked(k), Replied(j) -> k == j
            _, _ -> False
          }
        },
        within: duration.milliseconds(10),
        deadline: fn(r: ReplyRecords, t: ReplyEvent) {
          case t {
            Asked(k) ->
              case table.get(r.asked, k) {
                Some(at) -> Some(instant.add(at, duration.milliseconds(10)))
                None -> None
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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.erase_service(counter()),
      tazuna.erase_service(alarms()),
      tazuna.erase_service(ledger()),
      tazuna.erase_service(replies()),
    ],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: replies(),
      creates: [
        tazuna.create(table: fn(r: ReplyRecords) { r.asked }, at_most: 1),
      ],
      others_at_most: 1,
      steps: 3,
      explore_depth: 3,
      explore_states: 100,
      waits: [duration.milliseconds(5)],
      values: [
        tazuna.values(of: tazuna.declare_command(ask()), try: [tazuna.ints([1])]),
      ],
    ),
    tazuna.scope(
      service: counter(),
      creates: [],
      others_at_most: 1,
      steps: 3,
      explore_depth: 3,
      explore_states: 100,
      waits: [duration.milliseconds(5)],
      values: [
        tazuna.values(of: tazuna.declare_command(add()), try: [tazuna.ints([1])]),
      ],
    ),
    tazuna.scope(
      service: alarms(),
      creates: [
        tazuna.create(table: fn(r: AlarmRecords) { r.opened }, at_most: 1),
        tazuna.create(table: fn(r: AlarmRecords) { r.armed }, at_most: 1),
      ],
      others_at_most: 1,
      steps: 5,
      explore_depth: 6,
      explore_states: 1000,
      waits: [duration.milliseconds(60)],
      values: [
        tazuna.values(of: tazuna.declare_command(open()), try: [
          tazuna.ints([1]),
        ]),
        tazuna.values(of: tazuna.declare_command(arm()), try: [tazuna.ints([1])]),
      ],
    ),
    tazuna.scope(
      service: ledger(),
      creates: [],
      others_at_most: 1,
      steps: 2,
      explore_depth: 1,
      explore_states: 10,
      waits: [],
      values: [
        tazuna.values(of: tazuna.declare_command(put()), try: [tazuna.ints([1])]),
      ],
    ),
  ])
}
