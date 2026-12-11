import gleam/option
import tazuna
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type AlarmRecords {
  AlarmRecords(
    opened: table.Table(Int, instant.Instant),
    armed: table.Table(Int, instant.Instant),
  )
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
  ReplyRecords(asked: table.Table(Int, instant.Instant))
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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(counter()),
      tazuna.any_service(alarms()),
      tazuna.any_service(ledger()),
      tazuna.any_service(replies()),
    ],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: replies(),
        bounds: tazuna.bounds(max_items: 1, except: [
          tazuna.bound(
            of: tazuna.table_field(fn(data: ReplyRecords) { data.asked }),
            max_items: 1,
          ),
        ]),
        explore: tazuna.explore(
          max_depth: 3,
          max_states: 100,
          items_at_most: 1,
          advances: [duration.milliseconds(5)],
          values: [
            tazuna.values(
              of: tazuna.command_input(ask()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 3),
      ),
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 3,
          max_states: 100,
          items_at_most: 1,
          advances: [duration.milliseconds(5)],
          values: [
            tazuna.values(
              of: tazuna.command_input(add()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 3),
      ),
      tazuna.scope(
        service: alarms(),
        bounds: tazuna.bounds(max_items: 1, except: [
          tazuna.bound(
            of: tazuna.table_field(fn(data: AlarmRecords) { data.opened }),
            max_items: 1,
          ),
          tazuna.bound(
            of: tazuna.table_field(fn(data: AlarmRecords) { data.armed }),
            max_items: 1,
          ),
        ]),
        explore: tazuna.explore(
          max_depth: 6,
          max_states: 1000,
          items_at_most: 1,
          advances: [duration.milliseconds(60)],
          values: [
            tazuna.values(
              of: tazuna.command_input(open()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
            tazuna.values(
              of: tazuna.command_input(arm()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 5),
      ),
      tazuna.scope(
        service: ledger(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 1,
          max_states: 10,
          items_at_most: 1,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(put()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 2),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("below_three", fn(data: Data) { data.total < 3 }),
    ],
    deadlines: [
      tazuna.deadline(
        name: "acknowledged",
        after: fn(_event: Event) { True },
        then: fn(_t: Event, _event: Event) { False },
        within: duration.milliseconds(1),
        at: fn(_data: Data, _event: Event) { option.None },
      ),
    ],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Added(n) -> Data(total: ctx.data.total + n)
  }
}

fn add() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload)])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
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
    invariants: [],
    deadlines: [
      tazuna.deadline(
        name: "nothing_answers_an_arming",
        after: fn(event: AlarmEvent) {
          case event {
            Armed(_) -> True
            Opened(_) -> False
          }
        },
        then: fn(_t: AlarmEvent, _event: AlarmEvent) { False },
        within: duration.milliseconds(10),
        at: arming_deadline,
      ),
    ],
    cascade_limit: 1,
  )
}

fn alarm_apply(
  ctx: tazuna.ApplyContext(AlarmRecords),
  event: AlarmEvent,
) -> AlarmRecords {
  let data = ctx.data
  case event {
    Opened(k) ->
      AlarmRecords(..data, opened: table.insert(data.opened, k, ctx.now))
    Armed(k) ->
      AlarmRecords(
        ..data,
        armed: table.insert(
          data.armed,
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
    callers: tazuna.outside(Opener, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(AlarmRecords, AlarmCaller, Int)) {
      case table.get(ctx.data.opened, ctx.payload) {
        Ok(_) -> Ok([])
        Error(Nil) -> Ok([Opened(ctx.payload)])
      }
    },
    ensures: [],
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
    callers: tazuna.outside(Opener, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(AlarmRecords, AlarmCaller, Int)) {
      case
        table.get(ctx.data.opened, ctx.payload),
        table.get(ctx.data.armed, ctx.payload)
      {
        Ok(at), Error(Nil) ->
          case
            instant.is_after(
              ctx.now,
              instant.add(at, duration.milliseconds(50)),
            )
          {
            True -> Ok([Armed(ctx.payload)])
            False -> Ok([])
          }
        _, _ -> Ok([])
      }
    },
    ensures: [],
  )
}

fn alarm() -> tazuna.Machine(AlarmRecords, AlarmEvent, Int, Phase) {
  tazuna.machine(
    name: "alarm",
    instances: fn(data: AlarmRecords) { table.keys(data.armed) },
    initial: Waiting,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(AlarmRecords, Int, Phase)) {
        case ctx.state, table.get(ctx.data.opened, ctx.key) {
          Waiting, Ok(at) ->
            option.Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(50)),
              enter: Rang,
            ))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    entry: fn(_ctx) { [] },
    invariants: [],
  )
}

fn arming_deadline(
  data: AlarmRecords,
  trigger: AlarmEvent,
) -> option.Option(instant.Instant) {
  case trigger {
    Armed(k) ->
      case table.get(data.armed, k) {
        Ok(at) -> option.Some(at)
        Error(Nil) -> option.None
      }
    Opened(_) -> option.None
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
    invariants: [],
    deadlines: [],
    cascade_limit: 2,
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
    callers: tazuna.outside(Clerk, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(LedgerRecords, LedgerCaller, Int)) {
      Ok([Put(ctx.payload)])
    },
    ensures: [],
  )
}

fn write() -> tazuna.Command(
  LedgerRecords,
  LedgerEvent,
  LedgerCaller,
  Int,
  tazuna.Never,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(LedgerRecords, LedgerCaller, Int)) {
      Ok([Written(ctx.payload)])
    },
    ensures: [],
  )
}

fn copy() -> tazuna.Reaction(LedgerRecords, LedgerEvent) {
  tazuna.reaction(
    name: "copy",
    react: fn(_ctx: tazuna.ReactionContext(LedgerRecords), event: LedgerEvent) {
      case event {
        Put(n) -> [
          tazuna.request_command(
            command: write(),
            payload: n,
            on_response: fn(_response) { [] },
          ),
          tazuna.request_command(
            command: write(),
            payload: n + 1,
            on_response: fn(_response) { [] },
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
    invariants: [],
    deadlines: [
      tazuna.deadline(
        name: "an_ask_is_replied_to",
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
        at: fn(data: ReplyRecords, t: ReplyEvent) {
          case t {
            Asked(k) ->
              case table.get(data.asked, k) {
                Ok(at) ->
                  option.Some(instant.add(at, duration.milliseconds(10)))
                Error(Nil) -> option.None
              }
            Replied(_) -> option.None
          }
        },
      ),
    ],
    cascade_limit: 1,
  )
}

fn reply_apply(
  ctx: tazuna.ApplyContext(ReplyRecords),
  event: ReplyEvent,
) -> ReplyRecords {
  case event {
    Asked(k) -> ReplyRecords(asked: table.insert(ctx.data.asked, k, ctx.now))
    Replied(k) -> ReplyRecords(asked: table.delete(ctx.data.asked, k))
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
    callers: tazuna.outside(Asker, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(ReplyRecords, ReplyCaller, Int)) {
      case table.get(ctx.data.asked, ctx.payload) {
        Ok(_) -> Ok([])
        Error(Nil) -> Ok([Asked(ctx.payload)])
      }
    },
    ensures: [],
  )
}

fn reply() -> tazuna.Command(
  ReplyRecords,
  ReplyEvent,
  ReplyCaller,
  Int,
  tazuna.Never,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(ReplyRecords, ReplyCaller, Int)) {
      Ok([Replied(ctx.payload)])
    },
    ensures: [],
  )
}

/// Replies 10 ms after an ask, but says nothing of how late its timer may
/// fire, so nothing keeps the clock from passing the reply's deadline.
fn replier() -> tazuna.Machine(ReplyRecords, ReplyEvent, Int, Reply) {
  tazuna.machine(
    name: "replier",
    instances: fn(data: ReplyRecords) { table.keys(data.asked) },
    initial: Pending,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(ReplyRecords, Int, Reply)) {
        case ctx.state, table.get(ctx.data.asked, ctx.key) {
          Pending, Ok(at) ->
            option.Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(10)),
              enter: Replying,
            ))
          _, _ -> option.None
        }
      },
      lateness: tazuna.unbounded(),
    ),
    entry: fn(ctx: tazuna.MachineContext(ReplyRecords, Int, Reply)) {
      case ctx.state {
        Replying -> [
          tazuna.request_command(
            command: reply(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
        Pending -> []
      }
    },
    invariants: [],
  )
}
