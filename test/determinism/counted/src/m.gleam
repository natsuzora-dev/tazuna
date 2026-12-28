//// Rules that break only after many steps in one direction, each seen in one place of the data: a number that `add`
//// raises by one, how many alike items `open` puts in a bag, a duration that `work` adds to, a text that `advance`
//// moves on, and how often `retry` sent a mail again, which only the request that waits holds. The other commands have
//// nothing to do with any of them.

import gleam/option
import tazuna
import tazuna/bag
import tazuna/duration

pub type Data {
  Data(
    total: Int,
    open: bag.Bag(Int),
    worked: duration.Duration,
    status: String,
    gave_up: Bool,
    paused: Bool,
    noted: Bool,
    flagged: Bool,
    shared: Bool,
    pinned: Bool,
    muted: Bool,
  )
}

pub type Event {
  Added
  Opened
  Worked
  Advanced
  Mailed
  MailFailed(times: Int)
  MailSent
  SetPaused(on: Bool)
  SetNoted(on: Bool)
  SetFlagged(on: Bool)
  SetShared(on: Bool)
  SetPinned(on: Bool)
  SetMuted(on: Bool)
}

pub type Caller {
  User
}

pub type Refusal {
  Refused
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(beta())], externals: [
    tazuna.external(name: "mailer", declarations: [
      tazuna.declare_external_command(send()),
    ]),
  ])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [scope(beta())],
  )
}

fn scope(service: tazuna.Service(Data)) -> tazuna.Scope {
  tazuna.scope(
    service: service,
    bounds: tazuna.bounds(max_items: 20, except: []),
    explore: tazuna.explore(
      advances: [],
      values: tazuna.values(ints: [], strings: [], dates: [], outside_ids: 0),
      except: [],
    ),
    search: tazuna.search(max_steps: 5),
  )
}

fn beta() -> tazuna.Service(Data) {
  tazuna.service(
    name: "beta",
    initial: Data(
      total: 0,
      open: bag.from_list([]),
      worked: duration.minutes(0),
      status: "new",
      gave_up: False,
      paused: False,
      noted: False,
      flagged: False,
      shared: False,
      pinned: False,
      muted: False,
    ),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(open()),
      tazuna.declare_command(work()),
      tazuna.declare_command(advance()),
      tazuna.declare_command(mail()),
      tazuna.declare_command(set_paused()),
      tazuna.declare_command(set_noted()),
      tazuna.declare_command(set_flagged()),
      tazuna.declare_command(set_shared()),
      tazuna.declare_command(set_pinned()),
      tazuna.declare_command(set_muted()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [retry()],
    invariants: invariants(),
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added -> Data(..data, total: data.total + 1)
    Opened -> Data(..data, open: bag.insert(data.open, 1))
    Worked ->
      Data(..data, worked: duration.add(data.worked, duration.minutes(10)))
    Advanced -> Data(..data, status: next(data.status))
    Mailed -> data
    MailFailed(times) -> Data(..data, gave_up: data.gave_up || times >= 7)
    MailSent -> data
    SetPaused(on) -> Data(..data, paused: on)
    SetNoted(on) -> Data(..data, noted: on)
    SetFlagged(on) -> Data(..data, flagged: on)
    SetShared(on) -> Data(..data, shared: on)
    SetPinned(on) -> Data(..data, pinned: on)
    SetMuted(on) -> Data(..data, muted: on)
  }
}

fn next(status: String) -> String {
  case status {
    "new" -> "read"
    "read" -> "answered"
    "answered" -> "sent"
    "sent" -> "seen"
    "seen" -> "paid"
    "paid" -> "packed"
    "packed" -> "shipped"
    _ -> "closed"
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Nil)) { Ok([Added]) },
    ensures: [],
  )
}

fn open() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Nil)) { Ok([Opened]) },
    ensures: [],
  )
}

fn work() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Nil)) { Ok([Worked]) },
    ensures: [],
  )
}

fn advance() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Nil)) {
      Ok([Advanced])
    },
    ensures: [],
  )
}

fn mail() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Nil)) { Ok([Mailed]) },
    ensures: [],
  )
}

fn send() -> tazuna.ExternalCommand(Nil, Nil, Refusal) {
  tazuna.external_command()
}

fn retry() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(react: fn(_ctx: tazuna.ReactionContext(Data), event) {
    case event {
      Mailed -> [send_after(0)]
      MailFailed(times) if times < 7 -> [send_after(times)]
      _ -> []
    }
  })
}

fn send_after(times: Int) -> tazuna.Request(Event) {
  tazuna.request_external_command(
    command: send(),
    payload: Nil,
    on_response: fn(response) {
      case response {
        Ok(_) -> [MailSent]
        Error(_) -> [MailFailed(times + 1)]
      }
    },
  )
}

fn set_paused() -> tazuna.Command(Data, Event, Caller, Bool, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Bool)) {
      Ok([SetPaused(ctx.payload)])
    },
    ensures: [],
  )
}

fn set_noted() -> tazuna.Command(Data, Event, Caller, Bool, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Bool)) {
      Ok([SetNoted(ctx.payload)])
    },
    ensures: [],
  )
}

fn set_flagged() -> tazuna.Command(Data, Event, Caller, Bool, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Bool)) {
      Ok([SetFlagged(ctx.payload)])
    },
    ensures: [],
  )
}

fn set_shared() -> tazuna.Command(Data, Event, Caller, Bool, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Bool)) {
      Ok([SetShared(ctx.payload)])
    },
    ensures: [],
  )
}

fn set_pinned() -> tazuna.Command(Data, Event, Caller, Bool, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Bool)) {
      Ok([SetPinned(ctx.payload)])
    },
    ensures: [],
  )
}

fn set_muted() -> tazuna.Command(Data, Event, Caller, Bool, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Bool)) {
      Ok([SetMuted(ctx.payload)])
    },
    ensures: [],
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [
    tazuna.rule("under_20", fn(data: Data) { data.total < 20 }),
    tazuna.rule("fewer_than_20_open", fn(data: Data) {
      bag.size(data.open) < 20
    }),
    tazuna.rule("not_worked_two_hours", fn(data: Data) {
      data.worked != duration.hours(2)
    }),
    tazuna.rule("not_closed", fn(data: Data) { data.status != "closed" }),
    tazuna.rule("not_given_up", fn(data: Data) { !data.gave_up }),
  ]
}
