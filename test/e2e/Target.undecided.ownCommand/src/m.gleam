import gleam/option
import tazuna
import tazuna/duration
import tazuna/instant

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type Marks {
  Marks(
    h: option.Option(instant.Instant),
    at: option.Option(instant.Instant),
    hit: Bool,
  )
}

pub type MarkEvent {
  Opened(h: instant.Instant)
  Marked(at: instant.Instant)
  Hit
}

pub type Miss {
  Miss
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.any_service(counter()), tazuna.any_service(probe())],
    externals: [
      tazuna.external(name: "mail", declarations: [
        tazuna.declare_external_command(send()),
      ]),
    ],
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
        service: counter(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
          values: [],
        ),
        search: tazuna.search(max_steps: 5),
      ),
      tazuna.scope(
        service: probe(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 5,
          max_states: 10_000,
          items_at_most: 1,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(open()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
            tazuna.values(
              of: tazuna.command_input(mark()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
            tazuna.values(
              of: tazuna.command_input(check()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(audit()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [notify()],
    invariants: [
      tazuna.rule("not_negative", fn(data: Data) { data.total >= 0 }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added(n) -> Data(total: data.total + n)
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

fn audit() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Int)) { Ok([]) },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn notify() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_ctx: tazuna.ReactionContext(Data), event: Event) {
      case event {
        Added(n) -> [
          tazuna.request_external_command(
            command: send(),
            payload: n,
            on_response: fn(_response) { [] },
          ),
          tazuna.request_command(
            command: audit(),
            payload: n,
            on_response: fn(_response) { [] },
          ),
        ]
      }
    },
  )
}

fn probe() -> tazuna.Service(Marks) {
  tazuna.service(
    name: "probe",
    initial: Marks(h: option.None, at: option.None, hit: False),
    apply: apply_mark,
    declarations: [
      tazuna.declare_command(open()),
      tazuna.declare_command(mark()),
      tazuna.declare_command(check()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply_mark(ctx: tazuna.ApplyContext(Marks), event: MarkEvent) -> Marks {
  let data = ctx.data
  case event {
    Opened(h) -> Marks(..data, h: option.Some(h))
    Marked(at) -> Marks(..data, at: option.Some(at))
    Hit -> Marks(..data, hit: True)
  }
}

fn open() -> tazuna.Command(
  Marks,
  MarkEvent,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Marks, Caller, Int)) {
      Ok([Opened(instant.add(ctx.now, duration.milliseconds(1000)))])
    },
    ensures: [],
  )
}

fn mark() -> tazuna.Command(
  Marks,
  MarkEvent,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Marks, Caller, Int)) {
      Ok([Marked(instant.add(ctx.now, duration.milliseconds(50)))])
    },
    ensures: [],
  )
}

fn check() -> tazuna.Command(
  Marks,
  MarkEvent,
  Caller,
  Int,
  Miss,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Marks, Caller, Int)) {
      case ctx.data.h, ctx.data.at {
        option.Some(h), option.Some(at) ->
          case
            instant.is_after(
              instant.add(ctx.now, duration.milliseconds(30)),
              at,
            )
            && instant.is_after(
              at,
              instant.add(ctx.now, duration.milliseconds(10)),
            )
            && instant.is_before(
              instant.add(ctx.now, duration.milliseconds(200)),
              h,
            )
            && instant.is_after(
              instant.add(ctx.now, duration.milliseconds(210)),
              h,
            )
          {
            True -> Ok([Hit])
            False -> Error(Miss)
          }
        _, _ -> Error(Miss)
      }
    },
    ensures: [],
  )
}

fn send() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}
