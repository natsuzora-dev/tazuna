import tazuna.{type CommandContext}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Ticked(at: Int)
  Sent
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Records), _e: Event) -> Records {
  let r = ctx.records
  r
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
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(c: CommandContext(Records, Caller, Int)) {
      Ok([Ticked(c.input)])
    },
    ensures: [],
  )
}

/// The clock's source, as the clock defines it.
fn tick() -> tazuna.Source(Clock, Int) {
  tazuna.source(name: "tick")
}

/// The clock's source again, but carrying the mail's owner type.
fn tick_of_mail() -> tazuna.Source(Mail, Int) {
  tazuna.source(name: "tick")
}

fn send() -> tazuna.ExternalCommand(Mail, String, Nil, Nil) {
  tazuna.external_command(name: "send")
}

/// The mail's command, but carrying the clock's owner type.
fn send_of_clock() -> tazuna.ExternalCommand(Clock, String, Nil, Nil) {
  tazuna.external_command(name: "send")
}

fn notify() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_c: tazuna.ReactionContext(Records), _e: Event) {
      [
        tazuna.request_command(
          command: send_of_clock(),
          input: "hi",
          on_answer: fn(_a) { [Sent] },
        ),
      ]
    },
  )
}

fn tasks() -> tazuna.Service(Records) {
  tazuna.service(
    name: "tasks",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [tazuna.subscribe(to: tick_of_mail(), wrap: Ticked)],
    machines: [],
    reactions: [notify()],
    invariants: [],
    responses: [],
    cascade: 10,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks())], externals: [
    tazuna.external(owner: Clock, name: "clock", declarations: [
      tazuna.declare_source(tick()),
    ]),
    tazuna.external(owner: Mail, name: "mail", declarations: [
      tazuna.declare_external_command(send()),
    ]),
    tazuna.external(owner: Nil, name: "post", declarations: []),
  ])
}

pub type Clock {
  Clock
}

pub type Mail {
  Mail
}
