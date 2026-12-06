import tazuna.{type CommandContext}

pub type Records {
  Records(count: Int)
}

pub type Event {
  Bumped
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Records), _e: Event) -> Records {
  let r = ctx.records
  Records(count: r.count + 1)
}

fn nobody() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "nobody",
    callers: tazuna.outside([]),
    accepts: fn(_n: Nil) { [] },
    decide: fn(_c: CommandContext(Records, Caller, Nil)) { Ok([Bumped]) },
    ensures: fn(_c, _r) { [] },
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(
        tazuna.service(
          name: "counter",
          initial: Records(count: 0),
          apply: apply,
          declarations: [
            tazuna.declare_command(nobody()),
          ],
          subscriptions: [],
          machines: [],
          reactions: [],
          invariants: fn(_r) { [] },
          responses: [],
          cascade: 2,
          scenarios: [],
        ),
      ),
    ],
    externals: [],
  )
}
