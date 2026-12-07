import layout/counter/data/records.{
  type Caller, type Event, type Records, Added, User,
}
import tazuna.{type CommandContext}

pub fn add() -> tazuna.Command(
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
    accepts: fn(amount) { [#("positive", amount > 0)] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: fn(ctx: CommandContext(Records, Caller, Int), after: Records) {
      [#("grows", after.total > ctx.records.total)]
    },
  )
}
