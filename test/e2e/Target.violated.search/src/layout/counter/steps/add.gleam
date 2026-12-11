import layout/counter/data/data
import tazuna

pub fn add() -> tazuna.Command(
  data.Data,
  data.Event,
  data.Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(data.User, []),
    validates: [tazuna.rule("positive", fn(amount) { amount > 0 })],
    decide: fn(ctx: tazuna.CommandContext(data.Data, data.Caller, Int)) {
      Ok([data.Added(ctx.payload)])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(data.Data, data.Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}
