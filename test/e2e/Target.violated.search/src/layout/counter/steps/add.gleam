import layout/counter/data/records
import tazuna

pub fn add() -> tazuna.Command(
  records.Records,
  records.Event,
  records.Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(records.User, []),
    accepts: [tazuna.rule("positive", fn(amount) { amount > 0 })],
    decide: fn(ctx: tazuna.CommandContext(records.Records, records.Caller, Int)) {
      Ok([records.Added(ctx.input)])
    },
    ensures: [
      tazuna.rule(
        "grows",
        fn(after: tazuna.After(records.Records, records.Caller, Int)) {
          after.records.total > after.ctx.records.total
        },
      ),
    ],
  )
}
