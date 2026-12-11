import layout/counter/data/records
import tazuna

pub fn apply(
  ctx: tazuna.ApplyContext(records.Records),
  event: records.Event,
) -> records.Records {
  case event {
    records.Added(amount) -> records.Records(total: ctx.records.total + amount)
  }
}
