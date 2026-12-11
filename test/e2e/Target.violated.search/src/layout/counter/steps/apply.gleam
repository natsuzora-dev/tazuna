import layout/counter/data/records.{type Event, type Records}
import tazuna

pub fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    records.Added(amount) -> records.Records(total: ctx.records.total + amount)
  }
}
