import layout/counter/data/records.{type Event, type Records, Added, Records}
import tazuna

pub fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Added(amount) -> Records(total: ctx.records.total + amount)
  }
}
