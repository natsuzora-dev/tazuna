import layout/counter/data/data
import tazuna

pub fn apply(
  ctx: tazuna.ApplyContext(data.Data),
  event: data.Event,
) -> data.Data {
  case event {
    data.Added(amount) -> data.Data(total: ctx.data.total + amount)
  }
}
