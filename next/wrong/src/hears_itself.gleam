import base.{type In, type Out, Counted}
import tazuna.{NoLimit}
import tazuna/bag
import topics.{type Count, Count}

pub fn spec() -> tazuna.Spec {
  base.alone(base.counts([hear()], [tell()], []))
}

fn hear() -> In {
  tazuna.on_message(
    from: topics.counts(),
    late_by: NoLimit,
    events: fn(_data, told: Count, _step) { [Counted(told.id, told.count)] },
  )
}

fn tell() -> Out {
  tazuna.send(
    to: topics.counts(),
    messages: fn(event) {
      case event {
        Counted(id:, count:) -> bag.from_list([Count(id:, count: count + 1)])
        _ -> bag.from_list([])
      }
    },
    promises: [],
  )
}
