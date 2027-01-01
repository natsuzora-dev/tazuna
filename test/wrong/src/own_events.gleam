import base.{type In, type Out, Counted}
import tazuna.{NoLimit}
import tazuna/bag

pub fn spec() -> tazuna.Spec {
  base.alone(base.counts([hear()], [tell()], []))
}

fn hear() -> In {
  tazuna.on_message(
    from: tazuna.own_events(),
    late_by: NoLimit,
    events: fn(_data, event: base.Event, _step) { [event] },
  )
}

fn tell() -> Out {
  tazuna.send(
    to: tazuna.own_events(),
    messages: fn(event) {
      case event {
        Counted(..) -> bag.from_list([event])
        _ -> bag.from_list([])
      }
    },
    promises: [],
  )
}
