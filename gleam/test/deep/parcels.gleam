//// An order of messages: what was sent first is heard last.

import tazuna.{
  type Id, type Input, type OwnPast, type Past, type Rule, type Topic, NoLimit,
}
import tazuna/bag
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Seen {
  Seen(parcel: Id, number: Int, town: String)
}

pub fn sightings() -> Topic(Seen) {
  tazuna.topic()
}

pub type Data {
  Data(last: Table(Id, Seen))
}

pub type Event {
  Moved(seen: Seen)
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [parcels()], externals: [
    tazuna.external(
      "carrier",
      inputs: [],
      outputs: [tazuna.sends(to: sightings(), promises: [numbers_go_up()])],
      deadlines: [],
    ),
  ])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

fn numbers_go_up() -> Rule(fn(Seen, Instant, Past) -> Bool) {
  tazuna.rule(fn(seen: Seen, _at, past) {
    seen.number > 0
    && bag.all(tazuna.history(past, sightings()), satisfying: fn(sent) {
      sent.message.parcel != seen.parcel || sent.message.number < seen.number
    })
  })
}

fn parcels() -> tazuna.Service {
  tazuna.service(
    "parcels",
    start: Data(last: table.new()),
    apply: fn(data: Data, event: Event) {
      Data(table.insert(data.last, event.seen.parcel, event.seen))
    },
    inputs: [hear_sightings()],
    outputs: [],
    always: [the_last_one_is_known()],
    deadlines: [],
    own_deadlines: [],
  )
}

fn hear_sightings() -> Input(Data, Event) {
  tazuna.on_message(
    from: sightings(),
    late_by: NoLimit,
    events: fn(data: Data, seen: Seen, _step) {
      case table.get(data.last, seen.parcel) {
        Ok(known) if known.number >= seen.number -> []
        _ -> [Moved(seen)]
      }
    },
  )
}

fn the_last_one_is_known() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.heard(own, sightings()), satisfying: fn(heard) {
      case table.get(data.last, heard.message.parcel) {
        Ok(known) -> known.number >= heard.message.number
        Error(Nil) -> False
      }
    })
  })
}
