//// Something that only the past shows: a pump that is stopped and started
//// again gives a dose each time.

import gleam/option.{type Option, None, Some}
import tazuna.{
  type Ask, type Input, type OwnPast, type Row, type Rule, type Step, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table

pub type Data {
  Data(next: Option(Instant), last: Option(Instant))
}

pub type Event {
  Dosed(next: Instant, at: Instant)
  Stopped
}

pub type Caller {
  Nurse
}

pub type Refusal {
  TooSoon
  NotNow
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "pump",
        start: Data(next: None, last: None),
        apply: fn(data: Data, event: Event) {
          case event {
            Dosed(next:, at:) -> Data(next: Some(next), last: Some(at))
            Stopped -> Data(..data, next: None)
          }
        },
        inputs: [begin(), stop(), dose()],
        outputs: [],
        always: [no_five_doses_in_two_hours()],
        deadlines: [],
        own_deadlines: [],
      ),
    ],
    externals: [],
  )
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

fn dosed(step: Step) -> Event {
  Dosed(next: instant.add(step.now, duration.hours(1)), at: step.now)
}

fn begin() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Nil)) { True },
    requires: [],
    events: fn(data: Data, _ask, step: Step) {
      case data.next, data.last {
        None, Some(last) ->
          case
            instant.is_before(step.now, instant.add(last, duration.hours(1)))
          {
            True -> Error(TooSoon)
            False -> Ok([dosed(step)])
          }
        None, None -> Ok([dosed(step)])
        Some(_), _ -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn stop() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Nil)) { True },
    requires: [],
    events: fn(data: Data, _ask, _step) {
      case data.next {
        Some(_) -> Ok([Stopped])
        None -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn dose() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { table.from_list([#(0, data.next)]) },
    due: fn(next) { next },
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, _row: Row(Int, Option(Instant)), step: Step) {
      [dosed(step)]
    },
  )
}

fn no_five_doses_in_two_hours() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(_data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(last) {
      bag.count(own.events, where: fn(event) {
        event.message != Stopped
        && !instant.is_after(event.at, last.at)
        && instant.is_after(event.at, instant.add(last.at, duration.hours(-2)))
      })
      < 5
    })
  })
}
