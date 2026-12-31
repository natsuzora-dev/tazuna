//// A late message: the answer comes after nobody waits for it any more.

import gleam/option.{None, Some}
import tazuna.{
  type Ask, type Id, type Input, type OwnPast, type Past, type Row, type Rule,
  type Step, type Topic, AtMost, NoLimit,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type PriceWanted {
  PriceWanted(quote: Id)
}

pub type Price {
  Price(quote: Id, cents: Int)
}

pub fn wanted() -> Topic(PriceWanted) {
  tazuna.topic()
}

pub fn prices() -> Topic(Price) {
  tazuna.topic()
}

pub type State {
  Waiting(until: Instant)
  Priced(cents: Int)
  GivenUp
}

pub type Data {
  Data(quotes: Table(Id, State))
}

pub type Event {
  Asked(quote: Id, until: Instant)
  Answered(quote: Id, cents: Int)
  GaveUp(quote: Id)
}

pub type Caller {
  Buyer
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [quotes()], externals: [
    tazuna.external(
      "market",
      inputs: [tazuna.receives(from: wanted())],
      outputs: [tazuna.sends(to: prices(), promises: [only_what_was_asked()])],
      deadlines: [],
    ),
  ])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

fn only_what_was_asked() -> Rule(fn(Price, Instant, Past) -> Bool) {
  tazuna.rule(fn(price: Price, _at, past) {
    price.cents > 0
    && bag.any(tazuna.history(past, wanted()), satisfying: fn(sent) {
      sent.message.quote == price.quote
    })
  })
}

fn quotes() -> tazuna.Service {
  tazuna.service(
    "quotes",
    start: Data(quotes: table.new()),
    apply:,
    inputs: [ask(), hear_prices(), give_up()],
    outputs: [
      tazuna.send(
        to: wanted(),
        messages: fn(event: Event) {
          case event {
            Asked(quote:, ..) -> bag.from_list([PriceWanted(quote)])
            _ -> bag.from_list([])
          }
        },
        promises: [],
      ),
    ],
    always: [what_was_given_up_stays()],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  let #(quote, state) = case event {
    Asked(quote:, until:) -> #(quote, Waiting(until))
    Answered(quote:, cents:) -> #(quote, Priced(cents))
    GaveUp(quote:) -> #(quote, GivenUp)
  }
  Data(table.insert(data.quotes, quote, state))
}

fn ask() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Nil)) { True },
    requires: [],
    events: fn(_data, _ask, step: Step) -> Result(List(Event), Nil) {
      let until = instant.add(step.now, duration.minutes(10))
      Ok([Asked(tazuna.new_id(step, "quote"), until)])
    },
    ensures: [],
  )
}

fn hear_prices() -> Input(Data, Event) {
  tazuna.on_message(
    from: prices(),
    late_by: NoLimit,
    events: fn(data: Data, price: Price, _step) {
      case table.get(data.quotes, price.quote) {
        Ok(Waiting(..)) -> [Answered(price.quote, price.cents)]
        _ -> []
      }
    },
  )
}

fn give_up() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.quotes },
    due: fn(state) {
      case state {
        Waiting(until:) -> Some(until)
        _ -> None
      }
    },
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, row: Row(Id, State), _step) { [GaveUp(row.key)] },
  )
}

fn what_was_given_up_stays() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        GaveUp(quote:) -> table.get(data.quotes, quote) == Ok(GivenUp)
        _ -> True
      }
    })
  })
}
