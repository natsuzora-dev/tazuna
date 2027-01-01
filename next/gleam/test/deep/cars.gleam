//// Cars for rent: the bank holds a deposit, the car goes out and comes back,
//// damage is written down, and what is left of the deposit is given back.

import tazuna.{
  type Ask, type Id, type Input, type OwnPast, type Past, type Rule, type Step,
  type Topic, NoLimit,
}
import tazuna/bag
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type HoldWanted {
  HoldWanted(rental: Id, cents: Int)
}

pub type Hold {
  Held(rental: Id)
  Refused(rental: Id)
}

pub type GiveBack {
  GiveBack(rental: Id, cents: Int)
}

pub fn holds_wanted() -> Topic(HoldWanted) {
  tazuna.topic()
}

pub fn holds() -> Topic(Hold) {
  tazuna.topic()
}

pub fn given_back() -> Topic(GiveBack) {
  tazuna.topic()
}

pub type State {
  Asked
  Ready
  Outside(km: Int)
  Back(damage: Int)
  Settled
  Ended
}

pub type Rental {
  Rental(deposit: Int, state: State)
}

pub type Data {
  Data(rentals: Table(Id, Rental))
}

pub type Event {
  Booked(rental: Id, deposit: Int)
  Came(rental: Id, to: State)
  Closed(rental: Id, back: Int)
}

pub type Caller {
  Desk
}

pub type Reading {
  Reading(rental: Id, km: Int)
}

pub type Damage {
  Damage(rental: Id, cents: Int)
}

pub type Refusal {
  Unknown
  NotNow
  TooLittle
  TooMuch
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [cars()], externals: [
    tazuna.external(
      "bank",
      inputs: [
        tazuna.receives(from: holds_wanted()),
        tazuna.receives(from: given_back()),
      ],
      outputs: [tazuna.sends(to: holds(), promises: [only_what_was_asked()])],
      deadlines: [],
    ),
  ])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

fn only_what_was_asked() -> Rule(fn(Hold, Instant, Past) -> Bool) {
  tazuna.rule(fn(hold: Hold, _at, past) {
    bag.any(tazuna.history(past, holds_wanted()), satisfying: fn(sent) {
      sent.message.rental == hold.rental
    })
  })
}

fn cars() -> tazuna.Service {
  tazuna.service(
    "cars",
    start: Data(rentals: table.new()),
    apply:,
    inputs: [book(), hear_bank(), hand_over(), take_back(), damaged(), settle()],
    outputs: [
      tazuna.send(
        to: holds_wanted(),
        messages: fn(event: Event) {
          case event {
            Booked(rental:, deposit:) ->
              bag.from_list([HoldWanted(rental, deposit)])
            _ -> bag.from_list([])
          }
        },
        promises: [],
      ),
      tazuna.send(
        to: given_back(),
        messages: fn(event: Event) {
          case event {
            Closed(rental:, back:) -> bag.from_list([GiveBack(rental, back)])
            _ -> bag.from_list([])
          }
        },
        promises: [never_less_than_nothing()],
      ),
    ],
    always: [no_damage_above_the_deposit()],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Booked(rental:, deposit:) ->
      Data(table.insert(data.rentals, rental, Rental(deposit, state: Asked)))
    Came(rental:, to:) -> on(data, rental, to)
    Closed(rental:, ..) -> on(data, rental, Settled)
  }
}

fn on(data: Data, id: Id, state: State) -> Data {
  case table.get(data.rentals, id) {
    Ok(rental) -> Data(table.insert(data.rentals, id, Rental(..rental, state:)))
    Error(Nil) -> data
  }
}

fn book() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Int)) { True },
    requires: [the_deposit_is_enough()],
    events: fn(_data, ask: Ask(Caller, Int), step: Step) -> Result(
      List(Event),
      Refusal,
    ) {
      Ok([Booked(tazuna.new_id(step, "rental"), ask.what)])
    },
    ensures: [],
  )
}

fn hear_bank() -> Input(Data, Event) {
  tazuna.on_message(
    from: holds(),
    late_by: NoLimit,
    events: fn(data: Data, hold: Hold, _step) {
      case table.get(data.rentals, hold.rental), hold {
        Ok(Rental(state: Asked, ..)), Held(rental:) -> [Came(rental, to: Ready)]
        Ok(Rental(state: Asked, ..)), Refused(rental:) -> [
          Came(rental, to: Ended),
        ]
        _, _ -> []
      }
    },
  )
}

fn hand_over() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Reading)) { True },
    requires: [no_reading_below_zero()],
    events: fn(data: Data, ask: Ask(Caller, Reading), _step) {
      let Reading(rental:, km:) = ask.what
      case table.get(data.rentals, rental) {
        Error(Nil) -> Error(Unknown)
        Ok(Rental(state: Ready, ..)) -> Ok([Came(rental, to: Outside(km))])
        Ok(_) -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn take_back() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Reading)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Reading), _step) {
      let Reading(rental:, km:) = ask.what
      case table.get(data.rentals, rental) {
        Error(Nil) -> Error(Unknown)
        Ok(Rental(state: Outside(km: before), ..)) ->
          case km > before {
            True -> Ok([Came(rental, to: Back(damage: 0))])
            False -> Error(TooLittle)
          }
        Ok(_) -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn damaged() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Damage)) { True },
    requires: [damage_costs_something()],
    events: fn(data: Data, ask: Ask(Caller, Damage), _step) {
      let Damage(rental:, cents:) = ask.what
      case table.get(data.rentals, rental) {
        Error(Nil) -> Error(Unknown)
        Ok(Rental(deposit:, state: Back(damage:))) ->
          case damage + cents <= deposit {
            True -> Ok([Came(rental, to: Back(damage + cents))])
            False -> Error(TooMuch)
          }
        Ok(_) -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn settle() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Id)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case table.get(data.rentals, ask.what) {
        Error(Nil) -> Error(Unknown)
        Ok(Rental(deposit:, state: Back(damage:))) ->
          Ok([Closed(ask.what, back: deposit - damage)])
        Ok(_) -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn never_less_than_nothing() -> Rule(fn(GiveBack, Instant, Past) -> Bool) {
  tazuna.rule(fn(back: GiveBack, _at, _past) { back.cents >= 0 })
}

fn no_damage_above_the_deposit() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.rentals, satisfying: fn(_rental, rental) {
      case rental.state {
        Back(damage:) -> damage <= rental.deposit
        _ -> True
      }
    })
  })
}

fn the_deposit_is_enough() -> Rule(fn(Int) -> Bool) {
  tazuna.rule(fn(deposit) { deposit >= 200 })
}

fn no_reading_below_zero() -> Rule(fn(Reading) -> Bool) {
  tazuna.rule(fn(at: Reading) { at.km >= 0 })
}

fn damage_costs_something() -> Rule(fn(Damage) -> Bool) {
  tazuna.rule(fn(found: Damage) { found.cents > 0 })
}
