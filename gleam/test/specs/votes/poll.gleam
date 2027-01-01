//// Votes that can be changed: a tally for each choice against the ballots, and all
//// tallies against the number of ballots.

import tazuna.{
  type Ask, type Id, type Input, type OwnPast, type Rule, type Service,
  type Step,
}
import tazuna/bag
import tazuna/table.{type Table}

pub type Data {
  Data(tallies: Table(Id, Int), ballots: Table(Id, Id))
}

pub type Event {
  ChoiceAdded(choice: Id)
  Voted(voter: Id, choice: Id)
  Withdrawn(voter: Id)
}

pub type Caller {
  Clerk
}

pub type Vote {
  Vote(voter: Id, choice: Id)
}

pub type Refusal {
  NoSuchChoice
  NoVote
}

pub fn service() -> Service {
  tazuna.service(
    "poll",
    start: Data(tallies: table.new(), ballots: table.new()),
    apply: apply,
    inputs: [add_choice(), vote(), withdraw()],
    outputs: [],
    always: [
      each_ballot_is_for_a_choice(),
      each_choice_told_of_is_there(),
      a_tally_is_the_number_of_ballots_for_it(),
      all_tallies_are_all_ballots(),
      the_ballots_for_all_choices_are_all_ballots(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    ChoiceAdded(choice:) ->
      Data(..data, tallies: table.insert(data.tallies, choice, 0))
    Voted(voter:, choice:) -> {
      let before = without(data, voter)
      Data(
        tallies: with(before.tallies, choice, 1),
        ballots: table.insert(before.ballots, voter, choice),
      )
    }
    Withdrawn(voter:) -> without(data, voter)
  }
}

fn without(data: Data, voter: Id) -> Data {
  case table.get(data.ballots, voter) {
    Ok(choice) ->
      Data(
        tallies: with(data.tallies, choice, -1),
        ballots: table.delete(data.ballots, voter),
      )
    Error(Nil) -> data
  }
}

fn with(tallies: Table(Id, Int), choice: Id, more: Int) -> Table(Id, Int) {
  case table.get(tallies, choice) {
    Ok(has) -> table.insert(tallies, choice, has + more)
    Error(Nil) -> tallies
  }
}

fn add_choice() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [],
    events: fn(_data: Data, _ask: Ask(Caller, Nil), step: Step) -> Result(
      List(Event),
      Refusal,
    ) {
      Ok([ChoiceAdded(tazuna.new_id(step, "choice"))])
    },
    ensures: [],
  )
}

fn vote() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Vote), _step) {
      case table.get(data.tallies, ask.what.choice) {
        Ok(_) -> Ok([Voted(ask.what.voter, ask.what.choice)])
        Error(Nil) -> Error(NoSuchChoice)
      }
    },
    ensures: [],
  )
}

fn withdraw() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case table.get(data.ballots, ask.what) {
        Ok(_) -> Ok([Withdrawn(ask.what)])
        Error(Nil) -> Error(NoVote)
      }
    },
    ensures: [],
  )
}

fn each_ballot_is_for_a_choice() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.ballots, satisfying: fn(_voter, choice) {
      table.get(data.tallies, choice) != Error(Nil)
    })
  })
}

fn each_choice_told_of_is_there() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        ChoiceAdded(choice:) | Voted(choice:, ..) ->
          table.get(data.tallies, choice) != Error(Nil)
        Withdrawn(..) -> True
      }
    })
  })
}

fn a_tally_is_the_number_of_ballots_for_it() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.tallies, satisfying: fn(choice, tally) {
      tally == table.count(data.ballots, where: fn(_voter, of) { of == choice })
    })
  })
}

fn all_tallies_are_all_ballots() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    bag.sum(table.values(data.tallies), of: fn(tally) { tally })
    == table.size(data.ballots)
  })
}

fn the_ballots_for_all_choices_are_all_ballots() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, _own) {
    bag.sum(table.keys(data.tallies), of: fn(choice) {
      table.count(data.ballots, where: fn(_voter, of) { of == choice })
    })
    == table.size(data.ballots)
  })
}
