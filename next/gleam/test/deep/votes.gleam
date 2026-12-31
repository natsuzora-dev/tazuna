//// A copy: a vote that arrives twice counts once.

import tazuna.{
  type Id, type Input, type OwnPast, type Past, type Rule, type Topic, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Vote {
  Vote(voter: Id, choice: Choice)
}

pub type Choice {
  Yes
  No
}

pub fn votes() -> Topic(Vote) {
  tazuna.topic()
}

pub type Data {
  Data(voters: Table(Id, Nil), yes: Int, no: Int)
}

pub type Event {
  Counted(vote: Vote)
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tally()], externals: [
    tazuna.external(
      "voters",
      inputs: [],
      outputs: [tazuna.sends(to: votes(), promises: [each_votes_once()])],
      deadlines: [],
    ),
  ])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

fn each_votes_once() -> Rule(fn(Vote, Instant, Past) -> Bool) {
  tazuna.rule(fn(vote: Vote, _at, past) {
    bag.all(tazuna.history(past, votes()), satisfying: fn(sent) {
      sent.message.voter != vote.voter
    })
  })
}

fn tally() -> tazuna.Service {
  tazuna.service(
    "tally",
    start: Data(voters: table.new(), yes: 0, no: 0),
    apply:,
    inputs: [hear_votes()],
    outputs: [],
    always: [each_vote_counts_once()],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  let voters = table.insert(data.voters, event.vote.voter, Nil)
  case event.vote.choice {
    Yes -> Data(..data, voters:, yes: data.yes + 1)
    No -> Data(..data, voters:, no: data.no + 1)
  }
}

fn hear_votes() -> Input(Data, Event) {
  tazuna.on_message(
    from: votes(),
    late_by: AtMost(duration.hours(1)),
    events: fn(data: Data, vote: Vote, _step) {
      case table.get(data.voters, vote.voter) {
        Ok(Nil) -> []
        Error(Nil) -> [Counted(vote)]
      }
    },
  )
}

fn each_vote_counts_once() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    data.yes + data.no == bag.size(tazuna.heard(own, votes()))
  })
}
