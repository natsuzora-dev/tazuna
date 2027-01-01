//// Two that cross: each asks the other before either has said yes.

import tazuna.{type Ask, type Id, type Input, type OwnPast, type Rule}
import tazuna/table.{type Table}

pub type Pair {
  Pair(from: Id, to: Id)
}

pub type Data {
  Data(asked: Table(Pair, Nil), friends: Table(Pair, Nil))
}

pub type Event {
  Wanted(pair: Pair)
  Agreed(pair: Pair)
}

pub type Caller {
  Person(id: Id)
}

pub type Refusal {
  Again
  Itself
  NotAsked
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "friends",
        start: Data(asked: table.new(), friends: table.new()),
        apply: fn(data: Data, event: Event) {
          case event {
            Wanted(pair:) ->
              Data(..data, asked: table.insert(data.asked, pair, Nil))
            Agreed(pair:) ->
              Data(
                asked: table.delete(data.asked, pair),
                friends: table.insert(data.friends, pair, Nil),
              )
          }
        },
        inputs: [want(), agree()],
        outputs: [],
        always: [nobody_is_a_friend_twice()],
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

fn has(pairs: Table(Pair, Nil), pair: Pair) -> Bool {
  table.get(pairs, pair) == Ok(Nil)
}

fn turned(pair: Pair) -> Pair {
  Pair(from: pair.to, to: pair.from)
}

fn want() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Id)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      let pair = Pair(from: ask.who.id, to: ask.what)
      let is_known = has(data.friends, pair) || has(data.friends, turned(pair))
      case pair.from == pair.to, is_known {
        True, _ -> Error(Itself)
        _, True -> Error(Again)
        _, False -> Ok([Wanted(pair)])
      }
    },
    ensures: [],
  )
}

fn agree() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Id)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      let pair = Pair(from: ask.what, to: ask.who.id)
      case has(data.asked, pair), has(data.friends, turned(pair)) {
        False, _ -> Error(NotAsked)
        True, True -> Error(Again)
        True, False -> Ok([Agreed(pair)])
      }
    },
    ensures: [],
  )
}

fn nobody_is_a_friend_twice() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.friends, fn(pair, _nil) { !has(data.friends, turned(pair)) })
  })
}
