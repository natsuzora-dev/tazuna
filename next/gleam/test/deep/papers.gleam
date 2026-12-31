//// Seven steps on one paper: what is changed after two have read it is read
//// again before it is out.

import tazuna.{type Ask, type Id, type Input, type OwnPast, type Rule, type Step}
import tazuna/bag
import tazuna/table.{type Table}

pub type Paper {
  Paper(author: Id, edition: Int, readers: Table(Id, Nil), state: State)
}

pub type State {
  Draft
  InReview
  Out
}

pub type Data {
  Data(papers: Table(Id, Paper))
}

pub type Event {
  Written(paper: Id, author: Id)
  Submitted(paper: Id)
  Approved(paper: Id, reader: Id, edition: Int)
  Published(paper: Id, edition: Int)
  Changed(paper: Id)
}

pub type Caller {
  Person(id: Id)
}

pub type Refusal {
  Unknown
  NotYours
  Yours
  NotNow
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "papers",
        start: Data(papers: table.new()),
        apply:,
        inputs: [write(), submit(), approve(), publish(), change()],
        outputs: [],
        always: [two_have_read_what_is_out()],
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

fn on(data: Data, id: Id, do: fn(Paper) -> Paper) -> Data {
  case table.get(data.papers, id) {
    Ok(paper) -> Data(table.insert(data.papers, id, do(paper)))
    Error(Nil) -> data
  }
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Written(paper:, author:) ->
      Data(table.insert(
        data.papers,
        paper,
        Paper(author, 1, readers: table.new(), state: Draft),
      ))
    Submitted(paper:) ->
      on(data, paper, fn(paper) { Paper(..paper, state: InReview) })
    Approved(paper:, reader:, ..) ->
      on(data, paper, fn(paper) {
        Paper(..paper, readers: table.insert(paper.readers, reader, Nil))
      })
    Published(paper:, ..) ->
      on(data, paper, fn(paper) { Paper(..paper, state: Out) })
    Changed(paper:) ->
      on(data, paper, fn(paper) {
        Paper(
          ..paper,
          edition: paper.edition + 1,
          state: InReview,
          readers: table.new(),
        )
      })
  }
}

fn write() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Nil)) { True },
    requires: [],
    events: fn(_data, ask: Ask(Caller, Nil), step: Step) -> Result(
      List(Event),
      Refusal,
    ) {
      Ok([Written(tazuna.new_id(step, "paper"), ask.who.id)])
    },
    ensures: [],
  )
}

fn submit() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Id)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case table.get(data.papers, ask.what) {
        Error(Nil) -> Error(Unknown)
        Ok(paper) if paper.author != ask.who.id -> Error(NotYours)
        Ok(Paper(state: Draft, ..)) -> Ok([Submitted(ask.what)])
        Ok(_) -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn approve() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Id)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case table.get(data.papers, ask.what) {
        Error(Nil) -> Error(Unknown)
        Ok(paper) if paper.author == ask.who.id -> Error(Yours)
        Ok(Paper(state: InReview, edition:, ..)) ->
          Ok([Approved(ask.what, ask.who.id, edition)])
        Ok(_) -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn publish() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Id)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case table.get(data.papers, ask.what) {
        Error(Nil) -> Error(Unknown)
        Ok(Paper(state: InReview, readers:, edition:, ..)) ->
          case table.size(readers) >= 2 {
            True -> Ok([Published(ask.what, edition)])
            False -> Error(NotNow)
          }
        Ok(_) -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn change() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Id)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case table.get(data.papers, ask.what) {
        Error(Nil) -> Error(Unknown)
        Ok(paper) if paper.author != ask.who.id -> Error(NotYours)
        Ok(Paper(state: Out, ..)) -> Ok([Changed(ask.what)])
        Ok(_) -> Error(NotNow)
      }
    },
    ensures: [],
  )
}

fn two_have_read_what_is_out() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(_data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        Published(paper:, edition:) ->
          bag.count(own.events, where: fn(other) {
            case other.message {
              Approved(paper: p, edition: e, ..) -> p == paper && e == edition
              _ -> False
            }
          })
          >= 2
        _ -> True
      }
    })
  })
}
