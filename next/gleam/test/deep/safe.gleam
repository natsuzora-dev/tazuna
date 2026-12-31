//// The right number six times in a row: a wrong one starts again.

import tazuna.{type Ask, type Input}

pub type Data {
  Data(right: Int, is_open: Bool)
}

pub type Event {
  RightPressed
  WrongPressed
  Opened
}

pub type Caller {
  Owner
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "safe",
        start: Data(right: 0, is_open: False),
        apply: fn(data: Data, event: Event) {
          case event {
            RightPressed -> Data(..data, right: data.right + 1)
            WrongPressed -> Data(..data, right: 0)
            Opened -> Data(..data, is_open: True)
          }
        },
        inputs: [press()],
        outputs: [],
        always: [],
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

fn wanted(right: Int) -> Int {
  case right {
    0 -> 31
    1 -> 14
    2 -> 15
    3 -> 92
    4 -> 65
    _ -> 35
  }
}

fn press() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Int)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Int), _step) {
      case ask.what == wanted(data.right), data.right {
        True, 5 -> Ok([RightPressed, Opened])
        True, _ -> Ok([RightPressed])
        False, _ -> Ok([WrongPressed])
      }
    },
    ensures: [no_wrong_number_opens()],
  )
}

fn no_wrong_number_opens() {
  tazuna.rule(
    fn(change: tazuna.Change(Data), ask: Ask(Caller, Int), _step: tazuna.Step) {
      !change.after.is_open || change.before.is_open || ask.what == 35
    },
  )
}
