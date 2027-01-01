//// Numbers that must be hit: a sum that is just so, and one that no part of
//// the spec writes.

import tazuna.{type Ask, type Input, type OwnPast, type Rule}

pub type Data {
  Data(total: Int, prizes: Int)
}

pub type Event {
  Added(points: Int)
  PrizeWon
  CouponUsed
}

pub type Caller {
  Player
}

pub type Refusal {
  NoCoupon
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "points",
        start: Data(total: 0, prizes: 0),
        apply: fn(data: Data, event: Event) {
          case event {
            Added(points:) -> Data(..data, total: data.total + points)
            PrizeWon -> Data(total: 0, prizes: data.prizes + 1)
            CouponUsed -> Data(..data, prizes: data.prizes + 1)
          }
        },
        inputs: [add(), use_coupon()],
        outputs: [],
        always: [the_total_is_below_a_thousand()],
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

fn add() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Int)) { True },
    requires: [between_one_and_forty()],
    events: fn(data: Data, ask: Ask(Caller, Int), _step) -> Result(
      List(Event),
      Refusal,
    ) {
      case data.total + ask.what == 97, data.total + ask.what > 900 {
        True, _ -> Ok([Added(ask.what), PrizeWon])
        _, True -> Ok([])
        _, False -> Ok([Added(ask.what)])
      }
    },
    ensures: [],
  )
}

fn between_one_and_forty() -> Rule(fn(Int) -> Bool) {
  tazuna.rule(fn(points: Int) { points >= 1 && points <= 40 })
}

fn use_coupon() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Int)) { True },
    requires: [],
    events: fn(_data, ask: Ask(Caller, Int), _step) {
      case ask.what > 100_000 && ask.what * 7 % 9973 == 4321 {
        True -> Ok([CouponUsed])
        False -> Error(NoCoupon)
      }
    },
    ensures: [],
  )
}

fn the_total_is_below_a_thousand() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) { data.total < 1000 })
}
