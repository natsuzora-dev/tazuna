//// Each part that a spec can have. A message, an event and a row are made so
//// that each of them fits in the place of another, which no type would see.
//// The parts are run on all that the functions `tried_..` give.

import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import tazuna.{
  type Ask, type Change, type Deadline, type Id, type Input, type Model,
  type Output, type OwnPast, type Past, type Row, type Rule, type Spec,
  type Step, type Topic, AtMost, NoLimit,
}
import tazuna/bag
import tazuna/date
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Who {
  Owner
  Clerk(level: Int)
}

pub type Two {
  Two(a: Int, b: Int)
}

pub type Data {
  Data(
    counts: Table(Int, Int),
    low: Int,
    seen: List(Int),
    waits: Table(Int, Wait),
  )
}

pub type Wait {
  Wait(n: Int, until: Option(Instant))
}

pub type Event {
  Moved(n: Int)
  Noted(n: Int, at: Instant)
  Made(id: Id, n: Int)
}

pub type Refusal {
  Empty
  TooMany(n: Int)
}

pub type Told {
  Told(n: Int, other: Int)
}

pub fn tried_who(_step: Step) -> List(Who) {
  [Owner, Clerk(1), Clerk(2)]
}

pub fn tried_what(_step: Step) -> List(Two) {
  [Two(0, 1), Two(2, 1), Two(3, -4)]
}

pub fn tried_data(step: Step) -> List(Data) {
  [
    Data(counts: table.new(), low: 0, seen: [], waits: table.new()),
    Data(
      counts: table.from_list([#(1, 5), #(2, 0)]),
      low: 1,
      seen: [3, 2],
      waits: table.from_list([
        #(4, Wait(1, Some(step.now))),
        #(1, Wait(5, None)),
      ]),
    ),
  ]
}

pub fn tried_event(step: Step) -> List(Event) {
  [
    Moved(2),
    Moved(-1),
    Noted(1, instant.add(step.now, duration.seconds(1))),
    Made(tazuna.new_id(step, "made"), 2),
  ]
}

pub fn tried_message(_step: Step) -> List(Told) {
  [Told(1, 2), Told(2, 1), Told(-3, 3)]
}

pub fn spec() -> Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "desk",
        start: Data(..start(), low: 0),
        apply:,
        inputs: [
          each_twice(),
          those_above(),
          those_that_are_there(),
          by_case(),
          one_in_another(),
          named_list(),
          in_steps(),
          picked_by_helper(),
          how_many(),
          hear_order(),
          hear_answer(),
          wait_is_over(),
        ],
        outputs: [send_news(), send_bills()],
        always: [low_is_not_below(), all_is_as_told()],
        deadlines: [ordered_is_told()],
        own_deadlines: [moved_is_noted(), answer_is_heard()],
      ),
    ],
    externals: [
      tazuna.external(
        "office",
        inputs: [tazuna.receives(bills()), tazuna.receives(news())],
        outputs: [
          tazuna.sends(to: answers(), promises: [answers_an_order()]),
          tazuna.sends(to: orders(), promises: [new_each_time(), not_early()]),
        ],
        deadlines: [news_is_answered()],
      ),
    ],
  )
}

pub fn small() -> Model {
  tazuna.model(
    at_most: 2,
    except: [
      tazuna.limit(of: fn(data: Data) { data.seen }, at_most: 4),
      tazuna.limit(of: fn(data: Data) { data.counts }, at_most: 3),
    ],
    values: [
      tazuna.Strings(["a", "b"]),
      tazuna.Ints([7, -7]),
      tazuna.OutsideIds(1),
      tazuna.Dates([date.from_epoch_day(12)]),
      tazuna.Ints([8]),
    ],
  )
}

pub fn other_model() -> Model {
  tazuna.model(at_most: 1, except: [], values: [])
}

fn start() -> Data {
  Data(
    counts: table.from_list([#(4, 1)]),
    low: 9,
    seen: [1],
    waits: table.new(),
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Moved(n) if n <= 0 -> Data(..data, low: data.low + 1)
    Moved(n) -> Data(..data, counts: table.insert(data.counts, n, data.low))
    Noted(n:, ..) | Made(n:, ..) -> Data(..data, seen: [n, ..data.seen])
  }
}

// Topics

pub fn orders() -> Topic(Told) {
  tazuna.topic()
}

pub fn answers() -> Topic(Told) {
  tazuna.topic()
}

pub fn news() -> Topic(Told) {
  tazuna.topic()
}

pub fn bills() -> Topic(Told) {
  tazuna.topic()
}

// Inputs

/// One of each way to give events of a list that is written out.
fn each_twice() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Who, Two)) { True },
    requires: [],
    events: fn(_data, ask: Ask(Who, Two), _step) {
      Ok(
        list.flat_map([ask.what.a, ask.what.b], fn(n) { [Moved(n), Moved(-n)] }),
      )
    },
    ensures: [],
  )
}

fn those_above() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Who, Two)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Who, Two), _step) {
      let Two(a:, b:) = ask.what
      Ok(
        list.filter_map([a, b, a + b], fn(n) {
          case n > data.low {
            True -> Ok(Moved(n))
            False -> Error(Nil)
          }
        }),
      )
    },
    ensures: [],
  )
}

fn those_that_are_there() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Who, Two)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Who, Two), _step) {
      let found = fn(key) {
        table.get(data.counts, key) |> result.map(fn(n) { Moved(n * 10 + key) })
      }
      let positive = fn(n) {
        case n > 0 {
          True -> Some(Moved(n))
          False -> None
        }
      }
      Ok(list.append(
        result.values([found(ask.what.b), found(2), found(ask.what.a)]),
        option.values([positive(ask.what.a), positive(ask.what.b)]),
      ))
    },
    ensures: [],
  )
}

fn by_case() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Who, Two)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Who, Two), step: Step) {
      Ok(
        list.flat_map([ask.what.b, ask.what.a], fn(n) {
          case table.get(data.counts, n), n {
            Ok(count), _ -> [Moved(count), Noted(n, step.now)]
            Error(Nil), 0 -> []
            Error(Nil), m -> [
              Noted(m + 1, instant.add(step.now, duration.days(n))),
            ]
          }
        }),
      )
    },
    ensures: [],
  )
}

fn one_in_another() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Who, Two)) { True },
    requires: [],
    events: fn(_data, ask: Ask(Who, Two), _step) {
      Ok({
        use n <- list.flat_map([ask.what.a, ask.what.b])
        use m <- list.flat_map([10, n])
        use k <- list.map([m, n])
        Moved(n * 100 + m * 10 + k)
      })
    },
    ensures: [],
  )
}

fn named_list() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Who, Two)) { True },
    requires: [],
    events: fn(_data, ask: Ask(Who, Two), _step) {
      let moves = list.flat_map([ask.what.a, ask.what.b], fn(n) { [Moved(n)] })
      let high = list.filter(moves, fn(event) { event != Moved(1) })
      Ok(list.flatten([high, moves, [Moved(50)], list.reverse(moves)]))
    },
    ensures: [],
  )
}

fn in_steps() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask: Ask(Who, Two)) {
      case ask.who {
        Owner -> ask.what.a > 0
        Clerk(level:) -> level > ask.what.b
      }
    },
    requires: [a_is_not_two(), b_is_above_a()],
    events: fn(data: Data, ask: Ask(Who, Two), step: Step) {
      let Two(a:, b:) = ask.what
      use count <- table.lookup(data.counts, b, or: Empty)
      let n = count + a
      case n > 7 {
        True -> Error(TooMany(n))
        False -> {
          let b = b + n
          let a = b * 2
          Ok([Moved(a), Made(tazuna.new_id(step, "first"), b), Moved(n)])
        }
      }
    },
    ensures: [no_fewer_counts(), low_goes_up_by_one(), is_later()],
  )
}

fn a_is_not_two() -> Rule(fn(Two) -> Bool) {
  tazuna.rule(fn(what: Two) { what.a != 2 })
}

fn b_is_above_a() -> Rule(fn(Two) -> Bool) {
  tazuna.rule(fn(what: Two) { what.b > what.a })
}

fn no_fewer_counts() -> Rule(fn(Change(Data), Ask(Who, Two), Step) -> Bool) {
  tazuna.rule(fn(data: Change(Data), _ask, _step) {
    table.size(data.after.counts) >= table.size(data.before.counts)
  })
}

fn low_goes_up_by_one() -> Rule(fn(Change(Data), Ask(Who, Two), Step) -> Bool) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Who, Two), _step) {
    data.after.low == data.before.low + ask.what.b
  })
}

fn is_later() -> Rule(fn(Change(Data), Ask(Who, Two), Step) -> Bool) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Who, Two), step: Step) {
    ask.who == Owner
    && instant.diff(from: step.now, to: instant.add(step.now, duration.days(1)))
    == duration.hours(24)
    || data.before.seen == [3, 2]
  })
}

fn picked_by_helper() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask: Ask(Who, Two)) { ask.who != Owner },
    requires: [],
    events: fn(data: Data, ask: Ask(Who, Two), step: Step) {
      case ask.what, ask.who {
        Two(a: 0, ..), _ -> Error(Empty)
        Two(a:, b:), Clerk(level: n) if n > b -> Ok(pair(b, a, step))
        Two(b: n, ..), _ -> Ok([Moved(n), ..pair(n, data.low, step)])
      }
    },
    ensures: [],
  )
}

fn pair(n: Int, m: Int, step: Step) -> List(Event) {
  list.map([#(n, m), #(m, n)], fn(x) { Noted(x.0 * 3 + x.1, step.now) })
}

fn how_many() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask: Ask(Who, Two)) {
      ask.what.b > ask.what.a || ask.who == Owner
    },
    requires: [b_is_above_a()],
    result: fn(data: Data, ask: Ask(Who, Two), now: Instant) {
      #(table.get(data.counts, ask.what.a), data.seen, ask.who, now)
    },
  )
}

fn hear_order() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders(),
    late_by: AtMost(duration.minutes(5)),
    events: fn(data: Data, told: Told, step: Step) {
      let from_told =
        list.flat_map([told.other, told.n], fn(n) {
          case n > data.low {
            True -> [Moved(n)]
            False -> [Noted(n, step.now), Moved(0)]
          }
        })
      list.append(from_told, from_told)
    },
  )
}

fn hear_answer() -> Input(Data, Event) {
  tazuna.on_message(
    from: answers(),
    late_by: NoLimit,
    events: fn(data: Data, told: Told, step: Step) {
      case table.get(data.counts, told.n) {
        Ok(_) -> []
        Error(Nil) -> [Made(tazuna.new_id(step, "answer"), told.other)]
      }
    },
  )
}

fn wait_is_over() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) {
      table.filter(data.waits, fn(key, wait) { key > wait.n || data.low > 0 })
    },
    due: fn(wait: Wait) -> Option(Instant) {
      case wait.until {
        Some(at) -> Some(instant.add(at, duration.seconds(wait.n)))
        None -> None
      }
    },
    late_by: AtMost(duration.seconds(2)),
    events: fn(data: Data, row: Row(Int, Wait), step: Step) {
      option.values([
        Some(Moved(row.key * 10 + row.value.n)),
        case row.value.n > data.low {
          True -> Some(Noted(row.key, step.now))
          False -> None
        },
      ])
    },
  )
}

// Outputs

fn send_news() -> Output(Data, Event) {
  tazuna.send(
    to: news(),
    messages: fn(event) {
      case event {
        Moved(n) -> bag.from_list([Told(n, 1), Told(1, n)])
        Noted(n:, ..) ->
          bag.from_list(list.map([n, n + 1], fn(m) { Told(m, n) }))
        Made(..) -> bag.from_list([])
      }
    },
    promises: [told_before(), not_early()],
  )
}

fn send_bills() -> Output(Data, Event) {
  tazuna.send(
    to: bills(),
    messages: fn(event) {
      bag.from_list(case event {
        Made(n:, ..) -> [Told(other: n, n: 7)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn said(past: Past, on: Topic(Told), told: Told) -> Bool {
  bag.any(tazuna.history(past, on), fn(earlier) { earlier.message == told })
}

fn told_before() -> Rule(fn(Told, Instant, Past) -> Bool) {
  tazuna.rule(fn(told: Told, _at, past) {
    said(past, orders(), told) || said(past, news(), Told(told.other, told.n))
  })
}

fn not_early() -> Rule(fn(Told, Instant, Past) -> Bool) {
  tazuna.rule(fn(told: Told, at: Instant, past) {
    bag.all(tazuna.history(past, answers()), fn(earlier) {
      instant.is_before(earlier.at, at) || earlier.message.n == told.n
    })
  })
}

fn answers_an_order() -> Rule(fn(Told, Instant, Past) -> Bool) {
  tazuna.rule(fn(told: Told, _at, past) { said(past, orders(), told) })
}

fn new_each_time() -> Rule(fn(Told, Instant, Past) -> Bool) {
  tazuna.rule(fn(told: Told, _at, past) { !said(past, orders(), told) })
}

// What holds always, and deadlines

fn low_is_not_below() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) { data.low >= 0 })
}

/// Of what was sent, of what was heard and of the own events.
fn all_is_as_told() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    let sent = bag.size(tazuna.history(own.shared, orders()))
    let heard = bag.size(tazuna.heard(own, orders()))
    let answered = bag.size(tazuna.heard(own, answers()))
    let moved =
      bag.count(own.events, fn(event) {
        case event.message {
          Moved(..) -> True
          _ -> False
        }
      })
    sent <= data.low && { heard == 0 || answered > 0 } && moved < 2
  })
}

fn ordered_is_told() -> Deadline(Past) {
  tazuna.deadline(
    after: orders(),
    by: fn(told: Told, at) {
      case told.n > 0 {
        True -> Some(instant.add(at, duration.hours(told.other)))
        False -> None
      }
    },
    done: fn(told, past) { said(past, news(), told) },
  )
}

fn moved_is_noted() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event: Event, at) {
      case event {
        Moved(n) -> Some(instant.add(at, duration.minutes(n)))
        Noted(at: noted, ..) -> Some(noted)
        Made(..) -> None
      }
    },
    done: fn(event, own: OwnPast(Event)) {
      bag.any(own.events, fn(later) { later.message != event })
    },
  )
}

fn answer_is_heard() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: answers(),
    by: fn(_told, at) { Some(at) },
    done: fn(told, own: OwnPast(Event)) {
      bag.any(tazuna.heard(own, answers()), fn(x) { x.message == told })
      || said(own.shared, bills(), told)
    },
  )
}

fn news_is_answered() -> Deadline(Past) {
  tazuna.deadline(
    after: news(),
    by: fn(told: Told, at) { Some(instant.add(at, duration.days(told.n))) },
    done: fn(told, past) { said(past, answers(), told) },
  )
}
