//// A command for each form in which code can write a value that its input is compared with. Every one is accepted at
//// some run, so explore reads each form.

import gleam/option
import tazuna
import tazuna/bag
import tazuna/calendar
import tazuna/date
import tazuna/duration
import tazuna/instant
import tazuna/string

pub type Data {
  Data(began: option.Option(instant.Instant))
}

pub type Event {
  Began
  Done
}

pub type Early {
  Early
}

pub type Caller {
  User
}

pub type Limits {
  Limits(most: Int, wait_days: Int)
}

pub type Coupon {
  Coupon(code: String, percent: Int)
}

const limits: Limits = Limits(most: 60, wait_days: 90)

fn at_least(n: Int, min: Int) -> Bool {
  n >= min
}

fn size(text: String) -> Int {
  string.length(text)
}

fn days(n: Int) -> duration.Duration {
  duration.hours(n * 24)
}

fn is(code: String) -> fn(String) -> Bool {
  fn(p: String) { p == code }
}

fn started() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, Nil)) { Ok([Began]) },
    ensures: [],
  )
}

/// Accepted once the wait since the first start is over.
fn waited() -> tazuna.Command(Data, Event, Caller, Nil, Early) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Nil)) {
      case c.data.began {
        option.Some(t) ->
          case instant.is_after(c.now, instant.add(t, days(limits.wait_days))) {
            True -> Ok([Done])
            False -> Error(Early)
          }
        option.None -> Error(Early)
      }
    },
    ensures: [],
  )
}

fn captured() -> tazuna.Command(Data, Event, Caller, String, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("rule", is("captured"))],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, String)) { Ok([Done]) },
    ensures: [],
  )
}

fn helper_argument() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("rule", fn(p: Int) { at_least(p, 50) })],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, Int)) { Ok([Done]) },
    ensures: [],
  )
}

fn record_field() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("rule", fn(p: Int) { p == limits.most })],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, Int)) { Ok([Done]) },
    ensures: [],
  )
}

fn helper_length() -> tazuna.Command(Data, Event, Caller, String, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("rule", fn(p: String) { size(p) >= 5 })],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, String)) { Ok([Done]) },
    ensures: [],
  )
}

fn matched_length() -> tazuna.Command(Data, Event, Caller, String, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("rule", fn(p: String) {
        case string.length(p), p {
          8, "aaaaaaab" -> True
          _, _ -> False
        }
      }),
    ],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, String)) { Ok([Done]) },
    ensures: [],
  )
}

fn counted_length() -> tazuna.Command(Data, Event, Caller, String, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("rule", fn(p: String) {
        {
          let n = string.length(p) - 1
          n >= 19
        }
      }),
    ],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, String)) { Ok([Done]) },
    ensures: [],
  )
}

fn inside_option() -> tazuna.Command(
  Data,
  Event,
  Caller,
  option.Option(String),
  tazuna.Never,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("rule", fn(p: option.Option(String)) {
        p == option.Some("VIP")
      }),
    ],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, option.Option(String))) {
      Ok([Done])
    },
    ensures: [],
  )
}

fn inside_record() -> tazuna.Command(Data, Event, Caller, Coupon, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("rule", fn(p: Coupon) {
        p == Coupon(code: "TEN", percent: 77)
      }),
    ],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, Coupon)) { Ok([Done]) },
    ensures: [],
  )
}

fn inside_bag() -> tazuna.Command(Data, Event, Caller, String, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("rule", fn(p: String) {
        bag.contains(bag.from_list(["AA", "BB"]), p)
      }),
    ],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, String)) { Ok([Done]) },
    ensures: [],
  )
}

fn calendar_date() -> tazuna.Command(
  Data,
  Event,
  Caller,
  date.Date,
  tazuna.Never,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("rule", fn(p: date.Date) {
        option.Some(p) == calendar.date(2026, calendar.April, 1)
      }),
    ],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, date.Date)) {
      Ok([Done])
    },
    ensures: [],
  )
}

fn shop() -> tazuna.Service(Data) {
  tazuna.service(
    name: "shop",
    initial: Data(began: option.None),
    apply: fn(ctx: tazuna.ApplyContext(Data), e: Event) {
      case e, ctx.data.began {
        Began, option.None -> Data(began: option.Some(ctx.now))
        _, _ -> ctx.data
      }
    },
    declarations: [
      tazuna.declare_command(started()),
      tazuna.declare_command(waited()),
      tazuna.declare_command(captured()),
      tazuna.declare_command(helper_argument()),
      tazuna.declare_command(record_field()),
      tazuna.declare_command(helper_length()),
      tazuna.declare_command(matched_length()),
      tazuna.declare_command(counted_length()),
      tazuna.declare_command(inside_option()),
      tazuna.declare_command(inside_record()),
      tazuna.declare_command(inside_bag()),
      tazuna.declare_command(calendar_date()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(shop())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model([
    tazuna.scope(
      service: shop(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      values: [],
    ),
  ])
}
