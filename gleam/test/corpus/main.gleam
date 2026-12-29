import corpus/shapes
import gleam/option
import tazuna
import tazuna/bag
import tazuna/calendar
import tazuna/date
import tazuna/duration
import tazuna/instant
import tazuna/string
import tazuna/table

pub type Event {
  Opened(id: Int, title: String)
  Closed(id: Int)
}

pub const limits: #(Int, Int) = #(1000, -0x_F)

pub const names: List(String) = ["a\tb", "tab	raw", "\u{1F600}\"\\"]

pub const pick: fn(Int, String) -> Int = choose

pub const both: #(#(Int, Int), Int) = #(limits, step)

pub const step: Int = shapes.unit

pub fn spec() -> tazuna.Spec {
  let _ = kept_alternatives(Closed(1))
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

/// The engine judges no spec without a service.
fn counter() -> tazuna.Service(Int) {
  tazuna.service(
    name: "counter",
    initial: 0,
    apply: fn(ctx: tazuna.ApplyContext(Int), _event: Event) { ctx.data + 1 },
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [tazuna.rule("counts", fn(n: Int) { n >= 0 })],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn choose(first a: Int, second _b: String) -> Int {
  a
}

pub fn labels() -> Int {
  let x = choose(second: "s", first: 1)
  let second = "t"
  let y = choose(2, second:)
  x + y
}

pub fn pipes(n: Int) -> Int {
  let a = n |> choose(second: "x")
  let b = "y" |> choose(first: a)
  let c = n |> fn(k) { k * 2 }
  let adder = fn(k: Int) -> fn(Int) -> Int { fn(j) { k + j } }
  let d = n |> adder(1)()
  a + b + c + d
}

pub fn with_callback(
  k: Int,
  then f: fn(Int, String) -> Result(Int, String),
) -> Result(Int, String) {
  f(k, "v")
}

pub fn with_unit(f: fn(Nil) -> Int) -> Int {
  f(Nil)
}

pub fn uses() -> Result(Int, String) {
  use n: Int, _s <- with_callback(3)
  Ok(n + units())
}

pub fn units() -> Int {
  use _ <- with_unit
  1
}

pub fn lets(e: Event) -> Int {
  let #(a, b): #(Int, _) = #(1, "two")
  let shapes.Pair(c, _) = shapes.Pair(3, b)
  let id = e.id
  { a + c } * id
}

pub fn cases(e: Event, n: Int, s: String) -> String {
  case e, n {
    Opened(title:, ..), _ if title != "" -> title <> s
    Opened(id: 10, ..), _ | Closed(id: 10), _ -> "ten"
    Closed(..) as closed, -2 -> describe(closed)
    _, 0x1F -> "hex"
    _, _ ->
      case s {
        "\t" -> "tab"
        _ -> "other"
      }
  }
}

pub fn describe(e: Event) -> String {
  case e {
    Opened(_, title) -> title
    Closed(_) -> "closed"
  }
}

pub fn options(o: option.Option(Int)) -> option.Option(Int) {
  case o {
    option.Some(x) if x > 0 -> option.Some(x - 1)
    option.Some(_) -> option.None
    option.None -> option.None
  }
}

pub fn shapes_use(s: shapes.Shape) -> #(Int, String, Int) {
  let c = shapes.Circle(name: "c", r: 2)
  let r = shapes.Rect("r", 1, h: 3)
  let total = shapes.area(of: c) + shapes.area(r) + shapes.area(s)
  #(total, shapes.label(s), shapes.unit)
}

pub fn generics() -> Int {
  let box = shapes.Box(item: 1, count: 0)
  let named = shapes.map_box(box, with: fn(i) { "item" <> describe(Closed(i)) })
  let bumped = shapes.bump(named)
  bumped.count
}

pub fn operators(a: Int, b: Int, p: Bool) -> Bool {
  let n = a + b - a * b / 2 % 3
  let m = -n
  let q = !p
  n < m && m <= a || a > b && b >= n && q == p && a != b
}

pub fn lists() -> List(List(Int)) {
  let empty = []
  [[1, 2], empty, [limits.0]]
}

pub fn bodies() -> fn() -> Int {
  fn() { { 1 } }
}

pub fn tallied(n: Int) -> #(Int, Int) {
  let pair: #(Int, Int) = #(n, shapes.tally(of: #(n, 1)).total)
  pair
}

pub fn trailing(n: Int) -> #(Int, Int) {
  let #(_a, _): #(Int, Int) = #(n, n)
}

pub fn statements(f: fn() -> Int) -> Int {
  f()
  let g = fn() -> Int {
    let x = f()
    x
  }
  g() + pick(1, "p")
}

pub type Rejection {
  Missing
  TooLong
}

pub fn builtins(
  titles: table.Table(Int, String),
  id: Int,
  at: instant.Instant,
) -> Result(#(Int, instant.Instant), Rejection) {
  use title <- table.lookup(titles, id, or: Missing)
  use <- tazuna.require(string.length(title) <= 10, or: TooLong)
  let lengths =
    table.values(titles)
    |> bag.map(with: string.length)
  let longest = case bag.max_by(lengths, by: fn(n) { n }) {
    Ok(n) -> n
    Error(bag.Empty) -> 0
    Error(bag.Tie) -> -1
  }
  Ok(#(longest, instant.add(at, duration.milliseconds(longest))))
}

pub fn captures(
  ids: bag.Bag(Int),
) -> #(bag.Bag(Event), Int, option.Option(Event)) {
  let closed = bag.map(ids, with: Closed)
  let opened = bag.map(ids, with: Opened(_, "new"))
  let titled = bag.map(ids, with: Opened(title: "t", id: _))
  let firsts = choose(second: "s", first: _)
  let wrap = option.Some
  #(closed, bag.size(opened) + bag.size(titled) + firsts(1), wrap(Closed(2)))
}

pub fn rules(wait: duration.Duration) -> List(tazuna.Rule(Int)) {
  [
    tazuna.rule("positive", fn(n: Int) { n > 0 }),
    tazuna.rule("waits", fn(_n: Int) { wait != duration.milliseconds(0) }),
  ]
}

pub fn library() -> Bool {
  calendar.weekday(date.from_epoch_day(0)) == calendar.Thursday
}

/// A kept parameter that a pipe or a `use` callback fills closes over its
/// source as an argument does.
pub fn kept_fills(
  n: Int,
) -> #(tazuna.Timers(Int, Int, Int), tazuna.Timers(Int, Int, Int)) {
  let piped =
    fn(ctx: tazuna.TimerContext(Int, Int, Int)) {
      case ctx.key > n {
        True -> option.None
        False -> option.None
      }
    }
    |> tazuna.timers(lateness: tazuna.unbounded())
  let used = {
    use ctx <- tazuna.timers(lateness: tazuna.unbounded())
    case ctx.key > n {
      True -> option.None
      False -> option.None
    }
  }
  #(piped, used)
}

/// Each alternative elaborates the clause's body, so the kept function is
/// written twice and each copy is a site of its own.
pub fn kept_alternatives(e: Event) -> tazuna.Rule(Int) {
  case e {
    Opened(id: n, ..) | Closed(id: n) ->
      tazuna.rule("r", fn(subject) {
        case subject > n {
          True -> True
          False -> False
        }
      })
  }
}
