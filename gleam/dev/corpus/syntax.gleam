//// All of Gleam's syntax that has a meaning here. Each public function is run
//// on Erlang and as a term, and gives the same on both (dev/meaning.gleam).
//// Operands are chosen so that a swapped argument, or a clause taken out of
//// order, gives something else.

import corpus/other.{type Colour, Green, Mixed, Red, brightness} as things
import gleam/list
import gleam/option.{type Option, None, Some} as maybe

fn ints() -> List(Int) {
  [-101, -8, -7, -2, -1, 0, 1, 2, 3, 7, 8, 100, 9_223_372_036_854_775_808]
}

fn pairs() -> List(#(Int, Int)) {
  [
    #(-7, 2),
    #(7, -2),
    #(-7, -2),
    #(7, 2),
    #(-8, 3),
    #(8, -3),
    #(1, 3),
    #(-1, 3),
    #(1, -3),
    #(0, 5),
    #(5, 0),
    #(-5, 0),
    #(0, 0),
    #(6, 6),
    #(18_446_744_073_709_551_616, 10),
    #(-18_446_744_073_709_551_617, 10),
  ]
}

fn on_pairs(f: fn(Int, Int) -> a) -> List(a) {
  list.map(pairs(), fn(p) { f(p.0, p.1) })
}

fn equal(a: a, b: a) -> Bool {
  a == b
}

fn differ(a: a, b: a) -> Bool {
  a != b
}

// Numbers and texts

pub fn plus() {
  on_pairs(fn(a, b) { a + b })
}

pub fn minus() {
  on_pairs(fn(a, b) { a - b })
}

pub fn times() {
  on_pairs(fn(a, b) { a * b })
}

pub fn divide() {
  on_pairs(fn(a, b) { a / b })
}

pub fn remainder() {
  on_pairs(fn(a, b) { a % b })
}

pub fn less() {
  on_pairs(fn(a, b) { a < b })
}

pub fn at_most() {
  on_pairs(fn(a, b) { a <= b })
}

pub fn more() {
  on_pairs(fn(a, b) { a > b })
}

pub fn at_least() {
  on_pairs(fn(a, b) { a >= b })
}

pub fn same_and_not() {
  on_pairs(fn(a, b) { #(a == b, a != b) })
}

pub fn negated() {
  list.map(ints(), fn(n) { #(-n, -{ n + 1 }, 3 - -n) })
}

pub fn precedence() {
  on_pairs(fn(a, b) {
    #(1 + a * 3 - 8 / 3 % 2, a - b - 1, a < b + 1 == True, { a - b } * 2)
  })
}

pub fn literals() {
  [0x_FF, 0o17, 0b1101, -0x10, 1_000_000, -0, 007]
}

pub fn joined_texts() {
  list.map(["", "a", "é", "e\u{301}", "\u{1F600}", "日本"], fn(s) {
    s <> "-" <> s <> ""
  })
}

pub fn escapes() {
  [
    "\t\n\r\f",
    "\"q\"",
    "\\",
    "\u{48}i",
    "tab	raw",
    "two
lines",
  ]
}

pub fn text_equality() {
  #(equal("e\u{301}", "é"), equal("a", "a"), differ("a", "A"), equal("", " "))
}

// Bools

fn truths() -> List(#(Bool, Bool)) {
  [#(True, True), #(True, False), #(False, True), #(False, False)]
}

pub fn both() {
  list.map(truths(), fn(p) { p.0 && !p.1 })
}

pub fn either() {
  list.map(truths(), fn(p) { p.0 || !p.1 })
}

pub fn mixed() {
  list.map(truths(), fn(p) { p.0 || p.1 && !p.0 == p.1 })
}

/// Erlang does not work out the second part, and here nothing can fail.
pub fn short_circuit() {
  list.map(ints(), fn(n) { n != 0 && 10 / n > 2 || n == 0 })
}

// Custom types

pub type Shape {
  Circle(r: Int)
  Rect(w: Int, h: Int)
  Tagged(name: String, shape: Colour, r: Int)
  Dot
}

pub type Tree {
  Tree(left: Int, inner: Inner, right: Int)
}

pub type Inner {
  Inner(a: Int, b: String)
}

pub type Pair(a, b) {
  Pair(first: a, second: b)
}

fn shapes() -> List(Shape) {
  [
    Circle(0),
    Circle(r: 4),
    Rect(0, 9),
    Rect(h: 3, w: 4),
    Rect(5, 5),
    Tagged("x", Red, 1),
    Tagged(shape: Mixed(1, 2), r: 2, name: "y"),
    Tagged("", Mixed(green: 3, red: 4), 3),
    Dot,
  ]
}

pub fn constructed() {
  shapes()
}

pub fn constructor_as_function() {
  #(
    list.map(ints(), Circle),
    list.map(ints(), Rect(_, 1)),
    list.map(ints(), Rect(w: 1, h: _)),
    on_pairs(Rect),
    on_pairs(Pair),
  )
}

pub fn fields() {
  let t = Tree(1, Inner(2, "b"), 3)
  #(t.left, t.right, t.inner.a, t.inner.b, { t.inner }.a)
}

pub fn updated() {
  let t = Tree(1, Inner(2, "b"), 3)
  let u = Tree(..t, right: t.left + 10)
  let v = Tree(..u, inner: Inner(..u.inner, a: 9), left: 0)
  #(t, u, v, Rect(..Rect(1, 2), h: 7))
}

/// `r` is the first field of one and the third of another.
pub fn field_of_each() {
  let t = [Tagged("n", Green, 5), Tagged("m", Red, 6)]
  list.map(t, fn(s) {
    case s {
      Circle(..) -> s.r
      Tagged(..) -> s.r * 2
      Rect(..) | Dot -> 0
    }
  })
}

pub fn equal_values() {
  #(
    equal(Circle(1), Rect(1, 1)),
    equal(Rect(1, 2), Rect(1, 2)),
    equal(Rect(1, 2), Rect(2, 1)),
    differ(Dot, Dot),
    equal([Some(1), None], [Some(1), None]),
    equal([1, 2], [2, 1]),
    equal(#(1, "a"), #(1, "b")),
    equal(Ok(1), Error(1)),
  )
}

pub fn tuples() {
  let t = #(1, #("two", True), [3])
  let #(a, #(b, _), c) = t
  #(t.0, t.1.1, t.1.0, a, b, c, t.2)
}

// Case

pub fn on_literals() {
  list.map(ints(), fn(n) {
    case n {
      0 -> "zero"
      -7 -> "minus seven"
      1 | 2 | 0x64 -> "one, two, hundred"
      n if n < 0 && n % 2 == 0 -> "even below"
      n if n > 5 -> "above five"
      _ -> "other"
    }
  })
}

pub fn on_texts() {
  list.map(["", "a", "b", "\t", "\u{61}b", "A"], fn(s) {
    case s {
      "a" -> 1
      "\u{9}" -> 2
      "" -> 3
      "ab" | "A" -> 4
      _ -> 5
    }
  })
}

pub fn on_shapes() {
  list.map(shapes(), fn(s) {
    case s {
      Circle(0) -> #(0, "")
      Circle(r:) | Tagged(r: r, shape: Red, ..) -> #(r, "circle or red")
      Rect(w: 0, ..) -> #(1, "flat")
      Rect(w:, h: tall) if w == tall -> #(tall, "square")
      Rect(w, h) if w > h -> #(w - h, "wide")
      Rect(..) -> #(2, "tall")
      Tagged(name:, shape: Mixed(red:, green:) as colour, r: _) if red > 3 -> #(
        red * 100 + green + brightness(colour),
        name,
      )
      Tagged(shape: Mixed(green: g, ..), ..) as whole -> #(g + whole.r, "mixed")
      Tagged(..) -> #(3, "tagged")
      Dot -> #(4, "dot")
    }
  })
}

pub fn first_that_fits() {
  list.map(ints(), fn(n) {
    case n, n % 2 {
      _, 0 if n > 50 -> 1
      _, 0 -> 2
      7, _ -> 3
      _, 1 -> 4
      -7, -1 -> 5
      _, _ -> 6
    }
  })
}

pub fn several_subjects() {
  let all = [None, Some(1), Some(2), Some(3)]
  list.map(all, fn(a) {
    list.map(all, fn(b) {
      case a, b {
        Some(x), Some(y) if x == y -> x * 100
        Some(1 as x), Some(y) | Some(y), Some(1 as x) -> x * 10 + y
        Some(x), _ | None, Some(x) -> x
        None, None -> -1
      }
    })
  })
}

fn nested_in_ok(a: a, b: b) -> Result(#(a, Option(b)), Nil) {
  Ok(#(a, Some(b)))
}

pub fn deep_patterns() {
  let colours = [Red, Green, Mixed(1, 2), Mixed(2, 1)]
  list.map(colours, fn(a) {
    list.map(colours, fn(b) {
      case nested_in_ok(a, b) {
        Error(Nil) -> 0
        Ok(#(Red, Some(Red))) -> 1
        Ok(#(Red, Some(_))) -> 2
        Ok(#(Mixed(red: 1, ..), Some(Mixed(green: 1, ..)))) -> 3
        Ok(#(_, Some(Mixed(2, x)))) if x > 5 -> 4
        Ok(#(Mixed(x, y), Some(Green))) -> x * 10 + y
        Ok(#(Green, None)) -> 5
        Ok(#(x, Some(y))) if x == y -> 6
        Ok(#(_, _)) -> 7
      }
    })
  })
}

pub fn irrefutable() {
  let Tree(left:, inner: Inner(b: name, ..), ..) as whole =
    Tree(1, Inner(2, "b"), 3)
  let Pair(#(x, _), second: y) = Pair(#(1, 2), 3)
  #(left, name, whole.right, x, y)
}

pub fn case_in_places() {
  list.map(ints(), fn(n) {
    let sign = case n >= 0 {
      True -> 1
      False -> -1
    }
    case
      case n % 3 {
        0 -> Some(sign)
        _ -> None
      }
    {
      Some(s) -> s * 10
      None -> sign
    }
    + 1
  })
}

pub fn guards() {
  on_pairs(fn(a, b) {
    let edge = #(a, 0)
    case a, b {
      x, y if x == y || x + y == 0 -> 1
      x, _ if { x > 6 && !{ x > 7 } } -> 2
      _, y if y * 2 < edge.0 && y != -2 -> 3
      _, _ if edge.0 / 2 == things.limit - 3 -> 4
      x, y if #(x, y) == #(-8, 3) -> 5
      _, _ -> 6
    }
  })
}

// Names

pub fn shadowed() {
  let x = 1
  let y = {
    let x = x + 10
    let x = x * 2
    x + 1
  }
  let f = fn(x) { x - y }
  let x = x + 100
  #(x, y, f(5), case maybe.or(None, Some(x)) {
    Some(x) if x > 100 -> x - 100
    Some(y) -> y
    None -> x
  })
}

pub fn captured() {
  let n = 3
  let add = fn(m) { m + n }
  let n = 50
  #(add(1), n)
}

fn sub(from a: Int, minus b: Int) -> Int {
  a - b
}

pub fn calls() {
  #(
    sub(10, 3),
    sub(minus: 3, from: 10),
    sub(10, minus: 3),
    sub(_, 3)(10),
    sub(10, _)(3),
    sub(minus: _, from: 10)(3),
    list.map([1, 2], sub(from: _, minus: 1)),
  )
}

pub fn shorthand() {
  let minus = 1
  let from = 10
  #(sub(minus:, from:), Rect(h: minus, w: from), Inner(a: from, b: "b"))
}

pub fn pipes() {
  let add = fn(n) { fn(m) { m * 10 + n } }
  #(
    10 |> sub(3),
    10 |> sub(3, _),
    10 |> sub(minus: 3),
    3 |> add(4)(),
    4 |> fn(n) { n + 1 },
    5 |> Some,
    5 |> Rect(1),
    5 |> Rect(1, _) |> Some,
    [1, 2, 3] |> list.map(sub(_, 1)) |> list.length,
    1 + 2 |> sub(1),
  )
}

fn both_of(
  a: Option(a),
  b: Option(b),
  then: fn(a, b) -> Option(c),
) -> Option(c) {
  case a, b {
    Some(a), Some(b) -> then(a, b)
    _, _ -> None
  }
}

fn with(n: Int, f: fn(Int) -> a) -> a {
  f(n + 1)
}

pub fn used() {
  let give = fn(a, b) {
    use x, y <- both_of(a, b)
    use z <- maybe.then(Some(x))
    let sum = x * 10 + y + z
    use <- fn(next) { next() }
    Some(sum)
  }
  #(give(Some(1), Some(2)), give(None, Some(2)), {
    use n <- with(1)
    use m <- with(n * 10)
    #(n, m)
  })
}

pub fn used_pattern() {
  use #(a, b), Inner(b: name, ..) <- fn(f) { f(#(1, 2), Inner(3, "n")) }
  #(b, a, name)
}

const base = 40

const point = Inner(a: 1, b: "o")

const list_of = [1, 2, things.limit]

const nested = #(point, Some(base), list_of)

pub fn constants() {
  #(
    base + 2,
    point,
    list_of,
    nested.1,
    things.limit,
    things.names,
    Inner(..point, a: base),
  )
}

// Functions as values

pub fn local_functions() {
  let add = fn(a, b) { a * 10 + b }
  let choose = fn(up) {
    case up {
      True -> fn(n) { n + 1 }
      False -> fn(n) { n - 1 }
    }
  }
  #(add(1, 2), choose(True)(5), choose(False)(5), things.twice(add(_, 3))(0))
}

pub fn passed_on() {
  things.each_with([1, 2, 3], 10, sub)
}

pub fn generic() {
  let same = fn(p: Pair(a, b)) { Pair(p.second, p.first) }
  #(swap(Pair(1, "a")), swap(Pair(True, 2)), same(Pair(1, 2)))
}

fn swap(p: Pair(a, b)) -> Pair(b, a) {
  Pair(first: p.second, second: p.first)
}

// Lists

pub fn lists() {
  let end = [3, 4]
  #([1, 2, ..end], [0, ..[]], [[1], []], [#(1, "a")])
}

pub fn blocks() {
  let a = {
    let b = 2
    b * 3
  }
  #(a, { a + 1 } * 2, { a })
}

pub fn assigned() {
  let a = 1
  let _ = a + 1
  let _unused = 3
  let b: Int = 4
  let #(c, d) as e = #(5, 6)
  #(a, b, c, d, e)
}

@deprecated("still means something")
pub fn attributed() -> Int {
  7
}

/// The last statement is a `let`, which gives its value.
pub fn ends_with_let() {
  let _x = 5
}
