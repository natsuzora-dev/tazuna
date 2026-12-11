//// Values that Gleam on Erlang and the engine must agree on. `gleam run -m
//// corpus_ir` (dev/corpus_ir.gleam) computes each list on BEAM, the engine computes it from the IR,
//// and scripts/check compares the two. A case is its source text and its
//// value. Asymmetric operands make a swapped argument or a clause taken out of
//// order show as another value.

import gleam/option
import tazuna

pub type Point {
  Point(x: Int, y: Int)
}

pub type Boxed {
  Boxed(n: Int, f: fn(Int) -> Int)
}

pub type Shape {
  Circle(r: Int)
  Rect(w: Int, h: Int)
  Dot
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [], externals: [])
}

pub fn ints() -> List(#(String, Int)) {
  [
    #("-7 / 2", -7 / 2),
    #("7 / -2", 7 / -2),
    #("-7 % 2", -7 % 2),
    #("7 % -2", 7 % -2),
    #("-7 % -2", -7 % -2),
    #("divide(7, 0)", divide(7, 0)),
    #("divide(-7, 0)", divide(-7, 0)),
    #("remainder(-7, 0)", remainder(-7, 0)),
    #("1 + 2 * 3 - 8 / 2 % 3", 1 + 2 * 3 - 8 / 2 % 3),
    #("9_223_372_036_854_775_807 + 1", 9_223_372_036_854_775_807 + 1),
    #("-9_223_372_036_854_775_808 - 1", -9_223_372_036_854_775_808 - 1),
    #("4_294_967_296 * 4_294_967_296", 4_294_967_296 * 4_294_967_296),
    #("0x_FF + 0o17 + 0b101", 0x_FF + 0o17 + 0b101),
    #("-0x10", -0x10),
    #("negate(3)", negate(3)),
    #("10 |> sub(3)", 10 |> sub(3)),
    #("10 |> sub(3, _)", 10 |> sub(3, _)),
    #("sub(minus: 1, from: 10)", sub(minus: 1, from: 10)),
    #("apply(sub(from: _, minus: 4), 10)", apply(sub(from: _, minus: 4), 10)),
    #("apply(sub(minus: _, from: 4), 10)", apply(sub(minus: _, from: 4), 10)),
    #("shorthand()", shorthand()),
    #("closure()", closure()),
    #("adder(1)(10)", adder(1)(10)),
    #("shadowed()", shadowed()),
    #("used()", used()),
    #("used_pair()", used_pair()),
    #(
      "Point(x: 1, y: 5).y - Point(1, 5).x",
      Point(x: 1, y: 5).y - Point(1, 5).x,
    ),
    #("updated()", updated()),
    #("piped_constructor()", piped_constructor()),
    #("used_constructor()", used_constructor()),
    #("rect_width(Rect(w: 4, h: 9))", rect_width(Rect(w: 4, h: 9))),
    #("rect_width(Circle(2))", rect_width(Circle(2))),
    #("subject_field(Rect(w: 4, h: 9))", subject_field(Rect(w: 4, h: 9))),
    #("guarded_field(Rect(w: 4, h: 9))", guarded_field(Rect(w: 4, h: 9))),
    #(
      "nested_field(Some(Rect(w: 6, h: 1)))",
      nested_field(option.Some(Rect(w: 6, h: 1))),
    ),
    #("let_field(3)", let_field(3)),
    #("shadowed_let_field(3)", shadowed_let_field(3)),
    #("aliased_field(Rect(w: 4, h: 9))", aliased_field(Rect(w: 4, h: 9))),
    #("captured_field(Rect(w: 4, h: 9))", captured_field(Rect(w: 4, h: 9))),
    #("updated_variant(Rect(w: 4, h: 9))", updated_variant(Rect(w: 4, h: 9))),
    #("updated_variant(Dot)", updated_variant(Dot)),
    #("#(1, 20, 300).1", #(1, 20, 300).1),
    #("destructured()", destructured()),
    #("classify(0)", classify(0)),
    #("classify(16)", classify(16)),
    #("classify(3)", classify(3)),
    #("classify(-5)", classify(-5)),
    #("classify(101)", classify(101)),
    #("classify(50)", classify(50)),
    #("area(Circle(2))", area(Circle(2))),
    #("area(Rect(w: 0, h: 9))", area(Rect(w: 0, h: 9))),
    #("area(Dot)", area(Dot)),
    #("area(Rect(h: 3, w: 4))", area(Rect(h: 3, w: 4))),
    #("pair(0, 5)", pair(0, 5)),
    #("pair(5, 0)", pair(5, 0)),
    #("pair(7, 2)", pair(7, 2)),
    #("pair(2, 7)", pair(2, 7)),
    #("first_match(5)", first_match(5)),
    #("tupled(#(1, \"a\"))", tupled(#(1, "a"))),
    #("tupled(#(1, \"b\"))", tupled(#(1, "b"))),
    #("tupled(#(2, \"a\"))", tupled(#(2, "a"))),
    #("optional(Some(3))", optional(option.Some(3))),
    #("optional(Some(1))", optional(option.Some(1))),
    #("optional(None)", optional(option.None)),
    #("result(Ok(3))", result(Ok(3))),
    #("result(Error(4))", result(Error(4))),
    #("text(\"a\")", text("a")),
    #("text(\"\\t\")", text("\t")),
    #("text(\"b\")", text("b")),
  ]
}

pub fn strings() -> List(#(String, String)) {
  [
    #("\"ab\" <> \"cd\"", "ab" <> "cd"),
    #("\"\" <> \"x\" <> \"\"", "" <> "x" <> ""),
    #(
      "\"\\u{1F600}\" <> \"\\t\" <> \"\\\"\\\\\"",
      "\u{1F600}" <> "\t" <> "\"\\",
    ),
    #("\"\\f\\n\\r\"", "\f\n\r"),
    #("\"tab\traw\"", "tab	raw"),
    #("\"e\\u{301}\"", "e\u{301}"),
    #("named(Rect(1, 2))", named(Rect(1, 2))),
    #("named(Circle(1))", named(Circle(1))),
    #("named(Dot)", named(Dot)),
  ]
}

pub fn bools() -> List(#(String, Bool)) {
  [
    #("-3 < -2", less(-3, -2)),
    #("2 <= 2", at_most(2, 2)),
    #("3 > 3", more(3, 3)),
    #("3 >= 3", at_least(3, 3)),
    #(
      "9_223_372_036_854_775_808 > 9_223_372_036_854_775_807",
      more(9_223_372_036_854_775_808, 9_223_372_036_854_775_807),
    ),
    #("True && False", both(True, False)),
    #("False || True", either(False, True)),
    #("!True", flip(True)),
    #("True || False && False", True || False && False),
    #("Point(1, 2) == Point(1, 2)", same(Point(1, 2), Point(1, 2))),
    #("Point(1, 2) == Point(2, 1)", same(Point(1, 2), Point(2, 1))),
    #("Circle(1) == Rect(1, 1)", same(Circle(1), Rect(1, 1))),
    #("Dot != Dot", differ(Dot, Dot)),
    #("[1, 2] == [1, 2]", same([1, 2], [1, 2])),
    #("[1] == [1, 2]", same([1], [1, 2])),
    #("[[1], []] == [[1], []]", same([[1], []], [[1], []])),
    #("#(1, \"a\") == #(1, \"a\")", same(#(1, "a"), #(1, "a"))),
    #("\"\\u{E9}\" == \"e\\u{301}\"", same("\u{E9}", "e\u{301}")),
    #("Some(1) != None", differ(option.Some(1), option.None)),
    #("Ok(1) == Error(1)", same(Ok(1), Error(1))),
  ]
}

fn divide(a: Int, b: Int) -> Int {
  a / b
}

fn remainder(a: Int, b: Int) -> Int {
  a % b
}

fn negate(n: Int) -> Int {
  let m = n - 5
  let negated = -m
  negated
}

fn sub(from a: Int, minus b: Int) -> Int {
  a - b
}

fn apply(f: fn(Int) -> Int, x: Int) -> Int {
  f(x)
}

fn shorthand() -> Int {
  let minus = 2
  sub(from: 9, minus:)
}

fn closure() -> Int {
  let k = 5
  let f = fn(x) { x - k }
  f(2)
}

fn adder(k: Int) -> fn(Int) -> Int {
  fn(j) { k - j }
}

fn shadowed() -> Int {
  let x = 1
  let x = x - 10
  x
}

fn with(n: Int, f: fn(Int) -> Int) -> Int {
  f(n) - 100
}

fn used() -> Int {
  use x <- with(5)
  x * 2
}

fn with_pair(f: fn(#(Int, Int)) -> Int) -> Int {
  f(#(3, 8))
}

fn used_pair() -> Int {
  use #(a, b) <- with_pair
  a - b
}

fn updated() -> Int {
  let p = Point(1, 5)
  let q = Point(..p, x: 10)
  q.x - q.y
}

fn piped_constructor() -> Int {
  let p = 5 |> Point(y: 1)
  let q = 7 |> Point(2)
  p.x * 1000 + p.y * 100 + q.x * 10 + q.y
}

fn used_constructor() -> Int {
  let b = {
    use x <- Boxed(3)
    x * 2
  }
  b.f(b.n)
}

fn destructured() -> Int {
  let #(a, b) = #(10, 3)
  let Point(y:, x:) = Point(1, 5)
  let Point(c, _) = Point(100, 9)
  { a - b } * 1000 + { x - y } * 100 + c
}

fn classify(n: Int) -> Int {
  case n {
    0 -> 0
    0x10 | 0b11 -> 1
    m if m < 0 -> 2
    m if m > 100 -> 3
    _ -> 4
  }
}

fn rect_width(s: Shape) -> Int {
  case s {
    Rect(..) as r -> r.w * 10 + r.h
    _ -> 0
  }
}

fn subject_field(s: Shape) -> Int {
  case s {
    Rect(h: 9, ..) -> s.w - s.h
    Rect(..) -> s.h
    Circle(..) -> s.r
    Dot -> 0
  }
}

fn guarded_field(s: Shape) -> Int {
  case s {
    Rect(..) if s.w > s.h -> 1
    Rect(..) -> s.h * 100 + s.w
    _ -> 0
  }
}

fn nested_field(o: option.Option(Shape)) -> Int {
  case o {
    option.Some(Rect(..) as r) -> r.w - r.h
    _ -> 0
  }
}

fn let_field(n: Int) -> Int {
  let s = Rect(h: n, w: n * 2)
  s.w * 10 + s.h
}

fn shadowed_let_field(n: Int) -> Int {
  let s = Rect(w: n, h: 1)
  let s = Rect(w: s.h, h: s.w + 5)
  s.w * 100 + s.h
}

fn aliased_field(s: Shape) -> Int {
  case s {
    Rect(..) -> {
      let t = s
      t.w * 10 - t.h
    }
    _ -> 0
  }
}

fn captured_field(s: Shape) -> Int {
  case s {
    Rect(..) as r -> {
      let f = fn(k) { r.w * k - r.h }
      f(3)
    }
    _ -> 0
  }
}

fn updated_variant(s: Shape) -> Int {
  case s {
    Rect(..) as r -> {
      let t = Rect(..r, h: r.w + 100)
      t.w * 1000 + t.h
    }
    _ -> -1
  }
}

fn area(s: Shape) -> Int {
  case s {
    Circle(r:) -> 3 * r * r
    Rect(w: 0, ..) | Dot -> 0
    Rect(h:, w:) -> w * h - h
  }
}

fn pair(a: Int, b: Int) -> Int {
  case a, b {
    0, _ -> 1
    _, 0 -> 2
    x, y if x > y -> 3
    _, _ -> 4
  }
}

fn first_match(n: Int) -> Int {
  case n {
    m if m > 1 -> 1
    5 -> 2
    _ -> 3
  }
}

fn tupled(t: #(Int, String)) -> Int {
  case t {
    #(1, "b") -> 1
    #(1, s) if s == "a" -> 2
    _ -> 3
  }
}

fn optional(o: option.Option(Int)) -> Int {
  case o {
    option.Some(x) if x > 2 -> x
    option.Some(_) -> 0
    option.None -> -1
  }
}

fn result(r: Result(Int, Int)) -> Int {
  case r {
    Ok(x) -> x
    Error(e) -> -e
  }
}

fn text(s: String) -> Int {
  case s {
    "a" -> 1
    "\t" -> 2
    _ -> 3
  }
}

fn named(s: Shape) -> String {
  case s {
    Rect(w:, ..) as r -> "rect " <> width(w) <> sized(r)
    Circle(..) -> "circle"
    Dot -> "dot"
  }
}

fn width(w: Int) -> String {
  case w {
    1 -> "one"
    _ -> "wide"
  }
}

fn sized(s: Shape) -> String {
  case s == Rect(1, 2) {
    True -> " 1x2"
    False -> " other"
  }
}

fn less(a: Int, b: Int) -> Bool {
  a < b
}

fn at_most(a: Int, b: Int) -> Bool {
  a <= b
}

fn more(a: Int, b: Int) -> Bool {
  a > b
}

fn at_least(a: Int, b: Int) -> Bool {
  a >= b
}

fn both(a: Bool, b: Bool) -> Bool {
  a && b
}

fn either(a: Bool, b: Bool) -> Bool {
  a || b
}

fn flip(a: Bool) -> Bool {
  !a
}

fn same(a: a, b: a) -> Bool {
  a == b
}

fn differ(a: a, b: a) -> Bool {
  a != b
}
