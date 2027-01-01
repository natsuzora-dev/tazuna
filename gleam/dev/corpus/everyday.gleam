//// What an author writes every day: functions given and got back, `use`, and
//// clauses that stand in each other's way.

import gleam/bool
import gleam/int
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/order
import gleam/result

pub type Shape(a) {
  Leaf
  One(value: a)
  Two(left: a, right: a)
}

pub type Level {
  Low
  Mid
  High
}

fn adder(n: Int) {
  fn(x) { x + n }
}

fn level(n) {
  case n {
    n if n < 0 -> Low
    0 | 1 | 2 -> Mid
    _ -> High
  }
}

fn map_shape(shape: Shape(a), with f: fn(a) -> b) -> Shape(b) {
  case shape {
    Leaf -> Leaf
    One(v) -> One(f(v))
    Two(left: l, right: r) -> Two(f(l), right: f(r))
  }
}

fn compose(f: fn(a) -> b, g: fn(b) -> c) -> fn(a) -> c {
  fn(x) { x |> f |> g }
}

pub fn piped_through() {
  [3, 1, 2]
  |> list.map(adder(1))
  |> list.map(fn(x) { x * 2 })
  |> list.map(int.max(_, 5))
  |> list.any(fn(x) { x > 7 })
  |> bool.negate
}

pub fn shapes() {
  [Leaf, One(1), Two(2, 3)]
  |> list.map(map_shape(_, with: compose(adder(1), level)))
}

pub fn nested_options() {
  list.map([Some(Some(4)), Some(None), None], fn(o: Option(Option(Int))) {
    case o {
      Some(Some(x)) -> x
      Some(None) -> -1
      None -> -2
    }
  })
}

pub fn guards() {
  list.map([-1, 0, 5, 11, 12], fn(x) {
    let limit = 10
    case x, x % 2 {
      0, _ -> "zero"
      n, _ if n > limit && { n - 1 == limit || n < 0 } -> "just above"
      _, 0 | 11, _ -> "even"
      n, 1 if n >= 5 -> "odd"
      _, _ -> "rest"
    }
  })
}

pub fn results() {
  let parse = fn(x) {
    case x > 0 {
      True -> Ok(x)
      False -> Error("low")
    }
  }
  let both = fn(a, b) {
    use x <- result.try(parse(a))
    use y <- result.map(parse(b))
    x - y
  }
  #(
    both(5, 3),
    both(0, 1),
    both(1, 0),
    result.is_ok(both(1, 1)),
    result.or(both(0, 0), Ok(9)),
  )
}

pub fn ordered() {
  #(int.compare(1, 2), int.compare(2, 2) == order.Eq, order.negate(order.Lt))
}

pub fn is_empty() {
  #(list.is_empty([1]), list.is_empty([]))
}

pub fn counted() {
  list.count([1, 2, 3], int.is_odd)
}

pub fn clamped() {
  int.clamp(12, 1, 10)
}

pub fn grouped() {
  list.contains([1, 2] |> list.reverse, 2)
}

pub fn joined() {
  "a" <> "b" <> { "c" <> "" }
}
