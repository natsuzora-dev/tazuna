//// Clauses that each look at something else. A term with a test of its own for
//// every way through these would have millions of them.

import gleam/list

pub type X {
  A
  B
  C
}

pub type Row {
  Row(
    x0: X,
    x1: X,
    x2: X,
    x3: X,
    x4: X,
    x5: X,
    x6: X,
    x7: X,
    x8: X,
    x9: X,
    x10: X,
    x11: X,
    x12: X,
    x13: X,
    x14: X,
    x15: X,
    x16: X,
    x17: X,
    x18: X,
    x19: X,
    x20: X,
    x21: X,
    x22: X,
    x23: X,
  )
}

fn pair(row: Row) -> Int {
  case row {
    Row(x0: A, x1: A, ..) -> 0
    Row(x1: A, x2: A, ..) -> 1
    Row(x2: A, x3: A, ..) -> 2
    Row(x3: A, x4: A, ..) -> 3
    Row(x4: A, x5: A, ..) -> 4
    Row(x5: A, x6: A, ..) -> 5
    Row(x6: A, x7: A, ..) -> 6
    Row(x7: A, x8: A, ..) -> 7
    Row(x8: A, x9: A, ..) -> 8
    Row(x9: A, x10: A, ..) -> 9
    Row(x10: A, x11: A, ..) -> 10
    Row(x11: A, x12: A, ..) -> 11
    Row(x12: A, x13: A, ..) -> 12
    Row(x13: A, x14: A, ..) -> 13
    Row(x14: A, x15: A, ..) -> 14
    Row(x15: A, x16: A, ..) -> 15
    Row(x16: A, x17: A, ..) -> 16
    Row(x17: A, x18: A, ..) -> 17
    Row(x18: A, x19: A, ..) -> 18
    Row(x19: A, x20: A, ..) -> 19
    Row(x20: A, x21: A, ..) -> 20
    Row(x21: A, x22: A, ..) -> 21
    Row(x22: A, x23: A, ..) -> 22
    _ -> -1
  }
}

fn has_b(row: Row) -> Bool {
  case row {
    Row(x0: B, ..)
    | Row(x1: B, ..)
    | Row(x2: B, ..)
    | Row(x3: B, ..)
    | Row(x4: B, ..)
    | Row(x5: B, ..)
    | Row(x6: B, ..)
    | Row(x7: B, ..)
    | Row(x8: B, ..)
    | Row(x9: B, ..)
    | Row(x10: B, ..)
    | Row(x11: B, ..)
    | Row(x12: B, ..)
    | Row(x13: B, ..)
    | Row(x14: B, ..)
    | Row(x15: B, ..)
    | Row(x16: B, ..)
    | Row(x17: B, ..)
    | Row(x18: B, ..)
    | Row(x19: B, ..)
    | Row(x20: B, ..)
    | Row(x21: B, ..)
    | Row(x22: B, ..)
    | Row(x23: B, ..) -> True
    _ -> False
  }
}

fn rows() -> List(Row) {
  let c =
    Row(C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C)
  [
    c,
    Row(..c, x0: A, x1: A, x23: B),
    Row(..c, x0: A, x2: A, x4: A, x12: A, x13: A, x14: A),
    Row(..c, x11: B, x22: A, x23: A),
    Row(B, A, C, B, A, C, B, A, C, B, A, C, B, A, C, B, A, C, B, A, C, B, A, C),
  ]
}

pub fn by_pairs() {
  list.map(rows(), pair)
}

pub fn by_any() {
  list.map(rows(), has_b)
}
