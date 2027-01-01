//// What the corpus takes from another module.

import gleam/list

pub const limit: Int = 7

pub const names: List(String) = ["ada", "bob", "cy"]

pub type Colour {
  Red
  Green
  Mixed(red: Int, green: Int)
}

pub type Size =
  Int

pub fn brightness(of: Colour) -> Size {
  case of {
    Red -> 1
    Green -> 2
    Mixed(red:, green:) -> red * 10 + green
  }
}

pub fn twice(f: fn(a) -> a) -> fn(a) -> a {
  fn(x) { f(f(x)) }
}

pub fn each_with(items: List(a), other: b, f: fn(b, a) -> c) -> List(c) {
  list.map(items, f(other, _))
}
