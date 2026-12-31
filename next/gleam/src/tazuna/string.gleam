//// Strings: what a spec reads of one beyond `==` and `<>`.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.

/// The number of code points, where `gleam/string.length` counts graphemes.
pub fn length(_string: String) -> Int {
  panic as "tazuna's functions run only in the engine"
}
