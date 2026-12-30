//// Dates: days numbered from 1970-01-01. `tazuna/calendar` reads them.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.
////
//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`
//// in lean/. DO NOT EDIT.

/// A day of the proleptic Gregorian calendar, held as its day number since 1970-01-01.
///
/// A spec makes one from its day number, adds days and counts the days between two dates.
/// `tazuna/calendar` reads its year, month, day and weekday.
pub type Date

/// The date that many days after 1970-01-01 (before it when negative).
pub fn from_epoch_day(_days: Int) -> Date {
  panic as "tazuna's built-ins run only in the engine"
}

/// The date that many days later (earlier when negative).
pub fn add_days(_date: Date, _days: Int) -> Date {
  panic as "tazuna's built-ins run only in the engine"
}

/// The days from the first date to the second: negative when it is earlier.
pub fn days_between(from _from: Date, to _to: Date) -> Int {
  panic as "tazuna's built-ins run only in the engine"
}
