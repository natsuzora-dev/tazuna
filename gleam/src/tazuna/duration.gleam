//// Durations: lengths of time, each written with its unit.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.

/// A length of time, to the millisecond.
///
/// A number becomes one only with its unit, so every length that a spec writes names its unit.
/// `add` sums two, and `divide` makes a number of one again.
pub type Duration

/// That many milliseconds.
pub fn milliseconds(_amount: Int) -> Duration {
  panic as "tazuna's functions run only in the engine"
}

/// That many seconds.
pub fn seconds(_amount: Int) -> Duration {
  panic as "tazuna's functions run only in the engine"
}

/// That many minutes.
pub fn minutes(_amount: Int) -> Duration {
  panic as "tazuna's functions run only in the engine"
}

/// That many hours.
pub fn hours(_amount: Int) -> Duration {
  panic as "tazuna's functions run only in the engine"
}

/// That many days of 24 hours.
pub fn days(_amount: Int) -> Duration {
  panic as "tazuna's functions run only in the engine"
}

/// The sum of two durations.
pub fn add(_left: Duration, _right: Duration) -> Duration {
  panic as "tazuna's functions run only in the engine"
}

/// How many times the unit goes into the duration: `duration.divide(ride, by: duration.minutes(1))` is the whole minutes of a ride.
///
/// It is what `/` gives for the milliseconds of both: toward zero, so 90 seconds are 1 minute and -90 seconds are -1, and 0 for a unit of zero.
/// For the minutes begun, add a minute less a millisecond first.
pub fn divide(_duration: Duration, by _unit: Duration) -> Int {
  panic as "tazuna's functions run only in the engine"
}
