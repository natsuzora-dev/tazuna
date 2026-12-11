//// The east's source `ping`, for the variant that subscribes to two sources of
//// one name: `west` defines the other.

import tazuna

pub fn ping() -> tazuna.Source(Int) {
  tazuna.source()
}
