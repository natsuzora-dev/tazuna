//// The west's source `ping`, for the variant that subscribes to two sources of
//// one name: `east` defines the other.

import tazuna

pub fn ping() -> tazuna.Source(String) {
  tazuna.source()
}
