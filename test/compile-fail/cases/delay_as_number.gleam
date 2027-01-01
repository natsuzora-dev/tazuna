import tazuna

pub fn late_by() -> tazuna.Delay {
  // mismatch
  tazuna.AtMost(60_000)
}
