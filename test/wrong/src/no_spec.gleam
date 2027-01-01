import base
import tazuna

pub fn my_spec() -> tazuna.Spec {
  base.alone(base.counts([], [], []))
}
