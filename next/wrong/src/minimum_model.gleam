import base
import tazuna.{OutsideIds}

pub fn spec() -> tazuna.Spec {
  base.alone(base.counts([], [], []))
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: -1, except: [], values: [OutsideIds(-2)])
}
