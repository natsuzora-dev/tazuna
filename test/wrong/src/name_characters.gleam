import base
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [base.counts([], [], [])], externals: [
    tazuna.external("Card Company", inputs: [], outputs: [], deadlines: []),
  ])
}
