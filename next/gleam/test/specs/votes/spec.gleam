import specs/votes/poll
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [poll.service()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 6, except: [], values: [])
}
