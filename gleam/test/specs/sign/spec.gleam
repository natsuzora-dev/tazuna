import specs/sign/bookings
import specs/sign/branches
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [branches.service(), bookings.service()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 2, except: [], values: [])
}
