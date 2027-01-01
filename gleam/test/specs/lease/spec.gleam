import specs/lease/leases
import specs/lease/topics.{type Renewal}
import tazuna.{type Past, type Rule}
import tazuna/bag
import tazuna/instant.{type Instant}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [leases.service()], externals: [devices()])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

fn devices() -> tazuna.External {
  tazuna.external(
    "devices",
    inputs: [tazuna.receives(from: topics.endings())],
    outputs: [tazuna.sends(to: topics.renewals(), promises: [numbers_go_up()])],
    deadlines: [],
  )
}

fn numbers_go_up() -> Rule(fn(Renewal, Instant, Past) -> Bool) {
  tazuna.rule(fn(renewal: Renewal, _sent_at, past) {
    bag.all(tazuna.history(past, topics.renewals()), satisfying: fn(earlier) {
      earlier.message.lease != renewal.lease
      || earlier.message.number < renewal.number
    })
  })
}
