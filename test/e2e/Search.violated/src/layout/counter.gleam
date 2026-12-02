import layout/counter/data/records.{type Records, Records}
import layout/counter/rules/checks
import layout/counter/steps/add
import layout/counter/steps/apply
import tazuna

pub fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    init: Records(total: 0),
    apply: apply.apply,
    subscribes: [],
    declares: [tazuna.declare_command(add.add())],
    machines: [],
    reactions: [],
    invariants: checks.invariants,
    responses: [checks.a_big_add_is_followed_by_a_one()],
    cascade: 1,
    scenarios: [],
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    collections_at_most: 1,
    bounds: [],
    steps: 5,
    explore: tazuna.explore(depth: 0, states: 1, waits: [], values: []),
  )
}
