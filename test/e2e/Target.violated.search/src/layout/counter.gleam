import layout/counter/data/records.{type Records, Records}
import layout/counter/rules/checks
import layout/counter/steps/add
import layout/counter/steps/apply
import tazuna

pub fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply.apply,
    declarations: [tazuna.declare_command(add.add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: checks.invariants(),
    deadlines: [checks.a_big_add_is_followed_by_a_one()],
    cascade: 1,
    scenarios: [],
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(at_most: 1, except: []),
    explore: tazuna.explore(
      depth: 0,
      states: 1,
      items_at_most: 1,
      waits: [],
      values: [],
    ),
    search: tazuna.search(steps: 5),
  )
}
