import layout/counter/data/data
import layout/counter/rules/checks
import layout/counter/steps/add
import layout/counter/steps/apply
import tazuna

pub fn service() -> tazuna.Service(data.Data) {
  tazuna.service(
    name: "counter",
    initial: data.Data(total: 0),
    apply: apply.apply,
    declarations: [tazuna.declare_command(add.add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: checks.invariants(),
    deadlines: [checks.a_big_add_is_followed_by_a_one()],
    cascade_limit: 1,
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(max_items: 1, except: []),
    explore: tazuna.explore(
      max_depth: 0,
      max_states: 1,
      advances: [],
      values: tazuna.values(ints: [], strings: [], dates: [], outside_ids: 0),
      except: [],
    ),
    search: tazuna.search(max_steps: 5),
  )
}
