//// One service lists two commands and a reaction named `add`, each defined in its own module.

import east
import kinds
import north
import tazuna
import west

fn apply(ctx: tazuna.ApplyContext(kinds.Data), e: kinds.Event) -> kinds.Data {
  case e {
    kinds.Added(n) -> kinds.Data(total: ctx.data.total + n)
  }
}

fn counter() -> tazuna.Service(kinds.Data) {
  tazuna.service(
    name: "counter",
    initial: kinds.Data(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(east.add()),
      tazuna.declare_command(west.add()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [north.add()],
    invariants: [],
    deadlines: [],
    cascade_limit: 3,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}
