//// One service lists two commands named `add`, each defined in its own module.

import east
import kinds
import tazuna
import west

fn apply(
  ctx: tazuna.ApplyContext(kinds.Records),
  e: kinds.Event,
) -> kinds.Records {
  case e {
    kinds.Added(n) -> kinds.Records(total: ctx.records.total + n)
  }
}

fn counter() -> tazuna.Service(kinds.Records) {
  tazuna.service(
    name: "counter",
    initial: kinds.Records(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(east.add()),
      tazuna.declare_command(west.add()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade: 3,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}
