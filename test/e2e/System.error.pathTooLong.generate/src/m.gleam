import tazuna

pub type Data {
  Data
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.any_service(short()), tazuna.any_service(long())],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model([
    tazuna.scope(
      service: short(),
      bounds: tazuna.bounds(max_items: 0, except: []),
      values: [],
    ),
    tazuna.scope(
      service: long(),
      bounds: tazuna.bounds(max_items: 0, except: []),
      values: [],
    ),
  ])
}

fn short() -> tazuna.Service(Data) {
  tazuna.service(
    name: "alpha",
    initial: Data,
    apply: fn(_ctx, _event: tazuna.Never) { Data },
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 0,
  )
}

/// A directory of this name is one byte longer than any platform takes.
fn long() -> tazuna.Service(Data) {
  tazuna.service(
    name: "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz",
    initial: Data,
    apply: fn(_ctx, _event: tazuna.Never) { Data },
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 0,
  )
}
