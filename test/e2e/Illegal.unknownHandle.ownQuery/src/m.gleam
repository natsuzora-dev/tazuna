import tazuna.{type QueryContext}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Seen(total: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_query(total())],
    subscriptions: [],
    machines: [],
    reactions: [again()],
    invariants: [],
    responses: [],
    cascade: 3,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), _event: Event) -> Records {
  ctx.records
}

fn resolve(ctx: QueryContext(Records, Caller, Nil)) -> Int {
  ctx.records.total
}

fn total() -> tazuna.Query(Records, Caller, Nil, Int, tazuna.OutsideOnly) {
  tazuna.query(
    name: "total",
    callers: tazuna.outside(User, []),
    accepts: [],
    resolve: resolve,
  )
}

fn total_own() -> tazuna.Query(Records, Caller, Nil, Int, tazuna.Sendable) {
  tazuna.query(
    name: "total",
    callers: tazuna.own(),
    accepts: [],
    resolve: resolve,
  )
}

fn again() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "again",
    react: fn(_ctx: tazuna.ReactionContext(Records), event: Event) {
      case event {
        Seen(n) if n > 0 -> [
          tazuna.send_query(query: total_own(), input: Nil, on_answer: fn(t) {
            [Seen(t - 1)]
          }),
        ]
        _ -> []
      }
    },
  )
}
