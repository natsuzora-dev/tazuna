import tazuna

pub type Data {
  Data(total: Int)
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

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_query(total())],
    subscriptions: [],
    machines: [],
    reactions: [again()],
    invariants: [],
    deadlines: [],
    cascade_limit: 3,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), _event: Event) -> Data {
  ctx.data
}

fn resolve(ctx: tazuna.QueryContext(Data, Caller, Nil)) -> Int {
  ctx.data.total
}

fn total() -> tazuna.Query(Data, Caller, Nil, Int, tazuna.OutsideOnly) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: resolve,
  )
}

fn total_own() -> tazuna.Query(Data, Caller, Nil, Int, tazuna.OwnAllowed) {
  tazuna.query(callers: tazuna.own(), validates: [], resolve: resolve)
}

fn again() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(
    name: "again",
    react: fn(_ctx: tazuna.ReactionContext(Data), event: Event) {
      case event {
        Seen(n) if n > 0 -> [
          tazuna.request_query(
            query: total_own(),
            payload: Nil,
            on_response: fn(t) { [Seen(t - 1)] },
          ),
        ]
        _ -> []
      }
    },
  )
}
