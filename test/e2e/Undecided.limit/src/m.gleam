import tazuna.{type CommandContext}
import tazuna/table.{type Table}

pub type Records {
  Records(seen: Table(Int, Int), last: Table(Int, Int))
}

pub type Event {
  Seen(value: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e {
    Seen(n) ->
      Records(
        seen: table.insert(r.seen, n, n),
        last: table.insert(r.last, n, n),
      )
  }
}

fn see() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "see",
    callers: [tazuna.Outside(User)],
    accepts: fn(_n: Int) { [] },
    decide: fn(c: CommandContext(Records, Caller, Int)) { Ok([Seen(c.input)]) },
    ensures: fn(_c, _r) { [] },
  )
}

fn watcher() -> tazuna.Service(Records) {
  tazuna.service(
    name: "watcher",
    init: Records(seen: table.new(), last: table.new()),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(see())],
    machines: [],
    reactions: [],
    invariants: fn(r: Records) { [#("in step", [r.seen] == [r.last])] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(watcher())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: watcher(),
      creates: [
        tazuna.create(table: fn(r: Records) { r.seen }, at_most: 2),
        tazuna.create(table: fn(r: Records) { r.last }, at_most: 2),
      ],
      others_at_most: 1,
      steps: 5,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
  ])
}
