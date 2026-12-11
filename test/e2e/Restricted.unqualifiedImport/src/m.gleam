import gleam/option.{type Option, Some}
import tazuna.{type ApplyContext}
import tazuna/table

pub type Records {
  Records(total: Int, last: Option(Int), seen: table.Table(Int, Int))
}

pub type Event {
  Added(amount: Int)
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
    initial: Records(total: 0, last: option.None, seen: table.new()),
    apply: fn(ctx: ApplyContext(Records), event: Event) {
      let Added(n) = event
      Records(..ctx.records, total: ctx.records.total + n, last: Some(n))
    },
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("under 50", fn(records: Records) { records.total < 50 }),
    ],
    deadlines: [],
    cascade: 3,
  )
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: tazuna.CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: [],
  )
}
