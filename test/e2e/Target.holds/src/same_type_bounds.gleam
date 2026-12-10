import tazuna.{type CommandContext}
import tazuna/table.{type Table}

/// Two tables of one type with bounds 1 and 3: the small one's bound is checked as written, not widened to 3.
pub type Records {
  Records(small: Table(Int, Int), big: Table(Int, Int))
}

pub type Event {
  Dropped(key: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(pairs())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: pairs(),
        bounds: tazuna.bounds(at_most: 1, except: [
          tazuna.bound(of: tazuna.table_field(small_table), at_most: 1),
          tazuna.bound(of: tazuna.table_field(big_table), at_most: 3),
        ]),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(drop()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(steps: 3),
      ),
    ],
  )
}

fn pairs() -> tazuna.Service(Records) {
  tazuna.service(
    name: "pairs",
    initial: Records(small: table.new(), big: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(drop())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("never two small", fn(records: Records) {
        table.size(records.small) != 2
      }),
    ],
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Dropped(k) ->
      Records(..ctx.records, small: table.delete(ctx.records.small, k))
  }
}

fn drop() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "drop",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Dropped(ctx.input)])
    },
    ensures: [],
  )
}

fn small_table(records: Records) -> Table(Int, Int) {
  records.small
}

fn big_table(records: Records) -> Table(Int, Int) {
  records.big
}
