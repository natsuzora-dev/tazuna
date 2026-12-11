import tazuna
import tazuna/table

/// Two tables of one type with bounds 1 and 3: the small one's bound is checked as written, not widened to 3.
pub type Data {
  Data(small: table.Table(Int, Int), big: table.Table(Int, Int))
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
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: pairs(),
        bounds: tazuna.bounds(max_items: 1, except: [
          tazuna.bound(of: tazuna.table_field(small_table), max_items: 1),
          tazuna.bound(of: tazuna.table_field(big_table), max_items: 3),
        ]),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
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
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

fn pairs() -> tazuna.Service(Data) {
  tazuna.service(
    name: "pairs",
    initial: Data(small: table.new(), big: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(drop())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("never two small", fn(data: Data) {
        table.size(data.small) != 2
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Dropped(k) -> Data(..ctx.data, small: table.delete(ctx.data.small, k))
  }
}

fn drop() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Dropped(ctx.payload)])
    },
    ensures: [],
  )
}

fn small_table(data: Data) -> table.Table(Int, Int) {
  data.small
}

fn big_table(data: Data) -> table.Table(Int, Int) {
  data.big
}
