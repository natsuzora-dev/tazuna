//// The catalog: the products the shop sells, their prices, and day-long
//// sales. Staff edit it; everyone reads prices from it.

import gleam/option.{type Option, None, Some}
import shop/catalog.{type Records, Product, Records, Sale}
import shop/shared.{type Caller, Customer, Staff}
import tazuna.{
  type ApplyContext, type CommandContext, type QueryContext, type TimerContext,
}
import tazuna/duration
import tazuna/instant
import tazuna/string
import tazuna/table

pub type Event {
  ProductAdded(sku: String, name: String, price: Int)
  PriceSet(sku: String, price: Int)
  ProductRetired(sku: String)
  SaleStarted(sku: String, percent: Int)
  SaleEnded(sku: String)
}

pub type Rejection {
  DuplicateSku
  UnknownSku
  Retired
  AlreadyOnSale
  StillOnSale
  NotOnSale
}

pub type NewProduct {
  NewProduct(sku: String, name: String, price: Int)
}

pub type PriceChange {
  PriceChange(sku: String, price: Int)
}

pub type SaleStart {
  SaleStart(sku: String, percent: Int)
}

pub type SalePhase {
  Running
  Over
}

pub fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "catalog",
    initial: Records(products: table.new(), sales: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(add_product()),
      tazuna.declare_command(change_price()),
      tazuna.declare_command(retire_product()),
      tazuna.declare_command(start_sale()),
      tazuna.declare_command(end_sale()),
      tazuna.declare_query(price_of()),
      tazuna.declare_source(catalog.price_changed_events()),
    ],
    subscriptions: [],
    machines: [tazuna.any_machine(sale_clock())],
    reactions: [],
    invariants: invariants(),
    responses: [a_sale_ends_within_a_day()],
    cascade: 1,
    scenarios: [a_sale_runs_for_a_day()],
  )
}

fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    ProductAdded(sku, name, price) ->
      Records(
        ..records,
        products: table.insert(
          records.products,
          sku,
          Product(name: name, price: price, active: True),
        ),
      )
    PriceSet(sku, price) ->
      case table.get(records.products, sku) {
        Ok(product) ->
          Records(
            ..records,
            products: table.insert(
              records.products,
              sku,
              Product(..product, price: price),
            ),
          )
        Error(Nil) -> records
      }
    ProductRetired(sku) ->
      case table.get(records.products, sku) {
        Ok(product) ->
          Records(
            ..records,
            products: table.insert(
              records.products,
              sku,
              Product(..product, active: False),
            ),
          )
        Error(Nil) -> records
      }
    SaleStarted(sku, percent) ->
      Records(
        ..records,
        sales: table.insert(
          records.sales,
          sku,
          Sale(percent: percent, ends: instant.add(ctx.now, duration.hours(24))),
        ),
      )
    SaleEnded(sku) ->
      Records(..records, sales: table.delete(records.sales, sku))
  }
}

pub fn add_product() -> tazuna.Command(
  Records,
  Event,
  Caller,
  NewProduct,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add product",
    callers: tazuna.outside(Staff, []),
    accepts: [
      tazuna.rule("sku has 3 to 12 characters", fn(input: NewProduct) {
        valid_sku(input.sku)
      }),
      tazuna.rule("name is not empty", fn(input: NewProduct) {
        input.name != ""
      }),
      tazuna.rule("price is positive", fn(input: NewProduct) { input.price > 0 }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, NewProduct)) {
      use <- tazuna.require(
        table.get(ctx.records.products, ctx.input.sku) == Error(Nil),
        or: DuplicateSku,
      )
      Ok([ProductAdded(ctx.input.sku, ctx.input.name, ctx.input.price)])
    },
    ensures: [
      tazuna.rule(
        "the product is on sale at its price",
        fn(after: tazuna.After(Records, Caller, NewProduct)) {
          table.get(after.records.products, after.ctx.input.sku)
          == Ok(Product(
            name: after.ctx.input.name,
            price: after.ctx.input.price,
            active: True,
          ))
        },
      ),
    ],
  )
}

fn valid_sku(sku: String) -> Bool {
  string.length(sku) >= 3 && string.length(sku) <= 12
}

pub fn change_price() -> tazuna.Command(
  Records,
  Event,
  Caller,
  PriceChange,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "change price",
    callers: tazuna.outside(Staff, []),
    accepts: [
      tazuna.rule("price is positive", fn(input: PriceChange) {
        input.price > 0
      }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, PriceChange)) {
      use product <- table.lookup(
        ctx.records.products,
        ctx.input.sku,
        or: UnknownSku,
      )
      use <- tazuna.require(product.active, or: Retired)
      Ok([PriceSet(ctx.input.sku, ctx.input.price)])
    },
    ensures: [
      tazuna.rule(
        "the new price holds",
        fn(after: tazuna.After(Records, Caller, PriceChange)) {
          case table.get(after.records.products, after.ctx.input.sku) {
            Ok(product) -> product.price == after.ctx.input.price
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

pub fn retire_product() -> tazuna.Command(
  Records,
  Event,
  Caller,
  String,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "retire product",
    callers: tazuna.outside(Staff, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, String)) {
      use product <- table.lookup(
        ctx.records.products,
        ctx.input,
        or: UnknownSku,
      )
      use <- tazuna.require(product.active, or: Retired)
      use <- tazuna.require(
        table.get(ctx.records.sales, ctx.input) == Error(Nil),
        or: StillOnSale,
      )
      Ok([ProductRetired(ctx.input)])
    },
    ensures: [
      tazuna.rule(
        "the product is no longer sold",
        fn(after: tazuna.After(Records, Caller, String)) {
          case table.get(after.records.products, after.ctx.input) {
            Ok(product) -> !product.active
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

pub fn start_sale() -> tazuna.Command(
  Records,
  Event,
  Caller,
  SaleStart,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "start sale",
    callers: tazuna.outside(Staff, []),
    accepts: [
      tazuna.rule("between 1 and 90 percent off", fn(input: SaleStart) {
        input.percent >= 1 && input.percent <= 90
      }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, SaleStart)) {
      use product <- table.lookup(
        ctx.records.products,
        ctx.input.sku,
        or: UnknownSku,
      )
      use <- tazuna.require(product.active, or: Retired)
      use <- tazuna.require(
        table.get(ctx.records.sales, ctx.input.sku) == Error(Nil),
        or: AlreadyOnSale,
      )
      Ok([SaleStarted(ctx.input.sku, ctx.input.percent)])
    },
    ensures: [
      tazuna.rule(
        "the sale runs",
        fn(after: tazuna.After(Records, Caller, SaleStart)) {
          case table.get(after.records.sales, after.ctx.input.sku) {
            Ok(sale) -> sale.percent == after.ctx.input.percent
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

pub fn end_sale() -> tazuna.Command(
  Records,
  Event,
  Caller,
  String,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "end sale",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, String)) {
      use _sale <- table.lookup(ctx.records.sales, ctx.input, or: NotOnSale)
      Ok([SaleEnded(ctx.input)])
    },
    ensures: [
      tazuna.rule(
        "the sale is over",
        fn(after: tazuna.After(Records, Caller, String)) {
          table.get(after.records.sales, after.ctx.input) == Error(Nil)
        },
      ),
    ],
  )
}

/// The price a customer pays today, in cents, for a product still sold.
pub fn price_of() -> tazuna.Query(
  Records,
  Caller,
  String,
  Option(Int),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "price of",
    callers: tazuna.outside(Customer, [Staff]),
    accepts: [],
    resolve: fn(ctx: QueryContext(Records, Caller, String)) {
      case table.get(ctx.records.products, ctx.input) {
        Ok(product) if product.active ->
          case table.get(ctx.records.sales, ctx.input) {
            Ok(sale) -> Some(product.price * { 100 - sale.percent } / 100)
            Error(Nil) -> Some(product.price)
          }
        _ -> None
      }
    },
  )
}

/// Each sale runs until it ends, a day after it starts, then ends itself.
fn sale_clock() -> tazuna.Machine(Records, Event, String, SalePhase) {
  tazuna.machine(
    name: "sale clock",
    instances: fn(records: Records) { table.keys(records.sales) },
    initial: Running,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: TimerContext(Records, String, SalePhase)) {
        case ctx.state, table.get(ctx.records.sales, ctx.key) {
          Running, Ok(sale) -> Some(tazuna.Timer(at: sale.ends, enter: Over))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Running -> []
        Over -> [
          tazuna.send_command(
            command: end_sale(),
            input: ctx.key,
            on_answer: fn(_answer) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "an ended sale is already gone",
        fn(ctx: tazuna.MachineContext(Records, String, SalePhase)) {
          ctx.state == Running
        },
      ),
      tazuna.rule(
        "a running sale's product is sold",
        fn(ctx: tazuna.MachineContext(Records, String, SalePhase)) {
          case table.get(ctx.records.products, ctx.key) {
            Ok(product) -> product.active
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("every price is positive", fn(records: Records) {
      table.all(records.products, satisfying: fn(_sku, product) {
        product.price > 0
      })
    }),
    tazuna.rule("every product has a name", fn(records: Records) {
      table.all(records.products, satisfying: fn(_sku, product) {
        product.name != ""
      })
    }),
    tazuna.rule("every sale is 1 to 90 percent off", fn(records: Records) {
      table.all(records.sales, satisfying: fn(_sku, sale) {
        sale.percent >= 1 && sale.percent <= 90
      })
    }),
    tazuna.rule("every sale is of a product sold", fn(records: Records) {
      table.all(records.sales, satisfying: fn(sku, _sale) {
        case table.get(records.products, sku) {
          Ok(product) -> product.active
          Error(Nil) -> False
        }
      })
    }),
  ]
}

fn a_sale_ends_within_a_day() -> tazuna.Response(Records, Event) {
  tazuna.response(
    name: "a sale ends within a day",
    after: fn(event) {
      case event {
        SaleStarted(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        SaleStarted(sku: started, ..), SaleEnded(sku: ended) -> started == ended
        _, _ -> False
      }
    },
    within: duration.hours(24),
    deadline: fn(records: Records, trigger) {
      case trigger {
        SaleStarted(sku:, ..) ->
          case table.get(records.sales, sku) {
            Ok(sale) -> Some(sale.ends)
            Error(Nil) -> None
          }
        _ -> None
      }
    },
  )
}

fn a_sale_runs_for_a_day() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(
    name: "a sale runs for a day",
    first: tazuna.step_command(
      command: add_product(),
      caller: Staff,
      input: NewProduct(sku: "MUG-01", name: "Stoneware mug", price: 1800),
    ),
    others: [
      tazuna.step_command(
        command: start_sale(),
        caller: Staff,
        input: SaleStart(sku: "MUG-01", percent: 25),
      ),
      tazuna.step_query(query: price_of(), caller: Customer, input: "MUG-01"),
      tazuna.step_command(
        command: retire_product(),
        caller: Staff,
        input: "MUG-01",
      ),
      tazuna.step_wait(for: duration.hours(24)),
      tazuna.step_query(query: price_of(), caller: Customer, input: "MUG-01"),
    ],
  )
}

/// How far prove, explore and search look in this service.
pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(at_most: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.products }),
        at_most: 3,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.sales }),
        at_most: 2,
      ),
    ]),
    explore: tazuna.explore(
      depth: 6,
      states: 10_000,
      items_at_most: 2,
      waits: [],
      values: [
        // Prices and a sale's percent take the values around the rules' limits.
        // "" is a SKU too short and a missing name, and two SKUs let two sales
        // end together.
        tazuna.values(
          of: tazuna.command_input(add_product()),
          ints: [],
          strings: ["", "MUG-01", "TEA-02"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(change_price()),
          ints: [],
          strings: ["MUG-01", "TEA-02"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(retire_product()),
          ints: [],
          strings: ["MUG-01", "TEA-02"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(start_sale()),
          ints: [],
          strings: ["MUG-01", "TEA-02"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.query_input(price_of()),
          ints: [],
          strings: ["MUG-01", "TEA-02"],
          dates: [],
          outside_ids: 0,
        ),
        // The sale clock alone ends a sale; from outside the call is refused.
        tazuna.values(
          of: tazuna.command_input(end_sale()),
          ints: [],
          strings: ["MUG-01", "TEA-02"],
          dates: [],
          outside_ids: 0,
        ),
      ],
    ),
    search: tazuna.search(steps: 4),
  )
}
