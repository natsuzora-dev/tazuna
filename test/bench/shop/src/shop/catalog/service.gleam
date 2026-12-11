//// The catalog: the products the shop sells, their prices, and day-long
//// sales. Staff edit it; everyone reads prices from it.

import gleam/option
import shop/catalog
import shop/shared
import tazuna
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

pub fn service() -> tazuna.Service(catalog.Data) {
  tazuna.service(
    name: "catalog",
    initial: catalog.Data(products: table.new(), sales: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(add_product()),
      tazuna.declare_command(change_price()),
      tazuna.declare_command(retire_product()),
      tazuna.declare_command(start_sale()),
      tazuna.declare_command(end_sale()),
      tazuna.declare_query(price_of()),
      tazuna.declare_topic(catalog.price_changed_events()),
    ],
    subscriptions: [],
    machines: [tazuna.any_machine(sale_clock())],
    reactions: [],
    invariants: invariants(),
    deadlines: [a_sale_ends_within_a_day()],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(catalog.Data), event: Event) -> catalog.Data {
  let data = ctx.data
  case event {
    ProductAdded(sku, name, price) ->
      catalog.Data(
        ..data,
        products: table.insert(
          data.products,
          sku,
          catalog.Product(name: name, price: price, active: True),
        ),
      )
    PriceSet(sku, price) ->
      case table.get(data.products, sku) {
        Ok(product) ->
          catalog.Data(
            ..data,
            products: table.insert(
              data.products,
              sku,
              catalog.Product(..product, price: price),
            ),
          )
        Error(Nil) -> data
      }
    ProductRetired(sku) ->
      case table.get(data.products, sku) {
        Ok(product) ->
          catalog.Data(
            ..data,
            products: table.insert(
              data.products,
              sku,
              catalog.Product(..product, active: False),
            ),
          )
        Error(Nil) -> data
      }
    SaleStarted(sku, percent) ->
      catalog.Data(
        ..data,
        sales: table.insert(
          data.sales,
          sku,
          catalog.Sale(
            percent: percent,
            ends: instant.add(ctx.now, duration.hours(24)),
          ),
        ),
      )
    SaleEnded(sku) -> catalog.Data(..data, sales: table.delete(data.sales, sku))
  }
}

pub fn add_product() -> tazuna.Command(
  catalog.Data,
  Event,
  shared.Caller,
  NewProduct,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Staff, []),
    validates: [
      tazuna.rule("sku_has_3_to_12_characters", fn(payload: NewProduct) {
        valid_sku(payload.sku)
      }),
      tazuna.rule("name_is_not_empty", fn(payload: NewProduct) {
        payload.name != ""
      }),
      tazuna.rule("price_is_positive", fn(payload: NewProduct) {
        payload.price > 0
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(catalog.Data, shared.Caller, NewProduct),
    ) {
      use <- tazuna.require(
        table.get(ctx.data.products, ctx.payload.sku) == Error(Nil),
        or: DuplicateSku,
      )
      Ok([ProductAdded(ctx.payload.sku, ctx.payload.name, ctx.payload.price)])
    },
    ensures: [
      tazuna.rule(
        "the_product_is_on_sale_at_its_price",
        fn(after: tazuna.After(catalog.Data, shared.Caller, NewProduct)) {
          table.get(after.data.products, after.ctx.payload.sku)
          == Ok(catalog.Product(
            name: after.ctx.payload.name,
            price: after.ctx.payload.price,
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
  catalog.Data,
  Event,
  shared.Caller,
  PriceChange,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Staff, []),
    validates: [
      tazuna.rule("price_is_positive", fn(payload: PriceChange) {
        payload.price > 0
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(catalog.Data, shared.Caller, PriceChange),
    ) {
      use product <- table.lookup(
        ctx.data.products,
        ctx.payload.sku,
        or: UnknownSku,
      )
      use <- tazuna.require(product.active, or: Retired)
      Ok([PriceSet(ctx.payload.sku, ctx.payload.price)])
    },
    ensures: [
      tazuna.rule(
        "the_new_price_holds",
        fn(after: tazuna.After(catalog.Data, shared.Caller, PriceChange)) {
          case table.get(after.data.products, after.ctx.payload.sku) {
            Ok(product) -> product.price == after.ctx.payload.price
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

pub fn retire_product() -> tazuna.Command(
  catalog.Data,
  Event,
  shared.Caller,
  String,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Staff, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(catalog.Data, shared.Caller, String)) {
      use product <- table.lookup(
        ctx.data.products,
        ctx.payload,
        or: UnknownSku,
      )
      use <- tazuna.require(product.active, or: Retired)
      use <- tazuna.require(
        table.get(ctx.data.sales, ctx.payload) == Error(Nil),
        or: StillOnSale,
      )
      Ok([ProductRetired(ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "the_product_is_no_longer_sold",
        fn(after: tazuna.After(catalog.Data, shared.Caller, String)) {
          case table.get(after.data.products, after.ctx.payload) {
            Ok(product) -> !product.active
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

pub fn start_sale() -> tazuna.Command(
  catalog.Data,
  Event,
  shared.Caller,
  SaleStart,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Staff, []),
    validates: [
      tazuna.rule("between_1_and_90_percent_off", fn(payload: SaleStart) {
        payload.percent >= 1 && payload.percent <= 90
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(catalog.Data, shared.Caller, SaleStart),
    ) {
      use product <- table.lookup(
        ctx.data.products,
        ctx.payload.sku,
        or: UnknownSku,
      )
      use <- tazuna.require(product.active, or: Retired)
      use <- tazuna.require(
        table.get(ctx.data.sales, ctx.payload.sku) == Error(Nil),
        or: AlreadyOnSale,
      )
      Ok([SaleStarted(ctx.payload.sku, ctx.payload.percent)])
    },
    ensures: [
      tazuna.rule(
        "the_sale_runs",
        fn(after: tazuna.After(catalog.Data, shared.Caller, SaleStart)) {
          case table.get(after.data.sales, after.ctx.payload.sku) {
            Ok(sale) -> sale.percent == after.ctx.payload.percent
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

pub fn end_sale() -> tazuna.Command(
  catalog.Data,
  Event,
  shared.Caller,
  String,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(catalog.Data, shared.Caller, String)) {
      use _sale <- table.lookup(ctx.data.sales, ctx.payload, or: NotOnSale)
      Ok([SaleEnded(ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "the_sale_is_over",
        fn(after: tazuna.After(catalog.Data, shared.Caller, String)) {
          table.get(after.data.sales, after.ctx.payload) == Error(Nil)
        },
      ),
    ],
  )
}

/// The price a customer pays today, in cents, for a product still sold.
pub fn price_of() -> tazuna.Query(
  catalog.Data,
  shared.Caller,
  String,
  option.Option(Int),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    callers: tazuna.outside(shared.Customer, [shared.Staff]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(catalog.Data, shared.Caller, String)) {
      case table.get(ctx.data.products, ctx.payload) {
        Ok(product) if product.active ->
          case table.get(ctx.data.sales, ctx.payload) {
            Ok(sale) ->
              option.Some(product.price * { 100 - sale.percent } / 100)
            Error(Nil) -> option.Some(product.price)
          }
        _ -> option.None
      }
    },
  )
}

/// Each sale runs until it ends, a day after it starts, then ends itself.
fn sale_clock() -> tazuna.Machine(catalog.Data, Event, String, SalePhase) {
  tazuna.machine(
    name: "sale_clock",
    instances: fn(data: catalog.Data) { table.keys(data.sales) },
    initial: Running,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(catalog.Data, String, SalePhase)) {
        case ctx.state, table.get(ctx.data.sales, ctx.key) {
          Running, Ok(sale) ->
            option.Some(tazuna.Timer(at: sale.ends, enter: Over))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    entry: fn(ctx) {
      case ctx.state {
        Running -> []
        Over -> [
          tazuna.request_command(
            command: end_sale(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "an_ended_sale_is_already_gone",
        fn(ctx: tazuna.MachineContext(catalog.Data, String, SalePhase)) {
          ctx.state == Running
        },
      ),
      tazuna.rule(
        "a_running_sales_product_is_sold",
        fn(ctx: tazuna.MachineContext(catalog.Data, String, SalePhase)) {
          case table.get(ctx.data.products, ctx.key) {
            Ok(product) -> product.active
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn invariants() -> List(tazuna.Rule(catalog.Data)) {
  [
    tazuna.rule("every_price_is_positive", fn(data: catalog.Data) {
      table.all(data.products, satisfying: fn(_sku, product) {
        product.price > 0
      })
    }),
    tazuna.rule("every_product_has_a_name", fn(data: catalog.Data) {
      table.all(data.products, satisfying: fn(_sku, product) {
        product.name != ""
      })
    }),
    tazuna.rule("every_sale_is_1_to_90_percent_off", fn(data: catalog.Data) {
      table.all(data.sales, satisfying: fn(_sku, sale) {
        sale.percent >= 1 && sale.percent <= 90
      })
    }),
    tazuna.rule("every_sale_is_of_a_product_sold", fn(data: catalog.Data) {
      table.all(data.sales, satisfying: fn(sku, _sale) {
        case table.get(data.products, sku) {
          Ok(product) -> product.active
          Error(Nil) -> False
        }
      })
    }),
  ]
}

fn a_sale_ends_within_a_day() -> tazuna.Deadline(catalog.Data, Event) {
  tazuna.deadline(
    name: "a_sale_ends_within_a_day",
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
    at: fn(data: catalog.Data, trigger) {
      case trigger {
        SaleStarted(sku:, ..) ->
          case table.get(data.sales, sku) {
            Ok(sale) -> option.Some(sale.ends)
            Error(Nil) -> option.None
          }
        _ -> option.None
      }
    },
  )
}

/// How far prove, explore and search look in this service.
pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(max_items: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(data: catalog.Data) { data.products }),
        max_items: 3,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(data: catalog.Data) { data.sales }),
        max_items: 2,
      ),
    ]),
    explore: tazuna.explore(
      max_depth: 6,
      max_states: 10_000,
      items_at_most: 2,
      advances: [],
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
    search: tazuna.search(max_steps: 4),
  )
}
