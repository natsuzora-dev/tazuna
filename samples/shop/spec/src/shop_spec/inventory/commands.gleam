import gleam/option.{None}
import shop_spec/caller.{type Caller, Customer, Staff}
import shop_spec/events.{type Line}
import shop_spec/inventory/state.{type Records, Held, Restocked, Unavailable}
import tazuna.{type CommandContext, type Id, type QueryContext}
import tazuna/bag.{type Bag}
import tazuna/table

pub type Rejection {
  AlreadyHeld
  QuantityNotPositive
}

pub type Delivery {
  Delivery(sku: String, units: Int)
}

pub type Hold {
  Hold(order: Id, lines: Bag(Line))
}

pub fn restock() -> tazuna.Command(
  Records,
  state.Event,
  Caller,
  Delivery,
  Rejection,
) {
  tazuna.command(
    name: "restock",
    callers: [tazuna.Outside(Staff)],
    accepts: fn(input: Delivery) {
      [
        #("sku is not empty", input.sku != ""),
        #("units are positive", input.units > 0),
      ]
    },
    decide: fn(ctx) { Ok([Restocked(ctx.input.sku, ctx.input.units)]) },
    ensures: fn(_ctx, _after) { [] },
  )
}

/// Holds every line of an order, or reports that some product is short.
pub fn hold() -> tazuna.Command(Records, state.Event, Caller, Hold, Rejection) {
  tazuna.command(
    name: "hold",
    callers: [tazuna.Own],
    accepts: fn(_input) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Hold)) {
      let Hold(order, lines) = ctx.input
      let stock = ctx.records.stock
      use <- tazuna.require(
        table.get(ctx.records.holds, order) == None,
        or: AlreadyHeld,
      )
      use <- tazuna.require(
        bag.all(lines, satisfying: fn(line) { line.quantity > 0 }),
        or: QuantityNotPositive,
      )
      case
        bag.all(lines, satisfying: fn(line) {
          table.get(stock, line.sku) != None
          && state.wanted(lines, line.sku) <= state.units_of(stock, line.sku)
        })
      {
        True -> Ok([Held(order, lines)])
        False -> Ok([Unavailable(order)])
      }
    },
    ensures: fn(_ctx, _after) { [] },
  )
}

pub fn stock_level() -> tazuna.Query(Records, Caller, String, Int) {
  tazuna.query(
    name: "stock level",
    callers: [tazuna.Outside(Customer), tazuna.Outside(Staff)],
    accepts: fn(_sku) { [] },
    resolve: fn(ctx: QueryContext(Records, Caller, String)) {
      state.units_of(ctx.records.stock, ctx.input)
    },
  )
}
