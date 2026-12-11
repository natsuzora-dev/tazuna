//// Orders' deadline: every placed order is confirmed or cancelled in time.

import gleam/option
import shop_spec/orders
import shop_spec/orders/machines
import shop_spec/orders/state
import tazuna
import tazuna/duration
import tazuna/instant
import tazuna/table

pub fn a_placed_order_is_confirmed_or_cancelled_in_time() -> tazuna.Deadline(
  orders.Data,
  state.Event,
) {
  tazuna.deadline(
    name: "a_placed_order_is_confirmed_or_cancelled_in_time",
    after: fn(event) {
      case event {
        state.OrderPlaced(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        state.OrderPlaced(order:, ..), state.OrderConfirmed(order: done) ->
          done == order
        state.OrderPlaced(order:, ..), state.OrderCancelled(order: done, ..) ->
          done == order
        _, _ -> False
      }
    },
    within: duration.add(state.time_to_pay(), machines.lateness_bound()),
    at: fn(data: orders.Data, trigger) {
      case trigger {
        state.OrderPlaced(order:, ..) ->
          case table.get(data.orders, order) {
            Ok(found) ->
              case state.is_open(found.status) {
                True ->
                  option.Some(instant.add(
                    found.pay_by,
                    machines.lateness_bound(),
                  ))
                False -> option.None
              }
            Error(Nil) -> option.None
          }
        _ -> option.None
      }
    },
  )
}
