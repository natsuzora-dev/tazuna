import gleam/option.{None, Some}
import shop_spec/orders/machines
import shop_spec/orders/state.{
  type Records, OrderCancelled, OrderConfirmed, OrderPlaced,
}
import tazuna
import tazuna/duration
import tazuna/instant
import tazuna/table

pub fn a_placed_order_is_confirmed_or_cancelled_within_16_minutes() -> tazuna.Response(
  Records,
  state.Event,
) {
  tazuna.response(
    name: "a placed order is confirmed or cancelled within 16 minutes",
    after: fn(event) {
      case event {
        OrderPlaced(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        OrderPlaced(order:, ..), OrderConfirmed(order: done) -> done == order
        OrderPlaced(order:, ..), OrderCancelled(order: done, ..) ->
          done == order
        _, _ -> False
      }
    },
    within: duration.add(state.time_to_pay(), machines.firing_bound()),
    deadline: fn(records: Records, trigger) {
      case trigger {
        OrderPlaced(order:, ..) ->
          case table.get(records.orders, order) {
            Some(found) ->
              case state.is_open(found.status) {
                True -> Some(instant.add(found.pay_by, machines.firing_bound()))
                False -> None
              }
            None -> None
          }
        _ -> None
      }
    },
  )
}
