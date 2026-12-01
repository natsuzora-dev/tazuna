import gleam/option.{None, Some}
import shop_spec/orders/machines
import shop_spec/orders/state.{type Records, Paid, Placed, Voided}
import tazuna
import tazuna/duration
import tazuna/instant
import tazuna/table

pub fn a_placed_order_is_confirmed_or_cancelled_in_time() -> tazuna.Response(
  Records,
  state.Event,
) {
  tazuna.response(
    name: "a placed order is confirmed or cancelled in time",
    after: fn(event) {
      case event {
        Placed(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        Placed(order:, ..), Paid(order: done) -> done == order
        Placed(order:, ..), Voided(order: done, ..) -> done == order
        _, _ -> False
      }
    },
    within: duration.add(state.time_to_pay(), machines.firing_bound()),
    deadline: fn(records: Records, trigger) {
      case trigger {
        Placed(order:, ..) ->
          case table.get(records.orders, order) {
            Ok(found) ->
              case state.is_open(found.status) {
                True -> Some(instant.add(found.pay_by, machines.firing_bound()))
                False -> None
              }
            Error(Nil) -> None
          }
        _ -> None
      }
    },
  )
}
