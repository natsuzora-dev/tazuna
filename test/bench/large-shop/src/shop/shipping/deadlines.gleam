//// Shipping's deadline: every dispatched parcel is delivered or reported
//// lost in time.

import gleam/option
import shop/shipping
import shop/shipping/machines
import shop/shipping/state
import tazuna
import tazuna/duration
import tazuna/instant
import tazuna/table

pub fn a_dispatched_parcel_is_delivered_or_reported_lost_in_time() -> tazuna.Deadline(
  shipping.Data,
  state.Event,
) {
  tazuna.deadline(
    after: fn(event) {
      case event {
        state.ParcelHandedOver(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        state.ParcelHandedOver(order:), state.DeliveryConfirmed(order: done) ->
          done == order
        state.ParcelHandedOver(order:), state.ParcelReportedLost(order: done) ->
          done == order
        _, _ -> False
      }
    },
    within: duration.add(state.time_to_deliver(), machines.lateness_bound()),
    at: fn(data: shipping.Data, trigger) {
      case trigger {
        state.ParcelHandedOver(order:) ->
          case table.get(data.shipments, order) {
            Ok(found) if found.status == shipping.Dispatched ->
              option.Some(instant.add(found.lost_by, machines.lateness_bound()))
            _ -> option.None
          }
        _ -> option.None
      }
    },
  )
}
