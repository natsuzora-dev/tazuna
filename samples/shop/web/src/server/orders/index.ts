import { z } from "zod";
import type { InventoryEvent } from "../inventory/index.ts";
import type { PaymentsEvent } from "../payments/index.ts";
import type { Clock } from "../platform/clock.ts";
import { outboxReader } from "../platform/outbox.ts";
import { consumer, on, type Service } from "../platform/service.ts";
import { createOrders, type Mailer, type OrdersDb } from "./orders.ts";
import { ordersRoutes } from "./routes.ts";

export type { OrdersEvent } from "./events.ts";
export type { CancelReason, Mail, Mailer, OrderState, OrderStatus } from "./orders.ts";
export { openOrdersDb } from "./orders.ts";
export { newOrder, type OrdersApi } from "./routes.ts";
export { cancelReasons, orderStatuses } from "./schema.ts";

const aboutOrder = z.object({ orderId: z.string() });

export type OrdersTimer = "payment_deadline";

export function ordersService(deps: { db: OrdersDb; clock: Clock; mailer: Mailer }): Service<OrdersTimer> {
  const orders = createOrders(deps);
  const timers: Record<OrdersTimer, (key: string) => void> = {
    payment_deadline: (key) => orders.expireUnpaidOrder(key),
  };
  return {
    name: "orders",
    routes: ordersRoutes(orders),
    ...consumer<InventoryEvent | PaymentsEvent>({
      "stock.reserved": on(aboutOrder, ({ orderId }) => orders.stockReserved(orderId)),
      "stock.reservation_failed": on(aboutOrder, ({ orderId }) => orders.stockUnavailable(orderId)),
      "payment.captured": on(aboutOrder, ({ orderId }) => orders.paymentCaptured(orderId)),
      "payment.declined": on(aboutOrder, ({ orderId }) => orders.paymentFailed(orderId)),
    }),
    wake: async () => orders.expiredOrders().map((key) => ({ timer: "payment_deadline", key })),
    run: async (job) => timers[job.timer](job.key),
    outbox: outboxReader(deps.db),
  };
}
