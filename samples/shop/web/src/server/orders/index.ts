import { z } from "zod";
import type { Clock } from "../platform/clock.ts";
import { outboxReader } from "../platform/outbox.ts";
import { consumer, on, type Service } from "../platform/service.ts";
import { createOrders, type Mailer, type OrdersDb } from "./orders.ts";
import { type OrdersApi, ordersRoutes } from "./routes.ts";

export type { OrdersEvent } from "./events.ts";
export type { CancelReason, Mail, Mailer, OrderStatus } from "./orders.ts";
export { openOrdersDb } from "./orders.ts";
export { newOrder, type OrdersApi } from "./routes.ts";
export { cancelReasons, orderStatuses } from "./schema.ts";

const aboutOrder = z.object({ orderId: z.string() });

export function ordersService(deps: { db: OrdersDb; clock: Clock; mailer: Mailer }): Service<OrdersApi> {
  const orders = createOrders(deps);
  return {
    name: "orders",
    routes: ordersRoutes(orders),
    ...consumer({
      "stock.reserved": on(aboutOrder, ({ orderId }) => orders.stockReserved(orderId)),
      "stock.reservation_failed": on(aboutOrder, ({ orderId }) => orders.stockUnavailable(orderId)),
      "payment.captured": on(aboutOrder, ({ orderId }) => orders.paymentCaptured(orderId)),
      "payment.declined": on(aboutOrder, ({ orderId }) => orders.paymentFailed(orderId)),
    }),
    wake: async () => orders.expiredOrders().map((key) => ({ timer: "payment_deadline", key })),
    run: async (job) => {
      if (job.timer === "payment_deadline") orders.expireUnpaidOrder(job.key);
    },
    outbox: outboxReader(deps.db),
  };
}
