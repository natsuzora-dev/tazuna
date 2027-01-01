import { z } from "zod";
import type { OrdersEvent } from "../orders/index.ts";
import type { Clock } from "../platform/clock.ts";
import { outboxReader } from "../platform/outbox.ts";
import { consumer, on, type Service } from "../platform/service.ts";
import type { PaymentGateway } from "./gateway.ts";
import { createPayments, type PaymentsDb } from "./payments.ts";
import { paymentsRoutes } from "./routes.ts";

export type { PaymentGateway, WebhookEvent } from "./gateway.ts";
export { sign, signatureHeader, verifySignature, webhookEvent, webhookPath } from "./gateway.ts";
export { openPaymentsDb, type PaymentStatus, type PaymentsEvent } from "./payments.ts";
export type { PaymentsApi } from "./routes.ts";
export { paymentStatuses } from "./schema.ts";

export function paymentsService(deps: {
  db: PaymentsDb;
  clock: Clock;
  gateway: PaymentGateway;
  webhookSecret: string;
}): Service<never> {
  const payments = createPayments(deps);
  return {
    name: "payments",
    routes: paymentsRoutes(payments, deps.webhookSecret),
    ...consumer<OrdersEvent>({
      "order.payment_requested": on(
        z.object({ orderId: z.string(), amount: z.int().positive() }),
        ({ orderId, amount }) => payments.charge(orderId, amount),
      ),
      "order.cancelled": on(z.object({ orderId: z.string() }), ({ orderId }) => payments.orderCancelled(orderId)),
    }),
    wake: async () => [],
    run: async () => {},
    outbox: outboxReader(deps.db),
  };
}
