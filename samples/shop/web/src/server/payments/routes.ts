import { Hono } from "hono";
import { type Env, problem } from "../platform/http.ts";
import { requireRole } from "../platform/session.ts";
import { signatureHeader, verifySignature, webhookEvent, webhookPath } from "./gateway.ts";
import type { Payments } from "./payments.ts";

export function paymentsRoutes(payments: Payments, webhookSecret: string) {
  return new Hono<Env>()
    .get("/payments/:orderId", requireRole("staff"), (c) => {
      const payment = payments.get(c.req.param("orderId"));
      if (!payment) return problem(c, 404, "payment_not_found", "No payment for this order");
      return c.json({ amount: payment.amountCents, status: payment.status }, 200);
    })
    .post(webhookPath, async (c) => {
      const body = await c.req.text();
      if (!verifySignature(body, c.req.header(signatureHeader), webhookSecret)) {
        return problem(c, 401, "bad_signature", "The webhook signature does not match");
      }
      const event = webhookEvent.safeParse(JSON.parse(body));
      if (!event.success) return problem(c, 400, "validation_failed", "Unknown webhook event");
      const { type, orderId, amount } = event.data;
      if (!payments.get(orderId)) return problem(c, 404, "payment_not_found", "No payment for this order");
      if (type === "charge.succeeded") payments.chargeSucceeded(orderId, amount);
      else payments.chargeFailed(orderId);
      return c.json({ received: true }, 200);
    });
}

export type PaymentsApi = ReturnType<typeof paymentsRoutes>;
