import { createHmac, timingSafeEqual } from "node:crypto";
import { z } from "zod";

/**
 * The payment gateway's API as the shop uses it. An order's id is the reference of its one charge. The gateway reports
 * later, through a webhook, whether it took the money.
 */
export interface PaymentGateway {
  createCharge(request: { orderId: string; amount: number }): Promise<void>;
  createRefund(request: { orderId: string; amount: number }): Promise<void>;
}

/** The gateway may post one event more than once, each time with the same `id`. */
export const webhookEvent = z.object({
  id: z.string(),
  type: z.enum(["charge.succeeded", "charge.failed"]),
  createdAt: z.int(),
  orderId: z.string(),
  amount: z.int(),
});

export type WebhookEvent = z.infer<typeof webhookEvent>;

/** Where the gateway posts its webhooks, under the payments service's `/api/payments`. */
export const webhookPath = "/webhooks/paygate";
export const signatureHeader = "paygate-signature";

export function sign(body: string, secret: string): string {
  return createHmac("sha256", secret).update(body).digest("hex");
}

export function verifySignature(body: string, signature: string | undefined, secret: string): boolean {
  const expected = Buffer.from(sign(body, secret), "hex");
  const given = Buffer.from(signature ?? "", "hex");
  return given.length === expected.length && timingSafeEqual(given, expected);
}
