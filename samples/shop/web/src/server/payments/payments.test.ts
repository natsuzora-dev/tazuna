import { describe, expect, it } from "vitest";
import { testShop } from "../testing.ts";

type Shop = ReturnType<typeof testShop>;

const due = (shop: Shop, orderId: string, amount: number) =>
  shop.payments.handle({ id: 0, occurredAt: 0, type: "order.payment_requested", payload: { orderId, amount } });
const cancelled = (shop: Shop, orderId: string) =>
  shop.payments.handle({ id: 0, occurredAt: 0, type: "order.cancelled", payload: { orderId, reason: "customer" } });
const status = async (shop: Shop, orderId: string) =>
  (await shop.call("staff", "GET", `/api/payments/payments/${orderId}`)).body?.status;

describe("payments", () => {
  it("charges each order once, and never for nothing", async () => {
    const shop = testShop(["payments"]);
    await due(shop, "o1", 2400);
    await due(shop, "o1", 2400);
    await due(shop, "o2", 0);
    expect(shop.paygate.charges).toEqual([{ orderId: "o1", amount: 2400 }]);
    expect(await status(shop, "o1")).toBe("charging");
    expect((await shop.call("staff", "GET", "/api/payments/payments/o2")).status).toBe(404);
  });

  it("reports a captured or declined charge", async () => {
    const shop = testShop(["payments"]);
    await due(shop, "o1", 2400);
    await due(shop, "o2", 1200);
    await shop.paygate.settle("approve");
    await shop.paygate.settle("decline");
    expect(shop.published(shop.payments).slice(-2)).toEqual([
      { type: "payment.captured", payload: { orderId: "o1", amount: 2400 } },
      { type: "payment.declined", payload: { orderId: "o2" } },
    ]);
  });

  it("refunds a cancelled order's charge, whether the capture comes before or after the cancellation", async () => {
    const shop = testShop(["payments"]);
    await due(shop, "before", 2400);
    await shop.paygate.settle("approve");
    await cancelled(shop, "before");
    await cancelled(shop, "before");
    expect(shop.paygate.refunds).toEqual([{ orderId: "before", amount: 2400 }]);

    await due(shop, "after", 1200);
    await cancelled(shop, "after");
    expect(await status(shop, "after")).toBe("unwanted");
    await shop.paygate.settle("approve");
    expect(shop.paygate.refunds.slice(1)).toEqual([{ orderId: "after", amount: 1200 }]);
    expect([await status(shop, "before"), await status(shop, "after")]).toEqual(["refunded", "refunded"]);
  });

  it("does not charge an order whose cancellation came first", async () => {
    const shop = testShop(["payments"]);
    await cancelled(shop, "o1");
    await due(shop, "o1", 2400);
    expect(shop.paygate.charges).toEqual([]);
    expect(await status(shop, "o1")).toBe("skipped");
  });

  const event = { id: "e1", type: "charge.succeeded", createdAt: 0, orderId: "o1", amount: 2400 } as const;

  it("takes a webhook that the gateway posts twice once", async () => {
    const shop = testShop(["payments"]);
    await due(shop, "o1", 2400);
    await shop.webhook(event);
    expect((await shop.webhook(event)).status).toBe(200);
    expect(shop.published(shop.payments).filter(({ type }) => type === "payment.captured")).toHaveLength(1);
  });

  it("rejects a webhook the gateway did not sign", async () => {
    const shop = testShop(["payments"]);
    const response = await shop.app.request("/api/payments/webhooks/paygate", {
      method: "POST",
      headers: { "paygate-signature": "00" },
      body: JSON.stringify(event),
    });
    expect(response.status).toBe(401);
  });

  it("answers a webhook for no payment with payment_not_found", async () => {
    const shop = testShop(["payments"]);
    const response = await shop.webhook(event);
    expect(response.status).toBe(404);
    expect((await response.json()).type).toBe("payment_not_found");
  });

  it("shows payments to staff only", async () => {
    const shop = testShop(["payments"]);
    expect((await shop.call("customer", "GET", "/api/payments/payments/o1")).status).toBe(403);
  });
});
