// How each service's boundary reads in the spec's terms: which route is which command or query, which published
// event is which spec event, and which gateway webhook is which answer. The app never sees these names.

import type { Mail } from "../src/server/orders/index.ts";
import type { WebhookEvent } from "../src/server/payments/index.ts";
import { type Role, roles } from "../src/server/platform/session.ts";

// biome-ignore lint/suspicious/noExplicitAny: trace values are untyped JSON
type Json = any;

/**
 * An id as a trace writes it: `{ fresh: id }` for an id the service made, the id itself for one from outside. The
 * recorder knows which ids its service made (`makes`), so the app never sees the difference.
 */
export type IdOf = (id: string) => Json;

export interface RequestOp {
  /** The spec's command or query. */
  name: string;
  /** The app's route under `/api/<service>`. A command with none runs only inside the service (`tazuna.Own`). */
  route?: { method: "GET" | "POST"; path: string };
  /** The spec's input, read off an HTTP request. */
  input?(request: { params: Record<string, string>; query: URLSearchParams; body: Json }, id: IdOf): Json;
  /** The HTTP request for a spec input. */
  request?(input: Json): { params?: Record<string, string>; query?: Record<string, string>; body?: Json };
  /** A query's answer, read off its response. */
  output?(status: number, body: Json): Json;
  /** The spec's rule for each validation error path. */
  rules?: [RegExp, string][];
  /**
   * Validation error paths where the request fails to parse at the app's boundary, such as a malformed address. Such
   * a request never reaches the service, so it is no input of it and leaves no line in the trace.
   */
  syntax?: RegExp[];
  /** The spec's rejection for each problem type. */
  rejections?: Record<string, string>;
}

export interface Inbound {
  /** The app's event type, and the spec's source and value tag. */
  type: string;
  source: string;
  tag: string;
  toSpec(payload: Json, id: IdOf): Json;
  fromSpec(value: Json): Json;
}

export interface ServiceMapping {
  requests: RequestOp[];
  /** The spec event for each event the service publishes. */
  events: Record<string, (payload: Json, id: IdOf) => Json>;
  inbound: Inbound[];
  /** The spec machine for each kind of scheduled job, and the spec key for a job's key. */
  timers: Record<string, { machine: string; key(jobKey: string, id: IdOf): Json }>;
  /** The ids a published event makes: the service's own, which the trace writes as fresh. */
  makes(type: string, payload: Json): string[];
}

/** The spec's caller for each role the app signs in. */
export const callers: Record<Role, string> = { customer: "Customer", staff: "Staff" };

/** The role the app signs in for a spec caller. */
export function roleOf(caller: string): Role {
  const role = roles.find((each) => callers[each] === caller);
  if (!role) throw new Error(`no role for the spec caller ${caller}`);
  return role;
}

const line = ({ sku, quantity }: Json) => ({ tag: "Line", sku, quantity });
const tag = (name: Json) => ({ tag: name });
const some = (value: Json) => ({ tag: "Some", 0: value });
const none = { tag: "None" };

// Any spec string stands for an address the app has parsed, such as the `MUG` that `explore` tries. A replay sends it
// hex-coded at the reserved `.invalid` domain, which no real address uses, so it reads back as itself, and a real
// address reads as itself.
const replayAddress = /^a([0-9a-f]*)@replay\.invalid$/;
const address = (spec: string) => `a${Buffer.from(spec).toString("hex")}@replay.invalid`;

/** The spec's string for an address the app holds. */
export function specAddress(held: string): string {
  const hex = replayAddress.exec(held)?.[1];
  return hex === undefined ? held : Buffer.from(hex, "hex").toString();
}

const mailKinds: Record<Mail["template"], string> = {
  order_confirmed: "OrderConfirmation",
  order_cancelled: "OrderCancellation",
};

/** The spec's mail for one the app sends: who to, and what about, without the template's wording. */
export function specMail(mail: Mail, id: IdOf): Json {
  return {
    tag: "Mail",
    to: specAddress(mail.to),
    about: { tag: mailKinds[mail.template], order: id(mail.values.orderId) },
  };
}

function aboutOrder(type: string, source: string, specTag: string): Inbound {
  return {
    type,
    source,
    tag: specTag,
    toSpec: (payload, id) => ({ tag: specTag, order: id(payload.orderId) }),
    fromSpec: (value) => ({ orderId: value.order }),
  };
}

const ordersInbound: Inbound[] = [
  {
    type: "order.placed",
    source: "order",
    tag: "OrderPlaced",
    toSpec: (payload, id) => ({ tag: "OrderPlaced", order: id(payload.orderId), lines: payload.lines.map(line) }),
    fromSpec: (value) => ({
      orderId: value.order,
      lines: value.lines.map(({ sku, quantity }: Json) => ({ sku, quantity })),
    }),
  },
  {
    type: "order.payment_requested",
    source: "order",
    tag: "PaymentRequested",
    toSpec: (payload, id) => ({ tag: "PaymentRequested", order: id(payload.orderId), amount: payload.amount }),
    fromSpec: (value) => ({ orderId: value.order, amount: value.amount }),
  },
  aboutOrder("order.confirmed", "order", "OrderConfirmed"),
  aboutOrder("order.cancelled", "order", "OrderCancelled"),
];

const shopReasons: Record<string, string> = {
  out_of_stock: "NoStock",
  payment_failed: "PaymentDeclined",
  payment_timeout: "NotPaidInTime",
};

/** The spec's cancellation reason for the app's: the customer's, or one of the shop's. */
const cancelReason = (reason: string) =>
  reason === "customer" ? tag("ByCustomer") : { tag: "ByShop", reason: tag(shopReasons[reason]) };

const orderStatuses: Record<string, string> = {
  awaiting_stock: "AwaitingStock",
  awaiting_payment: "AwaitingPayment",
  confirmed: "Confirmed",
};

const orderStatus = ({ status, cancelReason: reason }: Json) =>
  status === "cancelled" ? { tag: "Cancelled", reason: cancelReason(reason) } : tag(orderStatuses[status]);

const paymentStatus = ({ status, transactionId: transaction }: Json) =>
  ({
    charging: tag("Charging"),
    captured: { tag: "Captured", transaction },
    declined: tag("Declined"),
    refunding: { tag: "Refunding", transaction },
    refunded: tag("Refunded"),
    refund_refused: { tag: "Refused", transaction },
  })[status as string];

/** A request whose input is the id in its path. */
const byId = (method: "GET" | "POST", path: string) => ({
  route: { method, path },
  input: ({ params }: { params: Record<string, string> }, id: IdOf) => id(params.id ?? ""),
  request: (id: string) => ({ params: { id } }),
});

export const mappings: Record<string, ServiceMapping> = {
  orders: {
    requests: [
      {
        name: "set price",
        route: { method: "POST", path: "/prices" },
        input: ({ body }) => ({ tag: "NewPrice", sku: body.sku, price: body.price }),
        request: ({ sku, price }) => ({ body: { sku, price } }),
        rules: [
          [/^sku$/, "sku is not empty"],
          [/^price$/, "price is positive"],
        ],
      },
      {
        name: "place order",
        route: { method: "POST", path: "/orders" },
        input: ({ body }) => ({ tag: "NewOrder", email: specAddress(body.email), lines: body.lines.map(line) }),
        request: ({ email, lines }) => ({
          body: { email: address(email), lines: lines.map(({ sku, quantity }: Json) => ({ sku, quantity })) },
        }),
        rules: [
          [/^lines$/, "an order has a line"],
          [/^lines\.\d+\.quantity$/, "each quantity is 1 to 10"],
        ],
        syntax: [/^email$/],
        rejections: { unknown_product: "NoSuchProduct" },
      },
      {
        name: "cancel order",
        ...byId("POST", "/orders/:id/cancel"),
        rejections: { order_not_found: "NoSuchOrder", order_not_open: "NotOpen" },
      },
      {
        name: "order status",
        ...byId("GET", "/orders/:id"),
        output: (status, body) => (status === 404 ? none : some(orderStatus(body))),
      },
      { name: "request payment" },
      { name: "confirm order" },
      { name: "cancel order for reason" },
    ],
    events: {
      "price.set": ({ sku, price }) => ({ tag: "PriceSet", sku, price }),
      "order.placed": ({ orderId, email, lines, total }, id) => ({
        tag: "OrderPlaced",
        order: id(orderId),
        email: specAddress(email),
        lines: lines.map(line),
        total,
      }),
      "order.payment_requested": ({ orderId, amount }, id) => ({
        tag: "PaymentRequested",
        order: id(orderId),
        amount,
      }),
      "order.confirmed": ({ orderId }, id) => ({ tag: "OrderConfirmed", order: id(orderId) }),
      "order.cancelled": ({ orderId, reason }, id) => ({
        tag: "OrderCancelled",
        order: id(orderId),
        reason: cancelReason(reason),
      }),
    },
    inbound: [
      aboutOrder("stock.reserved", "stock", "StockHeld"),
      aboutOrder("stock.reservation_failed", "stock", "StockHoldFailed"),
      aboutOrder("payment.captured", "payment", "ChargeCaptured"),
      aboutOrder("payment.declined", "payment", "ChargeDeclined"),
    ],
    timers: { payment_deadline: { machine: "payment deadline", key: (orderId, id) => id(orderId) } },
    makes: (type, payload) => (type === "order.placed" ? [payload.orderId] : []),
  },

  inventory: {
    requests: [
      {
        name: "restock product",
        route: { method: "POST", path: "/deliveries" },
        input: ({ body }) => ({ tag: "Delivery", sku: body.sku, units: body.units }),
        request: ({ sku, units }) => ({ body: { sku, units } }),
        rules: [
          [/^sku$/, "sku is not empty"],
          [/^units$/, "units are positive"],
        ],
      },
      {
        name: "stock level",
        route: { method: "GET", path: "/stock" },
        input: ({ query }) => query.get("sku") ?? "",
        request: (sku) => ({ query: { sku } }),
        output: (_status, body) => body.onHand,
      },
      { name: "hold stock" },
    ],
    events: {
      "stock.restocked": ({ sku, units }) => ({ tag: "ProductRestocked", sku, units }),
      "stock.reserved": ({ orderId, lines }, id) => ({ tag: "StockHeld", order: id(orderId), lines: lines.map(line) }),
      "stock.reservation_failed": ({ orderId }, id) => ({ tag: "StockHoldFailed", order: id(orderId) }),
    },
    inbound: ordersInbound,
    timers: {},
    makes: () => [],
  },

  payments: {
    requests: [
      {
        name: "payment status",
        ...byId("GET", "/payments/:id"),
        output: (status, body) => (status === 404 ? none : some(paymentStatus(body))),
      },
      { name: "start charge" },
      { name: "start refund" },
    ],
    events: {
      "payment.charge_started": ({ orderId, amount }, id) => ({ tag: "ChargeStarted", order: id(orderId), amount }),
      "payment.captured": ({ orderId, transaction }, id) => ({
        tag: "ChargeCaptured",
        order: id(orderId),
        transaction,
      }),
      "payment.declined": ({ orderId }, id) => ({ tag: "ChargeDeclined", order: id(orderId) }),
      "payment.refund_started": ({ orderId, transaction, amount }, id) => ({
        tag: "RefundStarted",
        order: id(orderId),
        transaction,
        amount,
      }),
      "payment.refunded": ({ orderId }, id) => ({ tag: "RefundCompleted", order: id(orderId) }),
      "payment.refund_failed": ({ orderId }, id) => ({ tag: "RefundRefused", order: id(orderId) }),
    },
    inbound: ordersInbound,
    timers: {},
    makes: () => [],
  },
};

/** The gateway's webhook route, which carries the answers to the shop's charge and refund requests. */
export const webhookRoute = { service: "payments", method: "POST", path: "/webhooks/paygate" } as const;

const failures: Record<string, string> = {
  card_declined: "CardDeclined",
  insufficient_funds: "InsufficientFunds",
  refund_window_closed: "RefundWindowClosed",
};
const failureCodes = Object.fromEntries(Object.entries(failures).map(([code, tagName]) => [tagName, code]));

/** A gateway webhook as the spec's answer to the request it names. */
export function gatewayAnswer(event: WebhookEvent): Json {
  const to = event.reference;
  switch (event.type) {
    case "charge.succeeded":
      return { in: "answer", to, ok: { tag: "Receipt", transaction: event.transaction } };
    case "refund.succeeded":
      return { in: "answer", to, ok: null };
    case "charge.failed":
    case "refund.failed":
      return { in: "answer", to, error: tag(failures[event.failureCode]) };
  }
}

/** The webhook the gateway sends for a spec answer to a `charge` or `refund` request. */
export function gatewayWebhook(request: "charge" | "refund", answer: Json, reference: string): WebhookEvent {
  const failure = (tagName: string) => failureCodes[tagName] as never;
  if (request === "charge") {
    return "ok" in answer
      ? { type: "charge.succeeded", reference, transaction: answer.ok.transaction }
      : { type: "charge.failed", reference, failureCode: failure(answer.error.tag) };
  }
  return "ok" in answer
    ? { type: "refund.succeeded", reference }
    : { type: "refund.failed", reference, failureCode: failure(answer.error.tag) };
}
