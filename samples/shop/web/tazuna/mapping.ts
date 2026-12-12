import { z } from "zod";
import type { InventoryEvent } from "../src/server/inventory/index.ts";
import {
  type CancelReason,
  cancelReasons,
  type Mail,
  newOrder,
  type OrderState,
  type OrderStatus,
  type OrdersEvent,
  type OrdersTimer,
  orderStatuses,
} from "../src/server/orders/index.ts";
import {
  chargeFailures,
  type PaymentStatus,
  type PaymentsEvent,
  paymentStatuses,
  refundFailures,
  type WebhookEvent,
  webhookPath,
} from "../src/server/payments/index.ts";
import type { DomainEvent } from "../src/server/platform/outbox.ts";
import type { ServiceName } from "../src/server/platform/service.ts";
import { type Role, roles } from "../src/server/platform/session.ts";
import {
  type ExternalResponse,
  type Fields,
  fieldsOf,
  type InLine,
  type Json,
  type Tagged,
  type TraceId,
  variant,
  variantOf,
} from "./trace.ts";

export type IdOf = (id: string) => TraceId;

interface Routed {
  /** The spec's command or query. */
  name: string;
  /** The app's route under `/api/<service>`. */
  route: { method: "GET" | "POST"; path: string };
  /** The spec's payload, read off an HTTP request. */
  payload(request: { params: Record<string, string | undefined>; query: URLSearchParams; body: Json }, id: IdOf): Json;
  /** The HTTP request for a spec payload. */
  request(payload: Json): { params?: Record<string, string>; query?: Record<string, string>; body?: Json };
}

interface CommandOp extends Routed {
  kind: "command";
  /**
   * Whether the request fails to parse at the app's boundary, such as a malformed address. Such a request never
   * reaches the service, so it is no input of it and leaves no line in the trace.
   */
  unparsed?(body: Json): boolean;
  /** The spec's rule for each validation error path. */
  rules?: [RegExp, string][];
  /** The spec's rejection for each problem type. */
  rejections?: Record<string, string>;
}

interface QueryOp extends Routed {
  kind: "query";
  /** The result, read off the HTTP response. */
  result(status: number, body: Json): Json;
}

export type RequestOp = CommandOp | QueryOp;

/**
 * For an event the service publishes, the ids it makes (the service's own, which a trace writes as fresh) and the
 * spec event, whose ids read as fresh once the made ones are noted.
 */
export type Publication = (event: DomainEvent) => { makes: string[]; value: (id: IdOf) => Tagged };

/** How a service reads one type of event it subscribes to, whose payloads are `P`: the spec value's variant and fields. */
interface InboundEntry<P> {
  variant: string;
  toSpec(payload: P, id: IdOf): Fields;
  fromSpec(value: Json): unknown;
}

export interface Inbound extends InboundEntry<unknown> {
  /** The app's event type, and the spec's topic with the service that lists it. */
  type: string;
  declaredBy: string;
  topic: string;
}

export interface ServiceMapping {
  requests: RequestOp[];
  publication: Publication;
  inbound: Inbound[];
  /** The spec machine for each kind of scheduled job, and the spec key for a job's key. */
  timers: Record<string, Timer>;
}

interface Timer {
  machine: string;
  key(jobKey: string, id: IdOf): TraceId;
}

type PayloadOf<E extends DomainEvent, T extends E["type"]> = Extract<E, { type: T }>["payload"];

/**
 * Entries keyed by event type, looked up by any type. The outbox hands back what the publisher wrote, so an entry
 * only ever gets payloads of its own type.
 */
function byType<Entry>(entries: object): Record<string, Entry | undefined> {
  return entries as Record<string, Entry | undefined>;
}

/** The publication of a service whose events are `E`, and the ids each type of event makes. */
function publishes<E extends DomainEvent>(
  events: { [T in E["type"]]: (payload: PayloadOf<E, T>, id: IdOf) => Tagged },
  makes: { [T in E["type"]]?: (payload: PayloadOf<E, T>) => string[] } = {},
): Publication {
  const toSpec = byType<(payload: unknown, id: IdOf) => Tagged>(events);
  const made = byType<(payload: unknown) => string[]>(makes);
  return (event) => {
    const value = toSpec[event.type];
    if (!value) throw new Error(`the mapping does not know the published event ${event.type}`);
    return { makes: made[event.type]?.(event.payload) ?? [], value: (id) => value(event.payload, id) };
  };
}

/** The events a service subscribes to of the topic `topic`, which `declaredBy` lists and whose events are `E`. */
function inbound<E extends DomainEvent>(
  declaredBy: string,
  topic: string,
  events: { [T in E["type"]]?: InboundEntry<PayloadOf<E, T>> },
): Inbound[] {
  return Object.entries(byType<InboundEntry<unknown>>(events)).flatMap(([type, entry]) =>
    entry ? [{ type, declaredBy, topic, ...entry }] : [],
  );
}

/** The spec's caller for each role the app signs in. */
export const callers: Record<Role, string> = { customer: "Customer", staff: "Staff" };

export function roleOf(caller: string): Role {
  const role = roles.find((each) => callers[each] === caller);
  if (!role) throw new Error(`no role for the spec caller ${caller}`);
  return role;
}

const lineFields = z.object({ sku: z.string(), quantity: z.number() });
const line = ({ sku, quantity }: z.infer<typeof lineFields>) => variant("Line", { sku, quantity });
/** Order lines as the spec writes them, each a `Line` value. */
const specLines = z.array(z.preprocess((value) => fieldsOf(value as Json), lineFields));
const some = (value: Json) => variant("Some", { 0: value });
const none = variant("None");

const replayAddress = /^a([0-9a-f]*)@replay\.invalid$/;
const address = (spec: string) => `a${Buffer.from(spec).toString("hex")}@replay.invalid`;

export function specAddress(held: string): string {
  const hex = replayAddress.exec(held)?.[1];
  return hex === undefined ? held : Buffer.from(hex, "hex").toString();
}

const mailKinds: Record<Mail["template"], string> = {
  order_confirmed: "OrderConfirmation",
  order_cancelled: "OrderCancellation",
};

export function specMail(mail: Mail, id: IdOf): Tagged {
  return variant("Mail", {
    to: specAddress(mail.to),
    about: variant(mailKinds[mail.template], { order: id(mail.values.orderId) }),
  });
}

const specOrderFields = z.object({ order: z.string() });

const aboutOrder = (name: string): InboundEntry<{ orderId: string }> => ({
  variant: name,
  toSpec: ({ orderId }, id) => ({ order: id(orderId) }),
  fromSpec: (value) => ({ orderId: specOrderFields.parse(value).order }),
});

const ordersInbound = inbound<OrdersEvent>("orders", "order_events", {
  "order.placed": {
    variant: "OrderOpened",
    toSpec: ({ orderId, lines }, id) => ({ order: id(orderId), lines: lines.map(line) }),
    fromSpec: (value) => {
      const { order, lines } = specOrderFields.extend({ lines: specLines }).parse(value);
      return { orderId: order, lines };
    },
  },
  "order.payment_requested": {
    variant: "PaymentDue",
    toSpec: ({ orderId, amount }, id) => ({ order: id(orderId), amount }),
    fromSpec: (value) => {
      const { order, amount } = specOrderFields.extend({ amount: z.number() }).parse(value);
      return { orderId: order, amount };
    },
  },
  "order.confirmed": aboutOrder("OrderPaid"),
  "order.cancelled": aboutOrder("OrderWithdrawn"),
});

const shopReasons: Record<Exclude<CancelReason, "customer">, string> = {
  out_of_stock: "NoStock",
  payment_failed: "PaymentDeclined",
  payment_timeout: "NotPaidInTime",
};

const cancelReason = (reason: CancelReason) =>
  reason === "customer" ? variant("ByCustomer") : variant("ByShop", { reason: variant(shopReasons[reason]) });

const openStatuses: Record<Exclude<OrderStatus, "cancelled">, string> = {
  awaiting_stock: "AwaitingStock",
  awaiting_payment: "AwaitingPayment",
  confirmed: "Confirmed",
};

const orderView: z.ZodType<OrderState> = z.union([
  z.object({ status: z.enum(orderStatuses).exclude(["cancelled"]), cancelReason: z.null() }),
  z.object({ status: z.literal("cancelled"), cancelReason: z.enum(cancelReasons) }),
]);

function orderStatus(body: Json): Tagged {
  const order = orderView.parse(body);
  return order.status === "cancelled"
    ? variant("Cancelled", { reason: cancelReason(order.cancelReason) })
    : variant(openStatuses[order.status]);
}

const paymentView = z.object({ status: z.enum(paymentStatuses), transactionId: z.string().nullable() });

function paymentStatus(body: Json): Tagged {
  const { status, transactionId: transaction } = paymentView.parse(body);
  const statuses: Record<PaymentStatus, Tagged> = {
    charging: variant("Charging"),
    captured: variant("Captured", { transaction }),
    declined: variant("Declined"),
    refunding: variant("Refunding", { transaction }),
    refunded: variant("Refunded"),
    refund_refused: variant("Refused", { transaction }),
  };
  return statuses[status];
}

const byId = (method: "GET" | "POST", path: string) => ({
  route: { method, path },
  payload: ({ params }: { params: Record<string, string | undefined> }, id: IdOf) => id(params.id ?? ""),
  request: (payload: Json) => ({ params: { id: z.string().parse(payload) } }),
});

/** The fields an HTTP request and the spec's payload share, for each command with a body. */
const newPriceFields = z.object({ sku: z.string(), price: z.number() });
const newOrderFields = z.object({ email: z.string(), lines: z.array(lineFields) });
const deliveryFields = z.object({ sku: z.string(), units: z.number() });

export const mappings: Record<ServiceName, ServiceMapping> = {
  orders: {
    requests: [
      {
        kind: "command",
        name: "set_price",
        route: { method: "POST", path: "/prices" },
        payload: ({ body }) => variant("NewPrice", newPriceFields.parse(body)),
        request: (payload) => ({ body: newPriceFields.parse(fieldsOf(payload)) }),
        rules: [
          [/^sku$/, "sku_is_not_empty"],
          [/^price$/, "price_is_positive"],
        ],
      },
      {
        kind: "command",
        name: "place_order",
        route: { method: "POST", path: "/orders" },
        unparsed: (body) => !newOrder.pick({ email: true }).safeParse(body).success,
        payload: ({ body }) => {
          const { email, lines } = newOrderFields.parse(body);
          return variant("NewOrder", { email: specAddress(email), lines: lines.map(line) });
        },
        request: (payload) => {
          const { email, lines } = newOrderFields.extend({ lines: specLines }).parse(fieldsOf(payload));
          return { body: { email: address(email), lines } };
        },
        rules: [
          [/^lines$/, "an_order_has_a_line"],
          [/^lines\.\d+\.quantity$/, "each_quantity_is_1_to_10"],
        ],
        rejections: { unknown_product: "NoSuchProduct" },
      },
      {
        kind: "command",
        name: "cancel_order",
        ...byId("POST", "/orders/:id/cancel"),
        rejections: { order_not_found: "NoSuchOrder", order_not_open: "NotOpen" },
      },
      {
        kind: "query",
        name: "order_status",
        ...byId("GET", "/orders/:id"),
        result: (status: number, body: Json) => (status === 404 ? none : some(orderStatus(body))),
      },
    ],
    publication: publishes<OrdersEvent>(
      {
        "price.set": ({ sku, price }) => variant("PriceSet", { sku, price }),
        "order.placed": ({ orderId, email, lines, total }, id) =>
          variant("OrderPlaced", { order: id(orderId), email: specAddress(email), lines: lines.map(line), total }),
        "order.payment_requested": ({ orderId, amount }, id) =>
          variant("PaymentRequested", { order: id(orderId), amount }),
        "order.confirmed": ({ orderId }, id) => variant("OrderConfirmed", { order: id(orderId) }),
        "order.cancelled": ({ orderId, reason }, id) =>
          variant("OrderCancelled", { order: id(orderId), reason: cancelReason(reason) }),
      },
      { "order.placed": ({ orderId }) => [orderId] },
    ),
    inbound: [
      ...inbound<InventoryEvent>("inventory", "stock_events", {
        "stock.reserved": aboutOrder("StockReserved"),
        "stock.reservation_failed": aboutOrder("StockShort"),
      }),
      ...inbound<PaymentsEvent>("payments", "payment_events", {
        "payment.captured": aboutOrder("PaymentTaken"),
        "payment.declined": aboutOrder("PaymentFailed"),
      }),
    ],
    timers: {
      payment_window: { machine: "payment_window", key: (orderId, id) => id(orderId) },
    } satisfies Record<OrdersTimer, Timer>,
  },

  inventory: {
    requests: [
      {
        kind: "command",
        name: "restock_product",
        route: { method: "POST", path: "/deliveries" },
        payload: ({ body }) => variant("Delivery", deliveryFields.parse(body)),
        request: (payload) => ({ body: deliveryFields.parse(fieldsOf(payload)) }),
        rules: [
          [/^sku$/, "sku_is_not_empty"],
          [/^units$/, "units_are_positive"],
        ],
      },
      {
        kind: "query",
        name: "stock_level",
        route: { method: "GET", path: "/stock" },
        payload: ({ query }) => query.get("sku") ?? "",
        request: (payload) => ({ query: { sku: z.string().parse(payload) } }),
        result: (_status, body) => z.object({ onHand: z.number() }).parse(body).onHand,
      },
    ],
    publication: publishes<InventoryEvent>({
      "stock.restocked": ({ sku, units }) => variant("ProductRestocked", { sku, units }),
      "stock.reserved": ({ orderId, lines }, id) =>
        variant("StockHeld", { order: id(orderId), lines: lines.map(line) }),
      "stock.reservation_failed": ({ orderId }, id) => variant("StockHoldFailed", { order: id(orderId) }),
    }),
    inbound: ordersInbound,
    timers: {},
  },

  payments: {
    requests: [
      {
        kind: "query",
        name: "payment_status",
        ...byId("GET", "/payments/:id"),
        result: (status: number, body: Json) => (status === 404 ? none : some(paymentStatus(body))),
      },
    ],
    publication: publishes<PaymentsEvent>({
      "payment.charge_started": ({ orderId, amount }, id) => variant("ChargeStarted", { order: id(orderId), amount }),
      "payment.captured": ({ orderId, transaction }, id) =>
        variant("ChargeCaptured", { order: id(orderId), transaction }),
      "payment.declined": ({ orderId }, id) => variant("ChargeDeclined", { order: id(orderId) }),
      "payment.refund_started": ({ orderId, transaction, amount }, id) =>
        variant("RefundStarted", { order: id(orderId), transaction, amount }),
      "payment.refunded": ({ orderId }, id) => variant("RefundCompleted", { order: id(orderId) }),
      "payment.refund_failed": ({ orderId }, id) => variant("RefundRefused", { order: id(orderId) }),
    }),
    inbound: ordersInbound,
    timers: {},
  },
};

export const webhookRoute = { service: "payments", method: "POST", path: webhookPath } as const;

type FailureCode = Extract<WebhookEvent, { failureCode: string }>["failureCode"];

const failures: Record<FailureCode, string> = {
  card_declined: "CardDeclined",
  insufficient_funds: "InsufficientFunds",
  refund_window_closed: "RefundWindowClosed",
};

function failureCode<C extends FailureCode>(response: { error: Tagged }, codes: readonly C[]): C {
  const [name] = variantOf(response.error);
  const code = codes.find((each) => failures[each] === name);
  if (!code) throw new Error(`the gateway has no failure code for ${name}`);
  return code;
}

export function gatewayResponse(event: WebhookEvent): Extract<InLine, { in: "response" }> {
  const to = event.reference;
  switch (event.type) {
    case "charge.succeeded":
      return { in: "response", to, ok: variant("Receipt", { transaction: event.transaction }) };
    case "refund.succeeded":
      return { in: "response", to, ok: null };
    case "charge.failed":
    case "refund.failed":
      return { in: "response", to, error: variant(failures[event.failureCode]) };
  }
}

export function gatewayWebhook(request: string, response: ExternalResponse, reference: string): WebhookEvent {
  const transaction = z.object({ transaction: z.string() });
  switch (request) {
    case "charge":
      return "ok" in response
        ? { type: "charge.succeeded", reference, transaction: transaction.parse(fieldsOf(response.ok)).transaction }
        : {
            type: "charge.failed",
            reference,
            failureCode: failureCode(response, chargeFailures.options),
          };
    case "refund":
      return "ok" in response
        ? { type: "refund.succeeded", reference }
        : { type: "refund.failed", reference, failureCode: failureCode(response, refundFailures.options) };
    default:
      throw new Error(`the gateway has no request ${request}`);
  }
}
