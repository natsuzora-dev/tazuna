import { z } from "zod";
import type { InventoryEvent } from "../src/server/inventory/index.ts";
import { type Mail, newOrder, type OrderStatus, type OrdersEvent, orderStatuses } from "../src/server/orders/index.ts";
import type { PaymentsEvent, WebhookEvent } from "../src/server/payments/index.ts";
import type { DomainEvent } from "../src/server/platform/outbox.ts";
import type { ServiceName } from "../src/server/platform/service.ts";
import type { Role } from "../src/server/platform/session.ts";
import { type Json, type TraceMessage, type Value, variant, variantOf } from "./trace.ts";

/** How a trace writes the program's ids and times. */
export interface Writer {
  /** `{ made: id }` for an id that the service made, and the id itself for any other. */
  id(id: string): Json;
  /** Milliseconds since the trace began. */
  time(time: number): number;
}

export const callers: Record<Role, string> = { customer: "Customer", staff: "Staff" };

/** Who sends on each topic that a service of the shop hears. */
export const senders: Record<string, string> = {
  order_messages: "orders",
  stock_messages: "inventory",
  payment_messages: "payments",
  gateway_replies: "payment_gateway",
};

export const hears: Record<ServiceName, string[]> = {
  orders: ["stock_messages", "payment_messages"],
  inventory: ["order_messages"],
  payments: ["order_messages", "gateway_replies"],
};

export const timers: Record<string, string> = { payment_window: "cancel_unpaid" };

// Events

type ShopEvent = OrdersEvent | InventoryEvent | PaymentsEvent;
type PayloadOf<T extends ShopEvent["type"]> = Extract<ShopEvent, { type: T }>["payload"];

/** An event in a service's outbox: the spec's event, and the message that the other services get, if any. */
interface Published<Payload> {
  event(payload: Payload, write: Writer): Value;
  message?: { topic: string; value(payload: Payload, write: Writer): Value };
  /** The ids that the service made for this event. */
  makes?(payload: Payload): string[];
}

const line = ({ sku, quantity }: { sku: string; quantity: number }) => variant("Line", { sku, quantity });

const aboutOrder =
  (name: string) =>
  ({ orderId }: { orderId: string }, write: Writer) =>
    variant(name, { order: write.id(orderId) });

const amountOfOrder =
  (name: string) =>
  ({ orderId, amount }: { orderId: string; amount: number }, write: Writer) =>
    variant(name, { order: write.id(orderId), amount });

const linesOfOrder =
  (name: string) =>
  ({ orderId, lines }: { orderId: string; lines: { sku: string; quantity: number }[] }, write: Writer) =>
    variant(name, { order: write.id(orderId), lines: lines.map(line) });

const shopEvents: { [T in ShopEvent["type"]]: Published<PayloadOf<T>> } = {
  "price.set": { event: ({ sku, price }) => variant("PriceSet", { sku, price }) },
  "order.placed": {
    event: ({ orderId, lines, total, payBy }, write) =>
      variant("OrderPlaced", {
        order: write.id(orderId),
        lines: lines.map(line),
        total,
        pay_by: write.time(payBy),
      }),
    message: { topic: "order_messages", value: linesOfOrder("Placed") },
    makes: ({ orderId }) => [orderId],
  },
  "order.payment_requested": {
    event: amountOfOrder("PaymentRequested"),
    message: { topic: "order_messages", value: amountOfOrder("PaymentDue") },
  },
  "order.confirmed": {
    event: ({ orderId, paid }, write) => variant("OrderConfirmed", { order: write.id(orderId), paid }),
    message: { topic: "order_messages", value: aboutOrder("Confirmed") },
  },
  "order.cancelled": {
    event: aboutOrder("OrderCancelled"),
    message: { topic: "order_messages", value: aboutOrder("Cancelled") },
  },

  "stock.restocked": { event: ({ sku, units }) => variant("Restocked", { sku, units }) },
  "stock.reserved": {
    event: linesOfOrder("Held"),
    message: { topic: "stock_messages", value: aboutOrder("StockHeld") },
  },
  "stock.reservation_failed": {
    event: aboutOrder("Short"),
    message: { topic: "stock_messages", value: aboutOrder("StockShort") },
  },
  "stock.sold": { event: aboutOrder("Sold") },
  "stock.released": { event: linesOfOrder("Released") },
  "stock.order_skipped": { event: aboutOrder("Skipped") },

  "payment.charge_started": { event: amountOfOrder("ChargeAsked") },
  "payment.captured": {
    event: amountOfOrder("ChargeTaken"),
    message: { topic: "payment_messages", value: amountOfOrder("PaymentTaken") },
  },
  "payment.declined": {
    event: aboutOrder("ChargeFailed"),
    message: { topic: "payment_messages", value: aboutOrder("PaymentFailed") },
  },
  "payment.unwanted": { event: amountOfOrder("ChargeUnwanted") },
  "payment.refunded": { event: amountOfOrder("RefundAsked") },
  "payment.skipped": { event: aboutOrder("Skipped") },
};

/** The outbox hands back what the service wrote, so each entry only gets payloads of its own type. */
const published = shopEvents as Record<string, Published<unknown>>;

export function publishedAs(event: DomainEvent): Published<unknown> {
  const found = published[event.type];
  if (!found) throw new Error(`the mapping does not know the event ${event.type}`);
  return found;
}

/** The types of the program's events that carry the messages of a topic. */
export const typesOn = (topic: string): string[] =>
  Object.entries(published).flatMap(([type, { message }]) => (message?.topic === topic ? [type] : []));

// Messages, as the replay hands them to the program

const specLines = z.array(
  z.preprocess((each) => variantOf(each as Json)[1], z.object({ sku: z.string(), quantity: z.number() })),
);
const order = z.object({ order: z.string() });
const orderAndAmount = order.extend({ amount: z.number() });

const eventAboutOrder = (type: ShopEvent["type"]) => (fields: Json) => ({
  type,
  payload: { orderId: order.parse(fields).order },
});

function eventWithAmount(type: ShopEvent["type"]) {
  return (fields: Json) => {
    const { order: orderId, amount } = orderAndAmount.parse(fields);
    return { type, payload: { orderId, amount } };
  };
}

const shopMessages: Record<string, (fields: Json) => DomainEvent> = {
  Placed: (fields) => {
    const { order: orderId, lines } = order.extend({ lines: specLines }).parse(fields);
    return { type: "order.placed", payload: { orderId, lines } };
  },
  PaymentDue: eventWithAmount("order.payment_requested"),
  Confirmed: eventAboutOrder("order.confirmed"),
  Cancelled: eventAboutOrder("order.cancelled"),
  StockHeld: eventAboutOrder("stock.reserved"),
  StockShort: eventAboutOrder("stock.reservation_failed"),
  PaymentTaken: eventWithAmount("payment.captured"),
  PaymentFailed: eventAboutOrder("payment.declined"),
};

export function eventOf(message: Json): DomainEvent {
  const [name, fields] = variantOf(message);
  const event = shopMessages[name];
  if (!event) throw new Error(`the mapping does not know the message ${name}`);
  return event(fields);
}

// The payment gateway and the mail provider

export const charge = amountOfOrder("Charge");
export const refund = amountOfOrder("Refund");

export function reply({ id, type, ...event }: WebhookEvent, write: Writer): TraceMessage {
  const name = type === "charge.succeeded" ? "Charged" : "Declined";
  return { id, topic: "gateway_replies", value: amountOfOrder(name)(event, write) };
}

export function webhookOf(message: Json): Pick<WebhookEvent, "type" | "orderId" | "amount"> {
  const [name, fields] = variantOf(message);
  const { order: orderId, amount } = orderAndAmount.parse(fields);
  return { type: name === "Charged" ? "charge.succeeded" : "charge.failed", orderId, amount };
}

export const mail = ({ template, values: { orderId, total } }: Mail, write: Writer): Value =>
  template === "order_confirmed"
    ? variant("Confirmation", { order: write.id(orderId), paid: total })
    : variant("Cancellation", { order: write.id(orderId) });

// Commands and queries

interface Route {
  /** The name of the spec's command or query. */
  name: string;
  method: "GET" | "POST";
  /** The route under `/api/<service>`. */
  path: string;
  /** The spec's payload, read off an HTTP request. */
  payload(request: { params: Record<string, string | undefined>; body: Json }, write: Writer): Json;
  /** The HTTP request for a payload of the spec. */
  request(payload: Json): { params?: Record<string, string>; body?: Json };
}

export interface Command extends Route {
  kind: "command";
  /** The spec's rule for each field that the program finds invalid. */
  rules: [RegExp, string][];
  /** The spec's refusal for each problem that the program answers with. */
  refusals: Record<string, string>;
  /** Whether the program refuses the request for something that the spec leaves out. */
  isLeftOut?(body: Json): boolean;
}

export interface Query extends Route {
  kind: "query";
  result(status: number, body: Json): Json;
}

const byId = {
  payload: ({ params }: { params: Record<string, string | undefined> }, write: Writer) => write.id(params.id ?? ""),
  request: (payload: Json) => ({ params: { id: z.string().parse(payload) } }),
};

const newPrice = z.object({ sku: z.string(), price: z.number() });
const orderedLines = z.object({ lines: z.array(z.object({ sku: z.string(), quantity: z.number() })) });
const delivery = z.object({ sku: z.string(), units: z.number() });

const statuses: Record<OrderStatus, string> = {
  awaiting_stock: "AwaitingStock",
  awaiting_payment: "AwaitingPayment",
  confirmed: "Confirmed",
  cancelled: "Cancelled",
};

export const routes: Record<ServiceName, (Command | Query)[]> = {
  orders: [
    {
      kind: "command",
      name: "set_price",
      method: "POST",
      path: "/prices",
      payload: ({ body }) => variant("NewPrice", newPrice.parse(body)),
      request: (payload) => ({ body: variantOf(payload)[1] }),
      rules: [
        [/^sku$/, "sku_is_not_empty"],
        [/^price$/, "price_is_positive"],
      ],
      refusals: {},
    },
    {
      kind: "command",
      name: "place_order",
      method: "POST",
      path: "/orders",
      payload: ({ body }) => orderedLines.parse(body).lines.map(line),
      request: (payload) => ({ body: { email: "ann@example.com", lines: specLines.parse(payload) } }),
      rules: [
        [/^lines$/, "order_has_lines"],
        [/^lines\.\d+\.quantity$/, "every_quantity_is_1_to_10"],
      ],
      refusals: { unknown_product: "NoSuchProduct" },
      isLeftOut: (body) => !newOrder.pick({ email: true }).safeParse(body).success,
    },
    {
      kind: "command",
      name: "cancel_order",
      method: "POST",
      path: "/orders/:id/cancel",
      ...byId,
      rules: [],
      refusals: { order_not_found: "NoSuchOrder", order_not_open: "NotOpen" },
    },
    {
      kind: "query",
      name: "order_status",
      method: "GET",
      path: "/orders/:id",
      ...byId,
      result: (status, body) => {
        if (status === 404) return variant("None");
        const found = z.object({ status: z.enum(orderStatuses) }).parse(body);
        return variant("Some", { 0: variant(statuses[found.status]) });
      },
    },
  ],
  inventory: [
    {
      kind: "command",
      name: "restock",
      method: "POST",
      path: "/deliveries",
      payload: ({ body }) => variant("Delivery", delivery.parse(body)),
      request: (payload) => ({ body: variantOf(payload)[1] }),
      rules: [
        [/^sku$/, "sku_is_not_empty"],
        [/^units$/, "units_are_positive"],
      ],
      refusals: {},
    },
  ],
  payments: [],
};
