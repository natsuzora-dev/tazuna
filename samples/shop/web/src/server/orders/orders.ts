import { randomUUID } from "node:crypto";
import { and, asc, eq, inArray, lte } from "drizzle-orm";
import type { Clock } from "../platform/clock.ts";
import { openDatabase } from "../platform/db.ts";
import { publish } from "../platform/outbox.ts";
import type { OrdersEvent } from "./events.ts";
import * as schema from "./schema.ts";
import { type cancelReasons, orderLines, type orderStatuses, orders, prices } from "./schema.ts";

export type OrderStatus = (typeof orderStatuses)[number];
export type CancelReason = (typeof cancelReasons)[number];

/** Where an order stands. Only a cancelled order has a reason; the table's check says the same of its rows. */
export type OrderState =
  | { status: Exclude<OrderStatus, "cancelled">; cancelReason: null }
  | { status: "cancelled"; cancelReason: CancelReason };

export interface Line {
  sku: string;
  quantity: number;
}

export const TIME_TO_PAY_MS = 15 * 60_000;

const openStatuses: readonly OrderStatus[] = ["awaiting_stock", "awaiting_payment"];

const moves = {
  requestPayment: { from: "awaiting_stock", to: "awaiting_payment" },
  confirm: { from: "awaiting_payment", to: "confirmed" },
} as const satisfies Record<string, { from: OrderStatus; to: OrderState["status"] }>;

/** A mail the provider writes from one of its templates, which hold the wording, and the values it fills in. */
export interface Mail {
  to: string;
  template: "order_confirmed" | "order_cancelled";
  values: { orderId: string; total: number };
}

export interface Mailer {
  send(mail: Mail): Promise<void>;
}

export function openOrdersDb(file = ":memory:") {
  return openDatabase(file, schema, `${import.meta.dirname}/migrations`);
}

export type OrdersDb = ReturnType<typeof openOrdersDb>;
type Tx = Parameters<Parameters<OrdersDb["transaction"]>[0]>[0];
type OrderRow = typeof orders.$inferSelect;

function state({ id, status, cancelReason }: OrderRow): OrderState {
  if (status !== "cancelled") return { status, cancelReason: null };
  if (cancelReason === null) throw new Error(`order ${id} is cancelled without a reason`);
  return { status, cancelReason };
}

export function createOrders({ db, clock, mailer }: { db: OrdersDb; clock: Clock; mailer: Mailer }) {
  const emit = (tx: Tx, event: OrdersEvent) => publish(tx, event, clock.now());

  const find = (tx: Tx | OrdersDb, id: string) => tx.select().from(orders).where(eq(orders.id, id)).get();

  function update(tx: Tx, order: OrderRow, from: readonly OrderStatus[], to: OrderState) {
    if (!from.includes(order.status)) return false;
    tx.update(orders).set(to).where(eq(orders.id, order.id)).run();
    return true;
  }

  const move = (tx: Tx, order: OrderRow, name: keyof typeof moves) =>
    update(tx, order, [moves[name].from], { status: moves[name].to, cancelReason: null });

  function cancel(tx: Tx, order: OrderRow, reason: CancelReason, from = openStatuses) {
    if (!update(tx, order, from, { status: "cancelled", cancelReason: reason })) return false;
    emit(tx, { type: "order.cancelled", payload: { orderId: order.id, reason } });
    return true;
  }

  function mail(order: OrderRow, template: Mail["template"]) {
    mailer
      .send({ to: order.email, template, values: { orderId: order.id, total: order.totalCents } })
      .catch((error) => console.error("mail not sent", error));
  }

  const mailCancelled = (order: OrderRow) => mail(order, "order_cancelled");

  function cancelFor(orderId: string, reason: CancelReason, from: OrderStatus) {
    const cancelled = db.transaction((tx) => {
      const order = find(tx, orderId);
      return order && cancel(tx, order, reason, [from]) ? order : undefined;
    });
    if (cancelled) mailCancelled(cancelled);
  }

  function view(order: OrderRow, lines: (Line & { position: number })[]) {
    const { id, email, totalCents, placedAt, payBy } = order;
    return { id, email, lines, total: totalCents, ...state(order), placedAt, payBy };
  }

  return {
    listPrices: () =>
      db.select({ sku: prices.sku, price: prices.priceCents }).from(prices).orderBy(asc(prices.sku)).all(),

    setPrice(sku: string, price: number) {
      db.transaction((tx) => {
        tx.insert(prices)
          .values({ sku, priceCents: price })
          .onConflictDoUpdate({ target: prices.sku, set: { priceCents: price } })
          .run();
        emit(tx, { type: "price.set", payload: { sku, price } });
      });
      return { sku, price };
    },

    placeOrder(email: string, lines: Line[]) {
      return db.transaction((tx) => {
        const skus = [...new Set(lines.map((line) => line.sku))];
        const priceOf = new Map(
          tx
            .select()
            .from(prices)
            .where(inArray(prices.sku, skus))
            .all()
            .map((row) => [row.sku, row.priceCents]),
        );
        if (!skus.every((sku) => priceOf.has(sku))) return { ok: false, error: "unknown_product" } as const;

        const now = clock.now();
        const order: OrderRow = {
          id: randomUUID(),
          email,
          totalCents: lines.reduce((sum, line) => sum + line.quantity * (priceOf.get(line.sku) ?? 0), 0),
          status: "awaiting_stock",
          cancelReason: null,
          placedAt: now,
          payBy: now + TIME_TO_PAY_MS,
        };
        tx.insert(orders).values(order).run();
        const numbered = lines.map((line, position) => ({ position, ...line }));
        tx.insert(orderLines)
          .values(numbered.map((line) => ({ orderId: order.id, ...line })))
          .run();
        emit(tx, {
          type: "order.placed",
          payload: { orderId: order.id, email, lines, total: order.totalCents, payBy: order.payBy },
        });
        return { ok: true, order: view(order, numbered) } as const;
      });
    },

    getOrder(id: string) {
      const order = find(db, id);
      if (!order) return undefined;
      const lines = db
        .select({ position: orderLines.position, sku: orderLines.sku, quantity: orderLines.quantity })
        .from(orderLines)
        .where(eq(orderLines.orderId, id))
        .orderBy(asc(orderLines.position))
        .all();
      return view(order, lines);
    },

    cancelOrder(id: string) {
      const result = db.transaction((tx) => {
        const order = find(tx, id);
        if (!order) return { ok: false, error: "order_not_found" } as const;
        if (!cancel(tx, order, "customer")) return { ok: false, error: "order_not_open" } as const;
        return { ok: true, order } as const;
      });
      if (result.ok) mailCancelled(result.order);
      return result;
    },

    stockReserved(orderId: string) {
      db.transaction((tx) => {
        const order = find(tx, orderId);
        if (order && move(tx, order, "requestPayment")) {
          emit(tx, { type: "order.payment_requested", payload: { orderId, amount: order.totalCents } });
        }
      });
    },

    stockUnavailable: (orderId: string) => cancelFor(orderId, "out_of_stock", "awaiting_stock"),

    paymentCaptured(orderId: string) {
      const confirmed = db.transaction((tx) => {
        const order = find(tx, orderId);
        if (!order || !move(tx, order, "confirm")) return undefined;
        emit(tx, { type: "order.confirmed", payload: { orderId, paid: order.totalCents } });
        return order;
      });
      if (confirmed) mail(confirmed, "order_confirmed");
    },

    paymentFailed: (orderId: string) => cancelFor(orderId, "payment_failed", "awaiting_payment"),

    expiredOrders(): string[] {
      return db
        .select({ id: orders.id })
        .from(orders)
        .where(and(inArray(orders.status, openStatuses), lte(orders.payBy, clock.now())))
        .orderBy(asc(orders.payBy), asc(orders.id))
        .all()
        .map(({ id }) => id);
    },

    expireUnpaidOrder(orderId: string) {
      const expired = db.transaction((tx) => {
        const order = find(tx, orderId);
        return order && order.payBy <= clock.now() && cancel(tx, order, "payment_timeout") ? order : undefined;
      });
      if (expired) mailCancelled(expired);
    },
  };
}

export type Orders = ReturnType<typeof createOrders>;
