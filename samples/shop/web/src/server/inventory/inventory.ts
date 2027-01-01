import { asc, eq, inArray, sql } from "drizzle-orm";
import type { Clock } from "../platform/clock.ts";
import { openDatabase } from "../platform/db.ts";
import { publish } from "../platform/outbox.ts";
import * as schema from "./schema.ts";
import { reservationLines, reservations, stock } from "./schema.ts";

export interface Line {
  sku: string;
  quantity: number;
}

export type InventoryEvent =
  | { type: "stock.restocked"; payload: { sku: string; units: number } }
  | { type: "stock.reserved"; payload: { orderId: string; lines: Line[] } }
  | { type: "stock.reservation_failed"; payload: { orderId: string } }
  | { type: "stock.sold"; payload: { orderId: string } }
  | { type: "stock.released"; payload: { orderId: string; lines: Line[] } }
  | { type: "stock.order_skipped"; payload: { orderId: string } };

export function openInventoryDb(file = ":memory:") {
  return openDatabase(file, schema, `${import.meta.dirname}/migrations`);
}

export type InventoryDb = ReturnType<typeof openInventoryDb>;
type Tx = Parameters<Parameters<InventoryDb["transaction"]>[0]>[0];

function unitsBySku(lines: Line[]): Map<string, number> {
  const units = new Map<string, number>();
  for (const { sku, quantity } of lines) units.set(sku, (units.get(sku) ?? 0) + quantity);
  return units;
}

export function createInventory({ db, clock }: { db: InventoryDb; clock: Clock }) {
  const emit = (tx: Tx, event: InventoryEvent) => publish(tx, event, clock.now());

  function moveShelf(tx: Tx, lines: Line[], move: "take off" | "put back") {
    for (const [sku, units] of unitsBySku(lines)) {
      tx.update(stock)
        .set({ onHand: sql`${stock.onHand} + ${move === "take off" ? -units : units}` })
        .where(eq(stock.sku, sku))
        .run();
    }
  }

  const reservedLines = (tx: Tx, orderId: string) =>
    tx
      .select({ sku: reservationLines.sku, quantity: reservationLines.quantity })
      .from(reservationLines)
      .where(eq(reservationLines.orderId, orderId))
      .orderBy(asc(reservationLines.position))
      .all();

  const statusOf = (tx: Tx, orderId: string) =>
    tx.select().from(reservations).where(eq(reservations.orderId, orderId)).get()?.status;

  const close = (tx: Tx, orderId: string) =>
    tx
      .insert(reservations)
      .values({ orderId, status: "closed" })
      .onConflictDoUpdate({ target: reservations.orderId, set: { status: "closed" } })
      .run();

  return {
    onHand: (sku: string) => db.select().from(stock).where(eq(stock.sku, sku)).get()?.onHand ?? 0,

    restock(sku: string, units: number) {
      return db.transaction((tx) => {
        const row = tx
          .insert(stock)
          .values({ sku, onHand: units })
          .onConflictDoUpdate({ target: stock.sku, set: { onHand: sql`${stock.onHand} + ${units}` } })
          .returning()
          .get();
        emit(tx, { type: "stock.restocked", payload: { sku, units } });
        return row;
      });
    },

    reserve(orderId: string, lines: Line[]) {
      db.transaction((tx) => {
        if (statusOf(tx, orderId)) return;
        const wanted = unitsBySku(lines);
        const onHand = new Map(
          tx
            .select()
            .from(stock)
            .where(inArray(stock.sku, [...wanted.keys()]))
            .all()
            .map((row) => [row.sku, row.onHand]),
        );
        const available = [...wanted].every(([sku, units]) => {
          const have = onHand.get(sku);
          return have !== undefined && units <= have;
        });
        if (!available) {
          close(tx, orderId);
          emit(tx, { type: "stock.reservation_failed", payload: { orderId } });
          return;
        }
        moveShelf(tx, lines, "take off");
        tx.insert(reservations).values({ orderId, status: "held" }).run();
        if (lines.length > 0) {
          tx.insert(reservationLines)
            .values(lines.map((line, position) => ({ orderId, position, ...line })))
            .run();
        }
        emit(tx, { type: "stock.reserved", payload: { orderId, lines } });
      });
    },

    release(orderId: string) {
      db.transaction((tx) => {
        const status = statusOf(tx, orderId);
        if (status === "closed") return;
        close(tx, orderId);
        if (status === "held") {
          const lines = reservedLines(tx, orderId);
          moveShelf(tx, lines, "put back");
          emit(tx, { type: "stock.released", payload: { orderId, lines } });
        } else {
          emit(tx, { type: "stock.order_skipped", payload: { orderId } });
        }
      });
    },

    sell(orderId: string) {
      db.transaction((tx) => {
        const status = statusOf(tx, orderId);
        if (status === "closed") return;
        close(tx, orderId);
        emit(tx, { type: status === "held" ? "stock.sold" : "stock.order_skipped", payload: { orderId } });
      });
    },
  };
}

export type Inventory = ReturnType<typeof createInventory>;
