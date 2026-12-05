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
  | { type: "stock.reservation_failed"; payload: { orderId: string } };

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

  function takeOffShelf(tx: Tx, lines: Line[]) {
    for (const [sku, units] of unitsBySku(lines)) {
      tx.update(stock)
        .set({ onHand: sql`${stock.onHand} - ${units}` })
        .where(eq(stock.sku, sku))
        .run();
    }
  }

  function putBackOnShelf(tx: Tx, lines: Line[]) {
    for (const [sku, units] of unitsBySku(lines)) {
      tx.update(stock)
        .set({ onHand: sql`${stock.onHand} + ${units}` })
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

  const isReserved = (tx: Tx, orderId: string) =>
    tx.select().from(reservations).where(eq(reservations.orderId, orderId)).get() !== undefined;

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
        if (isReserved(tx, orderId) || lines.some((line) => line.quantity <= 0)) return;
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
          emit(tx, { type: "stock.reservation_failed", payload: { orderId } });
          return;
        }
        takeOffShelf(tx, lines);
        tx.insert(reservations).values({ orderId, reservedAt: clock.now() }).run();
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
        if (!isReserved(tx, orderId)) return;
        putBackOnShelf(tx, reservedLines(tx, orderId));
        tx.delete(reservations).where(eq(reservations.orderId, orderId)).run();
      });
    },

    sell(orderId: string) {
      db.delete(reservations).where(eq(reservations.orderId, orderId)).run();
    },
  };
}

export type Inventory = ReturnType<typeof createInventory>;
