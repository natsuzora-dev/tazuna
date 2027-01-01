import { sql } from "drizzle-orm";
import { check, integer, primaryKey, sqliteTable, text } from "drizzle-orm/sqlite-core";

export { outbox } from "../platform/outbox.ts";

export const stock = sqliteTable("stock", { sku: text().primaryKey(), onHand: integer().notNull() }, (t) => [
  check("stock_on_hand", sql`${t.onHand} >= 0`),
]);

export const reservationStatuses = ["held", "closed"] as const;

/**
 * A closed order keeps its row: its events may be delivered twice and in any order, and `order.placed` must not hold
 * units for it again.
 */
export const reservations = sqliteTable("reservations", {
  orderId: text().primaryKey(),
  status: text({ enum: reservationStatuses }).notNull(),
});

export const reservationLines = sqliteTable(
  "reservation_lines",
  {
    orderId: text()
      .notNull()
      .references(() => reservations.orderId, { onDelete: "cascade" }),
    position: integer().notNull(),
    sku: text().notNull(),
    quantity: integer().notNull(),
  },
  (t) => [primaryKey({ columns: [t.orderId, t.position] }), check("reservation_quantity", sql`${t.quantity} > 0`)],
);
