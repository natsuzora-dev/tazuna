import { sql } from "drizzle-orm";
import { check, integer, sqliteTable, text } from "drizzle-orm/sqlite-core";

export { outbox } from "../platform/outbox.ts";

export const paymentStatuses = [
  "charging",
  /** The order was cancelled while the gateway had the charge. */
  "unwanted",
  "captured",
  "declined",
  "refunded",
  /** The order was cancelled before its payment was due. */
  "skipped",
] as const;

export const payments = sqliteTable(
  "payments",
  {
    orderId: text().primaryKey(),
    amountCents: integer(),
    status: text({ enum: paymentStatuses }).notNull(),
  },
  (t) => [
    check("payments_amount", sql`${t.amountCents} > 0`),
    check("payments_skipped", sql`(${t.status} = 'skipped') = (${t.amountCents} is null)`),
  ],
);
