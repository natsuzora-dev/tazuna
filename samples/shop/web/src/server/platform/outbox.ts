import { asc, gt, inArray, isNull } from "drizzle-orm";
import type { BaseSQLiteDatabase } from "drizzle-orm/sqlite-core";
import { integer, sqliteTable, text } from "drizzle-orm/sqlite-core";

export const outbox = sqliteTable("outbox", {
  id: integer().primaryKey({ autoIncrement: true }),
  type: text().notNull(),
  payload: text({ mode: "json" }).notNull(),
  occurredAt: integer().notNull(),
  publishedAt: integer(),
});

export interface DomainEvent {
  type: string;
  payload: unknown;
}

/** An event on its way to another service. It may be delivered more than once, each time with the same `id`. */
export interface Message extends DomainEvent {
  id: number;
  occurredAt: number;
}

type Db = BaseSQLiteDatabase<"sync", unknown, Record<string, unknown>>;

export function publish(tx: Db, event: DomainEvent, now: number): void {
  tx.insert(outbox).values({ type: event.type, payload: event.payload, occurredAt: now }).run();
}

export interface OutboxReader {
  unpublished(): Message[];
  markPublished(ids: number[], now: number): void;
  after(id: number): Message[];
}

export function outboxReader(db: Db): OutboxReader {
  const select = () =>
    db
      .select({ id: outbox.id, type: outbox.type, payload: outbox.payload, occurredAt: outbox.occurredAt })
      .from(outbox);
  return {
    unpublished: () => select().where(isNull(outbox.publishedAt)).orderBy(asc(outbox.id)).all(),
    markPublished: (ids, now) => {
      db.update(outbox).set({ publishedAt: now }).where(inArray(outbox.id, ids)).run();
    },
    after: (id) => select().where(gt(outbox.id, id)).orderBy(asc(outbox.id)).all(),
  };
}
