import type { Hono } from "hono";
import type { z } from "zod";
import type { Env } from "./http.ts";
import type { DomainEvent, Message, OutboxReader } from "./outbox.ts";

export interface Job<Timer extends string = string> {
  timer: Timer;
  key: string;
}

export const serviceNames = ["orders", "inventory", "payments"] as const;
export type ServiceName = (typeof serviceNames)[number];

export interface Service<Timer extends string = string> {
  name: ServiceName;
  routes: Hono<Env>;
  /** Handles one event another service published. Types the service does not consume are ignored. */
  handle(message: Message): Promise<void>;
  subscribes: readonly string[];
  /** The scheduler wakes at the clock's time: the jobs due now, in the order the service runs them. */
  wake(): Promise<Job<Timer>[]>;
  /** Runs one due job. A job that is no longer due does nothing. */
  run(job: Job<Timer>): Promise<void>;
  outbox: OutboxReader;
}

type Handler = { schema: z.ZodType; handle: (data: never) => void | Promise<void> };

/** Handles the events of types `E` that `handlers` names, where `E` is the publishers' events. */
export function consumer<E extends DomainEvent>(
  handlers: {
    [T in E["type"]]?: Handler;
  },
): Pick<Service, "handle" | "subscribes"> {
  const byType: Record<string, Handler | undefined> = handlers;
  return {
    subscribes: Object.keys(handlers),
    async handle(message) {
      const handler = byType[message.type];
      if (!handler) return;
      const parsed = handler.schema.safeParse(message.payload);
      if (!parsed.success) {
        console.error(`dropped ${message.type} message ${message.id}`, parsed.error.issues);
        return;
      }
      await handler.handle(parsed.data as never);
    },
  };
}

export function on<S extends z.ZodType>(schema: S, handle: (data: z.infer<S>) => void | Promise<void>) {
  return { schema, handle };
}
