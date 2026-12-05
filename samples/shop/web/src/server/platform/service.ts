import type { Hono } from "hono";
import type { z } from "zod";
import type { Env } from "./http.ts";
import type { Message, OutboxReader } from "./outbox.ts";

export interface Job {
  timer: string;
  key: string;
}

export const serviceNames = ["orders", "inventory", "payments"] as const;
export type ServiceName = (typeof serviceNames)[number];

export interface Service {
  name: ServiceName;
  routes: Hono<Env>;
  /** Handles one event another service published. Types the service does not consume are ignored. */
  handle(message: Message): Promise<void>;
  subscribes: readonly string[];
  /** The scheduler wakes at the clock's time: the jobs due now, in the order the service runs them. */
  wake(): Promise<Job[]>;
  /** Runs one due job. A job that is no longer due does nothing. */
  run(job: Job): Promise<void>;
  outbox: OutboxReader;
}

type Handlers = { [type: string]: { schema: z.ZodType; handle: (data: never) => void | Promise<void> } };

export function consumer(handlers: Handlers): Pick<Service, "handle" | "subscribes"> {
  return {
    subscribes: Object.keys(handlers),
    async handle(message) {
      const handler = handlers[message.type];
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
