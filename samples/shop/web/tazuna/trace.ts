import { z } from "zod";

export type Json = string | number | boolean | null | Json[] | { [key: string]: Json };
const json: z.ZodType<Json> = z.json();

/** A value of one of the spec's types: an object whose one key names the variant and holds its fields. */
export type Value = Record<string, Record<string, Json>>;
const value: z.ZodType<Value> = z
  .record(z.string(), z.record(z.string(), json))
  .refine((each) => Object.keys(each).length === 1, "a value names one variant");

export const variant = (name: string, fields: Record<string, Json> = {}): Value => ({ [name]: fields });

export function variantOf(given: Json): [string, Record<string, Json>] {
  const [entry] = Object.entries(value.parse(given));
  if (!entry) throw new Error("a value names no variant");
  return entry;
}

const message = z.object({ id: z.string(), topic: z.string(), value });
export type TraceMessage = z.infer<typeof message>;

const response = z.union([
  z.object({ outcome: z.literal("accepted") }),
  z.object({ outcome: z.literal("resolved"), result: json }),
  z.object({ outcome: z.literal("rejected"), rejection: value }),
  z.object({ outcome: z.literal("invalid"), cause: z.literal("callers") }),
  z.object({ outcome: z.literal("invalid"), cause: z.literal("rules"), rules: z.array(z.string()) }),
]);
export type Response = z.infer<typeof response>;

const line = z.union([
  z.object({ in: z.literal("clock"), advance: z.int().nonnegative() }),
  z.object({ in: z.enum(["command", "query"]), name: z.string(), id: z.string(), caller: value, payload: json }),
  z.object({ in: z.literal("sent"), by: z.string(), ago: z.int().nonnegative(), messages: z.array(message) }),
  z.object({ in: z.literal("arrival"), of: z.string() }),
  z.object({ in: z.literal("timer"), name: z.string(), key: json }),
  z.object({ out: z.literal("response"), to: z.string() }).and(response),
  z.object({ out: z.literal("event"), value }),
  z.object({ out: z.literal("message"), topic: z.string(), value }),
]);
export type Line = z.infer<typeof line>;

const header = z.object({ format: z.literal(2), service: z.string() });
export type Header = z.infer<typeof header>;

export function parseTrace(text: string): { header: Header; lines: Line[] } {
  const [first, ...rest] = text
    .trim()
    .split("\n")
    .map((each) => JSON.parse(each));
  return { header: header.parse(first), lines: rest.map((each) => line.parse(each)) };
}

export const parseJson = (text: string): Json => json.parse(JSON.parse(text));
