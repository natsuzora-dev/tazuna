import { z } from "zod";

export type Json = string | number | boolean | null | Json[] | { [key: string]: Json };
const json: z.ZodType<Json> = z.json();

/** A spec value's fields, by label. */
export type Fields = Record<string, Json>;

/** A value of one of the spec's custom types: an object whose one key names the variant and holds its fields. */
const tagged = z
  .record(z.string(), z.record(z.string(), json))
  .refine((value) => Object.keys(value).length === 1, "a custom type's value names one variant");
export type Tagged = Record<string, Fields>;

export const variant = (name: string, fields: Fields = {}): Tagged => ({ [name]: fields });

/** The variant's name and its fields. */
export function variantOf(value: Tagged): [string, Fields] {
  const [entry] = Object.entries(value);
  if (!entry) throw new Error("a custom type's value names no variant");
  return entry;
}

/** The fields of a value written as a custom type's. */
export const fieldsOf = (value: Json): Fields => variantOf(tagged.parse(value))[1];

/** An id as a trace writes it: `{ fresh: id }` for an id the service made, the id itself for one from outside. */
export type TraceId = string | { fresh: string };

const response = z.union([
  z.object({ outcome: z.literal("accepted") }),
  z.object({ outcome: z.literal("resolved"), result: json }),
  z.object({ outcome: z.literal("rejected"), rejection: tagged }),
  z.object({ outcome: z.literal("invalid"), cause: z.literal("callers") }),
  z.object({ outcome: z.literal("invalid"), cause: z.literal("rules"), rules: z.array(z.string()) }),
]);
export type Response = z.infer<typeof response>;

const externalResponse = z.union([z.object({ ok: json }), z.object({ error: tagged })]);
export type ExternalResponse = z.infer<typeof externalResponse>;

/** Only a clock line moves the service's time, by `advance` milliseconds, so no other line holds a time. */
const inLine = z.union([
  z.object({ in: z.literal("request"), id: z.string(), name: z.string(), caller: tagged, payload: json }),
  z.object({ in: z.literal("event"), declaredBy: z.string(), name: z.string(), value: tagged }),
  z.object({ in: z.literal("response"), to: z.string() }).and(externalResponse),
  z.object({ in: z.literal("clock"), advance: z.number().int().nonnegative() }),
  z.object({ in: z.literal("timer"), machine: z.string(), key: json }),
]);

const outLine = z.union([
  z.object({ out: z.literal("response"), to: z.string() }).and(response),
  z.object({ out: z.literal("event"), value: tagged }),
  z.object({ out: z.literal("request"), external: z.string(), name: z.string(), id: z.string(), payload: json }),
]);

const line = z.union([inLine, outLine]);
export type Line = z.infer<typeof line>;
export type InLine = z.infer<typeof inLine>;
export type OutLine = z.infer<typeof outLine>;

const header = z.object({ format: z.literal(1), service: z.string() });
export type Header = z.infer<typeof header>;

export function parseTrace(text: string): { header: Header; lines: Line[] } {
  const [first, ...rest] = text
    .trim()
    .split("\n")
    .map((each) => JSON.parse(each));
  return { header: header.parse(first), lines: rest.map((each) => line.parse(each)) };
}

export function parseJson(text: string): Json {
  return json.parse(JSON.parse(text));
}
