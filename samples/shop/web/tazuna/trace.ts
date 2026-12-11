import { z } from "zod";

export type Json = string | number | boolean | null | Json[] | { [key: string]: Json };
const json: z.ZodType<Json> = z.json();

/** A value of one of the spec's custom types: its variant's name in `tag`, and the variant's fields. */
const tagged = z.object({ tag: z.string() }).catchall(json);
export type Tagged = z.infer<typeof tagged>;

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

const time = z.number();

const externalResponse = z.union([z.object({ ok: json }), z.object({ error: tagged })]);
export type ExternalResponse = z.infer<typeof externalResponse>;

const inLine = z.union([
  z.object({ in: z.literal("request"), time, id: z.string(), name: z.string(), caller: tagged, payload: json }),
  z.object({ in: z.literal("event"), time, name: z.string(), value: tagged }),
  z.object({ in: z.literal("response"), time, to: z.string() }).and(externalResponse),
  z.object({ in: z.literal("clock"), time, machine: z.string(), key: json }),
  z.object({ in: z.literal("clock"), time }),
]);

const outLine = z.union([
  z.object({ out: z.literal("response"), time, to: z.string() }).and(response),
  z.object({ out: z.literal("event"), time, value: tagged }),
  z.object({ out: z.literal("request"), time, external: z.string(), name: z.string(), id: z.string(), payload: json }),
]);

const line = z.union([inLine, outLine]);
export type Line = z.infer<typeof line>;
export type InLine = z.infer<typeof inLine>;
export type OutLine = z.infer<typeof outLine>;

/** A line as the recorder writes it, before it stamps the line with the clock's time. */
export type Untimed<L extends Line> = L extends unknown ? Omit<L, "time"> : never;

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
