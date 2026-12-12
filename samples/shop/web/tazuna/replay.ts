import { mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, relative } from "node:path";
import { z } from "zod";
import { postWebhook } from "../src/server/fakes/webhook.ts";
import { ManualClock } from "../src/server/platform/clock.ts";
import { type ServiceName, serviceNames } from "../src/server/platform/service.ts";
import { signIns } from "../src/server/testing.ts";
import { gatewayWebhook, roleOf } from "./mapping.ts";
import { recordedShop, webhookSecret } from "./recorded-shop.ts";
import type { Recorder } from "./recorder.ts";
import { type Json, type Line, parseTrace, variantOf } from "./trace.ts";

const start = Date.UTC(2026, 0, 1);

const isFresh = (value: Json): value is { fresh: string } =>
  typeof value === "object" &&
  value !== null &&
  !Array.isArray(value) &&
  Object.keys(value).join() === "fresh" &&
  typeof value.fresh === "string";

const freshIn = (value: Json): string[] =>
  isFresh(value)
    ? [value.fresh]
    : typeof value === "object" && value !== null
      ? (Array.isArray(value) ? value : Object.values(value)).flatMap(freshIn)
      : [];

const namesShown = (lines: Line[]): string[] => [
  ...new Set(
    lines.flatMap((line) => ("out" in line ? [...(line.out === "request" ? [line.id] : []), ...freshIn(line)] : [])),
  ),
];

/**
 * The service's name for each name a spec trace's out lines show (fresh ids and request ids). The spec and the
 * service make the same things in the same order, each under its own names, so the n-th name of one is the n-th of
 * the other. A name the service has not made, as when a broken service skips a request, stays the spec's: the replay
 * goes on, and verify reports the difference.
 */
function ownNames(spec: Line[], own: Line[]): Map<string, string> {
  const shown = namesShown(own);
  return new Map(
    namesShown(spec).flatMap((name, n): [string, string][] => {
      const ownName = shown[n];
      return ownName === undefined ? [] : [[name, ownName]];
    }),
  );
}

async function replay(lines: Line[], service: ServiceName): Promise<Recorder> {
  const clock = new ManualClock(start);
  const { shop, recorded } = recordedShop({ names: [service], clock });
  const entry = recorded.get(service);
  if (!entry) throw new Error(`unknown service ${service}`);
  const { service: target, recorder } = entry;
  const { mapping } = recorder;

  const ours = (before: Line[], value: Json): Json => {
    const names = ownNames(before, recorder.lines);
    const go = (v: Json): Json => {
      if (isFresh(v)) return names.get(v.fresh) ?? v.fresh;
      return Array.isArray(v)
        ? v.map(go)
        : typeof v === "object" && v !== null
          ? Object.fromEntries(Object.entries(v).map(([k, x]) => [k, go(x)]))
          : v;
    };
    return go(value);
  };

  const signIn = signIns(shop.app);

  for (const [index, line] of lines.entries()) {
    if (!("in" in line)) continue;
    const before = lines.slice(0, index);
    const written = recorder.lines.length;
    switch (line.in) {
      case "request": {
        const op = mapping.requests.find((request) => request.name === line.name);
        if (!op) throw new Error(`${service} has no request ${line.name}`);
        const { params = {}, query, body } = op.request(ours(before, line.payload));
        const path = op.route.path.replace(/:(\w+)/g, (_, name) => encodeURIComponent(params[name] ?? ""));
        const search = query ? `?${new URLSearchParams(query)}` : "";
        const headers: Record<string, string> = { cookie: await signIn(roleOf(variantOf(line.caller)[0])) };
        if (body !== undefined) headers["content-type"] = "application/json";
        await shop.app.request(`/api/${service}${path}${search}`, {
          method: op.route.method,
          headers,
          body: body === undefined ? undefined : JSON.stringify(body),
        });
        break;
      }
      case "event": {
        const [name, fields] = variantOf(line.value);
        const inbound = mapping.inbound.find(
          (entry) => entry.declaredBy === line.declaredBy && entry.topic === line.name && entry.variant === name,
        );
        if (!inbound) throw new Error(`${service} has no inbound event ${line.declaredBy}.${line.name} ${name}`);
        await target.handle({ id: index, type: inbound.type, payload: inbound.fromSpec(ours(before, fields)) });
        break;
      }
      case "response": {
        const to = ownNames(before, recorder.lines).get(line.to) ?? line.to;
        const request = before.find((out) => "out" in out && out.out === "request" && out.id === line.to);
        if (request && "external" in request && request.external === "payment_gateway") {
          await postWebhook(shop.app, gatewayWebhook(request.name, line, to), webhookSecret);
        } else {
          await recorder.input(async () => recorder.write({ ...line, to }));
        }
        break;
      }
      case "clock": {
        clock.advance(line.advance);
        await target.wake();
        break;
      }
      case "timer": {
        const timer = Object.entries(mapping.timers).find(([, entry]) => entry.machine === line.machine);
        if (!timer) throw new Error(`${service} has no timer ${line.machine}`);
        await target.run({ timer: timer[0], key: z.string().parse(ours(before, line.key)) });
        break;
      }
    }
    if (!recorder.lines.slice(written).some((recorded) => "in" in recorded)) {
      throw new Error(`${service} recorded no in line for ${JSON.stringify(line)}`);
    }
  }
  return recorder;
}

function* traces(dir: string): Generator<string> {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const path = join(dir, entry.name);
    if (entry.isDirectory()) yield* traces(path);
    else if (entry.name.endsWith(".jsonl")) yield path;
  }
}

const [from, to] = process.argv.slice(2);
if (!from || !to) throw new Error("usage: node tazuna/replay.ts <traces to replay> <directory to write>");
rmSync(to, { recursive: true, force: true });
for (const file of traces(from)) {
  const { header, lines } = parseTrace(readFileSync(file, "utf8"));
  const out = join(to, relative(from, file));
  mkdirSync(dirname(out), { recursive: true });
  const recorder = await replay(lines, z.enum(serviceNames).parse(header.service)).catch((error) => {
    throw new Error(`${file}: ${error.message}`, { cause: error });
  });
  writeFileSync(out, recorder.jsonl());
}
