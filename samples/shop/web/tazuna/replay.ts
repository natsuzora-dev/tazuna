// Feeds the `in` lines of each spec trace under a directory (search's inputs or the scenarios' snapshots) to the
// service the trace names, and writes the service's own trace of the run under another directory, for `verify`.
// Usage: node tazuna/replay.ts <traces to replay> <directory to write>

import { mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, relative } from "node:path";
import { postWebhook } from "../src/server/fakes/webhook.ts";
import { ManualClock } from "../src/server/platform/clock.ts";
import { gatewayWebhook } from "./mapping.ts";
import { recordedShop, webhookSecret } from "./recorded-shop.ts";
import type { Line } from "./recorder.ts";

// biome-ignore lint/suspicious/noExplicitAny: trace lines are untyped JSON
type Json = any;

const roles: Record<string, "customer" | "staff"> = { Customer: "customer", Staff: "staff" };

// The service runs on a clock of its own, which starts at a real date; a spec trace counts time from 0.
const start = Date.UTC(2026, 0, 1);

async function replay(lines: Json[], service: string): Promise<Line[]> {
  const clock = new ManualClock(start);
  const { shop, services, recorders } = recordedShop({ names: [service], clock });
  const recorder = recorders.get(service);
  const [target] = services;
  if (!recorder || !target) throw new Error(`unknown service ${service}`);
  const { mapping } = recorder;

  // The fresh ids and request ids a run's out lines show, in order. A spec trace names them id1, r1, ...; the service
  // names the same things in the same order its own way, so the n-th name of one is the n-th of the other. An id from
  // outside is a plain string in both and stays as it is.
  const isFresh = (v: Json) => v && typeof v === "object" && !Array.isArray(v) && Object.keys(v).join() === "fresh";
  const freshIn = (v: Json): string[] =>
    isFresh(v)
      ? [v.fresh]
      : v && typeof v === "object"
        ? (Array.isArray(v) ? v : Object.values(v)).flatMap(freshIn)
        : [];
  const shown = (trace: Json[]) => [
    ...new Set(
      trace.flatMap((line) => (line.out ? [...(line.out === "request" ? [line.id] : []), ...freshIn(line)] : [])),
    ),
  ];
  // The spec's value with each fresh id the service's name for it: `{ fresh }` kept for a trace line, bare for the app.
  const rename = (spec: Json[], value: Json, keep: boolean): Json => {
    const specNames = shown(spec);
    const own = shown(recorder.lines);
    const go = (v: Json): Json => {
      if (isFresh(v)) {
        const name = own[specNames.indexOf(v.fresh)] ?? v.fresh;
        return keep ? { fresh: name } : name;
      }
      return Array.isArray(v)
        ? v.map(go)
        : v && typeof v === "object"
          ? Object.fromEntries(Object.entries(v).map(([k, x]) => [k, go(x)]))
          : v;
    };
    return go(value);
  };
  const ours = (spec: Json[], value: Json): Json => rename(spec, value, false);
  const ourRequest = (spec: Json[], to: string): string => shown(recorder.lines)[shown(spec).indexOf(to)] ?? to;

  const cookies = new Map<string, string>();
  const signIn = async (role: string) => {
    if (!cookies.has(role)) {
      const response = await shop.app.request("/api/session", {
        method: "PUT",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ role }),
      });
      cookies.set(role, (response.headers.get("set-cookie") ?? "").split(";")[0] ?? "");
    }
    return cookies.get(role) ?? "";
  };

  for (const [index, line] of lines.entries()) {
    if (!line.in) continue;
    clock.set(start + line.time);
    const before = lines.slice(0, index);
    const written = recorder.lines.length;
    switch (line.in) {
      case "request": {
        const op = mapping.requests.find((request) => request.name === line.name);
        if (!op) throw new Error(`${service} has no request ${line.name}`);
        const input = ours(before, line.input);
        if (!op.route || !op.request) {
          // The app has no route for a command that only the service runs, so no outside caller can reach it.
          await recorder.input(async () => {
            recorder.write({
              in: "request",
              id: line.id,
              name: line.name,
              caller: line.caller,
              input: rename(before, line.input, true),
            });
            recorder.write({ out: "answer", to: line.id, outcome: "invalid", cause: "callers" });
          });
          break;
        }
        const { params = {}, query, body } = op.request(input);
        const path = op.route.path.replace(/:(\w+)/g, (_, name) => encodeURIComponent(params[name] ?? ""));
        const search = query ? `?${new URLSearchParams(query)}` : "";
        const headers: Record<string, string> = { cookie: await signIn(roles[line.caller.tag] ?? "") };
        if (body !== undefined) headers["content-type"] = "application/json";
        await shop.app.request(`/api/${service}${path}${search}`, {
          method: op.route.method,
          headers,
          body: body === undefined ? undefined : JSON.stringify(body),
        });
        break;
      }
      case "event": {
        const inbound = mapping.inbound.find((entry) => entry.source === line.name && entry.tag === line.value.tag);
        if (!inbound) throw new Error(`${service} has no inbound event ${line.name} ${line.value.tag}`);
        await target.handle({ id: index, type: inbound.type, payload: inbound.fromSpec(ours(before, line.value)) });
        break;
      }
      case "answer": {
        const to = ourRequest(before, line.to);
        const request = before.find((out) => out.out === "request" && out.id === line.to);
        if (request?.external === "payment gateway") {
          await postWebhook(shop.app, gatewayWebhook(request.name, line, to), webhookSecret);
        } else {
          // The shop does not read the mail provider's delivery reports.
          const { in: _, time: __, ...answer } = line;
          await recorder.input(async () => recorder.write({ in: "answer", ...answer, to }));
        }
        break;
      }
      case "clock": {
        if (line.machine === undefined) {
          // The scheduler wakes, which moves the service's time; the trace runs each due job on a line of its own.
          await target.wake();
          break;
        }
        const timer = Object.entries(mapping.timers).find(([, entry]) => entry.machine === line.machine);
        if (!timer) throw new Error(`${service} has no timer ${line.machine}`);
        await target.run({ timer: timer[0], key: ours(before, line.key) });
        break;
      }
    }
    // An input the recorder missed leaves the recorded trace without it, and verify would pass a trace that checks
    // nothing about that input.
    if (!recorder.lines.slice(written).some((recorded) => recorded.in)) {
      throw new Error(`${service} recorded no in line for ${JSON.stringify(line)}`);
    }
  }
  return recorder.lines;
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
  const [header, ...lines] = readFileSync(file, "utf8")
    .trim()
    .split("\n")
    .map((text) => JSON.parse(text));
  const out = join(to, relative(from, file));
  mkdirSync(dirname(out), { recursive: true });
  const trace = await replay(lines, header.service).catch((error) => {
    throw new Error(`${file}: ${error.message}`, { cause: error });
  });
  writeFileSync(out, `${trace.map((line) => JSON.stringify(line)).join("\n")}\n`);
}
