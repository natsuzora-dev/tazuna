import { mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { z } from "zod";
import { postWebhook } from "../src/server/fakes/webhook.ts";
import type { PaymentGateway } from "../src/server/payments/index.ts";
import { ManualClock } from "../src/server/platform/clock.ts";
import { type ServiceName, serviceNames } from "../src/server/platform/service.ts";
import { roles } from "../src/server/platform/session.ts";
import { signIns } from "../src/server/testing.ts";
import { callers, eventOf, reply, routes, timers, webhookOf } from "./mapping.ts";
import { recordedShop, webhookSecret } from "./recorded-shop.ts";
import type { Recorder } from "./recorder.ts";
import { type Json, type Line, parseTrace, type TraceMessage, variantOf } from "./trace.ts";

const silentGateway: PaymentGateway = { createCharge: async () => {}, createRefund: async () => {} };

const made = z.strictObject({ made: z.string() });

/** The ids in a value that the service made. */
function madeIn(value: Json): string[] {
  const id = made.safeParse(value);
  if (id.success) return [id.data.made];
  return typeof value === "object" && value !== null ? Object.values(value).flatMap(madeIn) : [];
}

/** Gives the inputs of a trace to a service of the program, and returns what the recorder wrote. */
async function replay(lines: Line[], name: ServiceName): Promise<Recorder> {
  const clock = new ManualClock(Date.UTC(2026, 0, 1));
  const { shop, recorded } = recordedShop({ names: [name], clock, gateway: silentGateway });
  const entry = recorded.get(name);
  if (!entry) throw new Error(`no service ${name}`);
  const { service, recorder } = entry;
  const signIn = signIns(shop.app);

  // The program makes ids of its own, in the same order as the trace.
  const madeInTrace: string[] = [];
  const withOwnIds = (value: Json): Json => {
    const id = made.safeParse(value);
    if (id.success) return recorder.made[madeInTrace.indexOf(id.data.made)] ?? id.data.made;
    if (Array.isArray(value)) return value.map(withOwnIds);
    if (typeof value !== "object" || value === null) return value;
    return Object.fromEntries(Object.entries(value).map(([key, each]) => [key, withOwnIds(each)]));
  };

  async function ask(line: Extract<Line, { in: "command" | "query" }>) {
    const route = routes[name].find((each) => each.name === line.name);
    const role = roles.find((each) => callers[each] === variantOf(line.caller)[0]);
    if (!route || !role) throw new Error(`the mapping does not know ${JSON.stringify(line)}`);
    const { params = {}, body } = route.request(withOwnIds(line.payload));
    const path = route.path.replace(":id", encodeURIComponent(params.id ?? ""));
    await shop.app.request(`/api/${name}${path}`, {
      method: route.method,
      headers: { cookie: await signIn(role), "content-type": "application/json" },
      body: body === undefined ? undefined : JSON.stringify(body),
    });
  }

  /** What delivers each message that was sent, as often as the trace wants. */
  const deliveries = new Map<string, () => Promise<unknown>>();

  async function send({ id, topic, value }: TraceMessage, sentAt: number) {
    const own = withOwnIds(value);
    let message: TraceMessage | undefined;
    if (topic === "gateway_replies") {
      const event = { id, createdAt: sentAt, ...webhookOf(own) };
      message = reply(event, recorder.writer);
      deliveries.set(id, () => postWebhook(shop.app, event, webhookSecret));
    } else {
      const event = { id: deliveries.size + 1, occurredAt: sentAt, ...eventOf(own) };
      message = recorder.message(event);
      deliveries.set(id, () => service.handle(event));
    }
    await recorder.oneAtATime(() => message && recorder.writeSent(message, sentAt));
  }

  for (const line of lines) {
    if ("out" in line) {
      for (const id of madeIn(line)) if (!madeInTrace.includes(id)) madeInTrace.push(id);
      continue;
    }
    switch (line.in) {
      case "command":
      case "query":
        await ask(line);
        break;
      case "sent":
        for (const message of line.messages) await send(message, clock.now() - line.ago);
        break;
      case "arrival":
        await deliveries.get(line.of)?.();
        break;
      case "clock":
        clock.advance(line.advance);
        await service.wake();
        break;
      case "timer": {
        const key = withOwnIds(line.key);
        const due = (await service.wake()).find((job) => timers[job.timer] === line.name && job.key === key);
        if (!due) throw new Error(`nothing is due for ${JSON.stringify(line)}`);
        await service.run(due);
        break;
      }
    }
  }
  return recorder;
}

const [from, to] = process.argv.slice(2);
if (!from || !to) throw new Error("usage: node tazuna/replay.ts <traces to replay> <directory to write>");
rmSync(to, { recursive: true, force: true });
for (const file of readdirSync(from, { recursive: true, encoding: "utf8" })) {
  if (!file.endsWith(".jsonl")) continue;
  const { header, lines } = parseTrace(readFileSync(join(from, file), "utf8"));
  const recorder = await replay(lines, z.enum(serviceNames).parse(header.service));
  mkdirSync(dirname(join(to, file)), { recursive: true });
  writeFileSync(join(to, file), await recorder.jsonl());
}
