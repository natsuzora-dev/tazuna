import { Hono } from "hono";
import { z } from "zod";
import type { Mailer } from "../src/server/orders/index.ts";
import {
  type PaymentGateway,
  signatureHeader,
  verifySignature,
  webhookEvent,
  webhookPath,
} from "../src/server/payments/index.ts";
import type { Clock } from "../src/server/platform/clock.ts";
import type { Env } from "../src/server/platform/http.ts";
import type { DomainEvent, Message } from "../src/server/platform/outbox.ts";
import type { Service, ServiceName } from "../src/server/platform/service.ts";
import {
  type Command,
  callers,
  charge,
  hears,
  mail,
  publishedAs,
  type Query,
  refund,
  reply,
  routes,
  senders,
  timers,
  typesOn,
  type Writer,
} from "./mapping.ts";
import { type Header, type Json, type Line, parseJson, type Response, type TraceMessage, variant } from "./trace.ts";

/** Writes the trace of one service. */
export class Recorder {
  readonly lines: Line[] = [];
  /** The ids that the service made, in their order. */
  readonly made: string[] = [];
  readonly service: ServiceName;
  readonly #clock: Clock;
  readonly #start: number;
  #time: number;
  readonly #sent = new Set<string>();
  #last: Promise<unknown> = Promise.resolve();

  constructor(service: ServiceName, clock: Clock) {
    this.service = service;
    this.#clock = clock;
    this.#start = clock.now();
    this.#time = this.#start;
  }

  readonly writer: Writer = {
    id: (id) => (this.made.includes(id) ? { made: id } : id),
    time: (time) => time - this.#start,
  };

  /**
   * Runs `work` once all earlier work is done, so that the `out` lines of one input never stand below another. Only a
   * clock line moves the time of a trace, so the time that went by is written first.
   */
  oneAtATime<T>(work: () => T | Promise<T>): Promise<T> {
    const run = this.#last.then(() => {
      const now = this.#clock.now();
      if (now > this.#time) this.write({ in: "clock", advance: now - this.#time });
      this.#time = now;
      return work();
    });
    this.#last = run.catch(() => {});
    return run;
  }

  write(line: Line): void {
    this.lines.push(line);
  }

  /** Someone sent this message. It may reach the service later, more than once, or never. */
  writeSent(message: TraceMessage, sentAt: number): void {
    if (this.#sent.has(message.id)) return;
    this.#sent.add(message.id);
    const by = senders[message.topic];
    if (!by) throw new Error(`the mapping does not know who sends on ${message.topic}`);
    this.write({ in: "sent", by, ago: Math.max(0, this.#time - sentAt), messages: [message] });
  }

  /** The message reaches the service. A second arrival of the same message is a copy. */
  writeArrival(message: TraceMessage, sentAt: number): void {
    this.writeSent(message, sentAt);
    this.write({ in: "arrival", of: message.id });
  }

  writeEvent(event: DomainEvent): void {
    const { event: own, message, makes } = publishedAs(event);
    this.made.push(...(makes?.(event.payload) ?? []));
    this.write({ out: "event", value: own(event.payload, this.writer) });
    if (message) this.write({ out: "message", topic: message.topic, value: message.value(event.payload, this.writer) });
  }

  /** The message that another service's event carries, as this service's trace writes it. */
  message(event: Message): TraceMessage | undefined {
    const { message } = publishedAs(event);
    if (!message || !hears[this.service].includes(message.topic)) return undefined;
    const { topic, value } = message;
    return { id: `${senders[topic]}-${event.id}`, topic, value: value(event.payload, this.writer) };
  }

  jsonl(): Promise<string> {
    const header: Header = { format: 2, service: this.service };
    return this.oneAtATime(() => [header, ...this.lines].map((line) => `${JSON.stringify(line)}\n`).join(""));
  }
}

const invalid = z.object({
  type: z.literal("validation_failed"),
  errors: z.array(z.object({ path: z.string() })),
});
const problem = z.object({ type: z.string() });

function responseOf(route: Command | Query, status: number, body: Json): Response {
  if (status === 401 || status === 403) return { outcome: "invalid", cause: "callers" };
  if (route.kind === "query") return { outcome: "resolved", result: route.result(status, body) };
  if (status < 300) return { outcome: "accepted" };
  const failure = invalid.safeParse(body);
  if (failure.success) {
    const broken = ([path]: [RegExp, string]) => failure.data.errors.some((error) => path.test(error.path));
    return { outcome: "invalid", cause: "rules", rules: route.rules.filter(broken).map(([, rule]) => rule) };
  }
  const refusal = route.refusals[problem.parse(body).type];
  if (!refusal) throw new Error(`${route.name}: the mapping does not know the answer ${JSON.stringify(body)}`);
  return { outcome: "rejected", rejection: variant(refusal) };
}

/**
 * The same service, with each of its inputs and outputs written down. `tellOthers` gets each event that it publishes,
 * because a message is in the trace of the service that hears it from the moment it is sent.
 */
export function recordService(
  service: Service,
  {
    recorder,
    webhookSecret,
    tellOthers,
  }: { recorder: Recorder; webhookSecret: string; tellOthers: (event: Message) => void },
): Service {
  let lastSeen = 0;

  async function input<T>(work: () => Promise<T>): Promise<T> {
    const result = await work();
    for (const event of service.outbox.after(lastSeen)) {
      lastSeen = event.id;
      recorder.writeEvent(event);
      tellOthers(event);
    }
    return result;
  }

  const prefix = `/api/${service.name}`;
  const patterns = routes[service.name].map((route) => ({
    route,
    pattern: new URLPattern({ pathname: prefix + route.path }),
  }));

  const recorded = new Hono<Env>()
    .post(webhookPath, async (c, next) => {
      const body = await c.req.text();
      if (!verifySignature(body, c.req.header(signatureHeader), webhookSecret)) return next();
      const event = webhookEvent.safeParse(JSON.parse(body));
      if (!event.success) return next();
      await recorder.oneAtATime(() =>
        input(async () => {
          recorder.writeArrival(reply(event.data, recorder.writer), event.data.createdAt);
          await next();
        }),
      );
    })
    .use(async (c, next) => {
      const { role, requestId: id } = c.var;
      const pathname = c.req.path;
      const found = patterns.find(({ route, pattern }) => route.method === c.req.method && pattern.test({ pathname }));
      if (!found || !role) return next();
      const { route, pattern } = found;
      const text = route.method === "GET" ? "" : await c.req.text();
      const body = text ? parseJson(text) : null;
      if (route.kind === "command" && route.isLeftOut?.(body)) return next();
      const params = pattern.exec({ pathname })?.pathname.groups ?? {};
      await recorder.oneAtATime(() =>
        input(async () => {
          const payload = route.payload({ params, body }, recorder.writer);
          recorder.write({ in: route.kind, name: route.name, id, caller: variant(callers[role]), payload });
          await next();
          const answer = await c.res.clone().text();
          const response = responseOf(route, c.res.status, answer ? parseJson(answer) : null);
          recorder.write({ out: "response", to: id, ...response });
        }),
      );
    })
    .route("/", service.routes);

  return {
    ...service,
    routes: recorded,
    // The spec's service hears every message of a topic, also those that the program has no use for.
    subscribes: hears[service.name].flatMap(typesOn),
    handle: (event) =>
      recorder.oneAtATime(() =>
        input(async () => {
          const message = recorder.message(event);
          if (!message) throw new Error(`${service.name} does not hear ${event.type}`);
          recorder.writeArrival(message, event.occurredAt);
          await service.handle(event);
        }),
      ),
    wake: () => recorder.oneAtATime(() => service.wake()),
    run: (job) =>
      recorder.oneAtATime(() =>
        input(async () => {
          const name = timers[job.timer];
          if (!name) throw new Error(`the mapping does not know the timer ${job.timer}`);
          recorder.write({ in: "timer", name, key: recorder.writer.id(job.key) });
          await service.run(job);
        }),
      ),
  };
}

export function recordMailer(mailer: Mailer, recorder: Recorder): Mailer {
  return {
    send(sent) {
      recorder.write({ out: "message", topic: "mails", value: mail(sent, recorder.writer) });
      return mailer.send(sent);
    },
  };
}

export function recordGateway(gateway: PaymentGateway, recorder: Recorder): PaymentGateway {
  const write = (value: ReturnType<typeof charge>) =>
    recorder.write({ out: "message", topic: "gateway_requests", value });
  return {
    createCharge(request) {
      write(charge(request, recorder.writer));
      return gateway.createCharge(request);
    },
    createRefund(request) {
      write(refund(request, recorder.writer));
      return gateway.createRefund(request);
    },
  };
}
