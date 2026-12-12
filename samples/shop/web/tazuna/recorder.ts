import { Hono } from "hono";
import { z } from "zod";
import type { Mailer } from "../src/server/orders/index.ts";
import { type PaymentGateway, webhookEvent } from "../src/server/payments/index.ts";
import type { Clock } from "../src/server/platform/clock.ts";
import type { Env } from "../src/server/platform/http.ts";
import type { DomainEvent, Message } from "../src/server/platform/outbox.ts";
import type { Service, ServiceName } from "../src/server/platform/service.ts";
import {
  callers,
  gatewayResponse,
  type IdOf,
  mappings,
  type RequestOp,
  type ServiceMapping,
  specMail,
  webhookRoute,
} from "./mapping.ts";
import { type Header, type Json, type Line, parseJson, type Response, variant } from "./trace.ts";

export class Recorder {
  readonly header: Header;
  readonly lines: Line[] = [];
  readonly mapping: ServiceMapping;
  readonly #clock: Clock;
  #time: number;
  readonly #made = new Set<string>();
  #queue: Promise<unknown> = Promise.resolve();

  constructor(service: ServiceName, clock: Clock) {
    this.header = { format: 1, service };
    this.mapping = mappings[service];
    this.#clock = clock;
    this.#time = clock.now();
  }

  readonly id: IdOf = (id) => (this.#made.has(id) ? { fresh: id } : id);

  write(line: Line): void {
    this.lines.push(line);
  }

  /** The time that passed since the last clock line, which is the only line that moves the service's time. */
  writeClock(): void {
    const now = this.#clock.now();
    this.write({ in: "clock", advance: now - this.#time });
    this.#time = now;
  }

  writePublished(event: DomainEvent): void {
    const { makes, value } = this.mapping.publication(event);
    for (const id of makes) this.#made.add(id);
    this.write({ out: "event", value: value(this.id) });
  }

  input<T>(work: () => Promise<T>): Promise<T> {
    const run = this.#queue.then(work);
    this.#queue = run.catch(() => {});
    return run;
  }

  jsonl(): string {
    return [this.header, ...this.lines].map((line) => `${JSON.stringify(line)}\n`).join("");
  }
}

const validationFailure = z.object({
  type: z.literal("validation_failed"),
  errors: z.array(z.object({ path: z.string() })),
});

const problemType = z.object({ type: z.string() });

function specResponse(op: RequestOp, status: number, body: Json): Response {
  if (status === 401 || status === 403) return { outcome: "invalid", cause: "callers" };
  const invalid = validationFailure.safeParse(body);
  if (status === 400 && invalid.success) {
    const paths = invalid.data.errors.map((error) => error.path);
    const rules = (op.kind === "command" ? (op.rules ?? []) : [])
      .filter(([pattern]) => paths.some((path) => pattern.test(path)))
      .map(([, rule]) => rule);
    return { outcome: "invalid", cause: "rules", rules };
  }
  if (op.kind === "query") return { outcome: "resolved", result: op.result(status, body) };
  if (status < 300) return { outcome: "accepted" };
  const problem = problemType.safeParse(body);
  const rejection = problem.success ? op.rejections?.[problem.data.type] : undefined;
  if (rejection) return { outcome: "rejected", rejection: variant(rejection) };
  throw new Error(`${op.name}: no spec response for ${status} ${JSON.stringify(body)}`);
}

export function recordService(service: Service, recorder: Recorder): Service {
  const { mapping } = recorder;
  const prefix = `/api/${service.name}`;
  let seen = service.outbox.after(0).at(-1)?.id ?? 0;

  function published() {
    for (const message of service.outbox.after(seen)) {
      seen = message.id;
      recorder.writePublished(message);
    }
  }

  const routes = mapping.requests.map((op) => ({
    op,
    method: op.route.method,
    pattern: new URLPattern({ pathname: prefix + op.route.path }),
  }));
  const webhook = service.name === webhookRoute.service ? prefix + webhookRoute.path : undefined;

  const recorded = new Hono<Env>()
    .use(async (c, next) => {
      if (c.req.method === webhookRoute.method && c.req.path === webhook) {
        return recorder.input(async () => {
          const event = webhookEvent.safeParse(JSON.parse(await c.req.text()));
          if (!event.success) return next();
          recorder.write(gatewayResponse(event.data));
          await next();
          published();
        });
      }
      const route = routes.find(
        ({ method, pattern }) => method === c.req.method && pattern.test({ pathname: c.req.path }),
      );
      const role = c.var.role;
      if (!route || !role) return next();
      await recorder.input(async () => {
        const text = c.req.method === "GET" ? "" : await c.req.text();
        const body = text ? parseJson(text) : null;
        if (route.op.kind === "command" && route.op.unparsed?.(body)) return next();
        const params = route.pattern.exec({ pathname: c.req.path })?.pathname.groups ?? {};
        const payload = route.op.payload({ params, query: new URL(c.req.url).searchParams, body }, recorder.id);
        const to = c.var.requestId;
        recorder.write({ in: "request", id: to, name: route.op.name, caller: variant(callers[role]), payload });
        await next();
        const sent = await c.res.clone().text();
        recorder.write({ out: "response", to, ...specResponse(route.op, c.res.status, sent ? parseJson(sent) : null) });
        published();
      });
    })
    .route("/", service.routes);

  const unmapped = service.subscribes.filter((type) => !mapping.inbound.some((entry) => entry.type === type));
  if (unmapped.length > 0)
    throw new Error(`${service.name} consumes ${unmapped.join()}, which the mapping does not know`);
  const specSubscriptions = mapping.inbound.map((entry) => entry.type);

  return {
    ...service,
    routes: recorded,
    subscribes: specSubscriptions,
    async handle(message: Message) {
      const inbound = mapping.inbound.find((entry) => entry.type === message.type);
      if (!inbound) throw new Error(`${service.name} got ${message.type}, which it does not subscribe to`);
      await recorder.input(async () => {
        const value = variant(inbound.variant, inbound.toSpec(message.payload, recorder.id));
        recorder.write({ in: "event", declaredBy: inbound.declaredBy, name: inbound.topic, value });
        await service.handle(message);
        published();
      });
    },
    wake: () =>
      recorder.input(async () => {
        recorder.writeClock();
        return service.wake();
      }),
    run: (job) =>
      recorder.input(async () => {
        const timer = mapping.timers[job.timer];
        if (!timer) throw new Error(`${service.name} ran a ${job.timer} job, which the mapping does not know`);
        recorder.write({ in: "timer", machine: timer.machine, key: timer.key(job.key, recorder.id) });
        await service.run(job);
        published();
      }),
  };
}

export function recordMailer(mailer: Mailer, recorder: Recorder): Mailer {
  let sent = 0;
  return {
    send(mail) {
      recorder.write({
        out: "request",
        external: "mailer",
        name: "send",
        id: `mail-${++sent}`,
        payload: specMail(mail, recorder.id),
      });
      return mailer.send(mail);
    },
  };
}

export function recordGateway(gateway: PaymentGateway, recorder: Recorder): PaymentGateway {
  const out = (name: string, id: string, payload: Json) =>
    recorder.write({ out: "request", external: "payment_gateway", name, id, payload });
  return {
    createCharge(request) {
      out(
        "charge",
        request.reference,
        variant("Charge", { order: recorder.id(request.orderId), amount: request.amount }),
      );
      return gateway.createCharge(request);
    },
    createRefund(request) {
      out("refund", request.reference, variant("Refund", { transaction: request.transaction, amount: request.amount }));
      return gateway.createRefund(request);
    },
  };
}
