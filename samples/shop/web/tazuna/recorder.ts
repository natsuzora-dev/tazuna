import { Hono } from "hono";
import type { Mailer } from "../src/server/orders/index.ts";
import type { PaymentGateway, WebhookEvent } from "../src/server/payments/index.ts";
import type { Clock } from "../src/server/platform/clock.ts";
import type { Env } from "../src/server/platform/http.ts";
import type { Message } from "../src/server/platform/outbox.ts";
import type { Service } from "../src/server/platform/service.ts";
import {
  callers,
  gatewayAnswer,
  type IdOf,
  mappings,
  type RequestOp,
  type ServiceMapping,
  specMail,
  webhookRoute,
} from "./mapping.ts";

export type Line = Record<string, unknown>;

export class Recorder {
  readonly lines: Line[];
  readonly mapping: ServiceMapping;
  readonly #clock: Clock;
  readonly #made = new Set<string>();
  #queue: Promise<unknown> = Promise.resolve();

  constructor(service: string, clock: Clock) {
    this.lines = [{ service, trace: 1 }];
    const mapping = mappings[service];
    if (!mapping) throw new Error(`no mapping for service ${service}`);
    this.mapping = mapping;
    this.#clock = clock;
  }

  readonly id: IdOf = (id) => (this.#made.has(id) ? { fresh: id } : id);

  made(type: string, payload: unknown): void {
    for (const id of this.mapping.makes(type, payload)) this.#made.add(id);
  }

  write(line: Line): void {
    this.lines.push({ ...line, time: this.#clock.now() });
  }

  input<T>(work: () => Promise<T>): Promise<T> {
    const run = this.#queue.then(work);
    this.#queue = run.catch(() => {});
    return run;
  }
}

type Body = { type?: string; errors?: { path: string }[] } | undefined;

const invalidPaths = (status: number, body: Body) =>
  status === 400 && body?.type === "validation_failed" ? (body.errors ?? []).map((error) => error.path) : [];

function specAnswer(op: RequestOp, status: number, body: Body): Line {
  if (status === 401 || status === 403) return { outcome: "invalid", cause: "callers" };
  const paths = invalidPaths(status, body);
  if (paths.length > 0) {
    const rules = (op.rules ?? [])
      .filter(([pattern]) => paths.some((path) => pattern.test(path)))
      .map(([, rule]) => rule);
    return { outcome: "invalid", cause: "rules", rules };
  }
  if (op.output) return { outcome: "answered", output: op.output(status, body) };
  if (status < 300) return { outcome: "accepted" };
  const rejection = body?.type && op.rejections?.[body.type];
  if (rejection) return { outcome: "rejected", rejection: { tag: rejection } };
  throw new Error(`${op.name}: no spec answer for ${status} ${JSON.stringify(body)}`);
}

export function recordService(service: Service, recorder: Recorder): Service {
  const { mapping } = recorder;
  const prefix = `/api/${service.name}`;
  let seen = service.outbox.after(0).at(-1)?.id ?? 0;

  function published() {
    for (const message of service.outbox.after(seen)) {
      seen = message.id;
      const event = mapping.events[message.type];
      if (!event) throw new Error(`${service.name} published ${message.type}, which the mapping does not know`);
      recorder.made(message.type, message.payload);
      recorder.write({ out: "event", value: event(message.payload, recorder.id) });
    }
  }

  const routes = mapping.requests.flatMap((op) =>
    op.route ? [{ op, method: op.route.method, pattern: new URLPattern({ pathname: prefix + op.route.path }) }] : [],
  );
  const webhook = service.name === webhookRoute.service ? prefix + webhookRoute.path : undefined;

  const recorded = new Hono<Env>()
    .use(async (c, next) => {
      if (c.req.method === webhookRoute.method && c.req.path === webhook) {
        return recorder.input(async () => {
          recorder.write(gatewayAnswer(JSON.parse(await c.req.text()) as WebhookEvent));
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
        const params = route.pattern.exec({ pathname: c.req.path })?.pathname.groups ?? {};
        const text = c.req.method === "GET" ? "" : await c.req.text();
        const input = route.op.input?.(
          {
            params: params as Record<string, string>,
            query: new URL(c.req.url).searchParams,
            body: text ? JSON.parse(text) : undefined,
          },
          recorder.id,
        );
        const to = c.var.requestId;
        const start = recorder.lines.length;
        recorder.write({ in: "request", id: to, name: route.op.name, caller: { tag: callers[role] }, input });
        await next();
        const answer = await c.res.clone().text();
        const body: Body = answer ? JSON.parse(answer) : undefined;
        const syntax = route.op.syntax ?? [];
        if (invalidPaths(c.res.status, body).some((path) => syntax.some((pattern) => pattern.test(path)))) {
          recorder.lines.splice(start);
          return;
        }
        recorder.write({ out: "answer", to, ...specAnswer(route.op, c.res.status, body) });
        published();
      });
    })
    .route("/", service.routes);

  const unmapped = service.subscribes.filter((type) => !mapping.inbound.some((entry) => entry.type === type));
  if (unmapped.length > 0)
    throw new Error(`${service.name} consumes ${unmapped.join()}, which the mapping does not know`);

  return {
    ...service,
    routes: recorded,
    subscribes: mapping.inbound.map((entry) => entry.type),
    async handle(message: Message) {
      const inbound = mapping.inbound.find((entry) => entry.type === message.type);
      if (!inbound) return service.handle(message);
      await recorder.input(async () => {
        const value = inbound.toSpec(message.payload, recorder.id);
        recorder.write({ in: "event", name: inbound.source, value });
        await service.handle(message);
        published();
      });
    },
    wake: () =>
      recorder.input(async () => {
        recorder.write({ in: "clock" });
        return service.wake();
      }),
    run: (job) =>
      recorder.input(async () => {
        const timer = mapping.timers[job.timer];
        if (!timer) throw new Error(`${service.name} ran a ${job.timer} job, which the mapping does not know`);
        recorder.write({ in: "clock", machine: timer.machine, key: timer.key(job.key, recorder.id) });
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
        input: specMail(mail, recorder.id),
      });
      return mailer.send(mail);
    },
  };
}

export function recordGateway(gateway: PaymentGateway, recorder: Recorder): PaymentGateway {
  const out = (name: string, id: string, input: Line) =>
    recorder.write({ out: "request", external: "payment gateway", name, id, input });
  return {
    createCharge(request) {
      out("charge", request.reference, { tag: "Charge", order: recorder.id(request.orderId), amount: request.amount });
      return gateway.createCharge(request);
    },
    createRefund(request) {
      out("refund", request.reference, { tag: "Refund", transaction: request.transaction, amount: request.amount });
      return gateway.createRefund(request);
    },
  };
}
