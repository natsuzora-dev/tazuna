import { Hono } from "hono";
import { requestId } from "hono/request-id";
import { inventoryService, openInventoryDb } from "./inventory/index.ts";
import { type Mailer, openOrdersDb, ordersService } from "./orders/index.ts";
import { openPaymentsDb, type PaymentGateway, paymentsService } from "./payments/index.ts";
import type { Clock } from "./platform/clock.ts";
import type { Env } from "./platform/http.ts";
import { createRelay } from "./platform/relay.ts";
import type { Service, ServiceName } from "./platform/service.ts";
import { session, sessionRoutes } from "./platform/session.ts";

/** The three services, each on its own database: a file in `dataDir`, or in memory without one. */
export function createServices({
  clock,
  mailer,
  gateway,
  webhookSecret,
  dataDir,
}: {
  clock: Clock;
  mailer: Mailer;
  gateway: PaymentGateway;
  webhookSecret: string;
  dataDir?: string;
}): Record<ServiceName, Service> {
  const file = (name: ServiceName) => (dataDir === undefined ? ":memory:" : `${dataDir}/${name}.db`);
  return {
    orders: ordersService({ db: openOrdersDb(file("orders")), clock, mailer }),
    inventory: inventoryService({ db: openInventoryDb(file("inventory")), clock }),
    payments: paymentsService({ db: openPaymentsDb(file("payments")), clock, gateway, webhookSecret }),
  };
}

export function createShop({
  services,
  clock,
  sessionSecret,
}: {
  services: readonly Service[];
  clock: Clock;
  sessionSecret: string;
}) {
  const relay = createRelay(services, clock);
  const app = new Hono<Env>()
    .use("/api/*", requestId(), session(sessionSecret), async (_c, next) => {
      await next();
      relay.schedule();
    })
    .route("/api/session", sessionRoutes(sessionSecret));
  for (const service of services) app.route(`/api/${service.name}`, service.routes);

  return {
    app,
    async tick() {
      for (const service of services) for (const job of await service.wake()) await service.run(job);
      relay.schedule();
    },
    settled: () => relay.settled(),
  };
}

export type Shop = ReturnType<typeof createShop>;
