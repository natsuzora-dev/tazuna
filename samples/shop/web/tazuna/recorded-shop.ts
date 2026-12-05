import { createShop } from "../src/server/app.ts";
import { LoggingMailer } from "../src/server/fakes/mailer.ts";
import { inventoryService, openInventoryDb } from "../src/server/inventory/index.ts";
import { openOrdersDb, ordersService } from "../src/server/orders/index.ts";
import { openPaymentsDb, type PaymentGateway, paymentsService } from "../src/server/payments/index.ts";
import type { Clock } from "../src/server/platform/clock.ts";
import type { Service } from "../src/server/platform/service.ts";
import type { ServiceName } from "./mapping.ts";
import { Recorder, recordGateway, recordMailer, recordService } from "./recorder.ts";

export const webhookSecret = "trace-webhook-secret";

const noGateway: PaymentGateway = { createCharge: async () => {}, createRefund: async () => {} };

export function recordedShop({
  names,
  clock,
  gateway = noGateway,
}: {
  names: readonly ServiceName[];
  clock: Clock;
  gateway?: PaymentGateway;
}) {
  const build: Record<ServiceName, (recorder: Recorder) => Service> = {
    orders: (recorder) =>
      ordersService({ db: openOrdersDb(), clock, mailer: recordMailer(new LoggingMailer(() => {}), recorder) }),
    inventory: () => inventoryService({ db: openInventoryDb(), clock }),
    payments: (recorder) =>
      paymentsService({ db: openPaymentsDb(), clock, gateway: recordGateway(gateway, recorder), webhookSecret }),
  };
  const recorders = new Map(names.map((name) => [name, new Recorder(name, clock)] as const));
  const services = [...recorders].map(([name, recorder]) => recordService(build[name](recorder), recorder));
  const shop = createShop({ services, clock, sessionSecret: "trace-session-secret" });
  return { shop, services, recorders };
}
