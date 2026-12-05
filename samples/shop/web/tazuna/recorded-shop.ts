import { createServices, createShop } from "../src/server/app.ts";
import { LoggingMailer } from "../src/server/fakes/mailer.ts";
import type { PaymentGateway } from "../src/server/payments/index.ts";
import type { Clock } from "../src/server/platform/clock.ts";
import type { Service, ServiceName } from "../src/server/platform/service.ts";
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
  const recorders: Record<ServiceName, Recorder> = {
    orders: new Recorder("orders", clock),
    inventory: new Recorder("inventory", clock),
    payments: new Recorder("payments", clock),
  };
  const services = createServices({
    clock,
    mailer: recordMailer(new LoggingMailer(() => {}), recorders.orders),
    gateway: recordGateway(gateway, recorders.payments),
    webhookSecret,
  });
  const recorded = new Map<ServiceName, { service: Service; recorder: Recorder }>(
    names.map((name) => [name, { service: recordService(services[name], recorders[name]), recorder: recorders[name] }]),
  );
  const shop = createShop({
    services: [...recorded.values()].map(({ service }) => service),
    clock,
    sessionSecret: "trace-session-secret",
  });
  return { shop, recorded };
}
