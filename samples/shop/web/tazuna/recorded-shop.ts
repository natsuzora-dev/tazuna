import { createServices, createShop } from "../src/server/app.ts";
import { LoggingMailer } from "../src/server/fakes/mailer.ts";
import type { PaymentGateway } from "../src/server/payments/index.ts";
import type { Clock } from "../src/server/platform/clock.ts";
import type { Message } from "../src/server/platform/outbox.ts";
import type { Service, ServiceName } from "../src/server/platform/service.ts";
import { Recorder, recordGateway, recordMailer, recordService } from "./recorder.ts";

export const webhookSecret = "trace-webhook-secret";

/** The services `names` on new databases in memory, each with a recorder of its own. */
export function recordedShop({
  names,
  clock,
  gateway,
}: {
  names: readonly ServiceName[];
  clock: Clock;
  gateway: PaymentGateway;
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

  function tellOthers(event: Message) {
    for (const name of names) {
      const recorder = recorders[name];
      // Nobody waits for this: the other service may be waiting for this one.
      void recorder.oneAtATime(() => {
        const message = recorder.message(event);
        if (message) recorder.writeSent(message, event.occurredAt);
      });
    }
  }

  const recorded = new Map<ServiceName, { service: Service; recorder: Recorder }>(
    names.map((name) => {
      const recorder = recorders[name];
      return [name, { service: recordService(services[name], { recorder, webhookSecret, tellOthers }), recorder }];
    }),
  );
  const shop = createShop({
    services: [...recorded.values()].map(({ service }) => service),
    clock,
    sessionSecret: "trace-session-secret",
  });
  return { shop, recorded };
}
