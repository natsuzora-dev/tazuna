import type { Clock } from "./clock.ts";
import type { Service } from "./service.ts";

export function createRelay(services: readonly Service[], clock: Clock) {
  let running: Promise<void> | undefined;
  let again = false;

  async function drain() {
    for (let delivered = true; delivered; ) {
      delivered = false;
      for (const from of services) {
        for (const message of from.outbox.unpublished()) {
          for (const to of services) {
            if (to !== from && to.subscribes.includes(message.type)) await to.handle(message);
          }
          from.outbox.markPublished([message.id], clock.now());
          delivered = true;
        }
      }
    }
  }

  return {
    schedule(): void {
      if (running) {
        again = true;
        return;
      }
      running = (async () => {
        do {
          again = false;
          await drain().catch((error) => console.error("event delivery failed", error));
        } while (again);
        running = undefined;
      })();
    },
    async settled(): Promise<void> {
      while (running) await running;
    },
  };
}
