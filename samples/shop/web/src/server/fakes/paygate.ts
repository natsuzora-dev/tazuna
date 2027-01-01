import { randomUUID } from "node:crypto";
import type { PaymentGateway, WebhookEvent } from "../payments/index.ts";
import type { Clock } from "../platform/clock.ts";

interface Request {
  orderId: string;
  amount: number;
}

export type Outcome = "approve" | "decline";

export class SimulatedPaygate implements PaymentGateway {
  readonly charges: Request[] = [];
  readonly refunds: Request[] = [];
  autoSettle: Outcome | undefined;
  readonly #clock: Clock;
  readonly #deliver: (event: WebhookEvent) => Promise<void>;

  constructor(clock: Clock, deliver: (event: WebhookEvent) => Promise<void>, autoSettle?: Outcome) {
    this.#clock = clock;
    this.#deliver = deliver;
    this.autoSettle = autoSettle;
  }

  async createCharge(request: Request) {
    this.charges.push(request);
    const outcome = this.autoSettle;
    // The real gateway answers later, never inside the request, so the answer waits for the next turn.
    if (outcome) setImmediate(() => void this.settle(outcome));
  }

  async createRefund(request: Request) {
    this.refunds.push(request);
  }

  async settle(outcome: Outcome): Promise<void> {
    const charge = this.charges.shift();
    if (!charge) return;
    const type = outcome === "approve" ? "charge.succeeded" : "charge.failed";
    await this.#deliver({ id: randomUUID(), type, createdAt: this.#clock.now(), ...charge });
  }
}
