import { eq } from "drizzle-orm";
import type { Clock } from "../platform/clock.ts";
import { openDatabase } from "../platform/db.ts";
import { publish } from "../platform/outbox.ts";
import type { PaymentGateway } from "./gateway.ts";
import * as schema from "./schema.ts";
import { payments } from "./schema.ts";

export type PaymentsEvent =
  | { type: "payment.charge_started"; payload: { orderId: string; amount: number } }
  | { type: "payment.captured"; payload: { orderId: string; amount: number } }
  | { type: "payment.declined"; payload: { orderId: string } }
  | { type: "payment.unwanted"; payload: { orderId: string; amount: number } }
  | { type: "payment.refunded"; payload: { orderId: string; amount: number } }
  | { type: "payment.skipped"; payload: { orderId: string } };

export function openPaymentsDb(file = ":memory:") {
  return openDatabase(file, schema, `${import.meta.dirname}/migrations`);
}

export type PaymentsDb = ReturnType<typeof openPaymentsDb>;
type Tx = Parameters<Parameters<PaymentsDb["transaction"]>[0]>[0];
export type PaymentStatus = (typeof payments.$inferSelect)["status"];
type GatewayCall = () => Promise<void>;

export function createPayments({ db, clock, gateway }: { db: PaymentsDb; clock: Clock; gateway: PaymentGateway }) {
  const emit = (tx: Tx, event: PaymentsEvent) => publish(tx, event, clock.now());

  const find = (tx: Tx | PaymentsDb, orderId: string) =>
    tx.select().from(payments).where(eq(payments.orderId, orderId)).get();

  const setStatus = (tx: Tx, orderId: string, status: PaymentStatus) =>
    tx.update(payments).set({ status }).where(eq(payments.orderId, orderId)).run();

  function afterCommit(work: (tx: Tx) => GatewayCall | undefined) {
    const call = db.transaction(work);
    call?.().catch((error) => console.error("payment gateway call failed", error));
  }

  function refund(tx: Tx, orderId: string, amount: number): GatewayCall {
    setStatus(tx, orderId, "refunded");
    emit(tx, { type: "payment.refunded", payload: { orderId, amount } });
    return () => gateway.createRefund({ orderId, amount });
  }

  return {
    get: (orderId: string) => find(db, orderId),

    charge(orderId: string, amount: number) {
      afterCommit((tx) => {
        if (find(tx, orderId)) return;
        tx.insert(payments).values({ orderId, amountCents: amount, status: "charging" }).run();
        emit(tx, { type: "payment.charge_started", payload: { orderId, amount } });
        return () => gateway.createCharge({ orderId, amount });
      });
    },

    orderCancelled(orderId: string) {
      afterCommit((tx) => {
        const payment = find(tx, orderId);
        if (!payment) {
          tx.insert(payments).values({ orderId, status: "skipped" }).run();
          emit(tx, { type: "payment.skipped", payload: { orderId } });
          return;
        }
        const { status, amountCents: amount } = payment;
        if (amount === null) return;
        if (status === "captured") return refund(tx, orderId, amount);
        if (status === "charging") {
          setStatus(tx, orderId, "unwanted");
          emit(tx, { type: "payment.unwanted", payload: { orderId, amount } });
        }
      });
    },

    chargeSucceeded(orderId: string, amount: number) {
      afterCommit((tx) => {
        const status = find(tx, orderId)?.status;
        if (status === "unwanted") return refund(tx, orderId, amount);
        if (status === "charging") {
          setStatus(tx, orderId, "captured");
          emit(tx, { type: "payment.captured", payload: { orderId, amount } });
        }
      });
    },

    chargeFailed(orderId: string) {
      afterCommit((tx) => {
        const status = find(tx, orderId)?.status;
        if (status === "charging" || status === "unwanted") {
          setStatus(tx, orderId, "declined");
          emit(tx, { type: "payment.declined", payload: { orderId } });
        }
      });
    },
  };
}

export type Payments = ReturnType<typeof createPayments>;
