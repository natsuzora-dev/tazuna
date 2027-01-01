import type { CancelReason, Line } from "./orders.ts";

export type OrdersEvent =
  | { type: "price.set"; payload: { sku: string; price: number } }
  | { type: "order.placed"; payload: { orderId: string; email: string; lines: Line[]; total: number; payBy: number } }
  | { type: "order.payment_requested"; payload: { orderId: string; amount: number } }
  | { type: "order.confirmed"; payload: { orderId: string; paid: number } }
  | { type: "order.cancelled"; payload: { orderId: string; reason: CancelReason } };
