import { type ClientResponse, hc, parseResponse } from "hono/client";
import { z } from "zod";
import type { InventoryApi } from "../server/inventory/index.ts";
import type { OrdersApi } from "../server/orders/index.ts";
import type { PaymentsApi } from "../server/payments/index.ts";
import type { SessionApi } from "../server/platform/session.ts";

export const sessionApi = hc<SessionApi>("/api/session");
export const ordersApi = hc<OrdersApi>("/api/orders");
export const inventoryApi = hc<InventoryApi>("/api/inventory");
export const paymentsApi = hc<PaymentsApi>("/api/payments");

const problem = z.object({
  type: z.string(),
  title: z.string(),
  errors: z.array(z.object({ path: z.string(), message: z.string() })).optional(),
});
type Problem = z.infer<typeof problem>;

export class ApiError extends Error {
  readonly problem: Problem;

  constructor(problem: Problem) {
    super(problem.errors?.map((error) => error.message).join(". ") || problem.title);
    this.problem = problem;
  }
}

export async function body<T extends ClientResponse<unknown>>(response: T) {
  if (!response.ok) throw new ApiError(problem.parse(await response.json()));
  return parseResponse(response);
}

export const money = (cents: number) =>
  new Intl.NumberFormat("en-US", { style: "currency", currency: "USD" }).format(cents / 100);
