import { z } from "zod";
import type { OrdersEvent } from "../orders/index.ts";
import type { Clock } from "../platform/clock.ts";
import { outboxReader } from "../platform/outbox.ts";
import { consumer, on, type Service } from "../platform/service.ts";
import { createInventory, type InventoryDb } from "./inventory.ts";
import { inventoryRoutes } from "./routes.ts";

export { type InventoryEvent, openInventoryDb } from "./inventory.ts";
export type { InventoryApi } from "./routes.ts";

const aboutOrder = z.object({ orderId: z.string() });
const placed = aboutOrder.extend({ lines: z.array(z.object({ sku: z.string(), quantity: z.int().positive() })) });

export function inventoryService(deps: { db: InventoryDb; clock: Clock }): Service<never> {
  const inventory = createInventory(deps);
  return {
    name: "inventory",
    routes: inventoryRoutes(inventory),
    ...consumer<OrdersEvent>({
      "order.placed": on(placed, ({ orderId, lines }) => inventory.reserve(orderId, lines)),
      "order.confirmed": on(aboutOrder, ({ orderId }) => inventory.sell(orderId)),
      "order.cancelled": on(aboutOrder, ({ orderId }) => inventory.release(orderId)),
    }),
    wake: async () => [],
    run: async () => {},
    outbox: outboxReader(deps.db),
  };
}
