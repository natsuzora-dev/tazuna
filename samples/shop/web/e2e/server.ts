import { mkdirSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { serve } from "@hono/node-server";
import { serveStatic } from "@hono/node-server/serve-static";
import { type Context, Hono } from "hono";
import { HTTPException } from "hono/http-exception";
import { type Outcome, SimulatedPaygate } from "../src/server/fakes/paygate.ts";
import { postWebhook } from "../src/server/fakes/webhook.ts";
import { ManualClock } from "../src/server/platform/clock.ts";
import { serviceNames } from "../src/server/platform/service.ts";
import { recordedShop, webhookSecret } from "../tazuna/recorded-shop.ts";
import { testShopHeader } from "./test-shop.ts";

const port = Number(process.env.PORT ?? 4173);
const traceDir = process.env.TRACE_DIR ?? "e2e-traces";
const start = Date.UTC(2026, 0, 1, 9);
rmSync(traceDir, { recursive: true, force: true });

function build(title: string) {
  const clock = new ManualClock(start);
  const paygate = new SimulatedPaygate(
    clock,
    (event) => postWebhook(recorded.shop.app, event, webhookSecret).then(() => {}),
    "approve",
  );
  const recorded = recordedShop({ names: serviceNames, clock, gateway: paygate });
  return { title, clock, paygate, ...recorded };
}

const shops = new Map<string, ReturnType<typeof build>>();

function shopOf(c: Context) {
  const test = c.req.header(testShopHeader);
  const shop = test === undefined ? undefined : shops.get(test);
  if (!shop) throw new HTTPException(400, { message: `no shop for the test the ${testShopHeader} header names` });
  return shop;
}

const app = new Hono()
  .post("/__test/shop", async (c) => {
    const test = c.req.header(testShopHeader);
    if (test === undefined) throw new HTTPException(400, { message: `no ${testShopHeader} header` });
    const { title } = await c.req.json<{ title: string }>();
    shops.set(test, build(title));
    return c.body(null, 204);
  })
  .post("/__test/clock", async (c) => {
    const { clock, shop } = shopOf(c);
    const { advanceMs } = await c.req.json<{ advanceMs: number }>();
    clock.advance(advanceMs);
    await shop.tick();
    await shop.settled();
    return c.body(null, 204);
  })
  .put("/__test/paygate", async (c) => {
    const { autoSettle } = await c.req.json<{ autoSettle: Outcome | null }>();
    shopOf(c).paygate.autoSettle = autoSettle ?? undefined;
    return c.body(null, 204);
  })
  .post("/__test/paygate/settle", async (c) => {
    const { paygate, shop } = shopOf(c);
    const { outcome } = await c.req.json<{ outcome: Outcome }>();
    await paygate.settle(outcome);
    await shop.settled();
    return c.body(null, 204);
  })
  .delete("/__test/shop", async (c) => {
    const { title, shop, recorded } = shopOf(c);
    await shop.settled();
    for (const [service, { recorder }] of recorded) {
      if (recorder.lines.length === 0) continue;
      mkdirSync(join(traceDir, service), { recursive: true });
      writeFileSync(join(traceDir, service, `${title}.jsonl`), await recorder.jsonl());
    }
    shops.delete(c.req.header(testShopHeader) ?? "");
    return c.body(null, 204);
  })
  .all("/api/*", (c) => shopOf(c).shop.app.fetch(c.req.raw))
  .use("/*", serveStatic({ root: "dist" }))
  .get("/*", serveStatic({ path: "dist/index.html" }));

serve({ fetch: app.fetch, port }, () => console.info(`e2e shop on http://localhost:${port}`));
