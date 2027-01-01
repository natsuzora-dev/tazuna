import { mkdirSync } from "node:fs";
import { serve } from "@hono/node-server";
import { serveStatic } from "@hono/node-server/serve-static";
import { createServices, createShop } from "./app.ts";
import { LoggingMailer } from "./fakes/mailer.ts";
import { SimulatedPaygate } from "./fakes/paygate.ts";
import { postWebhook } from "./fakes/webhook.ts";
import { systemClock } from "./platform/clock.ts";
import { serviceNames } from "./platform/service.ts";

const env = {
  port: Number(process.env.PORT ?? 3000),
  dataDir: process.env.DATA_DIR ?? "data",
  sessionSecret: process.env.SESSION_SECRET ?? "dev-session-secret",
  webhookSecret: process.env.PAYGATE_WEBHOOK_SECRET ?? "dev-webhook-secret",
};

mkdirSync(env.dataDir, { recursive: true });
const clock = systemClock;
const paygate = new SimulatedPaygate(
  clock,
  (event) => postWebhook(shop.app, event, env.webhookSecret).then(() => {}),
  "approve",
);
const services = createServices({
  clock,
  mailer: new LoggingMailer(),
  gateway: paygate,
  webhookSecret: env.webhookSecret,
  dataDir: env.dataDir,
});
const shop = createShop({
  clock,
  sessionSecret: env.sessionSecret,
  services: serviceNames.map((name) => services[name]),
});

shop.app.use("/*", serveStatic({ root: "dist" })).get("/*", serveStatic({ path: "dist/index.html" }));
setInterval(() => void shop.tick(), 5_000);
serve({ fetch: shop.app.fetch, port: env.port }, ({ port }) => console.info(`shop on http://localhost:${port}`));
