# The shop's web implementation

This is the shop from [`../spec`](../spec) as a team would build it today: a React app in the browser, and one Node server that runs the three services and serves the app.
Only `tazuna/` knows the spec, and the app never imports it.
This page is for wiring your own implementation to `verify`: what the app does that matters to a trace, and how `tazuna/` records one.

## How the services work together

- Each service is a module under `src/server/` with its own SQLite database, its own routes under `/api/<service>`, and its own outbox. No service reads another's tables or calls another's code.
- A service writes the events it publishes to its outbox in the same transaction as the change they report. The relay in `src/server/platform/relay.ts` delivers them to the services that subscribe, at least once.
- Orders cancels unpaid orders in a scheduled job. The scheduler in `src/server/main.ts` wakes every 5 seconds, well inside the minute the spec allows. Every service reads time from an injected `Clock`, so tests move time with `ManualClock` instead of waiting.
- Payments sends charges and refunds to the payment gateway and learns each outcome from the gateway's signed webhook.
- `src/server/fakes/` holds a simulated gateway, which approves every charge in `npm start`, and a mailer that logs.
- Sign-in is a stub: anyone can sign in as a customer or as staff. A real deployment replaces `src/server/platform/session.ts` with its identity provider and keeps the `requireRole` checks.

## Run the shop

```sh
npm ci
npm run build
npm start
```

The shop listens on http://localhost:3000 and keeps its databases in `data/`.
For development, run `npm run dev:api` and `npm run dev` side by side. Vite serves the app on port 5173 and passes `/api` to the server.

`npm test` runs the services' tests.
`npm run e2e` builds the app, starts `e2e/server.ts`, and runs the Playwright tests in `e2e/`. Run `npx playwright install chromium` once first.

## Record traces for verify

- `tazuna/mapping.ts` reads each service's boundary in the spec's terms: which route is which command or query, which published event is which spec event, and which webhook is the response to which request.
- `tazuna/recorder.ts` records one trace per service. Each input to the service is an `in` line, and its response, the events it publishes, and the requests it sends out are that input's `out` lines.
- `tazuna/recorded-shop.ts` builds the services on in-memory databases with a recorder each.
- `tazuna/replay.ts` feeds the spec's traces to one service at a time and writes the service's own trace. `e2e/server.ts` gives every Playwright test a shop of its own and records it, one trace per service.

`npm run verify` replays `../spec/examples/generated` into `traces/examples/generated` and verifies them.
After `npm run e2e`, `npm run verify:e2e` verifies the traces in `e2e-traces/`.

The recorder relies on these facts about the app:

- The spec's out events come from the outbox. An outbox event that `mapping.ts` does not name stops the recording.
- A trace puts all of an input's out lines before the next `in` line. The app takes inputs concurrently, so the recorder lets one input at a time into each service.
- Reads the spec does not model, such as the price list at `GET /api/orders/prices` and sign-in, are not recorded.
- A request that fails to parse at the app's boundary, such as an order whose email is not an address, never reaches the service, so the recorder writes no line for it. `unparsed` in `mapping.ts` tells such a request with the app's own schema.

A response from the mailer has no counterpart in the app, because the shop does not read delivery reports, so the replay writes its line itself.
A command only the service runs, such as `hold_stock` or `confirm_order`, has no route, and no spec trace sends one from outside.

The spec takes an order's email as any string, such as `MUG`, that stands for an address the app has parsed.
A replay sends each such string as an address at the reserved domain `replay.invalid`, and the recorder reads it back as the same string.
