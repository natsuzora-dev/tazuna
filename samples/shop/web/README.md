# The shop's web implementation

This is the shop from [`../spec`](../spec) as a team would build it: a React app in the browser, and one Node server that runs the three services and serves the app.
This page shows how to write a recorder that turns such an app's runs into traces for `verify`, with this app's `tazuna/` directory as the example.
Only `tazuna/` knows the spec, and the app never imports it.

## Run the shop

```sh
npm ci
npm run build
npm start
```

The shop listens on http://localhost:3000 and keeps its databases in `data/`.
For development, run `npm run dev:api` and `npm run dev` side by side. Vite serves the app on port 5173 and passes `/api` to the server.
`npm test` runs the services' tests.

## Know what the app does at each service's boundary

A recorder writes what crosses a service's boundary, so first list how inputs reach each service and how its outputs leave it.
In this app:

- Each service is a module under `src/server/` with its own SQLite database, its own routes under `/api/<service>`, and its own outbox. No service reads another's tables or calls another's code.
- A service writes the events it publishes to its outbox in the same transaction as the change they report. The relay in `src/server/platform/relay.ts` delivers them to the services that subscribe, at least once.
- Orders cancels unpaid orders in a scheduled job. The scheduler in `src/server/main.ts` wakes every 5 seconds, well inside the minute that the spec allows. Every service reads time from an injected `Clock`, so tests move time with `ManualClock` instead of waiting.
- Payments sends charges and refunds to the payment gateway and learns each outcome from the gateway's signed webhook.
- `src/server/fakes/` holds a simulated gateway, which approves every charge in `npm start`, and a mailer that logs.
- Sign-in is a stub: anyone can sign in as a customer or as staff. A real deployment replaces `src/server/platform/session.ts` with its identity provider and keeps the `requireRole` checks.

## Map the boundary to the spec's names

`tazuna/mapping.ts` reads each service's boundary in the spec's terms.
It says which route is which command or query, which published event is which spec event, and which webhook is the response to which request.

Some parts of the app have no counterpart in the spec, and the mapping leaves them out:

- Reads that the spec does not model, such as the price list at `GET /api/orders/prices` and sign-in, are not recorded.
- A request that fails to parse at the app's boundary, such as an order whose email is not an address, never reaches the service, so the recorder writes no line for it. `unparsed` in `mapping.ts` recognizes such a request with the app's own schema.
- An own command, such as `hold_stock` or `confirm_order`, has no route, and no spec trace sends one from outside.

## Record one trace per service

`tazuna/recorder.ts` records one trace per service.
Each input to the service is an `in` line, and its response, the events it publishes, and the requests it sends out are that input's `out` lines.
[Traces](../../../docs/traces.md) is the reference for the lines.

The recorder keeps each of the four assumptions that [What a recorder must keep](../../../docs/traces.md#what-a-recorder-must-keep) lists:

- `traceFaithful`: the recorder wraps each way an input reaches a service (its mapped routes, the gateway's webhook, the relay's deliveries, and the scheduler's wake-ups and jobs) and writes the input's `in` line before the service takes it, and the mapping writes each line from the request, response, event or call it records.
- `inputsOneAtATime`: the app takes inputs concurrently, so the recorder lets one input at a time into each service.
- `timeOnClockLines`: the recorder writes a clock line with how far the services' `Clock` moved since the last one.
- `stateDurable`: each recorded run starts the shop on new in-memory databases and keeps them to the end, with no restart.

The spec's out events come from the outbox, so the recorder reads them there. An outbox event that `mapping.ts` does not name stops the recording.

## Replay the spec's traces

`tazuna/recorded-shop.ts` builds the services on in-memory databases, with a recorder for each.
`tazuna/replay.ts` feeds the `in` lines of the spec's traces to one service at a time and writes the service's own trace.

Two inputs need care in a replay:

- A response from the mailer has no counterpart in the app, because the shop does not read delivery reports. The replay writes its line itself.
- The spec takes an order's email as any string, such as `MUG`, that stands for an address the app has parsed. A replay sends each such string as an address at the reserved domain `replay.invalid`, and the recorder reads it back as the same string.

`npm run verify` replays the traces in `../spec/examples/` into `traces/examples/` and verifies what it recorded.
Run [`generate`](../README.md#run-the-commands) in `../spec` first, so that the replay has the long runs in `examples/generated_runs/` too.

## Record the end-to-end tests

`e2e/server.ts` gives every Playwright test a shop of its own and records it, one trace per service.
Run `npx playwright install chromium` once, then `npm run e2e`, which builds the app, starts `e2e/server.ts`, and runs the tests in `e2e/`.
`npm run verify:e2e` then verifies the traces in `e2e-traces/`.
