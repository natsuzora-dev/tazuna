# The shop's web implementation

This is the shop of `../spec` as a team would build it: a React app in the browser, and one Node server that runs the three services and serves the app.
It shows how to turn an app's runs into traces that `verify` can judge.
Only the directory `tazuna/` knows the spec, and the app never imports it.

## Run the shop

```sh
npm ci
npm run build
npm start
```

The server listens on http://localhost:3000 and keeps its databases in `data/`.
For development, run `npm run dev:api` and `npm run dev` side by side, so that Vite serves the app on port 5173 and passes `/api` to the server.
`npm test` runs the services' tests.

## First, know the boundary

A recorder writes what crosses a service's boundary.
So first list how inputs reach each service and how its outputs leave it.

In this app:

- Each service is a module below `src/server/`, with its own SQLite database, its own routes below `/api/<service>` and its own outbox, which is a table of events to be sent. No service reads another's tables or calls its code.
- A service writes the events that it publishes to its outbox in the same transaction as the change. The relay, `src/server/platform/relay.ts`, delivers them to the subscribers, each at least once.
- Orders cancels unpaid orders in a scheduled job. The scheduler in `src/server/main.ts` wakes every 5 seconds, well within the minute that the spec allows. Every service reads the time from a `Clock` handed to it, so tests move a `ManualClock` and do not wait.
- Payments sends charges and refunds to the gateway, and learns each result from the gateway's signed webhook.
- `src/server/fakes/` has a gateway that approves every charge in `npm start`, and a mailer that logs.
- Sign-in is a stand-in, where anyone can sign in as customer or staff. A real shop replaces `src/server/platform/session.ts` with its identity provider and keeps the `requireRole` checks.

## Then map it to the spec's names

`tazuna/mapping.ts` says which route is which command or query, which published event is which event of the spec, and which webhook answers which request.

Some of the app is not in the spec, and the mapping leaves it out:

- Reads that the spec does not have, such as the prices at `GET /api/orders/prices`, and sign-in, are not recorded.
- A request that does not parse at the app's edge, such as an order whose email is no address, never reaches the service, so it has no line. `unparsed` in `mapping.ts` recognizes it with the app's own schema.
- An own command, such as `hold_stock` or `confirm_order`, has no route, and no trace of the spec sends one from outside.

## Record

`tazuna/recorder.ts` writes one [trace](../../../docs/traces.md) for each service.
Each input is an `in` line, and its response, the events published and the requests sent follow as `out` lines.

The recorder keeps the [four things that a recorder must keep](../../../docs/traces.md#what-a-recorder-must-keep):

- `traceFaithful`: it wraps each way an input can come, which are the mapped routes, the webhook, the relay's deliveries, and the scheduler's wake-ups and jobs. It writes the `in` line before the service takes the input. The mapping writes each line from the request, response, event or call itself.
- `inputsOneAtATime`: the app works concurrently, so the recorder lets one input at a time into each service.
- `timeOnClockLines`: it writes a clock line with how far the services' `Clock` has moved since the last one.
- `stateDurable`: each recorded run starts the shop on new databases in memory and keeps them to the end, with no restart.

The events of the spec come from the outbox, so the recorder reads them there.
An outbox event that `mapping.ts` does not name stops the recording, because no trace is better than one that leaves something out.

## Replay the spec's traces

`tazuna/recorded-shop.ts` builds the services on databases in memory, each with a recorder.
`tazuna/replay.ts` feeds the `in` lines of the spec's traces to one service at a time and writes the service's own trace.

Two inputs need care:

- A response of the mailer has no counterpart, as the shop reads no delivery reports. The replay writes that line itself.
- The spec takes the email of an order as any text, such as `MUG`, which stands for an address already parsed. The replay sends it as an address at the reserved domain `replay.invalid`, and the recorder reads it back as the same text.

Run `generate` in `../spec` first, so that the [long runs](../README.md#run-the-commands) are there too.
Then `npm run verify` replays the traces in `../spec/examples/` into `traces/examples/` and verifies them.

## Record the end-to-end tests

`e2e/server.ts` gives each Playwright test a shop of its own and records it, one trace for each service.
Run `npx playwright install chromium` once.
Then `npm run e2e` builds the app, starts `e2e/server.ts` and runs the tests in `e2e/`.
`npm run verify:e2e` verifies the traces in `e2e-traces/`.
