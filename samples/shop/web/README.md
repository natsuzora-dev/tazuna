# The shop's program

This is the shop of `../src` as a team would build it: a React app in the browser, and one Node server with the three services.
It shows how to write down what your program does, so that `verify` can compare it with the spec.
Only the directory `tazuna/` knows the spec, and the app never imports it.

## Run the shop

```sh
npm ci
npm run build
npm start
```

The server listens on http://localhost:3000 and keeps its databases in `data/`.
For development, run `npm run dev:api` and `npm run dev` side by side.
`npm test` runs the services' tests.

Anyone can sign in as customer or staff, the gateway takes every charge, and mails are only logged: see `src/server/fakes/` and `src/server/platform/session.ts`.

## How the services talk

- Each service is a module in `src/server/` with a database, routes and an outbox of its own. An outbox is a table of events to be sent, written in the same transaction as the change.
- `src/server/platform/relay.ts` delivers the events to the other services, each at least once. So a service must expect a message twice, and after later ones: inventory and payments keep the orders that are over.
- Orders looks for unpaid orders every 5 seconds. The spec allows a minute.
- The gateway answers a charge by a signed webhook.

## What is written down

`tazuna/recorder.ts` wraps a service, and writes a [trace](../../../docs/traces.md) of it:

| | In the trace |
| --- | --- |
| A request | a `command` or `query` line, and its response |
| A message of another service | a `sent` line when it is sent, and an `arrival` line when it gets here |
| A message that comes twice | a second `arrival` line with the same id |
| A message that never comes | `sent` without `arrival`. Once it is later than the spec allows, `verify` says so |
| A webhook | `sent` and `arrival` at once. `ago` is how long it was on its way, by the time in the webhook |
| A job of the scheduler | a `timer` line |
| Time | a `clock` line before the next input. Times in values count from the start of the trace |
| An id that the service made | `{"made":"..."}`. Any other id is a plain text |
| An event in the outbox | the spec's `event`, and the `message` that the others get |
| A mail, or a request to the gateway | a `message` line |

One input is written at a time, with all that it leads to, also when requests come side by side.
All three services run in one process here, so `tazuna/recorded-shop.ts` tells the others when one sends. Where each runs on its own, write `sent` when the message arrives, with the `ago` that its time of sending gives. A message that never comes is then not seen.

## Which name is which

`tazuna/mapping.ts` is the one place where the names of the program and of the spec meet.
It leaves out what the spec does not speak of: email addresses, why an order was cancelled, the price list, the stock and payment pages, and signing in.
An event that it does not know stops the recording.

## Play the spec's runs

Run `explore` and `generate` first, as [the sample's page](../README.md) does. Then:

```sh
npm run verify
```

`tazuna/replay.ts` gives the inputs of each run in `../examples/` to one service, writes what it did to `traces/`, and `verify` compares.

## Write down the end-to-end tests

```sh
npx playwright install chromium
npm run e2e
npm run verify:e2e
```

Each test has a shop of its own, and leaves one trace for each service in `e2e-traces/`.
