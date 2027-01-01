# The shop's program

This is the shop of `../src` as a team could build it: a React app in the browser, and one Node server with the three services.
This page shows how such a program writes down what it does, so that `verify` can compare it with the spec.
Only the directory `tazuna/` knows the spec, and the app never imports it.

Every command below runs in `samples/shop/web`, with Node 24 or later.

## Run the shop

```sh
npm ci
npm run build
npm start
```

The server listens on http://localhost:3000 and keeps its databases in `data/`.
For development, run `npm run dev:api` and `npm run dev` side by side.
`npm test` runs the program's tests.

Anyone can sign in as customer or staff, the payment gateway takes every charge, and mails are only logged: see `src/server/fakes/` and `src/server/platform/session.ts`.

## How the services talk

- Each service is a module in `src/server/`, with its own database, routes and outbox. An outbox is a table of events to be sent, written in the same transaction as the change.
- `src/server/platform/relay.ts` delivers the events to the other services, each at least once. So inventory and payments keep the orders that are over, to tell a late or second message from a new one.
- Orders looks for unpaid orders every 5 seconds. The spec allows a minute.
- The payment gateway answers a charge by a signed webhook.

## What is written down

`tazuna/recorder.ts` wraps a service, and writes a [trace](../../../docs/traces.md) of it:

| In the program | In the trace |
| --- | --- |
| A request | a `command` or `query` line, and its response |
| A message of another service | a `sent` line when it is sent, and an `arrival` line when it gets here |
| A message that comes twice | a second `arrival` line with the same id |
| A message that never comes | `sent` without `arrival` |
| A webhook | `sent` and `arrival` at once. `ago` is how long it was on its way, by the time in the webhook |
| A job of the scheduler | a `timer` line |
| Time that has gone by | a `clock` line before the next input |
| An id that the service made | `{"made":"..."}` |
| An event in the outbox | the spec's `event`, and the `message` that the others get, if any |
| A mail, or a request to the payment gateway | a `message` line |

Requests come side by side, so `oneAtATime` gives the recorder [one input at a time](../../../docs/traces.md#what-your-recorder-must-keep).

Here all three services run in one process, so `tazuna/recorded-shop.ts` tells the others when one of them sends.
Where each service runs on its own, write `sent` when the message arrives, with the `ago` that its time of sending gives.
Then a message that never comes is not in the trace, and `verify` cannot report it.

## Which name is which

`tazuna/mapping.ts` is the one place where the names of the program and the names of the spec meet.
It leaves out what the spec does not speak of, such as email addresses, prices on the screen and signing in.
A request that only such a thing turns away, such as an order without a usable email address, is not written down.
An event that the mapping does not know stops the recording.

## Give the spec's runs to the program

Run `explore` or `generate` first, as [the sample's page](../README.md) does. Then:

```sh
npm run verify
```

`tazuna/replay.ts` gives the inputs of each run in `../examples/` to one service, writes what the service did to `traces/`, and then `verify` compares.

## Write down the end-to-end tests

```sh
npx playwright install chromium
npm run e2e
npm run verify:e2e
```

Each test has a shop of its own, and leaves one trace in `e2e-traces/` for each service that it reaches.
