# The shop sample

This sample is a small online shop, sized like a system a team would specify: three services that talk through events, two outside systems, a deadline, and money.
It takes the spec through every tazuna command and shows what each stage found while the spec was written.
`spec/` holds the spec, a Gleam project, and `web/` holds an implementation of the shop as a team would build it today.

Start with the [todo sample](../todo/README.md) if you have not used tazuna before. This page assumes you know its commands.

## How the services talk

Orders runs the checkout.
It asks the other services for what it needs by publishing events, and it moves an order on when their events come back:

1. A customer places an order. Orders prices each line from its price list and publishes `OrderOpened`.
2. Inventory holds the stock for every line of the order, or for none of them, and publishes `StockReserved` or `StockShort`.
3. Once the stock is held, orders publishes `PaymentDue` with the total.
4. Payments charges the total at the payment gateway and publishes `PaymentTaken` or `PaymentFailed`.
5. Orders confirms a paid order and mails the customer.

An order that is not paid within 15 minutes is cancelled by the timer of the machine `payment deadline`, which may fire up to a minute late.
So the response promises 16 minutes.
The gateway may take the money after the order was cancelled, so payments refunds a late charge too.

`spec/src/shop_spec.gleam` lists the services in `spec()` and their scope in `model()`.
Each service is a module in `spec/src/shop_spec/`, such as `orders.gleam`, whose module doc says what it does.
That module holds what other services see: the records, the source and the events the source carries, so a subscriber imports it alone and writes `orders.order_events()` and `orders.OrderOpened`.
A service records its own events, which carry more, under other names, so orders records `OrderPlaced` and publishes `OrderOpened`.
The service's other parts are in the directory of the same name, the service itself in `orders/service.gleam`.
An external names its owner with a type of its own, such as `Gateway` in `payment_gateway.gleam`.

## Before you start

You need Gleam, Erlang/OTP, and Node 24 or later.
Run the commands from `spec/` unless a section says otherwise.

## Check the spec

```sh
gleam run -m tazuna -- check shop_spec
```

```json
{"kind":"Check.passed","service":"orders"}
{"kind":"Check.passed","service":"inventory"}
{"kind":"Check.passed","service":"payments"}
```

`prove` checks states with as many entries per table as the model allows: `bounds`' `at_most` bounds every table, and its `except` gives a table its own.

## Prove what holds

```sh
gleam run -m tazuna -- prove shop_spec --jobs 4
```

The invariants hold in the initial state, such as payments' `no cancelled order keeps its money`:

```json
{"kind":"Prove.notViolated","only":"payments/violated/invariant no+cancelled+order+keeps+its+money/initial","service":"payments","target":{"rule":"no cancelled order keeps its money","tag":"invariant"}}
```

Every step line reads `Prove.withinBounds`.
They did not at first.

`prove` found a real bug in inventory.
`hold stock` took the quantities in `OrderOpened` on trust.
A hold for a negative quantity adds stock instead of taking it, another order can then hold that stock, and cancelling the first order takes stock below zero, which breaks `no stock level is negative`.
Orders never sends such a quantity, but inventory must not depend on that, because an event from another service is an input like any other.
`hold stock` now rejects an order with a quantity that is not positive.

Two counterexamples showed states that no run reaches, and each led to one more invariant:

- After the fix, the same cancellation broke the invariant from a state that held a negative quantity. `hold stock` no longer makes such a hold, but `prove` checks every state where the invariants hold. The invariant `every held quantity is positive` says so.
- In orders, a clock line broke the response from a state where the deadline of an open order had already passed. No run reaches that state, because the clock line that fires a passed deadline cancels its order. The machine invariant `a passed deadline has cancelled its order` says so.

## Test the scenarios

```sh
gleam run -m tazuna -- test shop_spec --update
gleam run -m tazuna -- test shop_spec
```

Orders has two scenarios, `a paid order is confirmed` and `an unpaid order is cancelled`.
`test --update` writes their traces to `snapshots/orders/`, and later runs compare with them:

```json
{"kind":"Test.passed","scenario":"an unpaid order is cancelled","service":"orders"}
```

## Write inputs for an implementation

```sh
gleam run -m tazuna -- search shop_spec inputs --jobs 4
```

For a number or a string, `explore` tries the values on both sides of each limit a rule writes, and the values `model()` lists for what no rule names.
For `place order`, a line's quantity takes 0, 1, 10 and 11 from the rule `each quantity is 1 to 10`, and `model()` adds only the string `"MUG"`, for the SKU and the email.
Orders stops at its cap of 20,000 states during depth 6, since every payment deadline adds the times `explore` tries.

`explore` reaches every class of output and writes one trace for each to `inputs/`.
For example, `inputs/payments/event RefundCompleted.jsonl` charges an order, receives its cancellation after the gateway took the money, and refunds it.
It also writes a run for each pair of input kinds to `inputs/<service>/pairs/`.
`inputs/payments/pairs/event orders.order OrderWithdrawn then answer payment+gateway.charge Ok.jsonl` cancels an order while its charge is at the gateway, and then the gateway takes the money.

Some pairs read `Explore.pairUnreached`, each for a reason in the spec or the model.
Inventory and payments hold no instant, so a clock line never changes their state, and a pair's first input must change it.
Payments ignores `OrderOpened`, so that event never changes its state either.

Orders keeps each payment deadline to later steps, so its scope lists `keptTimes`.
Its targets and pairs that `explore` finds no run of read `Explore.inconclusive`, which judges nothing and exits 2, and a target keeps its `prove` verdict.

## Verify the implementation

`web/` is a React app and a Node server that runs the three services, each with its own database.
[Its README](web/README.md) describes the code that records each service's log.
Run these from `web/`:

```sh
npm run verify
npm run e2e
npm run verify:e2e
```

`npm run verify` feeds the `in` lines of each trace in `spec/inputs/` and `spec/snapshots/` to the service the trace names, records what the service does, and runs `verify` on the recorded traces.
`npm run e2e` runs the Playwright tests through the browser and records one trace per service for each test, and `npm run verify:e2e` verifies those traces.
Every trace passes:

```json
{"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"../web/traces/inputs/payments/event RefundCompleted.jsonl"}
```

<!-- scripts/check-breaks applies each break's patch in CI and holds the text between these comments to what verify prints. -->
<!-- break web/kept-charge.patch -->
The pair traces check runs that one trace per class leaves out.
To see one, replace `return refundIfCancelled(...)` in the `charge.succeeded` case of `web/src/server/payments/payments.ts` with `return;`, so a charge taken after the cancellation is kept.
`inputs/payments/event RefundCompleted.jsonl` still passes, since it refunds a charge the gateway took before the cancellation.
Three pair traces fail, among them the one that cancels first, because the spec refunds that charge in the same step:

```json
{"actual":["{\"out\":\"event\",\"time\":1767225600000,\"value\":{\"order\":\"0\",\"tag\":\"ChargeCaptured\",\"transaction\":\"\"}}"],"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"time\":1767225600000,\"value\":{\"order\":\"0\",\"tag\":\"ChargeCaptured\",\"transaction\":\"\"}}","{\"out\":\"event\",\"time\":1767225600000,\"value\":{\"amount\":1,\"order\":\"0\",\"tag\":\"RefundStarted\",\"transaction\":\"\"}}","{\"external\":\"payment gateway\",\"id\":\"?r1\",\"input\":{\"amount\":1,\"tag\":\"Refund\",\"transaction\":\"\"},\"name\":\"refund\",\"out\":\"request\",\"time\":1767225600000}"],"kind":"Verify.differs","line":6,"trace":"../web/traces/inputs/payments/pairs/event orders.order OrderWithdrawn then answer payment+gateway.charge Ok.jsonl"}
```
<!-- /break -->

<!-- break web/last-units.patch -->
Pairs order inputs, not values.
Change `units <= have` to `units < have` in `web/src/server/inventory/inventory.ts`, so the last units on the shelf are never held.
Only `inputs/inventory/pairs/command restock+product then event orders.order OrderOpened.jsonl` fails. It restocks one mug and then holds it.
That trace finds the bug only because a restock tries 1 unit, from the rule `units are positive`, and an order's quantity tries 1, which `model()` lists for the order events.
So pick the values no rule names with care, write end-to-end tests for the runs your users depend on, and verify their traces too.
<!-- /break -->
