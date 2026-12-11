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

An order that is not paid within 15 minutes is cancelled by the timer of the machine `payment_deadline`, which may fire up to a minute late.
So the deadline promises 16 minutes.
The gateway may take the money after the order was cancelled, so payments refunds a late charge too.

`spec/src/shop_spec.gleam` lists the services in `spec()` and their scope in `model()`.
Each service is a module in `spec/src/shop_spec/`, such as `orders.gleam`, whose module doc says what it does.
That module holds what other services see: the data, the topic and the events the topic carries, so a subscriber imports it alone and writes `orders.order_events()` and `orders.OrderOpened`.
A service records its own events, which carry more, under other names, so orders records `OrderPlaced` and publishes `OrderOpened`.
The service's other parts are in the directory of the same name, the service itself in `orders/service.gleam`.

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

`prove` checks states with as many entries per table as the model allows: `bounds`' `max_items` bounds every table, and its `except` gives a table its own.

## Prove what holds

```sh
gleam run -m tazuna -- prove shop_spec --model model --jobs 4
```

Every invariant and deadline reads `Target.holds`, with `stepsWithinBounds` in its `assumes`.
They did not at first.

`prove` found a real bug in inventory.
`hold_stock` took the quantities in `OrderOpened` on trust.
A hold for a negative quantity adds stock instead of taking it, another order can then hold that stock, and cancelling the first order takes stock below zero, which breaks `no_stock_level_is_negative`.
Orders never sends such a quantity, but inventory must not depend on that, because an event from another service is an input like any other.
`hold_stock` now rejects an order with a quantity that is not positive.

Two counterexamples showed states that no run reaches, and each led to one more invariant:

- After the fix, the same cancellation broke the invariant from a state that held a negative quantity. `hold_stock` no longer makes such a hold, but `prove` checks every state where the invariants hold. The invariant `every_held_quantity_is_positive` says so.
- In orders, a clock line broke the deadline from a state where the deadline of an open order had already passed. No run reaches that state, because the clock line that fires a passed deadline cancels its order. The machine invariant `a_passed_deadline_has_cancelled_its_order` says so.

## Write inputs for an implementation

```sh
gleam run -m tazuna -- search shop_spec --model model --jobs 4
```

For a number or a string, `explore` tries the values on both sides of each limit a rule writes, and the values `model()` lists for what no rule names.
For `place_order`, a line's quantity takes 0, 1, 10 and 11 from the rule `each_quantity_is_1_to_10`, and `model()` adds only the string `"MUG"`, for the SKU and the email.
Orders stops at its cap of 20,000 states during depth 6, since every payment deadline adds the times `explore` tries.

`explore` reaches every class of output and writes one trace for each to `examples/generated/`.
For example, `examples/generated/payments/outputs/event.RefundCompleted.jsonl` charges an order, receives its cancellation after the gateway took the money, and refunds it.
It also writes a run for each pair of input kinds to `examples/generated/<service>/pairs/`.
`examples/generated/payments/pairs/event.orders.order_events.OrderWithdrawn/response.payment_gateway.charge.Ok.jsonl` cancels an order while its charge is at the gateway, and then the gateway takes the money.

Some pairs are listed under the coverage's `pairsUnreached`, each for a reason in the spec or the model.
Inventory and payments hold no instant, so a clock line never changes their state, and a pair's first input must change it.
Payments ignores `OrderOpened`, so that event never changes its state either.

Orders keeps each payment deadline to later steps, so its scope lists `keptTimes`.
So its `looked` entries for `explore` speak only of the runs `explore` tried, and the command exits 0.

## Verify the implementation

`web/` is a React app and a Node server that runs the three services, each with its own database.
[Its README](web/README.md) describes the code that records each service's log.
Run these from `web/`:

```sh
npm run verify
npm run e2e
npm run verify:e2e
```

`npm run verify` feeds the `in` lines of each trace in `spec/examples/generated/` to the service the trace names, records what the service does, and runs `verify` on the recorded traces.
`npm run e2e` runs the Playwright tests through the browser and records one trace per service for each test, and `npm run verify:e2e` verifies those traces.
Every trace passes:

```json
{"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"../web/traces/examples/generated/payments/outputs/event.RefundCompleted.jsonl"}
```

<!-- scripts/check-breaks applies each break's patch in CI and holds the text between these comments to what verify prints. -->
<!-- break web/kept-charge.patch -->
The pair traces check runs that one trace per class leaves out.
To see one, replace `return refundIfCancelled(...)` in the `charge.succeeded` case of `web/src/server/payments/payments.ts` with `return;`, so a charge taken after the cancellation is kept.
`examples/generated/payments/outputs/event.RefundCompleted.jsonl` still passes, since it refunds a charge the gateway took before the cancellation.
Three pair traces fail, among them the one that cancels first, because the spec refunds that charge in the same step:

```json
{"actual":["{\"out\":\"event\",\"time\":1767225600000,\"value\":{\"order\":\"0\",\"tag\":\"ChargeCaptured\",\"transaction\":\"\"}}"],"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"time\":1767225600000,\"value\":{\"order\":\"0\",\"tag\":\"ChargeCaptured\",\"transaction\":\"\"}}","{\"out\":\"event\",\"time\":1767225600000,\"value\":{\"amount\":1,\"order\":\"0\",\"tag\":\"RefundStarted\",\"transaction\":\"\"}}","{\"external\":\"payment_gateway\",\"id\":\"?r1\",\"name\":\"refund\",\"out\":\"request\",\"payload\":{\"amount\":1,\"tag\":\"Refund\",\"transaction\":\"\"},\"time\":1767225600000}"],"kind":"Verify.differs","line":6,"trace":"../web/traces/examples/generated/payments/pairs/event.orders.order_events.OrderWithdrawn/response.payment_gateway.charge.Ok.jsonl"}
```
<!-- /break -->

<!-- break web/last-units.patch -->
Pairs order inputs, not values.
Change `units <= have` to `units < have` in `web/src/server/inventory/inventory.ts`, so the last units on the shelf are never held.
Only `examples/generated/inventory/pairs/command.restock_product/event.orders.order_events.OrderOpened.jsonl` fails. It restocks one mug and then holds it.
That trace finds the bug only because a restock tries 1 unit, from the rule `units_are_positive`, and an order's quantity tries 1, which `model()` lists for the order events.
So pick the values no rule names with care, write end-to-end tests for the runs your users depend on, and verify their traces too.
<!-- /break -->
