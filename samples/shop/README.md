# The shop sample

This sample is a small online shop: three services that talk through events, two external systems, a deadline, and money.
`spec/` holds the spec, a Gleam project, and `web/` holds an implementation of the shop as a team would build it.
This page shows how to read four lines that tazuna printed for the shop, and how to decide what to fix for each.

This page assumes that you know the commands from [the todo sample](../todo/README.md).

## How the services talk

Orders runs the checkout.
It asks the other services for what it needs by publishing events, and it moves an order on when their events come back:

1. A customer places an order. Orders prices each line from its price list and publishes `OrderOpened`.
2. Inventory holds the stock for every line of the order, or for none of them, and publishes `StockReserved` or `StockShort`.
3. Once the stock is held, orders publishes `PaymentDue` with the total.
4. Payments charges the total at the payment gateway and publishes `PaymentTaken` or `PaymentFailed`.
5. Orders confirms a paid order and mails the customer.

The timer of the machine `payment_window` cancels an order that is not paid within 15 minutes, and the timer may fire up to a minute late.
So the deadline promises 16 minutes.
The gateway may take the money after the order was cancelled, so payments refunds a late charge too.

`spec/src/shop_spec.gleam` lists the services in `spec()` and their scopes in `model()`.
Each service is a module in `spec/src/shop_spec/`, such as `orders.gleam`.
That module holds what other services see: the data, the topic, and the events the topic carries.
So a subscriber imports that module alone and writes `orders.order_events()` and `orders.OrderOpened`.
A service records its own events, which carry more, under other names: orders records `OrderPlaced` and publishes `OrderOpened`.
The service's other parts are in the directory of the same name, and the service itself is in `orders/service.gleam`.

## Run the commands

You need Gleam, Erlang/OTP, and Node 24 or later.
Run these commands from `spec/`:

```sh
gleam run -m tazuna -- check shop_spec
gleam run -m tazuna -- prove shop_spec --model model --jobs 4
gleam run -m tazuna -- search shop_spec --model model --jobs 4
```

`check` passes each service:

```json
{"kind":"Check.passed","service":"orders"}
{"kind":"Check.passed","service":"inventory"}
{"kind":"Check.passed","service":"payments"}
```

`prove` shows that every property holds, each with `stepsWithinBounds` in its `assumes`.
`search` reaches every output kind and writes one trace for each to `examples/generated/`, with a trace for each pair of input kinds it covers.
Some pairs are listed under `pairsUncovered`, each for a reason in the spec.
Inventory and payments hold no instant, so a clock line never changes their state, and a pair counts only where its first input changes the state.

`web/` runs the three services, each with its own database, and [its README](web/README.md) describes the code that records each service's trace.
Run these commands from `web/`:

```sh
npm run verify
npm run e2e
npm run verify:e2e
```

`npm run verify` feeds the `in` lines of each trace in `spec/examples/generated/` to the service that the trace names, records what the service does, and runs `verify` on the recorded traces.
`npm run e2e` runs the Playwright tests in a browser and records one trace per service for each test, and `npm run verify:e2e` verifies those traces.
Every trace passes:

```json
{"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"../web/traces/examples/generated/payments/outputs/event.RefundCompleted.jsonl"}
```

The four sections below show the lines that the same commands print for an earlier version of the spec and for two deliberate edits of the implementation.
Each patch beside this page makes that change, and CI checks that the commands still print the lines quoted here.

<!-- break spec/without-quantity-check.patch -->
## Inventory trusted another service's event

The own command `hold_stock` holds stock for the lines of an `OrderOpened` event.
In an earlier version of the spec, it took the quantities in the event on trust:

```gleam
      use <- tazuna.require(
        table.get(ctx.data.holds, order) == Error(Nil),
        or: AlreadyHeld,
      )
      case
        bag.all(lines, satisfying: fn(line) {
          state.wanted(lines, line.sku) <= state.units_of(stock, line.sku)
        })
```

For that version, `prove` leaves the invariant `every_held_quantity_is_positive` undecided:

```json
{"id":"inventory/properties/invariant.every_held_quantity_is_positive","kind":"Target.undecided","looked":[],"open":[{"after":{"data":{"Data":{"holds":[["zzzzzzzz",[{"Line":{"quantity":-3941,"sku":"z"}},{"Line":{"quantity":-3940,"sku":"zz"}}]]],"stock":[["zzz",225404]]}},"fresh":1,"machines":{},"nextId":0,"now":0,"pending":[]},"input":{"declaredBy":"orders","in":"event","name":"order_events","value":{"OrderOpened":{"lines":[{"Line":{"quantity":-3941,"sku":"z"}},{"Line":{"quantity":-3940,"sku":"zz"}}],"order":"zzzzzzzz"}}},"inputKind":{"declaredBy":"orders","name":"order_events","tag":"event","variant":"OrderOpened"},"out":[],"outcome":{"cause":"invariant","rules":[{"rule":"every_held_quantity_is_positive"},{"rule":"every_held_sku_has_a_stock_level"}],"tag":"fault"},"question":{"declaredBy":"orders","name":"order_events","tag":"event"},"state":{"data":{"Data":{"holds":[],"stock":[["zzz",225404]]}},"fresh":0,"machines":{},"nextId":0,"now":0,"pending":[]},"tag":"notInductive"},{"after":{"data":{"Data":{"holds":[["zzzzzzzz",[{"Line":{"quantity":-3941,"sku":"z"}},{"Line":{"quantity":-3940,"sku":"zz"}}]]],"stock":[["zzz",225404]]}},"fresh":1,"machines":{},"nextId":0,"now":0,"pending":[]},"input":{"declaredBy":"orders","in":"event","name":"order_events","value":{"OrderOpened":{"lines":[{"Line":{"quantity":-3941,"sku":"z"}},{"Line":{"quantity":-3940,"sku":"zz"}}],"order":"zzzzzzzz"}}},"inputKind":{"declaredBy":"orders","name":"order_events","tag":"event","variant":"PaymentDue"},"out":[],"outcome":{"cause":"invariant","rules":[{"rule":"every_held_quantity_is_positive"},{"rule":"every_held_sku_has_a_stock_level"}],"tag":"fault"},"question":{"declaredBy":"orders","name":"order_events","tag":"event"},"state":{"data":{"Data":{"holds":[],"stock":[["zzz",225404]]}},"fresh":0,"machines":{},"nextId":0,"now":0,"pending":[]},"tag":"notInductive"},{"after":{"data":{"Data":{"holds":[["zzzzzzzz",[{"Line":{"quantity":-3941,"sku":"z"}},{"Line":{"quantity":-3940,"sku":"zz"}}]]],"stock":[["zzz",225404]]}},"fresh":1,"machines":{},"nextId":0,"now":0,"pending":[]},"input":{"declaredBy":"orders","in":"event","name":"order_events","value":{"OrderOpened":{"lines":[{"Line":{"quantity":-3941,"sku":"z"}},{"Line":{"quantity":-3940,"sku":"zz"}}],"order":"zzzzzzzz"}}},"inputKind":{"declaredBy":"orders","name":"order_events","tag":"event","variant":"OrderPaid"},"out":[],"outcome":{"cause":"invariant","rules":[{"rule":"every_held_quantity_is_positive"},{"rule":"every_held_sku_has_a_stock_level"}],"tag":"fault"},"question":{"declaredBy":"orders","name":"order_events","tag":"event"},"state":{"data":{"Data":{"holds":[],"stock":[["zzz",225404]]}},"fresh":0,"machines":{},"nextId":0,"now":0,"pending":[]},"tag":"notInductive"},{"after":{"data":{"Data":{"holds":[["zzzzzzzz",[{"Line":{"quantity":-3941,"sku":"z"}},{"Line":{"quantity":-3940,"sku":"zz"}}]]],"stock":[["zzz",225404]]}},"fresh":1,"machines":{},"nextId":0,"now":0,"pending":[]},"input":{"declaredBy":"orders","in":"event","name":"order_events","value":{"OrderOpened":{"lines":[{"Line":{"quantity":-3941,"sku":"z"}},{"Line":{"quantity":-3940,"sku":"zz"}}],"order":"zzzzzzzz"}}},"inputKind":{"declaredBy":"orders","name":"order_events","tag":"event","variant":"OrderWithdrawn"},"out":[],"outcome":{"cause":"invariant","rules":[{"rule":"every_held_quantity_is_positive"},{"rule":"every_held_sku_has_a_stock_level"}],"tag":"fault"},"question":{"declaredBy":"orders","name":"order_events","tag":"event"},"state":{"data":{"Data":{"holds":[],"stock":[["zzz",225404]]}},"fresh":0,"machines":{},"nextId":0,"now":0,"pending":[]},"tag":"notInductive"}],"scope":{"bounds":{"except":[],"maxItems":2},"model":"model"},"service":"inventory","target":{"rule":"every_held_quantity_is_positive","tag":"invariant"}}
```

Read the line from `open`:

- Each entry is a counterexample to induction, `notInductive`: a state in which every invariant holds, and an input whose step breaks the target from that state.
- All four entries share one `question`, the topic `order_events`, so they show the same counterexample.
- The `input` is an `OrderOpened` event with the quantities -3941 and -3940. The solver picked these values and the names such as `"zzz"`.
- The `outcome` is a fault that breaks two invariants: `hold_stock` held the negative quantities.

A counterexample to induction is either a real bug or a state that no run reaches.
This one is a real bug.
The state hardly matters. From any state in which the order holds nothing yet, the step holds the negative quantities.
Orders never sends a quantity below 1, but tazuna checks each service alone, so a subscribed event may hold any value of its type.
Inventory must not depend on what orders sends.

The fix rejects an order with a quantity that is not positive:

```gleam
      use <- tazuna.require(
        table.get(ctx.data.holds, order) == Error(Nil),
        or: AlreadyHeld,
      )
      use <- tazuna.require(
        bag.all(lines, satisfying: fn(line) { line.quantity > 0 }),
        or: QuantityNotPositive,
      )
```
<!-- /break -->

<!-- break spec/without-window-invariant.patch -->
## The deadline failed from a state that no run reaches

The machine `payment_window` keeps one instance for each open order.
Its timer moves the instance from `Running` to `Passed`, and the entry of `Passed` cancels the order.
In an earlier version of the spec, the machine had no invariants:

```gleam
    invariants: [],
```

For that version, `prove` leaves the deadline undecided:

```json
{"id":"orders/properties/deadline.a_placed_order_is_confirmed_or_cancelled_in_time","kind":"Target.undecided","looked":[],"open":[{"after":{"data":{"Data":{"orders":[["zzzzzzz",{"Order":{"email":"zzz","lines":[],"pay_by":-47671,"status":{"AwaitingStock":{}},"total":11650}}]],"prices":[]}},"fresh":0,"machines":{"payment_window":[{"key":"zzzzzzz","state":{"Passed":{}}}]},"nextId":0,"now":12330,"pending":[]},"breaks":["passes"],"input":{"advance":12330,"in":"clock"},"inputKind":{"tag":"clock"},"out":[],"outcome":{"tag":"accepted"},"question":{"tag":"clock"},"state":{"data":{"Data":{"orders":[["zzzzzzz",{"Order":{"email":"zzz","lines":[],"pay_by":-47671,"status":{"AwaitingStock":{}},"total":11650}}]],"prices":[]}},"fresh":0,"machines":{"payment_window":[{"key":"zzzzzzz","state":{"Passed":{}}}]},"nextId":0,"now":0,"pending":[]},"tag":"notInductive","trigger":{"OrderPlaced":{"email":"zzzzzz","lines":[],"order":"zzzzzzz","total":42}}}],"scope":{"bounds":{"except":[{"field":["orders"],"maxItems":3}],"maxItems":2},"model":"model"},"service":"orders","target":{"deadline":"a_placed_order_is_confirmed_or_cancelled_in_time","tag":"deadline","within":960000}}
```

Read the line from `open`:

- The `input` is a clock line, and `breaks` is `passes`: as time moves on, it passes the time by which the trigger in `trigger` had to be met.
- In the `state`, the instance of the order is already `Passed`, but the order is still `AwaitingStock`, and its `pay_by` lies before `now`.

No run reaches that state.
The step that fires the timer also cancels the order, so an instance in `Passed` always belongs to a cancelled order.
The state is not a bug in the behavior.
It is a fact that the spec did not yet state.

The fix states the fact as an invariant of the machine:

```gleam
    invariants: [
      tazuna.rule(
        "a_passed_payment_window_has_cancelled_its_order",
        fn(ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Phase)) {
          ctx.state == Running
        },
      ),
    ],
```

An instance exists only while its order is open, so the invariant says that no open order has a passed payment window.
`prove` then shows that the deadline holds, and the new invariant holds too.
Do not weaken the deadline until the line goes away. That hides the question instead of answering it.
<!-- /break -->

<!-- break web/kept-charge.patch -->
## The implementation kept a late charge

This section is a deliberate edit of the implementation.
In `web/src/server/payments/payments.ts`, the `charge.succeeded` case refunds a charge that the gateway took after the order was cancelled:

```ts
            return refundIfCancelled(tx, { ...payment, status: "captured", transactionId: transaction });
```

The edit replaces that line with `return;`, so the payment keeps the late charge.
`examples/generated/payments/outputs/event.RefundCompleted.jsonl` still passes, since it refunds a charge the gateway took before the cancellation.
Three pair traces fail, among them the one that cancels the order while its charge is at the gateway:

```json
{"actual":["{\"out\":\"event\",\"value\":{\"ChargeCaptured\":{\"order\":\"0\",\"transaction\":\"\"}}}"],"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"value\":{\"ChargeCaptured\":{\"order\":\"0\",\"transaction\":\"\"}}}","{\"out\":\"event\",\"value\":{\"RefundStarted\":{\"amount\":1,\"order\":\"0\",\"transaction\":\"\"}}}","{\"external\":\"payment_gateway\",\"id\":\"?r1\",\"name\":\"refund\",\"out\":\"request\",\"payload\":{\"Refund\":{\"amount\":1,\"transaction\":\"\"}}}"],"kind":"Verify.differs","line":6,"trace":"../web/traces/examples/generated/payments/pairs/event.orders.order_events.OrderWithdrawn/response.payment_gateway.charge.Ok.jsonl"}
```

Read the line from `expected` and `actual`:

- `line` 6 is the `in` line whose window differs, and `cause` `window` says that the out lines differ.
- `expected` holds the out lines the spec gives: the captured charge, the start of a refund, and the refund request to the gateway.
- `actual` holds only the captured charge.

The spec refunds a charge taken after the cancellation, and the implementation does not, so the implementation is wrong.
The fix restores the call to `refundIfCancelled`.
The one trace per output kind did not find the bug, because its run took the money before the cancellation.
The pair trace takes the two inputs in the other order.
<!-- /break -->

<!-- break web/last-units.patch -->
## The implementation never held the last units

This section is a deliberate edit of the implementation.
In `web/src/server/inventory/inventory.ts`, a hold succeeds when the units wanted are at most the units on the shelf:

```ts
          return have !== undefined && units <= have;
```

The edit changes `units <= have` to `units < have`, so the last units on the shelf are never held.
Only `examples/generated/inventory/pairs/command.restock_product/event.orders.order_events.OrderOpened.jsonl` fails.
`verify` prints this line for it:

```json
{"actual":["{\"out\":\"event\",\"value\":{\"StockHoldFailed\":{\"order\":\"0\"}}}"],"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"value\":{\"StockHeld\":{\"lines\":[{\"Line\":{\"quantity\":1,\"sku\":\"MUG\"}}],\"order\":\"0\"}}}"],"kind":"Verify.differs","line":5,"trace":"../web/traces/examples/generated/inventory/pairs/command.restock_product/event.orders.order_events.OrderOpened.jsonl"}
```

Read the line from `expected` and `actual`:

- The trace restocks one mug and then opens an order for one mug.
- `expected` holds `StockHeld` for the one mug, and `actual` holds `StockHoldFailed`.

The implementation is wrong, and the fix restores `<=`.
That trace finds the bug only because two values happen to meet.
A restock tries 1 unit, from the rule `units_are_positive`, and an order's quantity tries 1, which `model()` lists for the order events.
So choose with care the values that no rule names, write end-to-end tests for the runs your users depend on, and verify their traces too.
<!-- /break -->
