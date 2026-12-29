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

The commands check the shop's spec, write its test inputs, and verify its implementation against them.
You need the Gleam and Erlang/OTP that [the README](../../README.md#get-started) lists, and Node 24 or later.
Run these commands from `spec/`:

```sh
gleam run -m tazuna -- check shop_spec
gleam run -m tazuna -- prove shop_spec --model model
gleam run -m tazuna -- explore shop_spec --model model
gleam run -m tazuna -- generate shop_spec --model model --seed 3
```

`check` passes each service:

```json
{"kind":"Check.passed","service":"orders"}
{"kind":"Check.passed","service":"inventory"}
{"kind":"Check.passed","service":"payments"}
```

`prove` shows that every property holds, each with `stepsWithinBounds` in its `assumes`.
`explore` reaches every output kind and writes one trace for each to `examples/generated/`.
`generate` writes 50 long runs of each service to `examples/generated_runs/`.
Its `kindsNotTaken` is empty for each service, so the runs take every kind of input. With some seeds, such as 2, no run takes the timer of an order's payment window, so the command names a seed that takes it.
Git ignores that directory, so run `generate` before you verify the implementation.

`web/` runs the three services, each with its own database, and [its README](web/README.md) describes the code that records each service's trace.
Run these commands from `web/`:

```sh
npm ci
npm run verify
npx playwright install chromium
npm run e2e
npm run verify:e2e
```

`npm ci` installs the app's packages, and `npx playwright install chromium` installs the browser that the end-to-end tests run in.
`npm run verify` feeds the `in` lines of each trace in `spec/examples/generated/` and `spec/examples/generated_runs/` to the service that the trace names, records what the service does, and runs `verify` on the recorded traces.
`npm run e2e` runs the Playwright tests in a browser and records one trace per service for each test, and `npm run verify:e2e` verifies those traces.
Every trace passes:

```json
{"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"../web/traces/examples/generated/payments/outputs/event.RefundCompleted.jsonl"}
```

Each of the four sections below applies one patch beside this page, two to the spec and two to the implementation, and shows a line that the same commands then print.
CI checks that the commands still print the lines quoted here.

<!-- break spec/without-quantity-check.patch -->
## Inventory trusted another service's event

The own command `hold_stock` holds stock for the lines of an `OrderOpened` event.
With `spec/without-quantity-check.patch` applied, it takes the quantities in the event on trust:

```gleam
...
use <- tazuna.require(
  table.get(ctx.data.holds, order) == Error(Nil),
  or: AlreadyHeld,
)
case
  bag.all(lines, satisfying: fn(line) {
    state.wanted(lines, line.sku) <= state.units_of(stock, line.sku)
  })
{
  True -> Ok([state.StockHeld(order:, lines:)])
  False -> Ok([state.StockHoldFailed(order:)])
}
```

With the patch, `prove` leaves the invariant `every_held_quantity_is_positive` undecided.
The line, with parts left out as `...`, shows the first of its four `open` entries in full:

```json
{"id":"inventory/properties/invariant.every_held_quantity_is_positive","kind":"Target.undecided","open":[{"after":{"data":{"Data":{"holds":[["zzzzzz",[{"Line":{"quantity":-31891,"sku":"z"}},{"Line":{"quantity":-21655,"sku":"zz"}}]]],"stock":[["zz",21656]]}},"fresh":1,"machines":{},"nextId":0,"now":0,"pending":[]},"input":{"declaredBy":"orders","in":"event","name":"order_events","value":{"OrderOpened":{"lines":[{"Line":{"quantity":-31891,"sku":"z"}},{"Line":{"quantity":-21655,"sku":"zz"}}],"order":"zzzzzz"}}},"inputKind":{"declaredBy":"orders","name":"order_events","tag":"event","variant":"OrderOpened"},"out":[],"outcome":{"cause":"invariant","rules":[{"rule":"every_held_quantity_is_positive"},{"rule":"every_held_sku_has_a_stock_level"}],"tag":"fault"},"question":{"declaredBy":"orders","name":"order_events","tag":"event"},"state":{"data":{"Data":{"holds":[],"stock":[["zz",1]]}},"fresh":0,"machines":{},"nextId":0,"now":0,"pending":[]},"tag":"notInductive"},{...,"variant":"PaymentDue"},...},{...,"variant":"OrderPaid"},...},{...,"variant":"OrderWithdrawn"},...}],"scope":{"bounds":{"except":[],"maxItems":2},"model":"model"},"service":"inventory","target":{"rule":"every_held_quantity_is_positive","tag":"invariant"}}
```

Read the line from `open`:

- Each entry is a counterexample to induction, `notInductive`: a state in which every invariant holds, and an input whose step breaks the target from that state.
- The four entries, one per input kind of the topic `order_events`, share one `question`, the topic itself, so they show the same counterexample.
- The `input` is an `OrderOpened` event with two lines, of quantities -31891 and -21655. The solver picked these values and the names such as `"zzzzzz"`.
- The `outcome` is a fault that breaks two invariants: `hold_stock` held the negative quantities.

This counterexample to induction is [a real bug](../../docs/concepts.md#a-counterexample-to-induction-is-a-decision-about-the-spec).
The state hardly matters. From any state in which the order holds nothing yet, the step holds a negative quantity.
Orders never sends a quantity below 1, but inventory takes the event as [any value of its type](../../docs/concepts.md#what-comes-from-outside-is-any-value).
Inventory must not depend on what orders sends.

The fix rejects an order with a quantity that is not positive:

```gleam
...
use <- tazuna.require(
  table.get(ctx.data.holds, order) == Error(Nil),
  or: AlreadyHeld,
)
use <- tazuna.require(
  bag.all(lines, satisfying: fn(line) { line.quantity > 0 }),
  or: QuantityNotPositive,
)
...
```
<!-- /break -->

<!-- break spec/without-window-invariant.patch -->
## The deadline failed from a state that no run reaches

The machine `payment_window` keeps one instance for each open order.
Its timer moves the instance from `Running` to `Passed`, and the entry of `Passed` cancels the order.
With `spec/without-window-invariant.patch` applied, the machine has no invariants:

```gleam
invariants: [],
```

With the patch, `prove` leaves the deadline undecided.
The line, with the state after the step left out as `...`:

```json
{"id":"orders/properties/deadline.a_placed_order_is_confirmed_or_cancelled_in_time","kind":"Target.undecided","open":[{"after":{...},"breaks":["passes"],"input":{"advance":1,"in":"clock"},"inputKind":{"tag":"clock"},"out":[],"outcome":{"tag":"accepted"},"question":{"tag":"clock"},"state":{"data":{"Data":{"orders":[[{"fresh":"id1"},{"Order":{"email":"","lines":[],"pay_by":-60000,"status":{"AwaitingStock":{}},"total":1}}]],"prices":[]}},"fresh":1,"machines":{"payment_window":[{"key":{"fresh":"id1"},"state":{"Passed":{}}}]},"nextId":0,"now":0,"pending":[]},"tag":"notInductive","trigger":{"OrderPlaced":{"email":"zzz","lines":[],"order":{"fresh":"id1"},"total":17}}}],"scope":{"bounds":{"except":[{"field":["orders"],"maxItems":3}],"maxItems":2},"model":"model"},"service":"orders","target":{"deadline":"a_placed_order_is_confirmed_or_cancelled_in_time","tag":"deadline","within":960000}}
```

Read the line from `open`:

- The `input` is a clock line, and `breaks` is `passes`: as time moves on, it passes the time by which the trigger in `trigger` had to be met.
- In the `state`, the instance of the order is already `Passed`, but the order is still `AwaitingStock`, and its `pay_by` lies before `now`.

No run reaches that state.
The step that fires the timer also cancels the order, so an instance in `Passed` always belongs to a cancelled order.
So this counterexample to induction is [a state that no run reaches](../../docs/concepts.md#a-counterexample-to-induction-is-a-decision-about-the-spec), not a bug in the behavior.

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
Only `examples/generated_runs/payments/20.jsonl` fails. It is a long run that `generate` wrote:

```json
{"actual":["{\"out\":\"event\",\"value\":{\"ChargeCaptured\":{\"order\":\"0\",\"transaction\":\"\"}}}"],"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"value\":{\"ChargeCaptured\":{\"order\":\"0\",\"transaction\":\"\"}}}","{\"out\":\"event\",\"value\":{\"RefundStarted\":{\"amount\":2,\"order\":\"0\",\"transaction\":\"\"}}}","{\"external\":\"payment_gateway\",\"id\":\"?r1\",\"name\":\"refund\",\"out\":\"request\",\"payload\":{\"Refund\":{\"amount\":2,\"transaction\":\"\"}}}"],"kind":"Verify.differs","line":21,"trace":"../web/traces/examples/generated_runs/payments/20.jsonl"}
```

Read the line from `expected` and `actual`:

- `line` 21 is the `in` line whose window differs, and `cause` `window` says that the `out` lines differ.
- `expected` holds the `out` lines the spec gives: the captured charge, the start of a refund, and the refund request to the gateway.
- `actual` holds only the captured charge.

The spec refunds a charge taken after the cancellation, and the implementation does not, so the implementation is wrong.
The fix restores the call to `refundIfCancelled`.
In that run the order is withdrawn while its charge is at the gateway, and only then does the gateway's response arrive.
<!-- /break -->

<!-- break web/last-units.patch -->
## The implementation never held the last units

This section is a deliberate edit of the implementation.
In `web/src/server/inventory/inventory.ts`, a hold succeeds when the units wanted are at most the units on the shelf:

```ts
return have !== undefined && units <= have;
```

The edit changes `units <= have` to `units < have`, so the last units on the shelf are never held.
`examples/generated/inventory/outputs/event.StockHeld.jsonl` still passes, since its run opens an order without lines.
Some of the long runs fail, and `verify` prints this line for one of them:

```json
{"actual":["{\"out\":\"event\",\"value\":{\"StockHoldFailed\":{\"order\":\"0\"}}}"],"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"value\":{\"StockHeld\":{\"lines\":[{\"Line\":{\"quantity\":1,\"sku\":\"a\"}}],\"order\":\"0\"}}}"],"kind":"Verify.differs","line":32,"trace":"../web/traces/examples/generated_runs/inventory/40.jsonl"}
```

Read the line from `expected` and `actual`:

- The trace restocks one unit of the product `a` and, at `line` 32, opens an order for one unit of it.
- `expected` holds `StockHeld` for the one unit, and `actual` holds `StockHoldFailed`.

The implementation is wrong, and the fix restores `<=`.
The runs find the bug only because two numbers happen to meet.
Half of the time an input takes a number that the state holds, such as the units on the shelf, and else 0, 1, 2 or one around a number in the spec, so an order often asks for just the units in stock.
A run that needs a number the spec only computes, such as the sum of two orders, can be missing, so write end-to-end tests for the runs your users depend on, and verify their traces too.
<!-- /break -->
