# The shop sample

A small online shop has three services that talk through events, two external systems (a payment gateway and a mail provider), a deadline and money.
`spec/` is its spec, and `web/` is an implementation as a team would build it.
This page reads four lines that tazuna printed for the shop, to decide what to fix.
It takes the [todo tutorial](../todo/README.md) as known.

## The shop

An order goes through these steps:

1. A customer places an order. Orders prices each line from its price list and publishes `OrderOpened`.
2. Inventory holds the stock for all lines of the order or for none, and publishes `StockReserved` or `StockShort`.
3. Once the stock is held, orders publishes `PaymentDue` with the total.
4. Payments charges it at the gateway and publishes `PaymentTaken` or `PaymentFailed`.
5. Orders confirms a paid order and mails the customer.

The timer of the machine `payment_window` cancels an order that is not paid within 15 minutes.
It may fire up to a minute late, so the deadline promises 16 minutes.
The gateway may take the money after the cancellation, so payments refunds a late charge too.

`spec/src/shop_spec.gleam` has `spec()` and `model()`.
Each service is a module in `spec/src/shop_spec/`, such as `orders.gleam`, with what other services may see: its data, its topic and the events on it.
The rest of a service is in the directory of the same name, so the service itself is `orders/service.gleam`.
A service records events of its own under other names than those that it publishes: orders records `OrderPlaced` and publishes `OrderOpened`.

## Run the commands

You need Gleam and Erlang/OTP as in the [README](../../README.md#get-started), and Node 24 or later.
Run these in `spec/`:

```sh
gleam run -m tazuna -- check shop_spec
gleam run -m tazuna -- prove shop_spec --model model
gleam run -m tazuna -- explore shop_spec --model model
gleam run -m tazuna -- generate shop_spec --model model --seed 3
```

`check` accepts each service:

```json
{"kind":"Check.passed","service":"orders"}
{"kind":"Check.passed","service":"inventory"}
{"kind":"Check.passed","service":"payments"}
```

`prove` shows that every property holds, each with `stepsWithinBounds` in `assumes`.
`explore` reaches every output kind and writes a trace for each to `examples/generated/`.
`generate` writes 50 long runs of each service to `examples/generated_runs/`, and `kindsNotTaken` is empty for each, so every kind of input is in some run.
The command names seed 3 because with some seeds, such as 2, no run has the timer of an order's payment window.
Git ignores the directory, so run `generate` before you verify the implementation.

Then run these in `web/`:

```sh
npm ci
npm run verify
npx playwright install chromium
npm run e2e
npm run verify:e2e
```

`npm ci` installs the app's packages.
`npm run verify` feeds the inputs of the traces in `spec/examples/generated/` and `spec/examples/generated_runs/` to the service that each trace names, records what it does, and runs `verify` on that.
`npx playwright install chromium` installs the browser for the tests.
`npm run e2e` runs them, recording one trace for each service and test, and `npm run verify:e2e` verifies those.
[The web README](web/README.md) describes the recorder.

Every trace passes, as this one does:

```json
{"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"../web/traces/examples/generated/payments/outputs/event.RefundCompleted.jsonl"}
```

Each of the next four sections applies one patch, two to the spec and two to the implementation.
In `spec/` or `web/`, `git apply <patch>` applies one and `git apply -R <patch>` undoes it, so undo each before you apply the next.
For the first section, run this in `spec/`:

```sh
git apply without-quantity-check.patch
```

CI checks that the commands still print the lines shown.

## Inventory trusted another service's event

<!-- break spec/without-quantity-check.patch -->

### The change

The patch is `spec/without-quantity-check.patch`.
The own command `hold_stock` holds stock for the lines of an `OrderOpened` event.
Patched, it takes the event's quantities on trust:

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

### The line

Run `prove` again.
It leaves the invariant `every_held_quantity_is_positive` undecided.
Parts are left out as `...`, and the first of four `open` entries is whole:

```json
{"id":"inventory/properties/invariant.every_held_quantity_is_positive","kind":"Target.undecided","open":[{"after":{"data":{"Data":{"holds":[["zzzzzz",[{"Line":{"quantity":-31891,"sku":"z"}},{"Line":{"quantity":-21655,"sku":"zz"}}]]],"stock":[["zz",21656]]}},"fresh":1,"machines":{},"nextId":0,"now":0,"pending":[]},"input":{"declaredBy":"orders","in":"event","name":"order_events","value":{"OrderOpened":{"lines":[{"Line":{"quantity":-31891,"sku":"z"}},{"Line":{"quantity":-21655,"sku":"zz"}}],"order":"zzzzzz"}}},"inputKind":{"declaredBy":"orders","name":"order_events","tag":"event","variant":"OrderOpened"},"out":[],"outcome":{"cause":"invariant","rules":[{"rule":"every_held_quantity_is_positive"},{"rule":"every_held_sku_has_a_stock_level"}],"tag":"fault"},"question":{"declaredBy":"orders","name":"order_events","tag":"event"},"state":{"data":{"Data":{"holds":[],"stock":[["zz",1]]}},"fresh":0,"machines":{},"nextId":0,"now":0,"pending":[]},"tag":"notInductive"},{...,"variant":"PaymentDue"},...},{...,"variant":"OrderPaid"},...},{...,"variant":"OrderWithdrawn"},...}],"scope":{"bounds":{"except":[],"maxItems":2},"model":"model"},"service":"inventory","target":{"rule":"every_held_quantity_is_positive","tag":"invariant"}}
```

### How to read it

Read the entry in `open`:

- `tag` is `notInductive`, so this is a counterexample to induction: a state in which every invariant holds, and an input that breaks one from there.
- There are four entries, one for each kind of event on the topic `order_events`. They share one `question`, which is the topic, and so they show the same counterexample.
- `input` is an `OrderOpened` event with the quantities -31891 and -21655. The solver chose these values, and names such as `"zzzzzz"`.
- `outcome` is a fault that breaks two invariants, for two reasons. The quantities are negative. And the SKU `"z"` has no stock level, which the comparison with the stock let through, because a negative number is below any stock.

### Whose mistake it is

This is a [real mistake](../../docs/concepts.md#a-counterexample-to-induction-is-a-decision-about-the-spec) of the spec.
The state hardly matters: from any state in which the order holds nothing yet, the step holds a negative quantity.
Orders never sends a quantity below 1, but inventory takes an event as [any value of its type](../../docs/concepts.md#what-comes-from-outside-is-any-value) and must not depend on what orders sends.

### The fix

Refuse an order with a quantity that is not positive:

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

## The deadline failed from a state that no run reaches

<!-- break spec/without-window-invariant.patch -->

### The change

The patch is `spec/without-window-invariant.patch`.
The machine `payment_window` keeps one instance for each open order.
Its timer moves the instance from `Running` to `Passed`, and entering `Passed` cancels the order.
Patched, the machine has no invariants:

```gleam
invariants: [],
```

### The line

Run `prove` again.
It leaves the deadline undecided.
The state after the step is left out:

```json
{"id":"orders/properties/deadline.a_placed_order_is_confirmed_or_cancelled_in_time","kind":"Target.undecided","open":[{"after":{...},"breaks":["passes"],"input":{"advance":1,"in":"clock"},"inputKind":{"tag":"clock"},"out":[],"outcome":{"tag":"accepted"},"question":{"tag":"clock"},"state":{"data":{"Data":{"orders":[[{"fresh":"id1"},{"Order":{"email":"","lines":[],"pay_by":-60000,"status":{"AwaitingStock":{}},"total":1}}]],"prices":[]}},"fresh":1,"machines":{"payment_window":[{"key":{"fresh":"id1"},"state":{"Passed":{}}}]},"nextId":0,"now":0,"pending":[]},"tag":"notInductive","trigger":{"OrderPlaced":{"email":"zzz","lines":[],"order":{"fresh":"id1"},"total":17}}}],"scope":{"bounds":{"except":[{"field":["orders"],"maxItems":3}],"maxItems":2},"model":"model"},"service":"orders","target":{"deadline":"a_placed_order_is_confirmed_or_cancelled_in_time","tag":"deadline","within":960000}}
```

### How to read it

Read the entry in `open`:

- `tag` is `notInductive` again.
- `input` is a clock line.
- `breaks` is `passes`: time moves past the moment by which the event in `trigger` had to be answered. The other values are `opensLate`, where an event that `after` picks gets no due time in time, and `movesLater`, where a waiting due time goes or moves later before its event comes.
- In `state`, the order's instance is already `Passed`, yet the order is still `AwaitingStock`, and its `pay_by` lies before `now`.

### Whose mistake it is

No run reaches that state, because the step that fires the timer also cancels the order.
So the service does the right thing here, and the spec lacks a fact.

### The fix

State the fact as an invariant of the machine:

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

An instance exists only while its order is open, so this says that no open order has a passed payment window.
Then `prove` shows the deadline, and the new invariant too.

<!-- /break -->

## The implementation kept a late charge

<!-- break web/kept-charge.patch -->

### The change

The patch is `web/kept-charge.patch`, an edit made on purpose.
In `web/src/server/payments/payments.ts`, the case `charge.succeeded` refunds a charge that the gateway took after the order was cancelled:

```ts
return refundIfCancelled(tx, { ...payment, status: "captured", transactionId: transaction });
```

The edit puts `return;` there, so the charge is kept.

### The line

Run `npm run verify` again.
`examples/generated/payments/outputs/event.RefundCompleted.jsonl` still passes, since it refunds a charge the gateway took before the cancellation.
Only `examples/generated_runs/payments/20.jsonl` fails.
It is one of the long runs of `generate`:

```json
{"actual":["{\"out\":\"event\",\"value\":{\"ChargeCaptured\":{\"order\":\"0\",\"transaction\":\"\"}}}"],"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"value\":{\"ChargeCaptured\":{\"order\":\"0\",\"transaction\":\"\"}}}","{\"out\":\"event\",\"value\":{\"RefundStarted\":{\"amount\":2,\"order\":\"0\",\"transaction\":\"\"}}}","{\"external\":\"payment_gateway\",\"id\":\"?r1\",\"name\":\"refund\",\"out\":\"request\",\"payload\":{\"Refund\":{\"amount\":2,\"transaction\":\"\"}}}"],"kind":"Verify.differs","line":21,"trace":"../web/traces/examples/generated_runs/payments/20.jsonl"}
```

### How to read it

- `kind` is `Verify.differs`, so the trace of the implementation does not match the spec.
- `line` is 21, which is the `in` line whose outputs differ.
- `cause` is `window`, which says that it is the `out` lines that differ.
- `expected` has the captured charge, the start of a refund and the refund request to the gateway.
- `actual` has only the captured charge.

### Whose mistake it is

The spec refunds and the implementation does not, so the implementation is wrong.
In that run the order is withdrawn while its charge is at the gateway, and only then does the gateway answer.
A test written by hand tends to miss that order of inputs.

### The fix

Restore the call to `refundIfCancelled`.

<!-- /break -->

## The implementation never held the last units

<!-- break web/last-units.patch -->

### The change

The patch is `web/last-units.patch`, also an edit made on purpose.
In `web/src/server/inventory/inventory.ts`, a hold succeeds when the units wanted are at most the units on the shelf:

```ts
return have !== undefined && units <= have;
```

The edit makes `units <= have` into `units < have`, so the last units are never held.

### The line

Run `npm run verify` again.
`examples/generated/inventory/outputs/event.StockHeld.jsonl` still passes, since its run opens an order without lines.
Some of the long runs fail, and this is the line for one:

```json
{"actual":["{\"out\":\"event\",\"value\":{\"StockHoldFailed\":{\"order\":\"0\"}}}"],"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"value\":{\"StockHeld\":{\"lines\":[{\"Line\":{\"quantity\":1,\"sku\":\"a\"}}],\"order\":\"0\"}}}"],"kind":"Verify.differs","line":32,"trace":"../web/traces/examples/generated_runs/inventory/40.jsonl"}
```

### How to read it

- `kind` is `Verify.differs` again.
- `line` is 32, where the trace opens an order for one unit of product `a`, of which it has put one unit in stock.
- `cause` is `window`, so the `out` lines differ.
- `expected` is `StockHeld`.
- `actual` is `StockHoldFailed`.

### Whose mistake it is

The implementation is wrong.
The run finds the mistake only because two numbers happen to be equal.
Half of the time an input takes a number that the state holds, such as the units on the shelf.
Otherwise it takes 0, 1, 2 or a number near one in the spec.
So an order often asks for exactly what is in stock.

A run that needs a number which the spec only computes, such as the sum of two orders, can be missing.
So write tests of your own for the runs that your users depend on, record them, and verify those traces too.

### The fix

Restore `<=`.

<!-- /break -->
