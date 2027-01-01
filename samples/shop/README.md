# The shop sample

A customer places an order.
The shop holds the units, charges the customer, and confirms the order or cancels it within 16 minutes.
Three services do this, and each counts on what the others promise.

This page shows how promises between services work, and what you do when one is missing.
It goes on from the [todo sample](../todo/README.md).

| Who | What it does |
| --- | --- |
| [orders](src/shop_spec/orders.gleam) | takes orders, and decides |
| [inventory](src/shop_spec/inventory.gleam) | holds the units of an order |
| [payments](src/shop_spec/payments.gleam) | charges, and gives money back |
| [payment gateway](src/shop_spec/payment_gateway.gleam), an external | takes the money |
| [mail provider](src/shop_spec/mail_provider.gleam), an external | sends the mails to the customer |

The services talk through messages.
`web/` is the program, a web shop in TypeScript, and [its page](web/README.md) shows how it writes down what it does.
`patches/` holds the changes that this page tries.

## What a promise is

A promise is a rule about the messages that a service sends.
Whoever hears those messages may count on it.
This one is in [`orders_contract.gleam`](src/shop_spec/orders_contract.gleam), and says that orders never both confirms and cancels an order:

```gleam
pub fn no_order_is_both_confirmed_and_cancelled() -> Rule(
  fn(OrderMessage, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(message: OrderMessage, _sent_at, past) {
    case message {
      Confirmed(order:) -> !was_sent(past, Cancelled(order:))
      Cancelled(order:) -> !was_sent(past, Confirmed(order:))
      Placed(..) | PaymentDue(..) -> True
    }
  })
}
```

Orders lists it in the `promises` of its `send`, and so has to keep it.

## Before you start

You need what the [todo sample](../todo/README.md#before-you-start) needs.
The sample is in the same repository:

```sh
git clone --branch v0.9.0 https://github.com/natsuzora-dev/tazuna.git
cd tazuna/samples/shop
```

Every command below runs in `samples/shop`.

<!-- scripts/check-readme runs what stands between these comments, and compares each json block with what was printed. -->
<!-- run -->

## Do the services fit together?

```sh
gleam run -m tazuna -- prove shop_spec
```

Among its lines are these:

```json
{"kind":"External.assumed","external":"payment_gateway","rules":[...,"payment_gateway.deadlines.every_charge_is_answered_in_5_minutes"]}
{"kind":"Rule.holds","rule":"orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled"}
{"kind":"Rule.holds","rule":"orders.deadlines.every_order_is_confirmed_or_cancelled_in_16_minutes"}
{"kind":"Rule.holds","rule":"inventory.always.no_confirmed_order_loses_its_units"}
{"kind":"Rule.holds","rule":"inventory.own_deadlines.no_units_are_held_after_17_minutes"}
{"kind":"Rule.holds","rule":"payments.own_deadlines.a_cancelled_order_has_its_money_back_in_7_minutes"}
{"kind":"Rule.holds","rule":"payment_gateway.can_keep.every_charge_is_answered_in_5_minutes"}
```

The name of a rule starts with who has it: here orders, inventory, payments or the gateway.
Each service is proved on its own, with [what it may rest on](../../docs/concepts.md#what-others-may-rest-on).
So inventory can promise itself 17 minutes: the 16 of orders, and one for the message to arrive.

`External.assumed` lists what is counted on from the [external](../../docs/concepts.md#a-spec-is-services-and-externals).

### A rule that is there for the proof

Nobody wants `orders.always.the_data_agree_with_what_was_sent` for its own sake.
It says that the data of orders still shows what orders has told the others.
Orders promises things about its messages, and it decides what to send by its data.
This rule is the link between the two, a [partner](../../docs/concepts.md#which-rule-to-write) of the promises.
Without it, `prove` leaves two promises of orders and its deadline undecided.

## A promise is left out

The patch takes `no_order_is_both_confirmed_and_cancelled` out of the promises of orders.
The code of orders stays as it was:

```sh
git apply patches/promise-left-out.patch
```

<!-- exits 2 -->
```sh
gleam run -m tazuna -- prove shop_spec
```

```json
{"kind":"Rule.undecided","rule":"inventory.always.no_confirmed_order_loses_its_units","brokenFrom":[{"state":{...,"sent":{"order_messages":[{...,"value":{"Cancelled":{"order":"order1"}},...},{...,"value":{"Confirmed":{"order":"order1"}},...}]},...},"input":{"in":"arrival","of":"message1"},"outputs":[{"out":"event","value":{"Released":...}}],...}
{"kind":"Rule.undecided","rule":"payments.always.no_confirmed_order_is_refunded",...}
```

Read three parts of the first line:

- In `state`, under `sent`, orders has sent both `Cancelled` and `Confirmed` for `order1`.
- `input` is the arrival of `message1`, the `Cancelled`.
- `outputs` shows that inventory then releases the units of a confirmed order.

The two lines are about inventory and payments, and no line is about orders.
Orders still does what it did. The others can no longer count on it.

What to do: ask whether orders can ever send both.
It cannot, so the promise is what is missing.
Put it back:

```sh
git apply -R patches/promise-left-out.patch
```

## The gateway is asked for too much

The patch takes the promise `every_order_is_charged_once` out of payments:

```sh
git apply patches/charged-twice.patch
```

<!-- exits 2 -->
```sh
gleam run -m tazuna -- prove shop_spec
```

```json
{"kind":"Rule.undecided","rule":"payment_gateway.can_keep.every_charge_is_answered_in_5_minutes","noMessageFound":[{"state":{...,"sent":{"gateway_replies":[{...,"value":{"Charged":{"order":"order1","amount":1}}}],"gateway_requests":[{"id":"message1",...,"value":{"Charge":{"order":"order1","amount":2}}},{...,"value":{"Charge":{"order":"order1","amount":1}}}]}},"due":[{"of":"message1",...}]}]}
{"kind":"Rule.holdsIf","rule":"payments.own_deadlines.a_cancelled_order_has_its_money_back_in_7_minutes","theseHold":["payment_gateway.can_keep.every_charge_is_answered_in_5_minutes"]}
```

The first line is about the gateway, not about payments: `can_keep` asks whether the gateway [can keep its promises](../../docs/concepts.md#a-spec-is-services-and-externals).
In its `state`, payments has sent two charges for `order1`, of 2 and of 1, and the gateway has answered the one of 1.
`due` says that the answer to the other, `message1`, is due now.
The gateway promised one answer for each order, so it has nothing left that it may send.

The second line says that a deadline of payments rests on this one.

What to do: either payments charges each order once, and promises it, or you count on less from the gateway.
Here the promise is right:

```sh
git apply -R patches/charged-twice.patch
```

## A mistake in the spec

The patch makes orders confirm an order when the money is taken, even if the order is cancelled:

```sh
git apply patches/cancelled-then-paid.patch
```

<!-- exits 1 -->
```sh
gleam run -m tazuna -- explore shop_spec --model small
```

```json
{"kind":"Rule.violated","rule":"orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled","trace":"examples/generated/orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled.jsonl","lastStep":{"state":{...,"status":{"Cancelled":{}}...},"input":{"in":"arrival","of":"message6"},"outputs":[...,{"out":"message","topic":"order_messages","value":{"Confirmed":...}},...],...}}
{"kind":"Rule.holdsIf","rule":"inventory.always.no_confirmed_order_loses_its_units","theseHold":["orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled"]}
{"kind":"Rule.holdsIf","rule":"payments.always.no_confirmed_order_is_refunded","theseHold":["orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled"]}
```

Two rules are now violated: this promise, and the rule that is there for the proof.
In `lastStep` of the first line above, the order is `Cancelled` in `state`, `input` is the arrival of a message, and `outputs` has `Confirmed`.
The two [`holdsIf`](../../docs/concepts.md#a-rule-that-holds-as-long-as-others-do) lines show whom this broken promise reaches: `theseHold` names it.

`trace` names the file with the whole run. Its end shows how it came about:

```sh
tail -n 10 examples/generated/orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled.jsonl
```

```json
{"in":"command","name":"cancel_order",...}
{"out":"message","topic":"order_messages","value":{"Cancelled":{"order":{"made":"order1"}}}}
{"in":"sent","by":"payments","ago":0,"messages":[{"id":"message6","topic":"payment_messages","value":{"PaymentTaken":...}}]}
{"in":"arrival","of":"message6"}
{"out":"message","topic":"order_messages","value":{"Confirmed":{"order":{"made":"order1"}}}}
```

The customer cancels, and then the message arrives that the money was taken.

What to do: change orders, not the promise.

```sh
git apply -R patches/cancelled-then-paid.patch
```

## Does the program do what the spec says?

Write 50 long runs for each service:

```sh
gleam run -m tazuna -- generate shop_spec --model small
```

```json
{"kind":"Generate.written","service":"payments","model":"small","seed":1,"directory":"examples/generated_runs/payments",...}
```

`npm run verify` gives the inputs of all runs in `examples/` to the program, one service at a time, and compares what it does with the spec:

```sh
(cd web && npm ci --ignore-scripts)
npm --prefix web run verify
```

```json
{"kind":"Verify.passed","trace":"web/traces/generated_runs/payments/13.jsonl","service":"payments",...}
```

All pass.
For `notJudged` in a line, see [what `verify` says](../../docs/guarantees.md#what-verify-says).

### The money of a cancelled order is kept

The patch changes the program: when the gateway takes the money of a cancelled order, the program no longer gives it back.

```sh
git apply patches/kept-charge.patch
```

<!-- exits 1 -->
```sh
npm --prefix web run verify
```

Several traces differ. This is one:

```json
{"kind":"Verify.differs","trace":"web/traces/generated_runs/payments/13.jsonl","service":"payments","line":24,...,"input":{"in":"arrival","of":"message10"},"cause":"outputs","onlyInSpec":[{"out":"event","value":{"RefundAsked":...}},...],"onlyInTrace":[{"out":"event","value":{"ChargeTaken":...}},...]}
```

`onlyInSpec` is what the spec does for the input on line 24 and the program did not: it asks for a refund.
`onlyInTrace` is what the program did instead: it takes the money.
The lines of the trace that lead there are these:

```sh
sed -n '13,15p;23,26p' web/traces/generated_runs/payments/13.jsonl
```

```json
{"in":"sent","by":"orders","ago":0,"messages":[{"id":"orders-4","topic":"order_messages","value":{"Cancelled":{"order":"order2"}}}]}
{"out":"event","value":{"ChargeUnwanted":{"order":"order2","amount":6}}}
{"in":"sent","by":"payment_gateway","ago":0,"messages":[{"id":"message10","topic":"gateway_replies","value":{"Charged":{"order":"order2","amount":6}}}]}
{"in":"arrival","of":"message10"}
{"out":"event","value":{"ChargeTaken":{"order":"order2","amount":6}}}
```

The order is cancelled while the gateway has the charge, and then the gateway says that it took the money.

What to do: fix the program.

```sh
git apply -R patches/kept-charge.patch
```

### The last unit is never sold

The patch writes `<` in the program where it means `<=`:

```sh
git apply patches/last-units.patch
```

<!-- exits 1 -->
```sh
npm --prefix web run verify
```

```json
{"kind":"Verify.differs","trace":"web/traces/generated_runs/inventory/01.jsonl","service":"inventory","line":25,...,"onlyInSpec":[{"out":"event","value":{"Held":...}},...],"onlyInTrace":[{"out":"event","value":{"Short":...}},...]}
```

The spec holds the units, and the program says that there are too few.
Look at the trace just before line 25:

```sh
sed -n '23,27p' web/traces/generated_runs/inventory/01.jsonl
```

```json
{"out":"event","value":{"Restocked":{"sku":"b","units":1}}}
{"in":"sent","by":"orders","ago":0,"messages":[{"id":"orders-6","topic":"order_messages","value":{"Placed":{"order":"order2","lines":[{"Line":{"sku":"b","quantity":1}}]}}}]}
{"in":"arrival","of":"orders-6"}
{"out":"event","value":{"Short":{"order":"order2"}}}
```

One unit of `b` came in, and `order2` wants one.

```sh
git apply -R patches/last-units.patch
```

<!-- /run -->

## Where to go next

- [The program](web/README.md): how it writes down what it does.
- [Concepts](../../docs/concepts.md): before your own spec.
