# The shop sample

A customer places an order. The shop holds the units, charges the customer, and confirms the order or cancels it within 16 minutes.
Three services do this, and each rests on what the others promise.

| Service | What it does | What the others may rest on |
| --- | --- | --- |
| [orders](src/shop_spec/orders.gleam) | takes orders, and decides | [orders_contract](src/shop_spec/orders_contract.gleam): no order is both confirmed and cancelled, each is one of them in 16 minutes, and no order or payment is for nothing |
| [inventory](src/shop_spec/inventory.gleam) | holds the units of an order | [inventory_contract](src/shop_spec/inventory_contract.gleam): only its messages |
| [payments](src/shop_spec/payments.gleam) | charges, and gives money back | [payments_contract](src/shop_spec/payments_contract.gleam): only what was due is taken |
| [payment gateway](src/shop_spec/payment_gateway.gleam), not ours | takes the money | each charge is answered once, in 5 minutes |
| [mail provider](src/shop_spec/mail_provider.gleam), not ours | writes to the customer | nothing |

- `web/` is the program: a web shop in TypeScript. [Its README](web/README.md) shows how its runs are written down.
- `patches/` holds the changes that this page tries.

New here? Start with the [todo sample](../todo/README.md), which explains each command.

## Before you start

You need the [Gleam and Erlang/OTP of the README](../../README.md#get-started), and Node 24 or later.
The sample uses the tazuna of the repository it lies in, so clone the repository at the tag of a release:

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

```json
{"kind":"Rule.holds","rule":"orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled"}
{"kind":"Rule.holds","rule":"orders.deadlines.every_order_is_confirmed_or_cancelled_in_16_minutes"}
{"kind":"Rule.holds","rule":"inventory.always.no_confirmed_order_loses_its_units"}
{"kind":"Rule.holds","rule":"inventory.own_deadlines.no_units_are_held_after_17_minutes"}
{"kind":"Rule.holds","rule":"payments.own_deadlines.a_cancelled_order_has_its_money_back_in_7_minutes"}
{"kind":"External.assumed","external":"payment_gateway","rules":[...,"payment_gateway.deadlines.every_charge_is_answered_in_5_minutes"]}
```

Each service is proved alone. Of the others it knows only what they promise.
The 17 minutes of inventory are the 16 of orders, and one for the message.
The last line is what nobody proves: what we count on from the gateway.

### A promise is left out

Orders still never confirms and cancels the same order, but no longer promises it:

```sh
git apply patches/promise-left-out.patch
```

<!-- exits 2 -->
```sh
gleam run -m tazuna -- prove shop_spec
```

```json
{"kind":"Rule.undecided","rule":"inventory.always.no_confirmed_order_loses_its_units","brokenFrom":[{"state":{...,"sent":{"order_messages":[{"id":"message1","at":0,"value":{"Cancelled":{"order":"order1"}},"heard":false},{"id":"message2","at":0,"value":{"Confirmed":{"order":"order1"}},"heard":false}]},...},"input":{"in":"arrival","of":"message1"},"outputs":[{"out":"event","value":{"Released":{"order":"order1","lines":[]}}}],...}
{"kind":"Rule.undecided","rule":"payments.always.no_confirmed_order_is_refunded",...}
```

Orders has sent both `Cancelled` and `Confirmed` for one order. Inventory puts the units back, and payments the money.
It is the two others that can no longer be proved, and not orders.

```sh
git apply -R patches/promise-left-out.patch
```

### Can the gateway do what we count on?

Payments no longer promises the gateway that it charges each order once:

```sh
git apply patches/charged-twice.patch
```

<!-- exits 2 -->
```sh
gleam run -m tazuna -- prove shop_spec
```

```json
{"kind":"Rule.undecided","rule":"payment_gateway.can_keep.every_charge_is_answered_in_5_minutes","noMessageFound":[{"state":{"now":300000,"sent":{"gateway_replies":[{"id":"message3","at":0,"value":{"Charged":{"order":"order1","amount":1}}}],"gateway_requests":[{"id":"message1","at":0,"value":{"Charge":{"order":"order1","amount":2}}},{"id":"message2","at":0,"value":{"Charge":{"order":"order1","amount":1}}}]}},"due":[{"of":"message1","by":300000}]}]}
{"kind":"Rule.holdsIf","rule":"payments.own_deadlines.a_cancelled_order_has_its_money_back_in_7_minutes","theseHold":["payment_gateway.can_keep.every_charge_is_answered_in_5_minutes"]}
```

We count on one answer for each order, and on an answer to each charge. With two charges for one order, nobody can do both.
What rests on a thing that nobody can do is worth nothing, so `prove` says so.

```sh
git apply -R patches/charged-twice.patch
```

## A mistake in the spec

Orders forgets to check that an order still waits for its payment when it hears that the money was taken:

```sh
git apply patches/cancelled-then-paid.patch
```

<!-- exits 1 -->
```sh
gleam run -m tazuna -- explore shop_spec --model small
```

```json
{"kind":"Rule.violated","rule":"orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled","trace":"examples/generated/orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled.jsonl",...}
{"kind":"Rule.holdsIf","rule":"inventory.always.no_confirmed_order_loses_its_units","theseHold":["orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled"]}
{"kind":"Rule.holdsIf","rule":"payments.always.no_confirmed_order_is_refunded","theseHold":["orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled"]}
```

`holdsIf` names whom the broken promise reaches. The run is in the file that `trace` names, and ends so:

```sh
tail -n 8 examples/generated/orders.promises.order_messages.no_order_is_both_confirmed_and_cancelled.jsonl
```

```json
{"out":"message","topic":"order_messages","value":{"Cancelled":{"order":{"made":"order1"}}}}
{"in":"sent","by":"payments","ago":0,"messages":[{"id":"...","topic":"payment_messages","value":{"PaymentTaken":{"order":{"made":"order1"},"amount":...}}}]}
{"out":"message","topic":"order_messages","value":{"Confirmed":{"order":{"made":"order1"}}}}
```

`in` lines with `sent` say that a message is on its way, and `arrival` that it is there.

```sh
git apply -R patches/cancelled-then-paid.patch
```

## Does the program do what the spec says?

Write 50 long runs for each service. In them, messages come late, twice, in any order, or not yet:

```sh
gleam run -m tazuna -- generate shop_spec --model small
```

```json
{"kind":"Generate.written","service":"payments","model":"small","seed":1,"directory":"examples/generated_runs/payments","runs":50,"inputs":2014,"notTaken":[]}
```

`npm run verify` plays them to the program, one service at a time, and compares:

```sh
(cd web && npm ci --ignore-scripts)
npm --prefix web run verify
```

```json
{"kind":"Verify.passed","trace":"web/traces/generated_runs/payments/13.jsonl","service":"payments","notJudged":[...,"payments.own_deadlines.a_cancelled_order_has_its_money_back_in_7_minutes"]}
```

All pass. `notJudged` are rules that ask about messages which payments may not have got, such as an answer of the gateway on its way.

### The money of a cancelled order is kept

The gateway takes the money after the order was cancelled, and the program forgets to give it back:

```sh
git apply patches/kept-charge.patch
```

<!-- exits 1 -->
```sh
npm --prefix web run verify
```

```json
{"kind":"Verify.differs","trace":"web/traces/generated_runs/payments/13.jsonl","service":"payments","line":24,"now":300000,"input":{"in":"arrival","of":"message10"},"cause":"outputs","onlyInSpec":[{"out":"event","value":{"RefundAsked":{"order":"order2","amount":6}}},{"out":"message","topic":"gateway_requests","value":{"Refund":{"order":"order2","amount":6}}}],"onlyInTrace":[{"out":"event","value":{"ChargeTaken":{"order":"order2","amount":6}}},{"out":"message","topic":"payment_messages","value":{"PaymentTaken":{"order":"order2","amount":6}}}]}
```

```sh
git apply -R patches/kept-charge.patch
```

### The last unit is never sold

The program writes `<` where it means `<=`:

```sh
git apply patches/last-units.patch
```

<!-- exits 1 -->
```sh
npm --prefix web run verify
```

```json
{"kind":"Verify.differs","trace":"web/traces/generated_runs/inventory/01.jsonl","service":"inventory","line":25,"now":0,"input":{"in":"arrival","of":"orders-6"},"cause":"outputs","onlyInSpec":[{"out":"event","value":{"Held":{"order":"order2","lines":[{"Line":{"sku":"b","quantity":1}}]}}},{"out":"message","topic":"stock_messages","value":{"StockHeld":{"order":"order2"}}}],"onlyInTrace":[{"out":"event","value":{"Short":{"order":"order2"}}},{"out":"message","topic":"stock_messages","value":{"StockShort":{"order":"order2"}}}]}
```

```sh
git apply -R patches/last-units.patch
```

<!-- /run -->

## Where to go next

- [The program](web/README.md): how to write down what your own services do.
- [Concepts](../../docs/concepts.md): before your own spec.
