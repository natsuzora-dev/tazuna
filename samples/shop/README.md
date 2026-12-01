# The shop sample

This sample is a small online shop, sized like a system a team would really specify: three services that talk through events, two outside systems, a deadline, and money.
It takes the spec through every tazuna command and shows what each stage found while the spec was written.
`spec/` holds the spec, a Gleam project.
`web/` holds an implementation of the shop as a team would build it today, and `verify` compares its logs with the spec.

The sample is user documentation.
tazuna's own tests never read it.
Start with the [todo sample](../todo/README.md) if you have not used tazuna before; this page assumes you know its commands.

## How the shop works

Orders runs the checkout.
It asks the other services for what it needs by publishing events, and it moves an order on when their events come back:

1. A customer places an order for one or more lines, such as two units of the product `MUG`. Orders prices each line from its price list, and publishes `OrderPlaced`.
2. Inventory holds the stock for every line of the order, or for none of them, and publishes `StockHeld` or `OutOfStock`.
3. Once the stock is held, orders publishes `PaymentDue` with the total.
4. Payments charges the total at the payment gateway, and publishes `PaymentCaptured` or `PaymentFailed`.
5. Orders confirms a paid order, and mails the customer.

An order that is not paid within 15 minutes of being placed is cancelled.
No scheduler runs a job at the exact instant, so the spec states how late the cancellation may run: the timer of the machine `payment deadline` says `firing: tazuna.late_by_at_most(firing_bound())`, one minute.
The web app's scheduler wakes every five seconds, well inside that minute; a log where the cancellation runs later fails `verify`.
For the same reason the response promises 16 minutes, not 15: 15 to pay, and the minute the cancellation may run late.
So is an order whose stock is short or whose payment fails, and the customer may cancel an order that is still open.
When an order is cancelled, inventory puts its stock back on the shelf, and payments refunds the charge if the gateway took the money.
The gateway may take the money after the order was cancelled, so payments refunds a late charge too.

Each service is one module in `spec/src/shop_spec/` that lists its parts, and the directory of the same name holds the parts by role: `state.gleam` the records, the events and `apply`, `commands.gleam` the commands and queries, and `machines.gleam`, `reactions.gleam`, `responses.gleam` and `scenarios.gleam` where the service has them. Each external is a module too, `mailer.gleam` and `payment_gateway.gleam`, and `caller.gleam` and `events.gleam` hold what the services share:

- `orders.gleam` keeps the orders and the price list. Staff run `set price`, and customers run `place order`, `cancel order`, and the query `order status`. The machine `payment deadline` has one instance per open order and cancels the order when its time to pay runs out. The reaction `checkout` turns the news from inventory and payments into the service's own commands, `request payment`, `confirm`, and `cancel for reason`, and asks the external `mailer` to mail the customer.
- `inventory.gleam` keeps the units on the shelf per product and the lines held for each open order. Staff run `restock`. The reaction `holder` runs the own command `hold` for each order placed.
- `payments.gleam` keeps one payment per order. The reaction `gateway` runs the own command `start charge` for each payment due, sends the charge to the external `payment gateway`, and runs `start refund` to refund a cancelled order's charge.

`spec/src/shop_spec.gleam` lists the services and the externals in `spec()`.
`model()` beside it holds the scope that `prove`, `explore`, and `search` check them in.

## Before you start

You need Gleam and Erlang/OTP, and Node 24 or later for the implementation in `web/`.
On its first run the launcher fetches the engine and z3 for its version.
To use an engine you built from this repository instead, set `TAZUNA_ENGINE` to its path, such as `lean/.lake/build/bin/tazuna-engine`, and put z3 on `PATH`.

Run every command below from `spec/`.
The times are from one run on an Apple M2 laptop with `--jobs 4` and an empty cache.

## Check the spec

```sh
gleam run -m tazuna -- check shop_spec
```

`check` converts the modules and checks the structure of each service:

```json
{"kind":"Check.passed","service":"orders"}
{"kind":"Check.passed","service":"inventory"}
{"kind":"Check.passed","service":"payments"}
```

The first draft of `model()` named a bound only for the orders table, and `check` printed one `Illegal.creates` line for each of the other four tables, such as `inventory: the table stock needs a create bound`.
Every table in a service's records needs a bound in the model, because `prove` checks states with that many entries and no more.
Each module's `scope()` now names them all.

## Prove what holds

```sh
gleam run -m tazuna -- prove shop_spec --jobs 4
```

`prove` checks each invariant, each `ensures` rule, the response, the `cascade` bound, and each own command, one input at a time.
It starts from any state where the invariants hold, not only from states a run reaches, and asks the solver whether one input can break the target.
It asks 291 questions and takes about 10 seconds.

The six invariants hold in the initial state:

```json
{"assumes":[],"kind":"Prove.proved","service":"payments","step":"init","target":{"rule":"no cancelled order keeps its money","tag":"invariant"}}
```

148 lines read `Prove.withinBounds`: no input breaks the target in any state that fits the model, such as three orders and two prices in orders.
Each line's `scope` lists those bounds.

### What prove found

`prove` found a real bug in inventory.
`hold` took the quantities in `OrderPlaced` on trust.
A hold for a quantity of -22775 adds stock instead of taking it, another order can then hold that stock, and cancelling the first order takes stock below zero:

```
holds: order ~35 holds -22775 units, stock 3275
input: OrderCancelled for order ~35
outcome: fault invariant no stock level is negative
```

Orders never sends such a quantity, but inventory must not depend on that: an event from another service is an input like any other.
`hold` now rejects an order with a quantity that is not positive.

Two counterexamples showed states that no run reaches, and each led to one more invariant:

- After the fix, the same cancellation broke the invariant from a state that held a negative quantity. `hold` no longer makes such a hold, but `prove` did not know that, because it checks every state where the invariants hold. The invariant `every held quantity is positive` says so, and `prove` now uses it.
- In orders, a clock line broke the response from a state where the `payment deadline` of an open order had already passed. That state cannot happen: the clock line that fires a passed deadline cancels its order in the same step. The machine invariant `a passed deadline has cancelled its order` says so.

This is the usual way to work with `prove`.
A counterexample from a state no run reaches tells you which fact the spec relies on but does not state.

### Own commands that commute

Some lines ask whether two own commands commute, such as `own command take and own command take commute`.
If one step queued both, the result would depend on which runs first.

`prove` reads off the code which own commands a step can queue together, and with which inputs:

- An event line applies one event, so each reaction runs once on it and takes one clause of its `case`. Each clause sends at most one own command, so no step queues two `start charge` commands, or `request payment` with the `cancel for reason` of `OutOfStock`, and `prove` does not ask whether such commands commute.
- A clock line fires one timer, so when two payment deadlines pass at once, each `cancel for reason` comes from a clock line of its own, and no step queues two of them.

So every commute line reads `Prove.withinBounds`, and `prove` exits 0.

## Test the scenarios

```sh
gleam run -m tazuna -- test shop_spec --update
gleam run -m tazuna -- test shop_spec
```

Orders has two scenarios:

- `a paid order is confirmed` sets the price of `MUG`, orders two mugs, receives `StockHeld` and `PaymentCaptured`, asks for the order's status, and answers the mail.
- `an unpaid order is cancelled` receives `StockHeld` but no payment. The status reads `AwaitingPayment` after 14 minutes, and after 15 minutes the payment deadline fires, the order is cancelled with the reason `NotPaidInTime`, and the mail goes out.

`test --update` writes their traces to `snapshots/orders/`, and later runs compare with them:

```json
{"kind":"Test.passed","scenario":"an unpaid order is cancelled","service":"orders"}
```

Inventory and payments have no scenarios, because their orders come from outside the service, and a scenario cannot yet name an id that the service did not make.

## Write inputs for an implementation

```sh
gleam run -m tazuna -- search shop_spec inputs --jobs 4
```

`search` runs `prove`, then `explore`, then its own stage.
It takes about 15 seconds, and `explore` takes about 7 of them.

`explore` runs the service from its initial state, tries every input from each state it reaches, and keeps going for six inputs.
For a field that holds a number or a string, it tries the values `model()` lists for that input.
They are the values on both sides of each limit the spec names, and `""` for a string that must not be empty.
An id field takes the ids the state holds, and as many other outside ids as the input's `outside_ids` says: one order that the service does not know for `cancel order` or `order status`, and two orders at once in the order events inventory and payments receive, so two charges can wait at the gateway together.
For `place order`, that is the quantities 0, 1, 10, and 11, around the rule `each quantity is 1 to 10`, and the one string `MUG`, since no rule of it limits a string:

| Service | States per depth | Transitions | Note |
| --- | --- | --- | --- |
| orders | 1, 1, 5, 125, 1670, 18198 | 230,086 | stops at its cap of 20,000 states |
| inventory | 1, 3, 6, 11, 15, 16, 16 | 2,832 | |
| payments | 1, 2, 10, 16, 33, 34, 37 | 2,816 | |

`explore` reaches all 49 classes of output, such as `place order rejected UnknownProduct` or `request payment gateway.refund`, and writes one trace for each to `inputs/`.
For example, `inputs/payments/event RefundDone.jsonl` charges an order, receives its cancellation after the gateway took the money, and refunds it.

One run per class shows each kind of input in one order only, so `explore` also writes, for each pair of input kinds, a run that takes the second right after the first, to `inputs/<service>/pairs/`.
A kind is a command, a query, an answer to a request, an event of a subscription, or a clock line, with the constructor of its value where there are several: `event order OrderCancelled then answer payment gateway.charge Ok` cancels an order while its charge is at the gateway, and then the gateway takes the money.
204 pairs read `Explore.pairReached`.
48 read `Explore.pairUnseen`, each for a reason in the spec or the model: inventory and payments hold no instant and have no timer, so a clock line never changes their state; payments ignores `OrderPlaced` and `OrderConfirmed`, and inventory `PaymentDue`, so these never change the state, which a pair's first input must; two refunds waiting at once take more inputs or values than the model gives.
Wherever a time enters a step, `explore` tries the instants the state holds, such as each payment deadline and that deadline plus its minute of lateness, each plus and minus each length of time the spec writes, with the millisecond before and after. So orders has many states per depth: its cap of 20,000 states stops it during depth 5.
Orders keeps each payment deadline from the step that set it to later steps, so its `uncoveredTimes` lists `keptTimes`, and the 12 pairs of orders it finds no run of, such as `answer mailer.send Ok then clock firing payment deadline`, read `Explore.inconclusive`, which judges nothing, and end with it as their `Target.final`: a line saying it found none would rest on times it never tried.

The nine targets of inventory and payments that a fault breaks read `Explore.notViolated`: no run of up to six inputs breaks them.
They include `no cancelled order keeps its money`, whichever comes first of the cancellation and the gateway's answer.
The nine of orders, among them the response that a placed order is confirmed or cancelled within 16 minutes, read `Explore.inconclusive` for the same reason as its pairs, so their `Target.final` stays `Prove.withinBounds`.

`search`'s own stage asks the solver for runs that reach what `explore` did not.
Here nothing is left for it, so it prints no `Search` line.

## Verify an implementation

`web/` is a React app and a Node server that runs the three services, each with its own database, and passes events between them through outboxes.
[Its README](web/README.md) describes the app and `web/tazuna/`, the only code in it that knows the spec.
Run these from `web/`:

```sh
npm run verify
npm run e2e
npm run verify:e2e
```

`npm run verify` feeds the `in` lines of each trace in `spec/inputs/` and `spec/snapshots/` to the service the trace names, records what the service does, and runs `verify` on the 249 recorded traces.
`npm run e2e` runs six Playwright tests through the browser, and records one trace per service for each test; `npm run verify:e2e` runs `verify` on those 17 traces.
Every trace passes:

```json
{"kind":"Verify.passed","trace":"../web/traces/inputs/payments/event RefundDone.jsonl"}
```

The pair traces check runs that one trace per class leaves out.
To see one, delete the refund from the `charge.succeeded` case in `web/src/server/payments/payments.ts`, so a charge taken after the cancellation is kept.
Each trace per class still passes, since `inputs/payments/event RefundDone.jsonl` refunds a charge the gateway took before the cancellation.
Three pair traces fail, among them the one that cancels first, because the spec refunds that charge in the same step:

```json
{"actual":["{\"out\":\"event\",\"time\":0,\"value\":{\"order\":\"0\",\"tag\":\"ChargeCaptured\",\"transaction\":\"\"}}"],"cause":"window","expected":["{\"out\":\"event\",\"time\":0,\"value\":{\"order\":\"0\",\"tag\":\"ChargeCaptured\",\"transaction\":\"\"}}","{\"out\":\"event\",\"time\":0,\"value\":{\"order\":\"0\",\"tag\":\"RefundStarted\",\"transaction\":\"\"}}","{\"external\":\"payment gateway\",\"id\":\"?r1\",\"input\":{\"amount\":1,\"tag\":\"Refund\",\"transaction\":\"\"},\"name\":\"refund\",\"out\":\"request\",\"time\":0}"],"kind":"Verify.differs","line":8,"trace":"../web/traces/inputs/payments/pairs/event order OrderCancelled then answer payment+gateway.charge Ok.jsonl"}
```

The same holds at a limit.
Change `units <= have` to `units < have` in `web/src/server/inventory/inventory.ts`, so the last units on the shelf are never held.
Inventory's `Held` trace holds an order with no lines and still passes, and `inputs/inventory/pairs/command restock then event order OrderPlaced.jsonl` fails: it restocks one mug and then holds it.
That trace finds the bug only because the values `model()` lists for `restock` and for an order's quantity are both 1.
Pairs order inputs, not values, so pick the values at each limit with the same care, write end-to-end tests for the runs your users depend on, and verify their traces too.
The trace of the end-to-end test `a payment the gateway takes after the customer cancels is refunded` fails on the first change, and `a paid order for the last units is confirmed` on the second.

## Read a line you do not know

```sh
gleam run -m tazuna -- explain Prove.unproved
```

`explain` prints what a kind of line means, its exit code, its fields, and the theorems behind it.
