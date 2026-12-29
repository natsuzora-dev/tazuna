# Concepts

This page explains the model that a spec describes and why tazuna's rules are what they are.
The doc comments of `tazuna` and its modules say what each DSL function does, `explain <kind>` says what a kind of line means, and [Guarantees](guarantees.md) says what a verdict claims.

## A service takes one input per step

A spec is a list of services and the externals they talk to.
An external is a system outside the spec, known only by the commands, queries, and topics it declares.

A step is one input that reaches a service from outside.
From its state and the input, the service computes its next state, its `out` lines, and one outcome.
The input is one of six kinds:

| Input | What it carries |
| --- | --- |
| A request for a command | The command, the caller, and the payload. |
| A request for a query | The query, the caller, and the payload. |
| A response from an external | The id of the request it answers, and the value. |
| An event of a subscribed topic | The topic, and the event. |
| A clock line | How far time moves, in milliseconds. |
| A timer line | The machine, and the key of the instance whose timer fires. |

A request for an own command or own query is no input.
A machine or a reaction sends it inside a step, and the step runs it in its cascade.
A response from an external can come in any later step, in any order among the pending requests, or never.

## The state has six parts

| Part | What it holds | When it changes |
| --- | --- | --- |
| `data` | A value of the type the spec defines, such as the todo's table of tasks. | When an event is applied. |
| `machines` | For each machine, its instances, by key. | When an event is applied, and when a timer fires. |
| `now` | The time, in milliseconds. | On a clock line. |
| `pending` | The requests sent to externals that have no response yet. | When a request is sent, and when its response comes. |
| `fresh` | The counter of the ids the service makes. | Each time a command's or own command's `decide` runs. |
| `nextId` | The counter of the ids of requests to externals. | Each time a request to an external is sent. |

In the initial state, `data` is the spec's `initial`, no machine has an instance, `now` is 0, nothing is pending, and both counters are 0.
`check` refuses a spec whose initial data breaks an invariant.

## Each step ends in one outcome

| Outcome | What happened | Next state | `out` lines |
| --- | --- | --- | --- |
| `accepted` | The step ran to its end and broke no property. | Every change the step made. | The events and requests the step made, and for a command, its response. |
| `resolved` | A query returned its result. | Unchanged. | The response with the result. |
| `rejected` | A command's `decide` returned a rejection. | Unchanged, but `fresh` moves on. | The response with the rejection. |
| `invalid` | The caller is not one of `callers`, or the payload breaks a `validates` rule. | Unchanged. | The response with the cause. |
| `notEnabled` | The state does not enable the input. | Unchanged. | None. |
| `fault` | The spec broke one of its properties. | Unchanged. | None. |

Which outcomes an input can give depends on its kind:

| Input | Outcomes | What `accepted` can change |
| --- | --- | --- |
| A request for a command | `accepted`, `rejected`, `invalid`, `fault` | Every part but `now`. |
| A request for a query | `resolved`, `invalid` | Nothing. |
| A response from an external | `accepted`, `notEnabled`, `fault` | Every part but `now`. |
| An event of a subscribed topic | `accepted`, `fault` | Every part but `now`. |
| A clock line | `accepted`, `notEnabled`, `fault` | `now` alone. |
| A timer line | `accepted`, `notEnabled`, `fault` | Every part but `now`. |

`invalid` and `notEnabled` both leave the state as it was, and they differ in who is wrong.
An invalid request is one that the service answers on the wire, so a correct client can send it.
A notEnabled input is one that no correct outside sends: a response that matches no pending request, a response that breaks its external query's `ensures`, a timer line whose timer is not due, or a clock line that moves time past a timer's allowed lateness.
So `verify` reads a notEnabled input in a trace as a difference from the spec.

A fault is a bug in the spec, never a rejection.
A step faults when it breaks an invariant or an `ensures` rule, when its cascade runs more requests than `cascade_limit` allows, or when an own request breaks the `validates` rules of what it requests.

A rejected step keeps the ids its `decide` made used up, because the rejection may show one.
An id that a line once showed never names another thing later.

## Inside a step, the cascade runs to completion

A step checks its input, applies events, runs its cascade, and checks the invariants, in this order.
A service applies one event in these steps:

1. `apply` folds the event into the data.
2. Each machine, in the order `machines` lists them, takes the event. Each instance, in the order of the keys, stays or enters a new state, and an entry returns requests.
3. Each reaction, in the order `reactions` lists them, returns requests for the event.
4. A request to an external becomes an `out` line and a pending request. A request to the service itself goes to the end of the cascade's queue.

The cascade then runs the queued own commands and own queries one at a time, first in, first out, as an Erlang process reads its mailbox.
Their responses go to the function the requester passed with the request, and become no `out` line.

An event comes from one of three places, and where it comes from decides how it is used:

| Use | A `decide` | A response handler | A subscription's `wrap` |
| --- | --- | --- | --- |
| Applied to the data, machines, and reactions | Yes | Yes | Yes |
| Written as an `out` line, which `verify` compares | Yes | Yes | No |
| Counted as an output kind that a target can reach | Yes | Yes | No |
| Seen by a deadline as a trigger or as the event that meets it | Yes | Yes | Yes |
| Counts as showing the ids it holds | Yes | Yes | No |

A wrapped event is not written because it follows from the spec and the event input before it.

## The spec writes every order

For the inputs of any trace, the spec gives exactly one set of `out` lines.
That makes the spec a test oracle, so `verify` can compare an implementation's trace with it.
If an outcome depended on an order nobody wrote, the spec and an implementation could disagree for a reason nobody wrote down.
So a spec cannot read an order it does not own:

- A `Bag` is a multiset and offers no order to read. `bag.min_by` and `bag.max_by` return `Error(Tie)` instead of picking one of two equal items.
- The `out` lines of one input and the pending requests are multisets, and ids compare up to renaming.
- The order in which a spec lists declarations, services, or externals, and the order in which a model lists values, mean nothing.
- A timer line fires one timer, the one it names, so timers due at one instant fire on separate lines in the order the trace writes, as TLA+ makes each timer's firing its own action.

The order of `machines` and of `reactions` is the one order a spec writes, and reordering either can change an outcome.
Work whose order nobody owns belongs to an external, whose responses arrive in any order.

For the same reason, a value on a line holds no wording that may change.
The shop sample's mail is `Mail(to, about: OrderConfirmation(order))`, and the mail provider's template holds the text.

## A due time is a value the data keeps

A spec cannot write an instant.
It takes one from `ctx.now` and moves and compares it, so moving every instant by the same amount changes no outcome.
A machine's timer reads its due time off the instance's state and the data, which `apply` wrote from `ctx.now`.
A timer whose time has passed stays due until a timer line names it.

No real scheduler fires a timer at its due time, so each machine with timers says how late they fire, and `lateness` has no default.
`tazuna.late_by_at_most` bounds the delay, as Lamport's "Real Time is Really Simple" bounds `now`.
`tazuna.unbounded` says nothing of when a timer fires, so a promise that needs the timer by some time is broken.
The bound is part of what the spec means.
So a deadline that a timer meets promises the timer's time plus the bound, as the todo sample promises 61 minutes for a reminder due after one hour.

A `deadline` says that after each event that `after` picks, an event that `then` accepts comes within `within`.
Its `at` reads the due time that the data keeps for a waiting trigger, so `prove` checks the deadline one step at a time, as it checks an invariant.
Whatever meets a trigger must change what `at` reads, so an event that `apply` folds into nothing cannot meet a trigger.

## What comes from outside is any value

What decides a step's outcome is the core: the data, the rules, the time, and the order of requests.
Lean runs the core, and the solver encodes exactly each step that can change the state, so a verdict about it is neither sampled nor approximate.

Everything that arrives from outside the service is the boundary: an external's response, an event of a subscribed topic, and the payload of a request.
tazuna takes each as any value of its type.
`prove` ranges over every value, and `explore` over the values that the doc comment of `scope` lists: those that the service's code writes, those that its state holds, and a few more.
A success then holds of every outside a real system can have, with no model of the outside that the spec did not write.
A violation may rest on a value no real outside sends.
Such a violation is a decision about the spec. Handle the value, or narrow the type that carries it.

## Lean alone gives a spec its meaning

A spec is written in Gleam, but only Lean defines what it means.
The launcher, the Gleam program that `gleam run -m tazuna` starts, converts the spec's modules to an IR, and the engine, a program written and proved in Lean, gives the IR its meaning.
The engine runs the IR for every command that judges a spec, and encodes it as SMT-LIB for `prove`.
Gleam never runs a spec, so no second interpreter can disagree with the definitions that the theorems are about.
Where Gleam's targets differ, Lean follows the Erlang target, so an `Int` has no bound, division truncates, and `x / 0` is 0.

A construct belongs in a spec only if Lean can run it, encode it exactly as SMT, and prove the encoding.
In a `query`, which `prove` asks nothing about, running it is enough for a function picked by a value and for a structure value.
`check` reports anything else as a `Restricted.*` line that names the construct, such as a `Float` or a recursive function.
The rule is about the data, not the subject.
A lease protocol fits as well as a business rule, but prices computed in `Float` do not, so a spec holds an amount in its smallest unit, such as cents.

The knowledge a spec needs comes in three kinds, and each has one place:

- A rule fixed forever, such as calendar arithmetic, is a library written in the spec language. `tazuna/calendar` is one, and a spec runs and proves it as its own code.
- Data that changes over time, such as a time zone, the holidays, or whether a mailbox exists, is the response of an external. The spec states what the service does with each response the external can give, and `prove` checks them all. For this reason, a spec converts neither between instants and dates nor between time zones.
- The syntax of an input, such as an email address written as text, is parsed at the app's boundary into a typed command, as an OpenAPI or Zod schema parses a request. A request that does not parse never reaches the service, so the spec sees only parsed values.

## Illegal states are unrepresentable

Types and structure come first, then proof, then tests.
Gleam's types say what they can.
A `Machine` carries its data and event types and a `Service` its data type, so a scope whose bounds name another service's data does not compile.
`check` turns what Gleam's types cannot say into `Illegal.*` lines, one kind per rule, each at the spec place that breaks it.

## Meaning and scope live apart

`spec()` holds only what the spec means.
A model function beside it, such as `pub fn model() -> tazuna.Model`, holds the scope that `prove` and `explore` check the spec in.
A root module may define any number of models, as a TLA+ spec has many `.cfg` files, and every run of `prove`, `explore`, and `generate` names one with `--model <name>`, even when there is only one.
`check` and `verify` need none. No other flag changes the scope. `--only` leaves targets out.

A model never repeats what the spec says.
`explore` takes the numbers, texts, dates, ids and lengths of time that the service's code writes from the spec itself, and a number also with its neighbors, such as 9, 10 and 11 for `quantity <= 10`.
So changing the limit changes what `explore` tries, with no second copy to forget.
A model's `values` are usually empty. They list only what the spec does not write, such as a number that only a computation from an input gives, and each `Explore.tried` line prints what the inputs of a service take their values from.

## A counterexample to induction is a decision about the spec

`prove` checks an invariant by induction.
It checks that each step keeps the invariant from any state within the bounds where every invariant holds.
Such a state may be one that no run reaches, so a step that breaks a target from it is a counterexample to induction, not a violation.
It appears as a `notInductive` entry in the `open` of a `Target.undecided` line.
Only a run from the initial state is a violation, as TLC reports one only with a behavior.

A counterexample to induction is one of two things:

- A real bug. Fix the behavior.
- A state that no run reaches. State the fact that rules it out as another invariant.

[The shop sample](../samples/shop/README.md) shows one of each.
Weakening an invariant or a deadline until the line goes away hides the question instead of answering it.
