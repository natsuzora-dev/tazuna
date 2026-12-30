# Concepts

This page explains what a service in a spec holds and does, and the reason for each rule that may surprise you.
It builds on the [todo tutorial](../samples/todo/README.md): tasks, the command `add`, the command `complete`, a reminder an hour later and a mailer.
[HexDocs](https://hexdocs.pm/tazuna/) says what each function of the language takes.

## What a spec holds

A spec is a list of services and of the externals they talk to.
An external is a system outside the spec, such as a mail provider, so the spec knows only the commands, queries and topics that it declares.
A topic is a named stream of events that one side publishes and a service can subscribe to.

A command asks a service to do something, and its `decide` function returns the events that happen, or a rejection.
A query only asks for an answer.
The `validates` rules say which payloads a command or query takes, and the `ensures` rules of a command say what must be true after it.
The function `apply` says how each event changes the data.

## A step is one input and all that it causes

A step starts with one input that reaches a service from outside.
From its state and that input, the service gives its next state, its `out` lines and one outcome.
A service takes one input at a time.

There are six kinds of input:

- A request for a command, with the command, the caller and the payload.
- A request for a query, with the query, the caller and the payload.
- A response of an external, with the id of the request that it answers, and the value.
- An event of a topic that the service subscribes to, with the topic and the event.
- A clock line, which says how far time moves, in milliseconds.
- A timer line, which names a machine and the key of the instance whose timer fires.

A response of an external may come in any later step, in any order among the requests that wait, or never.

A service can also have own commands and own queries.
Only the service itself requests them, from a machine or a reaction, inside a step, so no input asks for one.
A machine keeps one instance for each key, such as one reminder for each open task, and each instance has a state and may have a timer.
A reaction is a function that answers an event with requests.

## What the state holds

| Part | What it is | When it changes |
| --- | --- | --- |
| `data` | A value of the type that you define, such as the table of tasks. | An event is applied. |
| `machines` | The instances of each machine, by key. | An event is applied, or a timer fires. |
| `now` | The time in milliseconds. | A clock line comes. |
| `pending` | The requests to externals that have no response yet. | A request is sent, or its response comes. |
| `fresh` | The count from which the service's new ids are made. | The `decide` of a command or own command runs. |
| `nextId` | The count of the ids of requests to externals. | A request to an external is sent. |

At the start, `data` is the spec's `initial`, no machine has an instance, nothing waits, and `now` and both counts are 0.
`check` refuses a spec whose initial data breaks an invariant.

## Every step ends in one of six outcomes

| Outcome | When | What changes | `out` lines |
| --- | --- | --- | --- |
| `accepted` | The step ran to its end without a fault. | Every change that the step made. | The events and requests it made, and for a command its response. |
| `resolved` | A query gave its result. | Nothing. | The response with the result. |
| `rejected` | A command's `decide` returned a rejection. | Only `fresh`, which moves on. | The response with the rejection. |
| `invalid` | The caller may not ask this, or the payload breaks a `validates` rule. | Nothing. | The response with the cause. |
| `notEnabled` | The state does not allow this input now. | Nothing. | None. |
| `fault` | The spec broke one of its own properties. | Nothing. | None. |

Not every input can have every outcome:

| Input | Outcomes it can have | What it can change |
| --- | --- | --- |
| Command | `accepted`, `rejected`, `invalid`, `fault` | When accepted, all but `now`. |
| Query | `resolved`, `invalid` | Nothing. |
| Response | `accepted`, `notEnabled`, `fault` | All but `now`. |
| Event of a topic | `accepted`, `fault` | All but `now`. |
| Clock line | `accepted`, `notEnabled`, `fault` | Only `now`. |
| Timer line | `accepted`, `notEnabled`, `fault` | All but `now`. |

`invalid` and `notEnabled` differ in who is wrong.
A client may well send an invalid request, and the service answers it.
A correct outside never sends a `notEnabled` input, which is one of these:

- a response to no waiting request
- a response that breaks the `ensures` rule of the external query
- a timer that is not due
- a clock line that moves past the latest time at which a timer may fire

So `verify` reports a `notEnabled` input in a trace as a difference.

A fault is a mistake in the spec, never an answer to a client.
A step faults when it breaks an invariant or an `ensures` rule.
It also faults when an own request breaks the `validates` rules of what it asks for, or when its cascade runs more requests than `cascade_limit`.
The cascade is the chain of own requests that one input sets off.
A step that misses a deadline is accepted and is no fault, because only `prove` and `explore` judge deadlines.

A rejected step uses up the ids that it made, because the rejection may show one, and an id once shown never names another thing.

## What happens inside a step

A step checks the input, applies events, runs the cascade and then checks the invariants.

One event is applied in this order:

1. `apply` gives the new data.
2. Each machine takes the event, in the order in which `machines` lists them, and each machine's instances take it in the order of their keys. An instance stays or enters a new state, and entering one can return requests.
3. Each reaction, in the order of `reactions`, returns requests for the event.
4. A request to an external becomes an `out` line and waits in `pending`. A request to the service itself goes to the end of a queue.

The cascade then runs the queue, one request at a time, the first in first.
The response to such a request goes to the function that was given with the request, and it is no `out` line.

In the todo service, the reminder's timer line lets the machine enter `Due`, which requests the own command `remind`.
Its event `Reminded` lets the reaction `mail` ask the mailer.

## Where an event comes from

An event comes from a `decide`, from the function that takes a response (`on_response`), or from a subscription.
A subscription's `wrap` turns an event of a topic into an event of the service.
The source decides how the event is used:

| What happens to the event | From `decide` or `on_response` | From a subscription's `wrap` |
| --- | --- | --- |
| Applied to data, machines and reactions | Yes | Yes |
| Seen by deadlines | Yes | Yes |
| Written as an `out` line | Yes | No |
| Counts as an output kind | Yes | No |
| Shows the ids that it holds | Yes | No |

An event from a subscription is not written because it follows from the spec and the input before it.

## The spec writes every order

For the inputs of any trace, the spec gives exactly one set of `out` lines, so it can judge an implementation.
If the spec left an order open, a correct implementation could still differ from it.
So a spec cannot read an order that it does not own:

- A `Bag` holds items without order. Where two items are equal, `bag.min_by` and `bag.max_by` return `Error(Tie)` rather than pick one.
- The `out` lines of one input, and the waiting requests, have no order. Ids are compared up to their names, so what an implementation calls them does not matter.
- The order in which a spec lists declarations, services or externals means nothing. The same holds for the order in which a model lists its values.
- One timer line fires one timer, so timers that are due at the same instant fire on separate lines, in the order that the trace has.

The order of `machines` and of `reactions` is the only order that a spec writes, and changing either can change an outcome.
Work whose order nobody owns belongs to an external, whose responses come in any order.

For the same reason, a value on a line holds no wording that may change.
The mail of the [shop sample](../samples/shop/README.md) is `Mail(to, about: OrderConfirmation(order))`, and the mail provider's template has the text.

## Time is data that the spec keeps

A spec cannot write an instant.
It takes `ctx.now`, moves it by a length of time and compares, so moving every instant by the same amount changes no outcome.

A due time is a value that the data keeps: `apply` writes it from `ctx.now`, and the machine's timer reads it.
In the todo service, each open task holds the time of its reminder.
A timer whose time has passed stays due until a timer line names it.

No real scheduler fires at the exact time.
So each machine with timers says how late one may fire, which is its `lateness`, and there is no default.
`tazuna.late_by_at_most(...)` gives a bound.
`tazuna.unbounded` gives none, and then a promise that needs the timer by some time does not hold.
The bound is part of the meaning: the todo's reminder is due after one hour and may be a minute late, so the spec promises 61 minutes.

A deadline says that after each trigger, which is an event that `after` picks, an event that `then` accepts comes within `within`.
Its function `at` reads from the data the due time kept for each trigger that still waits, so `prove` can check one step at a time.
So what meets a deadline must change what `at` reads, and an event that `apply` ignores cannot meet it.

In the todo service, `Added` stores the time of the reminder.
`at` returns that time plus the minute of lateness while the reminder is pending, and nothing once it is sent or the task is gone.
If `apply` ignored `Reminded`, the due time would stay, and `prove` would leave the deadline undecided.

## What comes from outside is any value

A response, an event of a topic and a request's payload can each be any value of their type.
`prove` covers every value within the model's bounds.
`explore` tries values that the service's code writes, values that its state holds, and a few more.
So what holds, holds whatever a real outside sends, and the spec needs no model of the outside.

The price is that a run may break a property with a value that no real outside sends.
That asks you for a decision about the spec: handle the value, or make the type that carries it narrower.

## Lean alone gives a spec its meaning

You write the spec in Gleam, but only Lean says what it means.
Gleam compiles the spec and never runs it.
The launcher, which is the Gleam program that `gleam run -m tazuna` starts, turns the spec's modules into a form that the engine reads and runs.
The engine is written and proved in Lean, so no second interpreter can disagree with what the theorems speak of.
Where Gleam on Erlang and Gleam on JavaScript differ, Erlang's meaning counts: an `Int` has no bound, division drops the rest, and `x / 0` is 0.

What decides a step's outcome is judged exactly: the data, the rules, the time and the order of requests.
Lean runs it, and z3 gets an exact encoding of each step that can change the state, so the way a step is judged is neither sampled nor rounded.
`explore` does sample runs.

A construct is allowed in a spec only if Lean can run it, encode it exactly for z3 and prove the encoding.
A query may also use a function picked by a value, and a structure value.
A structure value is a value that describes a part of a spec, such as what `tazuna.bounds(...)` or `tazuna.rule(...)` returns.
`prove` asks nothing of a query, so there it is enough that Lean can run both.
For anything else, such as a `Float` or a recursive function, `check` prints a `Restricted.*` line that names it.
So amounts are whole numbers of the smallest unit, such as cents.

## Where knowledge belongs

A spec needs three kinds of knowledge, and each has its place:

| Knowledge | Such as | Its place |
| --- | --- | --- |
| Fixed forever | Calendar arithmetic | A library in the spec language, such as `tazuna/calendar`, which is run and proved as your own code is. |
| Changes over time | Time zones, holidays, whether a mailbox exists | A response of an external, and the spec says what it does with each one. |
| The form of an input | An email address in text | The place where the implementation receives it, which parses it as with an OpenAPI or Zod schema. |

So a spec turns no instant into a date and knows no time zones.
A request that does not parse never reaches the service.

## Mistakes are stopped early

Gleam's types stop what they can: a scope whose bounds name another service's data does not compile.
Next, `check` prints an `Illegal.*` line at the place in the spec, one kind for each rule.
Then `prove` finds a step that breaks a property, which no check of how the spec is written can see.
Tests of the implementation come last, because only they see what it does.

## A model says how far to look

`spec()` says what the services mean.
A model function beside it, such as `pub fn model() -> tazuna.Model`, says how far `prove`, `explore` and `generate` look.
A root module may have several, and each run names one with `--model <name>`, even when there is only one.
`check` needs none, because it checks every model of the root module.
`verify` needs none, because the bounds do not concern it.

A model does not repeat the spec.
`explore` reads the numbers, texts, dates, ids and lengths of time from the service's code, and tries each number with its neighbors, such as 9, 10 and 11 for `quantity <= 10`.
So when you change a limit in the code, what is tried changes too.
A model's `values` are usually empty, because they hold only what the code does not write, such as a number that only a calculation gives.
The `Explore.tried` line lists the values from the code, the model and the fixed ones.
It does not list values taken from the state, nor lengths of time.

## A counterexample to induction is a decision about the spec

To act on an answer of `prove`, you need to know how it works.
It checks that each step keeps the property, from every state within the bounds in which all invariants hold.
Such a state may be one that no run reaches.
So a step that breaks the property from there is a counterexample to induction, and it shows no broken run yet.
It stands in `open` of a `Target.undecided` line, with the tag `notInductive`.

It is one of two things:

- A real mistake. Mend what the service does.
- A state that no run reaches. Write the fact that rules it out as one more invariant.

The [shop sample](../samples/shop/README.md) shows one of each.
`explore` helps to tell them apart, because a run that it finds and that breaks the property settles it as a mistake.

Do not make an invariant or a deadline weaker until the line goes away, because that hides the question.

[Guarantees](guarantees.md) says what each verdict claims, [commands](commands.md) says what each command does, and [traces](traces.md) describes the file format.
