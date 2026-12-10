# Concepts

This page explains the model a spec describes and why tazuna's rules are what they are.
The doc comments of `tazuna` and its modules say what each DSL function does.
`explain <kind>` says what one kind of output line means, and [Guarantees](guarantees.md) says what a verdict claims.

## A spec is services that take one input per step

A spec is a list of services and the externals they talk to.
An external is a service outside the spec, known only by the commands, queries and events it declares.

A service keeps records, and events are the only writes. `apply` folds each event into the records.
It takes four kinds of input, one per step:

- a request for one of its commands or queries, from a caller,
- an answer to a request it sent an external,
- an event of a source it subscribes to,
- a clock line, which moves time and may fire one timer.

Each step gives one outcome: accepted, answered, rejected, invalid, notEnabled, or fault.
Invalid and notEnabled both leave the state as it was, and they differ in who is wrong.
An invalid request is one the service answers on the wire: `callers` does not list its origin, or its input breaks an `accepts` rule.
A notEnabled input is one the state does not enable, such as an answer to no pending request or a clock line that moves time back.
No correct outside sends a notEnabled input, so `verify` reads one in a log as a difference from the spec.
A fault is a bug in the spec, never a rejection: a broken invariant or `ensures` rule, more internal steps than `cascade` allows, or an own effect that its target does not accept.

Inside a step, the cascade runs to completion.
Each event is applied, then every machine instance and reaction reacts to it.
A request to an external goes out at once and waits as a pending request until an answer names it.
A command or query of the service's own waits in a queue and runs as one more internal step.

## Lean alone gives a spec its meaning

You write a spec in Gleam.
The launcher converts its modules to an IR, and the Lean engine gives the IR its meaning. It runs the IR for every command that judges a spec, and encodes it as SMT-LIB for `prove` and `search`.
Trust flows one way, from Gleam to the IR to Lean to the solver.
Gleam never runs a spec, so no second interpreter can disagree with the definitions the theorems are about.

Where Gleam's targets differ, Lean follows the Erlang target.
An `Int` has no bound, division truncates, and `x / 0` is 0.

## A spec holds only what Lean can run, encode exactly and prove

A spec states what a service does at its boundary: the requests it takes, its answers, the messages it exchanges with other services, and when each happens.
A construct belongs in a spec only if Lean can run it, encode it exactly as SMT, and prove the encoding.
`check` reports anything else as a `Restricted.*` line that names the construct, such as a `Float` or a recursive function.
The rule is about the data, not the subject.
A lease or lock protocol fits as well as a business rule, but prices computed in `Float` do not, so a spec holds an amount in its smallest unit, such as cents.

The knowledge a spec needs comes in three kinds, and each has one place:

- A rule fixed forever, such as calendar arithmetic, is a library written in the spec language. `tazuna/calendar` is one, and a spec runs and proves it as its own code.
- Data that changes over time, such as a time zone, the holidays, or whether a mailbox exists, is the answer of an external. A value written into the spec would go wrong the day the world changes. So the spec states what the service does with each answer the external can give, and `prove` checks them all. For this reason a spec converts neither between instants and dates nor between time zones.
- The syntax of an input, such as an email address written as text, is parsed at the app's boundary into a typed command, as an OpenAPI or Zod schema parses a request. A request that does not parse never reaches the service, so the spec sees only parsed values and holds no second copy of the format.

## A step is judged exactly, and what comes from outside is any value

What decides a step's outcome is the core: the records, the rules, the time and the order of effects.
Lean runs the core and the solver encodes it exactly, so a verdict about it is neither sampled nor approximate.

Everything that arrives from outside the service is the boundary: an external's answer, an event of a subscribed source, and the input of a request.
tazuna takes each as any value of its type: `prove` and `search` range over every value, and `explore` over the values its lines' `coverage` prints.
That over-approximates the outside, because a verdict then covers values the outside never sends, and it needs no model of the outside that the spec did not write.
So a success holds of every outside a real system can have, and a violation may rest on a value no real outside sends. Such a violation is a decision about the spec, like a counterexample to induction: handle the value, or narrow the type that carries it.
Every assumption a verdict rests on beyond the spec and its scope is printed in its `assumes`, so a reader sees the whole of what a verdict claims.

Planned for 0.8.0: the boundary made precise, as one mechanism. A publisher declares what it emits and tazuna checks that declaration, a subscriber relies only on it, and an external's answers get stated properties.

## The spec writes every order

For the inputs of any log, the spec gives exactly one set of outputs.
That makes the spec a test oracle, so `verify` can compare an implementation's log with it.
So a value on a log line holds no wording that may change.
The shop sample's mail is `Mail(to, about: OrderConfirmation(order))`, and the mail provider's template holds the text.
If an outcome depended on an order nobody wrote, the spec and an implementation could disagree for a reason nobody wrote down.

So a spec cannot read an order it does not own:

- A `Bag` is a multiset and offers no order to read. `bag.min_by` and `bag.max_by` return `Error(Tie)` instead of picking one of two equal items.
- The out lines of one input and the pending requests are multisets, and ids compare up to renaming.
- The order in which a spec lists declarations, services or externals, or a model lists waits, value sets or the values of one, means nothing. Reordering such a list changes no output.
- A clock line fires one timer, the one it names, so timers due at one instant fire on separate clock lines in the order the log writes, as TLA+ makes each timer's firing its own action.

A step runs its own commands and queries first in, first out, as an Erlang process reads its mailbox.
An event starts the effects of the machines in the order `machines` lists them, each machine's instances in the order of their keys, and then those of the reactions in the order `reactions` lists them.
An effect that a running own command starts waits behind every effect already waiting.
So the spec writes this order too, and reordering `machines` or `reactions` can change an outcome.
Work whose order nobody owns is an external's: its answers arrive in any order among the pending requests.

## A deadline is a value the records keep

A machine instance waits for a timer that `due` reads off its state and the records, and `due` sees no time.
So a deadline is an instant written into the records by `apply`, from `ctx.now`, and a timer whose time has passed stays due until a clock line names it.
A spec cannot write an instant, only move and compare one, so moving every instant by the same amount changes no outcome.

No real scheduler fires a timer at its deadline, so a machine with timers says how late they fire, and `firing` has no default.
`tazuna.late_by_at_most` bounds the delay, as Lamport's "Real Time is Really Simple" bounds `now` and UPPAAL bounds a location with an invariant.
`tazuna.no_bound` says nothing of when a timer fires, so a promise that needs the timer by some time is violated.
The bound is part of what the spec means.
So a response that a timer answers promises its deadline plus the bound, as the todo sample promises 61 minutes for a reminder due after one hour.

A response says that after each event `trigger`, an answering event comes within `within`.
Its `deadline` reads the deadline the records keep for a waiting trigger, so `prove` checks the response one step at a time, as it checks an invariant.
Whatever answers a trigger must change what `deadline` reads, so an event that `apply` folds into nothing cannot close a trigger.

## Meaning and scope live apart

`spec()` holds only what the spec means.
A model function beside it, such as `pub fn model() -> tazuna.Model`, holds the scope that `prove`, `explore` and `search` check it in, and the most a run may spend.
A root module may define any number of models, as a TLA+ spec has many `.cfg` files and an Alloy module many `run` commands, and `--model <name>` picks one.
No other flag changes the scope. `--only` leaves questions out.

A model never repeats what the spec says.
`explore` takes the values on both sides of each limit a rule writes, such as 10 and 11 for `quantity <= 10`, from the rule itself, so changing the limit changes what it tries with no second copy to forget.
A model's value set lists only what no rule says, such as a SKU, and each explore line prints every field's values with where they came from.

## Every verdict states what it rests on

- A verdict prints what it assumes in `assumes`, and the scope it rests on in `scope`.
- A `Target.undecided` line says in `open` why it has no verdict, such as a counterexample to induction or the solver's reason.
- No counterexample within the bounds is a success, `Target.holds` with `stepsWithinBounds` in its `assumes`, as Alloy reports no counterexample within its scope. Otherwise every spec with a growing table would fail.
- `explore` and `search` say not found, `Target.notFound`, never unreachable, of what they did not reach.

## A counterexample is a decision about the spec

`prove` checks an invariant by induction.
`check` refuses a spec whose initial state breaks it, and `prove` checks that each step keeps it from any state within the bounds where every invariant holds.
Such a state may be one no run reaches, so a step that breaks a target from it is a counterexample to induction, a `notInductive` entry in the `open` of a `Target.undecided` line, not a violation.
Only a run from the initial state is a violation, as TLC reports one only with a behavior and Dafny says "might not hold" of a failed one-step proof.
A counterexample to induction is one of two things:

- A real bug. Fix the behavior.
- A state no run reaches. State the fact that rules it out as another invariant.

Weakening an invariant or a response until the line goes away hides the bug instead of deciding.

## Illegal states are unrepresentable

Types and structure come first, then proof, then tests.
Gleam's types say what they can: a `Machine` carries its key and state types and a `Service` its records type, so a scenario's `step_timer` with a key of another type, or a scope whose bounds or value sets name another service's records or commands, does not compile; a scenario has a `first` step, and a model writes each budget and each leaf type's values once, by label.
`check` turns what Gleam's types cannot say into `Illegal.*` lines, one kind per rule, each at the spec place that breaks it.

tazuna applies the same rule to itself.
Every kind of output line is a constructor of one Lean type, `explain` covers every kind, and each kind an input can reach has an end-to-end test, or a unit test where the converter reports it.
