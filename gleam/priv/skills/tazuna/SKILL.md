---
name: tazuna
description: Write a tazuna spec of a service in Gleam, run tazuna's commands on it, and act on each line they print. Use when a Gleam project depends on tazuna, or when asked to specify a service, prove or explore a spec, verify an implementation's log, or fix a line tazuna printed.
---

# tazuna

This skill is the order of work.
What a construct or a line means is in the docs and in `explain`, so read those instead of guessing:

- [Concepts](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/concepts.md): what a spec is made of and why its rules are what they are.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/guarantees.md): what each command checks and what a line rests on.
- [Traces](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/traces.md): the log an implementation must write for `verify`.
- [The todo sample](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/samples/todo/README.md): one small spec through every command.
- The doc comment of each function of `tazuna` and its modules, which say what each DSL function means.

## Write the spec in this order

1. The types: the records the service keeps, its events, its callers, and each command's input and rejection.
2. The commands and queries, each with `accepts`, `decide` and `ensures`, then `apply` and the invariants.
3. The scenarios that show what the service does, one behavior each.
4. The machines, reactions and responses that the scenarios need.
5. The model: a scope per service with its bounds, `explore` with its `values`, and `search`.

Run `check` after every edit, and finish each step before you start the next.

## Write trace values as kind and values

`verify` compares every value an out line carries.
So a value that varies by wording, such as mail copy, a log message or a UI string, does not belong in the spec's types.
Write what the text is about instead, as a tag and the values it shows, such as `Mail(template: OrderCompleted, order, customer)`.

## Run the commands in this order

Every command prints JSON lines and exits with the code of its worst line.
Run the next command only when the one before it exits 0 or 2.

1. `gleam run -m tazuna -- check <root>` after every edit.
2. `gleam run -m tazuna -- test <root>` after a scenario or a step it runs changes.
   A new scenario has no snapshot, so it prints `Test.changed`. Run `test --update` to write the snapshot, and read the snapshot before you keep it.
3. `gleam run -m tazuna -- prove <root>` once `test` passes.
4. `gleam run -m tazuna -- explore <root> <traces-dir>` when `prove` leaves a target open, and to write test inputs for an implementation.
5. `gleam run -m tazuna -- search <root> <traces-dir>` when `explore` leaves a target open.
6. `gleam run -m tazuna -- verify <root> <traces-dir>` once an implementation has replayed the inputs and written its own traces.

`explore` and `search` run the stages before them, so run only the last one you need.
`--only <prefix>` reruns some targets while you fix one: a line's `only` is the prefix that keeps it. Run once without it before you stop.
[Three stages answer one question per target](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/guarantees.md#three-stages-answer-one-question-per-target) says which stage ends which target.

## Act on each line

For a line whose kind you do not know, run `gleam run -m tazuna -- explain <kind>` with its `kind`.
It prints what the line means, its exit code, its fields and the theorems behind it.
Then act by its group:

- `Restricted.*`: the spec uses Gleam that tazuna does not read. Rewrite it in the form the message names.
- `Illegal.*`: the spec or the model breaks a structure rule. Fix what the message names.
- `Fault.*`: a step of a scenario or a trace faults. Decide whether the behavior or the rule is wrong, and fix that one.
- `Test.badStep`: a scenario step cannot run. Fix the scenario as the `cause` says.
- `Test.changed`: the trace differs from the snapshot. Read every changed line. Run `test --update` only when each change is intended.
- `Prove.violated`, `Explore.violated`, `Search.violated`: a run from the initial state breaks the target. `explore` and `search` write that run under `<traces-dir>/<service>/violated/`. Add it as a scenario, then fix the behavior.
- `Prove.unproved`: a step breaks the target from a state that holds every invariant, and the state may be one no run reaches. Decide which, as [A counterexample is a decision about the spec](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/concepts.md#a-counterexample-is-a-decision-about-the-spec) says, then run `explore` to look for the run.
- `Prove.withinBounds` and the other lines that exit 0: done. Their `scope` says which bounds the verdict speaks of.
- `Explore.inconclusive`: judges nothing. Its `coverage` lists `uncoveredTimes`, or the initial state is past the written bounds, and the target's verdict is what another stage says of it.
- `Undecided.*`: no verdict. Report its reason. Change the spec only where the spec is wrong, never only to make a line decided.
- `Verify.differs`, `Trace.invalid`: the implementation's trace differs from the spec. Decide which side is wrong, and fix that one.
- `Budget.over`, `Run.unfinished`: the run spent more than the model allows, or ran out of time. Narrow the scope or raise the limit, and say which in your reply.
- `Internal.*`: a bug in tazuna. Report it with the spec that reached it.

## Read what a verdict assumes

A verdict holds only under its `assumes`.
Each entry has a `tag` and a `checkedBy`:

- `verify`: the verdict holds for an implementation only where `verify` passes on its traces. So run `verify` on the inputs `explore` wrote.
- `semantics`: tazuna's own semantics discharges it, and another line judges it.
- `recorder`: nothing checks it. A `verify` verdict holds only if the recorder that wrote the trace keeps it.

[The assumptions a line prints](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/guarantees.md#the-assumptions-a-line-prints) lists every tag.

## Never do these

- Never weaken an invariant, an `ensures` rule, a response or a scenario's expected output to silence a line. If the rule is wrong, say why before you change it.
- Never delete a scenario or a target to silence a line.
- Never add an invariant that no run keeps. `test` and `verify` report a broken invariant as a fault, so such an invariant fails there instead.
- Never run `test --update` before you read every `Test.changed` line.
