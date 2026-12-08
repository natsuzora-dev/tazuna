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
   A new scenario has no snapshot, so it prints `Test.changed`.
3. `gleam run -m tazuna -- prove <root>` once `test` passes.
4. `gleam run -m tazuna -- explore <root> <traces-dir>` when `prove` leaves a target open, and to write test inputs for an implementation.
5. `gleam run -m tazuna -- search <root> <traces-dir>` when `explore` leaves a target open.
6. `gleam run -m tazuna -- verify <root> <traces-dir>` once an implementation has replayed the inputs and written its own traces.

`explore` and `search` run the stages before them, so run only the last one you need.
`--only <prefix>` reruns some targets while you fix one: a line's `only` is the prefix that keeps it. Run once without it before you stop.
[Three stages answer one question per target](https://github.com/natsuzora-dev/tazuna/blob/v0.7.0/docs/guarantees.md#three-stages-answer-one-question-per-target) says which stage ends which target.

## Act on each line

A line's `kind` says what happened, and the table below says what to do next.
`gleam run -m tazuna -- explain <kind>` prints the same `next`, with a short `means`, the full `contract`, the exit code, the fields and the theorems behind the line.

<!-- gen-dsl: next per kind -->
| Kind | Next |
| --- | --- |
| `Internal.invalidIr`, `Internal.convert`, `Internal.engine` | Report a bug in tazuna with the spec that shows it. |
| `Usage.arguments` | Fix the command line as `message` says. |
| `Usage.system` | Fix what `message` names, such as a missing directory or a failed download, and run the command again. |
| `Build.failed` | Fix the errors Gleam printed, then run `check` again. |
| `Restricted.unreadSyntax` | Write that code another way, as older Gleam writes it. |
| `Restricted.float` | Count in Int, such as cents or milliseconds. |
| `Restricted.highCodePoint` | Keep the literal's code points at or below U+2FFFF. |
| `Restricted.bitArray` | Hold the data as an Int, a String or a custom type. |
| `Restricted.panic` | Name the failure as a rejection of the command. |
| `Restricted.todo` | Finish the function. |
| `Restricted.echo` | Remove the `echo`. |
| `Restricted.letAssert` | Match the value with `case`, and name the failure as a rejection. |
| `Restricted.assert` | State the property as an invariant or an `ensures` rule. |
| `Restricted.listSpread` | Write the list as a literal. |
| `Restricted.listPattern` | Read the list as a bag, `bag.from_list(items)`, with the functions of `tazuna/bag`. |
| `Restricted.stringPrefixPattern` | Compare whole strings with `==`, or keep the parts in fields of their own. |
| `Restricted.external` | Write the function's body in Gleam in `src/`. |
| `Restricted.foreignFunction` | Use `tazuna/bag`, `tazuna/table`, `tazuna/string`, `tazuna/date`, `tazuna/duration` or `tazuna/instant`, or write the function in `src/`. |
| `Restricted.foreignType` | Define the type in `src/`. |
| `Restricted.recursion` | Compute over a bag or a table with the functions of `tazuna/bag` and `tazuna/table`, such as `bag.sum`, instead. |
| `Restricted.recursiveType` | Keep the nested values in a table keyed by an id. |
| `Restricted.incomparable` | Compare data instead, such as an id the value carries. |
| `Restricted.keptCapture` | Do what the message says, such as define the function at the top level and call it by name. |
| `Restricted.structureValue` | Give built-ins types that hold only data, and build structure values only in the functions that assemble the spec. |
| `Restricted.functionChoice` | Call each function by name in its own branch, and pick the result instead of the function. |
| `Restricted.shadowedImport` | Rename the local value, or drop the unqualified import. |
| `Restricted.mixedReference` | Refer to the value or type one way in the module. |
| `Restricted.multiVariantUpdate` | Build the variant with its constructor. |
| `Restricted.variantField` | Match the variant with `case`, then read the field. |
| `Restricted.constructorValue` | Write the constructor applied to every argument. |
| `Restricted.annotationNeeded` | Annotate the parameter, return type or constant the message names. |
| `Restricted.rootSpec` | Define `pub fn spec() -> tazuna.Spec` in the root module. |
| `Illegal.wireName` | Rename one of the two things the message names. |
| `Illegal.owner` | Take the handle from the module that defines it for its owner, give each external a custom type of its own, and give two owners' handles different names. |
| `Illegal.unknownSource` | Fix the source's name or event type, or list the source where its events come from. |
| `Illegal.bounds` | Fix the bound the message names: one `bound` per collection, read as `fn(r) { r.field }`, at least as large as what the spec writes. |
| `Illegal.wireType` | Carry data on the wire instead, such as an id. |
| `Illegal.stateType` | Keep only data in the state, such as an id. |
| `Illegal.minimum` | Set the number at `where` to `least` or more. |
| `Illegal.scenario` | Fix the scenario the message names. |
| `Illegal.rejection` | Name the reasons in a custom type, or write Never for a command that never rejects. |
| `Illegal.machineKey` | Key the instances by an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant record of these. |
| `Illegal.unknownHandle` | Declare the request on the external, or fix its name or types. |
| `Illegal.handleName`, `Illegal.outsideIdName` | Write the name as a string literal. |
| `Illegal.tableKey` | Key the table by plain values, such as an id or a tuple of them. |
| `Illegal.response` | Rename one of the two responses. |
| `Illegal.ruleName` | Rename one of the two rules the message names. |
| `Illegal.tagLabel` | Rename the field labelled `tag`. |
| `Illegal.caseName` | Rename one of the two names so they differ by more than case. |
| `Illegal.initialInstances` | Make the initial records give the machine no key; an instance starts when an event is applied. |
| `Illegal.freshName` | Write each name as a literal once, in a function the other places call. |
| `Illegal.model` | Fix the model as the message says: one scope per service, and each input kind, leaf type and budget listed once. |
| `Check.passed` | Run `test` once the spec has scenarios. |
| `Fault.invariant` | Decide whether the step's behavior or the invariant is wrong, and fix that one. Never weaken the invariant only to silence the line. |
| `Fault.ensures` | Decide whether the step's behavior or the rule is wrong, and fix that one. Never weaken the rule only to silence the line. |
| `Fault.cascadeLimit` | Stop the effects that keep starting each other, or raise `cascade` if the chain is meant to be that long. |
| `Fault.invalidEffect` | Decide whether the step's behavior or the receiver's rule is wrong, and fix that one. Never weaken the receiver's rule only to silence the line. |
| `Test.passed`, `Verify.passed`, `Prove.proved`, `Prove.notViolated`, `Explain.kind`, `Engine.version`, `Budget.within` | Nothing. |
| `Test.changed` | Compare `expected` with `actual`. Run `test --update` only when every change is intended; else fix the spec. |
| `Test.written` | Read the snapshot, and keep it only if it shows what you meant. |
| `Test.badStep` | Fix step `scenarioStep` of the scenario as `cause` says. |
| `Verify.differs` | Decide whether the implementation or the spec is wrong, and fix that one. |
| `Trace.invalid` | Fix the recorder so it writes the trace format; for `otherFormat`, record in format `reads`, or run a tazuna that reads `format`. |
| `Prove.withinBounds` | Nothing, if the bounds in `scope` are large enough for the service; else raise them. |
| `Prove.violated` | Decide whether the initial records or the invariant is wrong, and fix that one. |
| `Prove.unproved` | If a run reaches `state`, fix the behavior; if none does, state why as another invariant. Run `explore` to look for the run. |
| `Prove.unasked` | Fix the initial state's `Prove.violated` line first; then prove asks about the target. |
| `Prove.unreachable` | Nothing, if the branch is meant never to run; else fix the behavior that should show it. |
| `Prove.unreachableWithinBounds` | Nothing, if the branch is meant never to run; else fix the behavior, or raise a bound `scope` names. |
| `Prove.notUnreachable` | Nothing; run `explore` to look for a run that shows it. |
| `Search.reached`, `Explore.reached`, `Explore.pairReached` | Nothing; `trace` is a test input for an implementation. |
| `Search.unreached` | Nothing, if no run is meant to show the target; else fix the behavior, or raise `steps` or the bounds. |
| `Search.violated`, `Explore.violated` | Add the run in `trace` as a scenario, then decide whether the behavior or the target is wrong and fix that one. |
| `Search.notViolated` | Nothing; for longer runs or larger bounds, decide the prove line that left the target open or raise `steps` or the bounds. |
| `Explore.unreached` | Nothing, if no run is meant to show the target; else fix the behavior, or give explore the `values` or `depth` that reach it. |
| `Explore.notViolated` | Nothing; for runs explore did not cover, decide the prove line that left the target open or run `search`. |
| `Explore.pairUnreached` | Nothing, if the pair cannot happen; else give explore the `values` that reach it. |
| `Explore.inconclusive` | Give the fields `untried` lists values in the scope's `values`; for `uncoveredTimes`, act on `Target.final`. |
| `Explore.coverage` | Give the input fields `untried` lists values in the scope's `values`, so explore tries them. |
| `Undecided.unknown` | Narrow the scope or raise `resource_limit`. Change the spec only where it is wrong, never only to decide the line. |
| `Undecided.unreadModel` | Report `gap` as a limit of tazuna. Change the spec only where it is wrong, never only to decide the line. |
| `Undecided.tryLimit` | Raise the model's `tries`, or record a shorter trace. |
| `Budget.over` | Narrow the scope or change the spec so the run spends less, or raise the budget, and say which you chose. |
| `Target.final` | Act on the verdict as `explain` says for its kind. |
<!-- gen-dsl: end -->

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
