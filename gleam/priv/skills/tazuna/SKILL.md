---
name: tazuna
description: Write a tazuna spec of a service in Gleam, run tazuna's commands on it, and act on each line they print. Use when a Gleam project depends on tazuna, or when asked to specify a service, prove or explore a spec, verify an implementation's log, or fix a line tazuna printed.
---

# tazuna

This skill is the order of work and what to do on each line.
For what a construct or a line means, read the docs and `explain` instead of guessing:

- [Concepts](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/concepts.md): the model a spec describes and why its rules are what they are.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/guarantees.md): what each line claims and what it rests on.
- [Traces](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/traces.md): the trace format that examples and an implementation's recorder use.
- [The todo sample](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/samples/todo/README.md): one small spec through every step.
- The doc comments of `tazuna` and its modules: what each DSL function means.
- `gleam run -m tazuna -- explain <kind>`: what a kind of line means.

## Write the spec in this order

1. The types: the data the service keeps, its events, its callers, and each command's payload and rejection. Keep wording out of every value that a line carries, as [The spec writes every order](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/concepts.md#the-spec-writes-every-order) says.
2. The commands and queries, each with `validates`, `decide`, and `ensures`, then `apply` and the invariants.
3. Examples that show what the service does, one behavior each, in a directory of `examples/` other than `examples/generated/` and `examples/generated_runs/`, such as `examples/handwritten/`.
4. The machines, reactions, and deadlines that the examples need.
5. The model: a scope per service with its bounds, `explore` with its `values`, and `search`.

Finish each step before you start the next.

## Run the commands in this order

Every command starts with `gleam run -m tazuna --`, prints JSON lines, and exits with the code of its worst line.

1. `check <root>` after every edit of the spec or the model.
2. `verify <root> examples/<dir> --model <name>` after an example or the spec changes.
3. `prove <root> --model <name>` once the examples pass.
4. `explore <root> --model <name>` to look for runs for the targets that `prove` did not settle, and to write test inputs into `examples/generated/`.
5. `search <root> --model <name>` when `explore` leaves a target undecided or not found.
6. `generate <root> --model <name>` to write long runs into `examples/generated_runs/`, once the spec has settled.
7. Run the implementation's tests, which feed the inputs in `examples/generated/` and `examples/generated_runs/` to the implementation and record its traces.
8. `verify <root> <traces-dir> --model <name>` on the recorded traces.

`explore` runs `prove` first, and `search` runs both, so run only the last stage you need.
`--only <prefix>` reruns some targets while you fix one: a line's `id` is the prefix that keeps it. Run once without it before you stop.

After each step, take the first row of that step that matches a line printed, and do what it says:

| Step | Line | Next |
| --- | --- | --- |
| 1 | `Build.failed`, `Restricted.*`, or `Illegal.*` | Fix the spec or the model. |
| 1 | `Check.passed` | Go to step 2, or to step 3 if you have no examples yet. |
| 2 | `Verify.differs` | Compare `expected`, the spec's `out` lines, with `actual`, the example's. Fix the spec or the example. |
| 2 | `Verify.fault` | Read `cause`, and fix the spec. |
| 2 | `Verify.malformed` | Fix how the example is written. |
| 2 | `Verify.passed` | Go to step 3. |
| 3 | `Target.*` | Go to step 4. |
| 4 | `Target.violated` | Fix the spec. |
| 4 | `Target.undecided` or `Target.notFound` | Go to step 5. |
| 4 | Any other | Go to step 6. |
| 5 | `Target.violated` | Fix the spec. |
| 5 | Any other | Go to step 6. |
| 6 | `Generate.written` | Go to step 7. |
| 8 | `Verify.differs` or `Verify.fault` | Fix the implementation or the spec. |
| 8 | `Verify.malformed` | Fix the recorder. |
| 8 | `Verify.undecided` | Raise the model's `try_limit`, or record a shorter trace. |
| 8 | `Verify.passed` | Done. |

## Act on each line

The table below says what to do on each kind of line.
`explain <kind>` prints the same `next`, with the full `contract`, the exit code, the fields, and the theorems behind the line.

<!-- gen-dsl: next per kind -->
| Kind | About | Next |
| --- | --- | --- |
| `Internal.error` | `run` | Report a bug in tazuna with the spec that shows it. |
| `Usage.arguments` | `run` | Fix the command line as `message` says. |
| `System.error` | `run` | Fix what `message` names, such as a missing directory or a failed download, and run the command again. |
| `Build.failed` | `run` | Fix the errors Gleam printed, then run `check` again. |
| `Restricted.unreadSyntax` | `specPlace` | Write that code another way, as older Gleam writes it. |
| `Restricted.float` | `specPlace` | Count in Int, such as cents or milliseconds. |
| `Restricted.highCodePoint` | `specPlace` | Keep the literal's code points at or below U+2FFFF. |
| `Restricted.bitArray` | `specPlace` | Hold the value as an Int, a String or a custom type. |
| `Restricted.panic` | `specPlace` | Name the failure as a rejection of the command. |
| `Restricted.todo` | `specPlace` | Finish the function. |
| `Restricted.echo` | `specPlace` | Remove the `echo`. |
| `Restricted.letAssert` | `specPlace` | Match the value with `case`, and name the failure as a rejection. |
| `Restricted.assert` | `specPlace` | State the property as an invariant or an `ensures` rule. |
| `Restricted.listSpread` | `specPlace` | Write the list as a literal. |
| `Restricted.listPattern` | `specPlace` | Read the list as a bag, `bag.from_list(items)`, with the functions of `tazuna/bag`. |
| `Restricted.stringPrefixPattern` | `specPlace` | Compare whole strings with `==`, or keep the parts in fields of their own. |
| `Restricted.external` | `specPlace` | Write the function's body in Gleam in `src/`. |
| `Restricted.foreignFunction` | `specPlace` | Use `tazuna/bag`, `tazuna/table`, `tazuna/string`, `tazuna/date`, `tazuna/duration` or `tazuna/instant`, or write the function in `src/`. |
| `Restricted.foreignType` | `specPlace` | Define the type in `src/`. |
| `Restricted.recursion` | `specPlace` | Compute over a bag or a table with the functions of `tazuna/bag` and `tazuna/table`, such as `bag.sum`, instead. |
| `Restricted.recursiveType` | `specPlace` | Keep the nested values in a table keyed by an id. |
| `Restricted.incomparable` | `specPlace` | Compare values that hold no function instead, such as an id the value carries. |
| `Restricted.keptCapture` | `specPlace` | Do what the message says, such as define the function at the top level and call it by name. |
| `Restricted.keepingBuiltinValue` | `specPlace` | Call the built-in where it is named, with the function it keeps written at the call. |
| `Restricted.structureValue` | `specPlace` | Give built-ins types that hold no structure value, and build structure values only in the functions that assemble the spec. |
| `Restricted.functionChoice` | `specPlace` | Call each function by name in its own branch, and pick the result instead of the function. |
| `Restricted.unqualifiedImport` | `specPlace` | Drop the braces from the import and write each name qualified, as `option.Option(Int)` and `option.Some`. |
| `Restricted.multiVariantUpdate` | `specPlace` | Match the record with `case`, bind its fields in the pattern, and build the new value with the constructor. |
| `Restricted.variantField` | `specPlace` | Match the value with `case` and bind the field in the pattern. |
| `Restricted.annotationNeeded` | `specPlace` | Annotate the parameter, return type or constant the message names. |
| `Restricted.typeAlias` | `specPlace` | Write the aliased type where the alias is used, or declare a custom type with one variant. |
| `Illegal.duplicateName` | `specPlace` | Rename the one at the line's place, or the other one of that name. |
| `Illegal.caseName` | `specPlace` | Rename one of `name` and `other` so they differ by more than case. |
| `Illegal.nameCharacters` | `specPlace` | Write `name` in snake case, such as `no_empty_title`. |
| `Illegal.nameNotLiteral` | `specPlace` | Write the name as a string literal at the call. |
| `Illegal.notFunctionBody` | `specPlace` | Define a function without parameters whose whole body is the call, and call that function where it is used. |
| `Illegal.duplicateDeclaration` | `specPlace` | List the handle in the one that owns it, and define another handle for the other. |
| `Illegal.unknownTopic` | `specPlace` | List the topic where its events come from, or subscribe to the one that is listed. |
| `Illegal.unknownHandle` | `specPlace` | List an external command or query on its external; list what the service requests of itself in its declarations. |
| `Illegal.notPlain` | `specPlace` | Keep only plain values in the type, such as an id. |
| `Illegal.tableKey` | `specPlace` | Key the table by values that hold none of these, such as an id or a tuple of ids. |
| `Illegal.machineKey` | `specPlace` | Key the instances by an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant record of these. |
| `Illegal.rejectionType` | `specPlace` | Name the reasons in a custom type, or write Never for a command that never rejects. |
| `Illegal.initialInstances` | `specPlace` | Make the initial data give the machine no key; an instance starts when an event is applied. |
| `Illegal.initialInvariant` | `specPlace` | Decide whether the initial data or the invariant is wrong, and fix that one. |
| `Illegal.initialBounds` | `specPlace` | Raise the bound at the line's place, or write a smaller value. |
| `Illegal.minimum` | `specPlace` | Set `number` at the line's place to `least` or more. |
| `Illegal.scopePerService` | `specPlace` | Give each service of the spec exactly one scope in the model's scopes. |
| `Illegal.notInService` | `specPlace` | Name an input kind, collection or machine of the scope's service. |
| `Illegal.duplicateSetting` | `specPlace` | Merge the two settings into one. |
| `Illegal.boundField` | `specPlace` | Write the function as `fn(d) { d.field }` for a table, bag or list field of the data. |
| `Illegal.valuesMissing` | `specPlace` | List values of the fields' types in the scope's `values` or in a `values_for` of the kind, or give `outside_ids` for an Id field. |
| `Check.passed` | `service` | Run `prove` on the spec. |
| `Verify.passed` | `traceFile` | Nothing. |
| `Verify.differs` | `traceFile` | Decide whether the implementation or the spec is wrong, and fix that one. |
| `Verify.fault` | `traceFile` | Decide whether the implementation, the step's behavior in the spec or the property `cause` names is wrong, and fix that one. |
| `Verify.malformed` | `traceFile` | Fix the recorder so it writes the trace format; for `otherFormat`, record in format `reads`, or run a tazuna that reads `format`. |
| `Verify.undecided` | `traceFile` | Raise the model's `try_limit`, or record a shorter trace. |
| `Target.holds` | `target` | Nothing, if `assumes` lists what you expect; for `stepsWithinBounds`, raise the bounds in `scope` if they are too small. |
| `Target.violated` | `target` | Read the run in `trace`, then decide whether the behavior or the property is wrong and fix that one. |
| `Target.undecided` | `target` | For each entry of `open`: look for a run, state an invariant, or shrink the bounds or raise `resource_limit`. |
| `Target.unreachable` | `target` | Nothing, if the branch is meant never to run; else fix the behavior that should show it. |
| `Target.reached` | `target` | Nothing; `trace` is a test input for an implementation. |
| `Target.notFound` | `target` | Nothing, if no run is meant to show it; else fix the behavior, or give explore more `values` and search a larger `max_steps`. |
| `Explore.coverage` | `service` | Nothing; where explore missed a run you expect, give it more `values`. |
| `Generate.written` | `service` | Run them on your implementation and `verify` the traces it records. Another `--seed` gives other runs. |
| `Explain.kind` | `kind` | Nothing. |
| `Budget.within` | `run` | Nothing. |
| `Budget.over` | `run` | Narrow the scope or change the spec so the run spends less, or raise the budget, and say which you chose. |
<!-- gen-dsl: end -->

## Act on what a verdict assumes

A verdict holds only under its `assumes`.
Act on each entry by its `checkedBy`:

- `verify`: run `verify` on the traces of an implementation that ran the inputs in `examples/generated/` and `examples/generated_runs/`.
- `semantics`: nothing. Another line of the run judges it.
- `recorder`: make sure the recorder keeps it. Nothing tazuna runs checks it.
- `unchecked`: for `stepsWithinBounds`, raise the bounds in the model if they are smaller than the runs you care about.

[The assumptions a line prints](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/guarantees.md#the-assumptions-a-line-prints) lists every tag.

## Never do these

- Never weaken an invariant, an `ensures` rule, a deadline, or an example's `out` lines to silence a line. If the rule is wrong, say why before you change it.
- Never delete an example or a target to silence a line.
- Never add an invariant that no run keeps. `verify` reports a broken invariant as a fault, so such an invariant fails there instead.
- Never write your own files into `examples/generated/` or `examples/generated_runs/`. A run of `explore` or `search` without `--only` deletes everything in the first, and `generate` everything in the second.
