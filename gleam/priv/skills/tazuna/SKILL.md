---
name: tazuna
description: Write a tazuna spec of a service in Gleam, run tazuna's commands on it, and act on each line they print. Use when a Gleam project depends on tazuna, or when asked to specify a service, prove or explore a spec, verify an implementation's log, or fix a line tazuna printed.
---

# tazuna

This skill gives the order of work on a spec, what to do on each line, and what never to do.
When you need more, read the source below instead of guessing:

| Source | What it answers |
| --- | --- |
| [Concepts](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/concepts.md) | The rules of a spec and why. |
| [Traces](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/traces.md) | The trace format. |
| [Commands](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/commands.md) | Flags, files and exit codes. |
| [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/guarantees.md) | What a verdict claims. |
| [Todo tutorial](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/samples/todo/README.md) | One spec through every step. |
| The doc comments of `tazuna` | The language. |
| `gleam run -m tazuna -- explain <kind>` | One kind of line. |

## Write the spec in this order

Finish each step before the next.

1. Write the types: the data, the events, the callers, and the payload and rejection of each command. [Keep wording out of every value that a line carries](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/concepts.md#the-spec-writes-every-order).
2. Write the commands and queries, each with `validates`, `decide` and `ensures`. Then write `apply` and the invariants.
3. Write examples that show what the service does, one behavior each. Put them in a directory of `examples/` other than `examples/generated/` and `examples/generated_runs/`, such as `examples/handwritten/`.
4. Write the machines, reactions and deadlines that the examples need.
5. Write the model: a scope for each service with its bounds, and `values: []`. Add a value only when `explore` finds no run for a target that needs a value that the spec does not write.

## Run the commands in this order

Start every command with `gleam run -m tazuna --`.
Each command prints JSON lines and exits with the code of its worst line.

1. Run `check <root>` after every edit of the spec or the model.
2. Run `verify <root> examples/<dir>` after an edit of an example or of the spec.
3. Run `prove <root> --model <name>` once the examples pass.
4. Run `explore <root> --model <name>`. It looks for a run for each target that `prove` did not settle for runs of any length, and writes test inputs to `examples/generated/`. It runs `prove` first, so it gives every answer of step 3 too.
5. Run `generate <root> --model <name>` once the spec no longer changes much. It writes long runs to `examples/generated_runs/`.
6. Run the tests of the implementation. They feed it the inputs of both directories and record its traces.
7. Run `verify <root> <traces-dir>` on the recorded traces.

While you fix one line, add `--only <prefix>` to keep the lines whose `id` starts with the prefix.
Run once without it before you stop.

After a step of this list, take the first row of that step that matches a printed line, and do what it says:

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
| 4 | `Target.undecided` or `Target.notFound` | Do what [Act on each line](#act-on-each-line) says, then go to step 5. |
| 4 | Any other | Go to step 5. |
| 5 | `Generate.written` | Go to step 6. |
| 7 | `Verify.differs` or `Verify.fault` | Fix the implementation or the spec. |
| 7 | `Verify.malformed` | Fix the recorder. |
| 7 | `Verify.undecided` | Record a shorter trace, or fewer ids that a line can hold in any order. |
| 7 | `Verify.passed` | Done. |

## Act on each line

`explain <kind>` prints the same `next` as this table, with more.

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
| `Illegal.pastBounds` | `specPlace` | Write fewer items, or raise the bound in `model`: the `bound` of `field` if it has one, else `max_items`, which also bounds collections in a field's items. |
| `Illegal.minimum` | `specPlace` | Set `number` at the line's place to 0 or more. |
| `Illegal.scopePerService` | `specPlace` | Give each service of the spec exactly one scope in the model's scopes. |
| `Illegal.notInService` | `specPlace` | Name a machine of the scope's service. |
| `Illegal.duplicateBound` | `specPlace` | Keep one of the two. |
| `Illegal.boundField` | `specPlace` | Write the function as `fn(d) { d.field }` for a table, bag or list field of the data. |
| `Check.passed` | `service` | Run `verify` on your examples, then `prove`. |
| `Verify.passed` | `traceFile` | Nothing. |
| `Verify.differs` | `traceFile` | Decide whether the implementation or the spec is wrong, and fix that one. |
| `Verify.fault` | `traceFile` | Decide whether the implementation, the step's behavior in the spec or the property `cause` names is wrong, and fix that one. |
| `Verify.malformed` | `traceFile` | Fix the recorder so it writes the trace format; for `otherFormat`, record in format `reads`, or run a tazuna that reads `format`. |
| `Verify.undecided` | `traceFile` | Record a shorter trace, or fewer ids that a line can hold in any order. |
| `Target.holds` | `target` | Nothing, if `assumes` lists what you expect; for `stepsWithinBounds`, raise the bounds in `scope` if they are too small. |
| `Target.violated` | `target` | Read the run in `trace`, then decide whether the behavior or the property is wrong and fix that one. |
| `Target.undecided` | `target` | Run `explore` if `turns` is absent. If `open` shows a number the code never writes, add it to `values` and rerun. Else state an invariant or shrink the bounds. |
| `Target.unreachable` | `target` | Nothing, if the branch is meant never to run; else fix the behavior that should show it. |
| `Target.reached` | `target` | Nothing; `trace` is a test input for an implementation. |
| `Target.notFound` | `target` | Run `explore`, if `turns` is absent. Else nothing, if no run is meant to show it; or fix the behavior, or give explore more `values`. |
| `Explore.tried` | `service` | Nothing; where explore missed a run that needs another value, list the value in the scope's `values`. |
| `Generate.written` | `service` | Run them on your implementation and `verify` the traces it records. Another `--seed` gives other runs. |
| `Explain.kind` | `kind` | Nothing. |
<!-- gen-dsl: end -->

## Act on what a verdict assumes

Act on each entry of `assumes` by its `checkedBy`:

| `checkedBy` | Do this |
| --- | --- |
| `verify` | Run `verify` on traces of the implementation, made from the inputs of both directories. |
| `semantics` | Nothing. Another line judges it. |
| `recorder` | Make sure that the recorder keeps it. No command can check it. |
| `unchecked` | For `stepsWithinBounds`, raise the bounds if they are smaller than the runs you care about. |

[All tags](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/guarantees.md#the-assumptions-a-line-prints).

## Never

- Never weaken an invariant, an `ensures` rule, a deadline or the `out` lines of an example to silence a line. If the rule is wrong, say why before you change it.
- Never delete a target, or a trace that you or `explore` wrote, to silence a line.
- Never add an invariant that some run breaks. `verify` reports a broken invariant as a fault, so it fails there instead.
- Never write your own files into `examples/generated/` or `examples/generated_runs/`. tazuna deletes them.
