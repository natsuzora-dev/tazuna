# Changelog

This file lists the changes a user of tazuna can see, in the form of [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
Before 1.0, a minor version may break the DSL.

## [0.7.0] - Unreleased

### Changed

- tazuna is rebuilt on Gleam, Lean 4 and Z3. A spec is a Gleam project that depends on the Hex package `tazuna`, and `gleam run -m tazuna -- <command> <module>` runs a command on it.
- Lean alone defines what a spec means. The converter turns the spec into an IR, and the engine, written and proved in Lean, loads it and asks Z3.
- On its first run, the launcher fetches the engine and z3 for your platform from the GitHub release of its version, and on every run refuses an engine whose SHA-256 differs from the one the package pins. `TAZUNA_ENGINE` runs another build of the engine instead, which must print the package's version. The engine runs only the z3 beside it, and only an official build of its Z3 release whose SHA-256 it holds.
- Every release covers Linux and macOS on x64 and arm64 and Windows on x64, and publishes, for each platform, the very engine and z3 that gave every e2e golden and the shop bench's search byte for byte with Linux x64's.

### Removed

- The TypeScript DSL and the npm package `@natsuzora-dev/tazuna`. The last TypeScript release is 0.6.1, at the tag `v0.6.1`.

### Added

#### Commands

- `check`, `prove`, `explore`, `search`, `verify` and `explain`. `prove` proves what holds in every state within the model's bounds by induction over one step, `explore` runs a breadth-first search over concrete states, and `search` asks the solver for runs up to a length. Each stage takes only the targets the stages before it left open.
- `check` refuses, before any stage runs, every error in a spec or a model it can see without running it, with one `Illegal.*` kind per rule and no free-text message: each line carries the `file`, `line` and `col` of the spec place and the rule's own fields. Among them are a spec whose initial state breaks an invariant (`Illegal.initialInvariant`), and a model that leaves a field of an input kind with no value for `explore` to try (`Illegal.valuesMissing`).
- tazuna reads the whole command line before it builds anything, so a wrong number of arguments, an option the command does not take, or an option given twice or with no value prints one `Usage.arguments` line and judges nothing. A command that takes a root module then runs `gleam build` on the spec's package. When the build fails, Gleam's errors stay on standard error as Gleam prints them, and the run prints one `Build.failed` line. A root module with no `spec() -> tazuna.Spec`, like a `--model` that names no model, is a `Usage.arguments` line. `prove`, `explore`, `search` and `verify` require `--model <name>`, so a run never picks a model on its own.
- `explore` and `search` write test inputs that aim at every kind of output the spec can give, and `explore` one for each pair of input kinds it reaches, which its `Explore.coverage` line lists. `verify` compares an implementation's log of those runs with the spec, and checks a trace written by hand as an example of what the service must do.
- `explore` and `search` write their traces in `examples/generated/` of the Gleam project, which tazuna owns whole: a run without `--only` first deletes everything there. Hand-written example traces go beside it in `examples/`.

#### DSL

- `tazuna.spec`, `service`, `command`, `query`, `own_command`, `own_query`, `machine`, `reaction`, `external`, `topic` and `deadline` define a spec. Invariants and a command's or query's `validates` and a command's `ensures` are lists of `tazuna.rule(name, holds)`, so each rule's name is a value the spec builds; an external query's `ensures` is one function of the payload and the result. A command's or query's `callers` is `outside(first, others)`, so none can be written with no caller, and `ctx.caller` is the caller that made it. An own command or own query has no callers: only the service's machines and reactions request it, through `request_command` or `request_query`, which take nothing else. A machine's `entry` and a reaction's `react` return a list of requests, and its timers fire with the `lateness` `late_by_at_most(duration)` or `unbounded()`. A command's or external command's rejection type is a custom type of the spec's own, or `Never` for one that never rejects, so no rejected outcome or `Error` answer exists to reach (`Illegal.rejectionType`).
- A command, query, own command, own query, topic, external command, external query, machine, reaction or deadline is a function without parameters whose whole body is the call to `tazuna.command`, `query`, `own_command`, `own_query`, `topic`, `external_command`, `external_query`, `machine`, `reaction` or `deadline`. The function's name is the name of what it defines, which a trace or a target's id writes, and `check` refuses such a call anywhere else (`Illegal.notFunctionBody`).
- A name the spec gives as a string, which is a service's, an external's, a machine's, a reaction's, a deadline's or a rule's name or a `fresh` label, is a lower-case letter followed by lower-case letters, digits and `_`, as a handle's name is by Gleam's syntax. `check` refuses any other (`Illegal.nameCharacters`), so an id and a file path hold every name as the spec writes it.
- A name is one thing within what holds it: the spec holds its services and externals, a service or an external everything it declares of any kind, so a command and a machine of one service cannot share a name, a list of rules its rules, and a command the labels of the `fresh` calls it reaches. `check` refuses a second one (`Illegal.duplicateName`, whose `nameScope` is `spec`, `service`, `external`, `ruleList` or `command`).
- A handle belongs to the service or external that lists it in its `declarations`. `check` refuses a handle that two of them list (`Illegal.duplicateDeclaration`), a request to an external command or query that no external lists (`Illegal.unknownHandle`), and a subscription to a topic that nothing lists (`Illegal.unknownTopic`).
- `tazuna.model(resource_limit:, try_limit:, budgets:, scopes:)` holds the scope `prove`, `explore` and `search` check in, apart from the spec. `resource_limit` is Z3's deterministic resource limit per question, and `try_limit` is the most tries `verify` makes on one trace to bind its names to the spec's ids. Running out of either leaves a target `Target.undecided` or gives `Verify.undecided`, never a failed budget.
- `tazuna.scope(service:, bounds:, explore:, search:)` groups each setting under the stage it serves. `tazuna.bounds(max_items:, except:)` bounds every bag, list and table, each machine's instances and the pending requests at `max_items` items in what `prove` and `search` consider, and `explore` keeps no state past them. Each `tazuna.bound(of:, max_items:)` in `except` gives one table, bag or list field of the data its own bound, the field named by `fn(d: Data) { d.field }`, and each `tazuna.instances_bound(of:, max_items:)` a machine's instances.
- `tazuna.explore(max_depth:, max_states:, advances:, values:, except:)` says what `explore` covers. A list, bag or table in an input it tries holds at most the bounds' `max_items` items. `tazuna.values(ints:, strings:, dates:, outside_ids:)` gives the fields of every input kind values to try, and each `tazuna.values_for(of:, values:)` in explore's `except` gives one kind its own, the kind named by `command_input`, `query_input`, `topic_input`, `external_command_input` or `external_query_input`. `explore` adds the values on both sides of each literal the spec compares a field with.
- `tazuna.search(max_steps:)` says how many inputs the longest run `search` unrolls holds.
- `tazuna.budgets(questions:, states:, steps_run:)` gives each measure `Some(n)` or `None`, and a run that spends more than a limit fails. Budgets count no wall time, so a run over a budget fails the same way on every machine.
- `tazuna/table` follows the names of `gleam/dict`: `delete`, `map_values`, and `get`, which returns a `Result`. `tazuna/bag`, `tazuna/date`, `tazuna/duration`, `tazuna/instant`, `tazuna/string` and the library `tazuna/calendar` hold the other values a spec computes with.
- `.label` reads only a field every variant of the type has at the same place, and a record update is only of a type with one variant, whatever the code around shows of the value's variant; `check` refuses any other as `Restricted.variantField` or `Restricted.multiVariantUpdate`. A `case` pattern reads the other fields.
- A spec declares no type alias (`Restricted.typeAlias`), so each type has one name, and every constant writes its type (`Restricted.annotationNeeded`), as every module function does.
- A spec refers to another module's type or value only qualified, as `option.Option(Int)` and `option.Some`: `check` refuses an import that names one unqualified as `Restricted.unqualifiedImport`, so each name has one spelling and no local name shadows an imported one.

#### Output

- Every command prints JSON lines, one finding per line, each with a `kind`, and exits with the code of its worst line: 0 ok, 1 failure, 2 undecided, 3 usage, 4 internal.
- `explain <kind>` prints what a kind of line means in a sentence or two (`means`), what to do next on one (`next`), exactly what it claims (`contract`), its exit code, each field a line of it can carry with its shape and when it is present, and in `basis` what backs it: under `backedBy`, the Lean theorems it rests on.
- Each target a stage judged gets one line, after every stage, whose kind is its verdict: `Target.holds`, `Target.violated` or `Target.undecided` for a property, `Target.unreachable`, `Target.reached` or `Target.notFound` for an output kind. Its fields say what the verdict rests on: `scope` and `assumes`, the run's `trace`, in `open` why nothing settled it, and in `looked` where `explore` and `search` found no run.
- A proof that holds only while every step stays within the bounds lists `stepsWithinBounds` in `assumes`, and its line exits 0.
- A line whose verdict rests on the model names it and prints the scope as written: `bounds` with its `maxItems` and `except`, and `Explore.coverage` also `explore`'s caps.
- Each line that names a target prints `id`, such as `counter/outputs/command.add/accepted`: the path of the target's test input file without `.jsonl`, and the `--only` prefix that keeps the line. An id joins a kind and its names by `.` and its levels by `/`.
- A response that breaks its external query's `ensures` ends its step in notEnabled with cause `responseBreaks`, and names no rule.
- Each entry of `assumes` is an object with its `tag`, the fields it is about, and `checkedBy`: `verify`, `semantics`, `recorder` or `unchecked`.

### Known limits

- Each service is checked alone. A subscribed event may hold any value of its topic's type, and no line checks what one service publishes against what another expects.
- `explore` covers the times one step can tell apart. A service that keeps an instant from one step to a later one lists it under the `coverage`'s `uncoveredTimes`, and `explore`'s `looked` entries then speak only of the runs it tried.
- `explore` reads a field's boundaries only from a comparison of the field with a literal. List other values in `tazuna.values`.
- The full list, with what is planned for each, is in the Limits section of `docs/guarantees.md`.

[0.7.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.0
