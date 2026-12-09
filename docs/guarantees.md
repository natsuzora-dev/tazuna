# Guarantees

Lean definitions in `lean/Tazuna` give a spec its meaning, and Lean theorems prove what each command's output says about that meaning.
This page is that contract: what a run's lines claim together, what they assume, what you trust, and what 0.7.0 does not check.
A verdict judges the service's own steps exactly and takes what comes from outside the service as any value of its type, as [Concepts](concepts.md) explains. What else it rests on, it prints in `assumes`.
The build fails when a theorem a kind names is missing, when a proof uses `sorry`, when the kernel, run again on every declaration of tazuna, rejects one or finds one resting on an axiom beyond Lean's standard three, or when the engine links one that is `unsafe`, `implemented_by`, `extern`, opaque (a `partial def`) or an initializer.

What one kind of line claims is in `explain <kind>`: its `contract`, its exit code, and in `basis` what backs it: under `backedBy`, the theorems it rests on, and for `Target.final`, under `byVerdict`, those of each verdict it can carry, per kind of target (`targetTags`).
This page does not repeat it.
[Concepts](concepts.md) explains why the rules are what they are, and [Traces](traces.md) how `verify` reads a log.

## A run exits with the code of its worst line

`explain <kind>` gives each kind's code.

<!-- gen-dsl: exit codes -->
| Code | Meaning |
| --- | --- |
| 0 | ok: every line is a success. |
| 1 | violation: a line is a violation. |
| 2 | undecided: a line is not settled and none is a violation. |
| 3 | usage: the command did not run as asked, or it had nothing to judge. The spec is not judged. |
| 4 | internal: tazuna has a bug. A spec that reaches it has found one: report it. |
<!-- gen-dsl: end -->

## Each line is about one thing

`explain <kind>` gives in `unit` what a line of the kind is about, and the lines of one run about one thing carry the same fields that name it.
A kind printed about two kinds of thing lists both, such as a fault from a `test` scenario and from a `verify` trace.

<!-- gen-dsl: line units -->
| `unit` | A line is about | Kinds |
| --- | --- | --- |
| `run` | the run as a whole, which no field names | `Internal.invalidIr`, `Internal.convert`, `Internal.engine`, `Usage.arguments`, `Usage.system`, `Build.failed`, `Engine.version`, `Budget.within`, `Budget.over` |
| `specPlace` | a place in the spec: a module's `file`, with `line` and `col` where the line has them, or what `message` or `where` names | `Internal.invalidIr`, `Internal.convert`, `Restricted.unreadSyntax`, `Restricted.float`, `Restricted.highCodePoint`, `Restricted.bitArray`, `Restricted.panic`, `Restricted.todo`, `Restricted.echo`, `Restricted.letAssert`, `Restricted.assert`, `Restricted.listSpread`, `Restricted.listPattern`, `Restricted.stringPrefixPattern`, `Restricted.external`, `Restricted.foreignFunction`, `Restricted.foreignType`, `Restricted.recursion`, `Restricted.recursiveType`, `Restricted.incomparable`, `Restricted.keptCapture`, `Restricted.structureValue`, `Restricted.functionChoice`, `Restricted.shadowedImport`, `Restricted.mixedReference`, `Restricted.multiVariantUpdate`, `Restricted.variantField`, `Restricted.constructorValue`, `Restricted.annotationNeeded`, `Restricted.rootSpec`, `Illegal.wireName`, `Illegal.owner`, `Illegal.unknownSource`, `Illegal.bounds`, `Illegal.wireType`, `Illegal.stateType`, `Illegal.minimum`, `Illegal.scenario`, `Illegal.rejection`, `Illegal.machineKey`, `Illegal.unknownHandle`, `Illegal.handleName`, `Illegal.tableKey`, `Illegal.response`, `Illegal.ruleName`, `Illegal.tagLabel`, `Illegal.caseName`, `Illegal.initialInstances`, `Illegal.outsideIdName`, `Illegal.freshName`, `Illegal.model` |
| `service` | one service, `service` | `Check.passed`, `Explore.coverage` |
| `target` | one target of a service, `service` and `target` | `Prove.unasked`, `Prove.unreachable`, `Prove.unreachableWithinBounds`, `Prove.notUnreachable`, `Search.reached`, `Search.unreached`, `Search.violated`, `Search.notViolated`, `Explore.reached`, `Explore.unreached`, `Explore.violated`, `Explore.notViolated`, `Explore.pairReached`, `Explore.pairUnreached`, `Explore.inconclusive`, `Undecided.unknown`, `Undecided.unreadModel`, `Target.final` |
| `targetInputKind` | one target at one input kind's step, `service`, `target` and `inputKind`, or at the initial state, which no input kind names | `Prove.proved`, `Prove.withinBounds`, `Prove.violated`, `Prove.notViolated`, `Prove.unproved`, `Undecided.unknown`, `Undecided.unreadModel` |
| `serviceInputKind` | one input kind's step of a service, `service` and `inputKind`, where the question is whether the step goes past the bounds | `Undecided.unknown`, `Undecided.unreadModel` |
| `scenario` | one scenario of a service, `service` and `scenario` | `Fault.invariant`, `Fault.ensures`, `Fault.cascadeLimit`, `Fault.invalidEffect`, `Test.passed`, `Test.changed`, `Test.written`, `Test.badStep` |
| `traceFile` | one trace file, `trace` | `Fault.invariant`, `Fault.ensures`, `Fault.cascadeLimit`, `Fault.invalidEffect`, `Verify.passed`, `Verify.differs`, `Trace.invalid`, `Undecided.tryLimit` |
| `kind` | one kind of line, `explained` | `Explain.kind` |
<!-- gen-dsl: end -->

## Three stages answer one question per target

Every target asks whether a run from the initial state reaches it.
A target that a fault breaks, such as an invariant or an `ensures` rule, is a bug where a run reaches it, and so is a response that a run answers late.
A behavior target, a class of out line, gives a test input where a run reaches it, and so does a pair of input kinds that a run takes in a row.
A command or query that lists no `Outside` caller has no behavior target: an implementation has no route to it from outside, so a trace that sends it from outside would judge only the adapter that writes the answer.

Three stages answer the question, as the TLA+ tools do:

- `prove` by induction from one step, as TLAPS and Ivy do.
- `explore` by a breadth-first search over concrete states, as TLC does.
- `search` by the solver's bounded search over runs within the bounds, as Apalache does.

Each stage takes only the targets the stages before it left open, and each command runs the stages up to its own, as a build tool's phases do.
So `explore` prints what `prove` prints and then its own lines, and `search` prints what `explore` prints and then its own.

`prove` leaves each target in one of three states:

- settled: its lines end it. The target reads proved, the initial state breaks it, or no step shows a behavior target at any depth.
- past the bounds: it holds, or no step shows it, only within the bounds. The proof within the bounds stands alone: whether a step stays within them is a question of its own, which only lifts the target to settled. Where that question has no answer, its `Undecided` line keeps the run at exit 2 and the target stays past the bounds.
- open: a line has a counterexample or no answer, or `prove` asks nothing about it because the initial state breaks another invariant. An open behavior target reads `Prove.notUnreachable` where a step's question about it has a model or `prove` asks nothing about it, and an `Undecided` kind where a question has no answer.

The target's kind and that state decide which stage ends it:

| Target | settled | past the bounds | open |
| --- | --- | --- | --- |
| a target a fault breaks | `prove` | `explore` | `explore`, then `search` where `explore` finds no run |
| a response | `prove` | `explore` | `explore` |
| a behavior target | `prove` | `explore` | `explore`, then `search` where `explore` finds no run |
| a pair of input kinds | | | `explore` |

A run that `explore` meets may break a target that no `prove` question names; that target joins the service's targets there, and `explore`'s line on it ends it.

Each command ends with one `Target.final` line per target a stage judged, with the target's verdict and the `scope` and `assumes` of the line that gave it, as `explain Target.final` says.
A line holds no verdict (an `Undecided` line, `Prove.unproved`, `Prove.unasked`, `Prove.notUnreachable` or `Explore.inconclusive`), a verdict with no run, or a run that breaks or shows the target, in that order, and a later stage's line takes the place of the earlier one only from a higher place in that order.
At the same place the earlier one stays: two verdicts speak of different runs, such as `Prove.withinBounds` of every depth within the bounds and `Explore.notViolated` of the runs `explore` covered, and `Prove.unproved` carries a counterexample to induction that `Explore.inconclusive` lacks.
An earlier stage's line stays as what that stage showed, and the exit code reads every line.
So an open target, other than a behavior target, keeps exit 2 through the `prove` line that left it open, `Prove.unproved`, `Prove.unasked` or an `Undecided` line, unless a run breaks it.

## Verdicts are scoped to the model

`prove`, `explore` and `search` check the root module's `spec()` in a model, which `--model <name>` picks.
The model holds no spec of its own, so every command judges the same `spec()`.

A verdict speaks only of states and inputs within the bounds the scope writes.
The scope writes them as `bounds(at_most:, except:)`.
Each `bound(of:, at_most:)` in `except` bounds the items of the one field or machine's instances it names, and `at_most` bounds every other list, bag and table a state or an input holds, the items of a named collection included.
The number of pending requests is bounded by `at_most` too.
A step from a state within the bounds that leaves a state past a bound goes past the bounds.
Each line whose verdict rests on the bounds names the model and prints them as the scope writes them, under `bounds` with its `atMost` and `except`.

A value a step computes on the way is held in the collection type's slots: the largest bound the scope gives a collection of that type, or the longest list literal in the spec's functions that writes its items, or the longest value of it that a function captures, where one is longer.
A list type that no state or input holds, such as a list a step builds and folds, gets only its longest literal.
The values a pending request carries were computed when it was sent, so they are bounded by their types' slots too.
A step whose computed value has more items than its type's slots also goes past the bounds.

`resource_limit` is Z3's deterministic resource limit per question, so one Z3 version gives the same answer on every machine.
A budget counts a measure that depends on the spec, the model, `--only`, the engine and the Z3 version, never on wall time, the machine or the cache. An answer the cache keeps counts as sent.
The Z3 version counts because the model Z3 returns for a question decides which further scripts the engine sends to confirm it.
So with the Z3 version the release pins, a run over a budget fails the same way on every machine.

## Lines do not depend on the schedule

What a line of `prove`, `explore` or `search` says depends on the spec, the model, `--only`, the engine and the Z3 version.
It does not depend on `--jobs`, on the machine's speed, or on the cache.
A line about a service depends on that service, the externals it calls and its scope in the model, not on the spec's other services.
It names a declared type without its module, adding `~` and a short digest of the type's content only where another type of the service has the same name, so moving a type to another module changes no line.

No flag bounds a run's wall clock, since which targets finish in time would depend on the machine.
A solver still running after ten minutes on one question ends the run in an `Internal.engine` line, so no run hangs and no verdict rests on wall time.

## What each stage adds

`check` loads the IR and evaluates `spec()`.
Every command but `explain` runs `check` first and stops at a finding.

`test` runs each scenario from the service's `initial` records at time 0 and compares its trace with `snapshots/<service>/<scenario>.jsonl` line by line as text.
A snapshot that `test` wrote or passed is one `verify` passes, unless `verify` runs out of the model's `tries`.

`prove` prints one `initial` line per service invariant and, for each target, one line per input kind whose inputs can break it.
The solver answers one question per step: per command, answer shape (one requester's request with one payload), event source and clock line, not per variant.
A step's question asks for a state where every invariant holds and an input whose step breaks the target.
An input kind's line takes the weakest answer of the steps that take its inputs, and its `step` names the step whose counterexample it shows or whose question it leaves undecided.
Its `assumes` lists the invariants it took as holding that this run did not prove.
The semantics discharges them itself, since a step that breaks an invariant faults and leaves the state as it was.
The list matters for an implementation that does not roll a faulting step back.

`explore` searches the states the service reaches, breadth first, on the inputs the scope generates.
An Int, String or Date field takes its boundaries and the model's values, and every explore line's `coverage` lists each field's values by source under `values`.
A field's boundaries are the values on both sides of each literal the kind's rules compare it with, such as 10 and 11 for `line.quantity <= 10`, so a limit is written once, in the spec.
The model's values are those its value set lists for the kind, for every field of their type, such as a SKU or a quantity no rule names.
A field that takes neither tries no value, so `explore` tries no input that holds it, and the `coverage` lists the field under `untried`.
A run through such an input may reach or break any target, so wherever `untried` lists a field, `explore` judges no target of the service unreached or not violated and prints `Explore.inconclusive` instead.
The line exits 2 and counts toward the `undecided` budget, as an `Undecided` line does: the run leaves a target it was asked about with no verdict, and values in the model can close the gap.
An id field takes the ids the state holds, the outside ids the spec names, and the kind's `outside_ids`.
Wherever a time enters a step, `explore` tries the instants the state holds, each moved by every length of time the spec writes, with the millisecond before and after.
As far as a step only compares a time with those moved instants, these tries cover every time for one step, as the regions of a timed automaton do (Alur and Dill, 1994).
A list, bag or table an input holds tries at most `items_at_most` items, which `explore(items_at_most:)` writes apart from the bounds.
A step into a state past the bounds is checked like any other, but `explore` keeps no such state, so it covers no run through one, as no verdict speaks of such a state.
Two states that differ only in the numbers of their fresh ids, kept in the same order, or by moving every instant alike, are one state, since no step can tell them apart.
The search stops at `depth` inputs or `states` states, as the scope's `explore` sets them, never by wall time, and every scoped line names the coverage it reached.
`explore` also writes a run for each pair of input kinds, one right after the other, so an implementation sees both orders of any two kinds.
That is the transition-pair criterion of model-based testing (Chow's switch cover, 1978).

`search` unrolls runs one input longer each time, up to `steps` inputs as the scope's `search` sets it, and splits each length into cubes by the input kinds of the last steps.
A `Search.unreached` or `Search.notViolated` line does not rest on how the search picks and splits its cubes.
The search writes a certificate of its cubes, and a small checker in Lean accepts the line only where the cubes cover the length.
That each cube's unsat answer answers that cube's question rests on the code that hands each answer to its question, which the trusted base lists.

## explore and search own their directory

A run that reaches a behavior target writes it to `<traces-dir>/<service>/<target>.jsonl`, a run that breaks a target to `<traces-dir>/<service>/violated/<target>.jsonl`, and a run that takes a pair of input kinds to `<traces-dir>/<service>/pairs/<a> then <b>.jsonl`.
Two targets never share a file.
A run with no `--only` first removes every `.jsonl` file under the directory, so the directory then holds exactly the runs its lines name.
Keep the directory for these traces alone.
With `--only`, a run removes the file of each target it ran and ended without a run, and leaves every other file.

## The assumptions a line prints

Each entry of `assumes` is an object: its `tag`, the fields that say what it is about, and `checkedBy`, which names what checks that the assumption holds.
A tool that reads the lines can keep or drop entries by tag or by `checkedBy`, and 0.8.0 adds tags.
The entries are sorted, so a line depends on no order the run took.

| `tag` | About | `checkedBy` | What checks it |
| --- | --- | --- | --- |
| `idsShownBeforeUse` | | `verify` | Ids the service made are used only after an out line showed them, and ids from outside are unrestricted. `verify` refuses a fresh id that no earlier out line showed. |
| `stepsTaken` | | `semantics` | No step of the run faults or is refused. Such a step leaves the state as it was, and a fault is judged on the line of the target it breaks. |
| `stepsBeforeLastTaken` | | `semantics` | No step before the last faults or is refused, for the same reason. |
| `lastStepTaken` | | `semantics` | The run's last step neither faults nor is refused. `Explore.pairUnreached` prints it, as explore counts a pair only where the step of its second input takes place. |
| `timerLate` | `machine`, `lateBy` | `verify` | The machine fires each timer at most `lateBy` milliseconds after its deadline. A line that judges steps or runs prints one entry per machine with timers, because the verdict holds only for an implementation that keeps the bound. `verify` reports a clock line past it. |
| `timerUnbounded` | `machine` | `verify` | The machine fires each timer at or after its deadline, however late. `verify` reports a clock line that names a timer not yet due. |
| `inputsOneAtATime` | | `recorder` | The implementation finishes an input before the trace's next `in` line. No trace can show it ([What a recorder must keep](traces.md#what-a-recorder-must-keep)). |
| `timeOnClockLines` | | `recorder` | Time moves and timers fire only on clock lines, one timer per clock line. |
| `stateDurable` | | `recorder` | The service keeps its state for the whole run, with no restart. |
| `invariantTaken` | `rule`, and `machine` for a machine's | `semantics` | An invariant the line took as holding before the step, which the run did not prove. It is a target, judged on its own line. |

## tazuna writes only its write targets

tazuna creates, overwrites and deletes files only under these roots, its write targets:

- The test input directory that you name to `explore` and `search`, where they write traces and, run without `--only`, first delete the `.jsonl` files.
- `snapshots/` in the Gleam project, which `test --update` writes.
- `build/tazuna/` in the Gleam project, where the launcher writes the IR and the engine keeps the answer cache in `prove-cache/` and each script it sends z3 in `scripts/`, deleted once z3 answers.
- `tazuna/` in the user cache directory, which is `~/Library/Caches` on macOS, `%LOCALAPPDATA%` on Windows, and elsewhere `$XDG_CACHE_HOME`, or `~/.cache` where that is unset. The launcher keeps the engine and z3 it fetched in `<version>/<platform>/` there.

tazuna follows a root that is a symbolic link, as `gleam build` follows a linked `build/` and cargo a linked `target/`: you named the root, or made the link, so its writes go where you chose.
Below a root, tazuna follows no symbolic link: a run that would create, overwrite or delete a file through one stops with a `Usage.system` line.

Two programs that tazuna starts write files of their own.
`gleam build`, which the launcher runs on the spec's package first, writes `build/` as Gleam's build always does.
z3, which the engine runs, writes none: it reads a script the engine wrote, which names no output file, and its answer comes back on a pipe.

## Trusted base

You trust these programs and documents.
Everything between them is proved or checked.

- Gleam, as the language a spec is written in. The launcher runs `gleam build` on the spec's package before it reads the spec, so every spec tazuna converts passes Gleam's own checks, such as its types and an exhaustive `case`, and Lean elaborates the IR with its own types.
- Gleam on Erlang's meaning of the Gleam a spec writes, as the converter maps each construct to the IR and Lean defines it. Gleam has no formal semantics to prove Lean's against, so each push compares the two on the cases of `gleam/dev/corpus/meaning.gleam`, computed on BEAM and in the engine: Int `/` and `%` at negative and zero divisors, big Ints, `<>`, string escapes, comparisons, `&&`, `||`, `==` on records, lists, tuples and strings, `case` with guards, alternatives and `as`, pipes, captures, `use`, record updates and closures. A value or construct no case covers is trusted. Int `/` truncates toward zero, `%` takes the dividend's sign, and both give 0 for a divisor of 0: the Gleam language tour does not state these, so Lean follows what Gleam on Erlang does.
- glance. The converter parses each module with it. On every conversion, the converter prints the IR back as Gleam and compares what glance reads from that text with what it read from the source.
- The converter's IR writer, which puts each part of the program under the key Lean reads with the same meaning. The round trip through glance checks the converter's program against the source, and on every run the engine refuses an IR text that is not, byte for byte, the text Lean's proved printer writes for the program it reads, so what you trust is the step between them: a field swapped between two keys of the same shape would pass both. The meaning corpus tests that step on each push for every construct it uses.
- The launcher's JSON writer, which writes the lines the launcher prints itself (`Usage.*`, `Build.failed`, `Internal.convert`, `Internal.engine` and the converter's findings) in Gleam rather than through Lean's proved printer, though their kind names and keys come from Gleam files gen-dsl generates from Lean's table: on each push, one line of every such kind, built as the launcher builds it, passes the check the engine makes of its own lines.
- The Lean kernel checks every proof, and the Lean compiler and its library (`Init`, `Std` and `Lean`), with the native code it runs in place of some of its definitions, build the engine.
- The code that runs the solver jobs and hands each answer to its question, as TLAPS trusts its proof manager to send every obligation.
- The script printer, which writes a question as SMT-LIB text: its declarations, the numbers it gives datatypes in order of first use, the sorts of its `define-fun` lines, and the names it reads back from an answer. The theorems speak of the script as a Lean value and prove the text of its terms. `smt-check` tests the printer by having Z3 read every kind of script.
- Z3, for an unsat answer to the script it read. A sat answer is not trusted, because Lean decodes the solver's model and recomputes the counterexample or replays the run. The answer cache keys each answer by the SHA-256 of its script and of the Z3 build, so a cached answer is trusted the same way.
- The five official Z3 builds of the version the release pins, one per platform, giving the same answer to the same script. Each push samples this: every e2e golden runs on all five platforms, and the shop bench's search must match linux-x64's byte for byte.
- The answer cache directory, `build/tazuna/prove-cache` in the Gleam project. The engine reads an answer file there as Z3's answer to the script its name keys, and checks nothing else of it, so you trust that only the engine writes there.
- The engine's determinism. `prove` first looks an answer up by a key of the engine, the IR's printed text, the model and the question, without building the script, so it trusts the engine to build the same script from the same program. No two programs print the same text (`readProgram_print_inj`).
- SMT-LIB. Lean states the standard's meaning of each term, and you trust that Z3 implements it. Division by 0, a declared function, and a selector applied to another constructor are free in a model, as the standard leaves them. Strings hold code points up to U+2FFFF, the standard's string domain, and a spec's strings hold no other.
- SHA-256, which the engine computes itself.
- That nothing puts a symbolic link below a write target's root while a run writes there: tazuna checks each name of a path and then writes, in two steps.
- The release. On every run, the launcher refuses an engine whose SHA-256 differs from the one the package pins, and the engine refuses a z3 whose SHA-256 is not that of an official build of its Z3 release, so you trust the release workflow, which publishes the engine and z3 the checks ran and pins them. You also trust that nothing changes the two files in the user cache directory between those checks and the run. With `TAZUNA_ENGINE` set, you trust that engine instead, which the launcher runs only if it prints the package's version; it still runs only an official z3 build beside it.

## Limits

These are what 0.7.0 does not check or does not prove, with what is planned for each.

- `explore` reads a field's boundaries off the spec's source, from a comparison of the field with a literal: `<`, `<=`, `>`, `>=`, `==`, `!=`, or a literal in a `case` pattern, in a command's or query's `accepts`, a command's `decide`, or a function they call. The literal side is a literal, an expression of literals, a constant, or a call of a function of no arguments that returns one. The field side is the input itself in `accepts`, `ctx.input` in `decide`, a field or tuple item of either, a variable a `let` or a pattern binds to one of those, or a field of a value of a type the spec declares, such as `line.quantity` in `bag.all(input.lines, satisfying: fn(line) { line.quantity >= 1 })`. A function they call compares the field its call passes, so moving a comparison into a helper changes nothing. A field of a declared type takes the boundaries of every comparison of that field, wherever the type sits in the input. A computed value, such as `bag.size(input.lines) >= 1` or `string.length(input.email) >= 3`, a parameter of a function passed as a value, such as the item `bag.all` hands its predicate, unless the comparison reads a field of it, a comparison in a reaction, a machine or a source's events, and a Date or Duration comparison give none, so list such values in `tazuna.values`. Planned: measure which comparisons specs write that the reading misses.
- Each service is checked alone. A subscribed event may hold any value of its source's type, whatever the publishing service can emit, so a verdict about one service can rest on an event no publisher sends. No line checks that what one service publishes matches what another expects, nor any property that spans services. Planned for 0.8.0: a publisher declares what it emits and tazuna checks that, a subscriber relies only on that declaration, and properties across services are checked under delay, loss and reordering.
- `explore` covers the times one step can tell apart, not those a later step can. A service that keeps an instant from one step to a later one lists `keptTimes` under the `coverage`'s `uncoveredTimes`, because a later step can need a time that sums several lengths, such as one between two stored deadlines. Every service with a timer or a response keeps one, since its records keep each deadline. Where the scope lists any `uncoveredTimes`, `explore` prints `Explore.inconclusive` for each target it finds no run of, instead of a line that says it found no run. A target a fault breaks and a behavior target that `prove` left open then go on to `search`, which judges them within `steps`. A response and a target that `prove` holds only within the bounds keep `prove`'s verdict where it gave one. A pair of input kinds, which `prove` never judges, ends with `Explore.inconclusive`. Planned for 0.8.0, in the same design as delay between services: measure what stays uncovered, then choose between longer searches and zones as UPPAAL keeps them.
- Which services compare times only with the instants they hold, moved by written lengths, is read off the spec's source. `explore` lists every other use, such as computing a time, under the `coverage`'s `uncoveredTimes`. No theorem yet ties that reading to the step, so the one-step coverage behind `Explore.unreached`, `Explore.notViolated` and `Explore.pairUnreached` rests on it. Planned for 0.8.0 with the zones: a theorem that a step with no listed use acts alike on two times that lie on the same side of every tried instant.
- `check` validates, rather than derives, a few facts of the program loading builds, such as that no two kept functions share a site. A program that breaks one prints `Internal.engine`, a tazuna bug.
- Ids that cannot be guessed, authentication, and anything else outside the spec's values are the implementation's concern.
