# Guarantees

Lean definitions in `lean/Tazuna` give a spec its meaning, and Lean theorems prove what each command's output says about that meaning.
This page is that contract: what a run's lines claim together, what they assume, what you trust, and what tazuna does not check.
A verdict judges the service's own steps exactly and takes what comes from outside the service as any value of its type, as [Concepts](concepts.md) explains.
What else a verdict rests on, its line prints in `assumes`.

What one kind of line claims is in `explain <kind>`: its `contract`, its exit code, and in `basis` the theorems it rests on.
This page does not repeat it.
The build fails when a theorem a kind names is missing, when a proof uses `sorry`, when the kernel, run again on every declaration of tazuna, rejects one or finds one resting on an axiom beyond Lean's standard three, or when the engine links one that is `unsafe`, `implemented_by`, `extern`, opaque (a `partial def`), or an initializer.

## Three stages answer one question per target

Every target asks whether a run from the initial state reaches it.
A target that a fault breaks, such as an invariant or an `ensures` rule, is a bug where a run reaches it, and so is a deadline that a run meets late.
A behavior target, a class of out line, gives a test input where a run reaches it.
A pair of input kinds that a run takes in a row gives a test input too, but it is no target: `explore` lists it in its coverage.
An own command or own query has no behavior target: an implementation has no route to it from outside, so a trace that sent it from outside would judge only the adapter that writes the response.
Nor has an event variant that no `decide` or `on_response` builds, where none of them takes or captures an event: only a subscription's `wrap` can make it, and a step applies that event but writes no out line of it.

Three stages answer the question, as the TLA+ tools do:

- `prove` by induction from one step, as TLAPS and Ivy do.
- `explore` by a breadth-first search over concrete states, as TLC does.
- `search` by the solver's bounded search over runs within the bounds, as Apalache does.

Each stage takes only the targets the stages before it left open, and each command runs the stages up to its own, as a build tool's phases do.
`prove` leaves each target in one of three states:

- settled: the target holds, or no step shows a behavior target, at any depth.
- past the bounds: it holds, or no step shows it, only for runs whose steps stay within the bounds. Whether a step stays within them is a question of its own, which only lifts the target to settled. Where that question has a model or no answer, the target stays past the bounds.
- open: a step's question about the target has a counterexample to induction or no answer, or, for a behavior target, a step's question has a model or `prove` asks nothing about it.

The target's kind and that state decide which stage ends it:

| Target | settled | past the bounds | open |
| --- | --- | --- | --- |
| a target a fault breaks | `prove` | `explore` | `explore`, then `search` where `explore` finds no run |
| a deadline | `prove` | `explore` | `explore` |
| a behavior target | `prove` | `explore` | `explore`, then `search` where `explore` finds no run |

A command prints one `Target` line per target a stage judged, after every stage it runs, its `Explore.coverage` lines and its budget lines.
The line's kind is the answer the stages gave, with the exit code in brackets:

| Target | no run exists, as `prove` showed | a stage found a run | neither |
| --- | --- | --- | --- |
| a property: a target a fault breaks, or a deadline | `Target.holds` (0) | `Target.violated` (1) | `Target.undecided` (2) |
| a behavior target | `Target.unreachable` (0) | `Target.reached` (0) | `Target.notFound` (0), or `Target.undecided` (2) where a question has no answer |

A run a later stage found is never hidden.
A target past the bounds where no later stage finds a run reads `Target.holds` or `Target.unreachable`, and its `assumes` lists `stepsWithinBounds` with `cause`.
The exit code stays 0.
`open` says why a target is undecided, one entry per input kind whose steps `prove` did not show keep a property, and `looked` gives where `explore` and `search` looked for a run and found none.

## Verdicts are scoped to the model

`prove`, `explore` and `search` check the root module's `spec()` in the model that `--model <name>` names, which each of them requires.
The model holds no spec of its own, so every command judges the same `spec()`.

A verdict speaks only of states and inputs within the bounds the scope writes.
The scope writes them as `bounds(max_items:, except:)`.
Each `bound(of:, max_items:)` in `except` bounds the items of the one field or machine's instances it names, and `max_items` bounds every other list, bag and table a state or an input holds, the items of a named collection included.
The number of pending requests is bounded by `max_items` too.
A step from a state within the bounds that leaves a state past a bound goes past the bounds.
Each line whose verdict rests on the bounds names the model and prints them as the scope writes them, under `bounds` with its `maxItems` and `except`.

A value a step computes on the way is held in the collection type's slots: the largest bound the scope gives a collection of that type, or the longest list literal in the spec's functions that writes its items, or the longest value of it that a function captures, where one is longer.
A list type that no state or input holds, such as a list a step builds and folds, gets only its longest literal.
The values a pending request carries were computed when it was sent, so they are bounded by their types' slots too.
A step whose computed value has more items than its type's slots also goes past the bounds.

`resource_limit` is Z3's deterministic resource limit per question, so one Z3 version gives the same answer on every machine.
A budget counts a measure that depends on the spec, the model, `--only`, the engine and the Z3 version, never on wall time, the machine or the cache. An answer the cache keeps counts as sent.
The Z3 version counts because the model Z3 returns for a question decides which further scripts the engine sends to confirm it.
So with the Z3 version the release pins, a run over a budget fails the same way on every machine.

## What each stage adds

`check` loads the IR and evaluates `spec()`.
Every command but `explain` runs `check` first and stops at a finding.

`prove` prints, for each target, one line per input kind whose inputs can break it.
The solver answers one question per group of steps: the steps of a command, of a response shape (one requester's request with one payload), of an event topic, of a clock line and of a machine's timer, not per variant.
A question asks for a state where every invariant holds and an input of its group whose step breaks the target.
An input kind's line takes the weakest answer of the questions that cover its inputs, and its `question` names the question whose counterexample it shows or that it leaves undecided.
Its `assumes` lists the invariants it took as holding that this run did not prove.
The semantics discharges them itself, since a step that breaks an invariant faults and leaves the state as it was.
The list matters for an implementation that does not roll a faulting step back.

`explore` searches the states the service reaches, breadth first, on the inputs the scope generates.
An Int, String or Date field takes its boundaries and the model's values, and every explore line's `coverage` lists each field's values, by where each comes from, under `values`.
A field's boundaries are the values on both sides of each literal the kind's rules compare it with, such as 10 and 11 for `line.quantity <= 10`, so a limit is written once, in the spec.
The model's values are those the scope's `values` list, or the kind's `values_for` in their place, for every field of their type, such as a SKU or a quantity no rule names.
An id field takes the ids the state holds, the outside ids the spec names, and as many others as the values' `outside_ids` says.
A field that takes no value, or an id field without `outside_ids`, would leave `explore` trying no input of the kind, and a run through one may reach or break any target, so `check` refuses such a model with `Illegal.valuesMissing`.
Wherever a time enters a step, `explore` tries the instants the state holds, each moved by every length of time the spec writes, with the millisecond before and after.
As far as a step only compares a time with those moved instants, these tries cover every time for one step, as the regions of a timed automaton do (Alur and Dill, 1994).
A list, bag or table an input holds tries at most the `max_items` of the scope's `bounds`.
A step into a state past the bounds is checked like any other, but `explore` keeps no such state, so it covers no run through one, as no verdict speaks of such a state.
Two states that differ only in the numbers of their fresh ids, kept in the same order, or by moving every instant alike, are one state, since no step can tell them apart.
The search stops at `max_depth` inputs or `max_states` states, as the scope's `explore` sets them, never by wall time, and every scoped line names the coverage it reached.
`explore` also writes a run for each pair of input kinds it covers, one right after the other, so an implementation sees both orders of any two kinds.
Its `Explore.coverage` line lists those pairs under `pairsCovered`, with each run's file, and the others under `pairsUncovered`.
That is the transition-pair criterion of model-based testing (Chow's switch cover, 1978).

`search` unrolls runs one input longer each time, up to `steps` inputs as the scope's `search` sets it, and splits each length into cubes by the input kinds of the last steps.
A `search` entry of a target's `looked` does not rest on how the search picks and splits its cubes.
The search writes a certificate of its cubes, and a small checker in Lean accepts the line only where the cubes cover the length.
That each cube's unsat answer answers that cube's question rests on the code that hands each answer to its question, which the trusted base lists.

## The assumptions a line prints

Each entry of `assumes` is an object: its `tag`, the fields that say what it is about, and `checkedBy`, which names what checks that the assumption holds.
A tool that reads the lines can keep or drop entries by tag or by `checkedBy`.
The entries are sorted in the order of the table below, so a line depends on no order the run took.

| `tag` | About | `checkedBy` | What checks it |
| --- | --- | --- | --- |
| `idsShownBeforeUse` | | `verify` | Ids the service made are used only after an out line showed them, and ids from outside are unrestricted. `verify` refuses a fresh id that no earlier out line showed. |
| `stepsTaken` | | `semantics` | No step of the run ends in fault or notEnabled. Such a step leaves the state as it was, and a fault is judged on the line of the target it breaks. |
| `stepsBeforeLastTaken` | | `semantics` | No step before the last ends in fault or notEnabled, for the same reason. |
| `lastStepTaken` | | `semantics` | The run's last step ends in neither fault nor notEnabled. `Explore.coverage` prints it for `pairsUncovered`, as explore counts a pair only where the step of its second input takes place. |
| `timerLate` | `machine`, `lateBy` | `verify` | The machine fires each timer at most `lateBy` milliseconds after it is due. A line that judges steps or runs prints one entry per machine with timers, because the verdict holds only for an implementation that keeps the bound. `verify` reports a clock line past it. |
| `timerUnbounded` | `machine` | `verify` | The machine fires each timer once it is due, however late. `verify` reports a timer line that names a timer not yet due. |
| `inputsOneAtATime` | | `recorder` | The implementation finishes an input before the trace's next `in` line. No trace can show it ([What a recorder must keep](traces.md#what-a-recorder-must-keep)). |
| `timeOnClockLines` | | `recorder` | Time moves only on clock lines, and a timer fires only on its timer line. |
| `stateDurable` | | `recorder` | The service keeps its state for the whole run, with no restart. |
| `invariantTaken` | `rule`, and `machine` for a machine's | `semantics` | An invariant the line took as holding before the step, which the run did not prove. It is a target, judged on its own line. |
| `stepsWithinBounds` | `cause` | `unchecked` | No step of the run goes past the model's bounds, which `prove` did not show: a step can (`pastBounds`), or the solver gave no answer (`noAnswer`). The line speaks only of runs within the bounds. |

## A run exits with the code of its worst line

Each kind of line has one exit code, which `explain <kind>` gives, and a run exits with the highest code among its lines.

<!-- gen-dsl: exit codes -->
| Code | Meaning |
| --- | --- |
| 0 | ok: every line is a success. |
| 1 | failure: a line is a failure. |
| 2 | undecided: a line is not settled and none is a failure. |
| 3 | cannotRun: the command could not run as asked, or it had nothing to judge. The spec is not judged. |
| 4 | internal: tazuna has a bug. A spec that reaches it has found one: report it. |
<!-- gen-dsl: end -->

## Each line is about one thing

`explain <kind>` gives in `unit` what a line of the kind is about, and the lines of one run about one thing carry the same fields that name it.

<!-- gen-dsl: line units -->
| `unit` | A line is about | Kinds |
| --- | --- | --- |
| `run` | the run as a whole, which no field names | `Internal.error`, `Usage.arguments`, `System.error`, `Build.failed`, `Budget.within`, `Budget.over` |
| `specPlace` | a place in the spec: a module's `file`, `line` and `col` | `Restricted.unreadSyntax`, `Restricted.float`, `Restricted.highCodePoint`, `Restricted.bitArray`, `Restricted.panic`, `Restricted.todo`, `Restricted.echo`, `Restricted.letAssert`, `Restricted.assert`, `Restricted.listSpread`, `Restricted.listPattern`, `Restricted.stringPrefixPattern`, `Restricted.external`, `Restricted.foreignFunction`, `Restricted.foreignType`, `Restricted.recursion`, `Restricted.recursiveType`, `Restricted.incomparable`, `Restricted.keptCapture`, `Restricted.keepingBuiltinValue`, `Restricted.structureValue`, `Restricted.functionChoice`, `Restricted.unqualifiedImport`, `Restricted.multiVariantUpdate`, `Restricted.variantField`, `Restricted.annotationNeeded`, `Restricted.typeAlias`, `Illegal.duplicateName`, `Illegal.caseName`, `Illegal.nameCharacters`, `Illegal.nameNotLiteral`, `Illegal.notFunctionBody`, `Illegal.duplicateDeclaration`, `Illegal.unknownTopic`, `Illegal.unknownHandle`, `Illegal.notPlain`, `Illegal.tableKey`, `Illegal.machineKey`, `Illegal.rejectionType`, `Illegal.initialInstances`, `Illegal.initialInvariant`, `Illegal.initialBounds`, `Illegal.minimum`, `Illegal.scopePerService`, `Illegal.notInService`, `Illegal.duplicateSetting`, `Illegal.boundField`, `Illegal.valuesMissing` |
| `service` | one service, `service` | `Check.passed`, `Explore.coverage` |
| `target` | one target of a service, `service` and `target` | `Target.holds`, `Target.violated`, `Target.undecided`, `Target.unreachable`, `Target.reached`, `Target.notFound` |
| `traceFile` | one trace file, `trace` | `Verify.passed`, `Verify.differs`, `Verify.fault`, `Verify.malformed`, `Verify.undecided` |
| `kind` | one kind of line, `explained` | `Explain.kind` |
<!-- gen-dsl: end -->

## Lines do not depend on the schedule

What a line of `prove`, `explore` or `search` says depends on the spec, the model, the engine and the Z3 version. `--only` chooses which lines a run prints and changes none of them.
It does not depend on `--jobs`, on the machine's speed, or on the cache.
A line about a service depends on that service, the externals it calls and its scope in the model, not on the spec's other services.
It names a declared type without its module, adding `~` and a short digest of the type's content only where another type of the service has the same name, so moving a type to another module changes no line.

No flag bounds a run's wall clock, since which targets finish in time would depend on the machine.
A solver still running after ten minutes on one question ends the run in a `System.error` line, so no run hangs and no verdict rests on wall time.
A lower `resource_limit` in the model keeps questions within it.

## Each run checks the engine and z3

On its first run, the launcher fetches the engine and z3 for your platform from the GitHub release of the package's version, and keeps them in the user cache directory.
The engine runs only the z3 beside it.
Each run makes these checks:

| What is checked | By | When | Against |
| --- | --- | --- | --- |
| The engine's SHA-256 | The launcher | Every run | The value the package pins. |
| The version the engine prints | The launcher | Every run | The package's version. |
| z3's SHA-256 | The engine | Every run of `prove`, `explore`, or `search` | The official builds of the Z3 release that the engine was checked with, one per platform. |

A fetch that fails, a check that fails, or a missing z3 beside the engine ends the run in a `System.error` line, and nothing is judged.
With `TAZUNA_ENGINE` set to the path of an engine, the launcher runs that engine instead and skips the first check.
The launcher and the engine are one release: the engine reads only the IR that the launcher wrote for that run.

## tazuna writes only its write targets

tazuna creates, overwrites and deletes files only under these roots, its write targets:

- `examples/generated/` in the Gleam project, where `explore` and `search` write traces and, run without `--only`, first delete everything, a symbolic link removed itself and not followed.
- `build/tazuna/` in the Gleam project, where the launcher writes the IR and the engine keeps the answer cache in `prove-cache/` and each script it sends z3 in `scripts/`, deleted once z3 answers.
- `tazuna/` in the user cache directory, which is `~/Library/Caches` on macOS, `%LOCALAPPDATA%` on Windows, and elsewhere `$XDG_CACHE_HOME`, or `~/.cache` where that is unset. The launcher keeps the engine and z3 it fetched in `<version>/<platform>/` there.

tazuna follows a root that is a symbolic link, as `gleam build` follows a linked `build/` and cargo a linked `target/`: you made the link, so its writes go where you chose.
Below a root, tazuna follows no symbolic link: a run that would create, overwrite or delete a file through one stops with a `System.error` line.

A file name that tazuna derives from the spec's names may be at most 255 bytes of UTF-8.
A whole path, with the working directory, may be at most 259 UTF-16 units on Windows, 1023 bytes on macOS, and 4095 bytes elsewhere.
tazuna refuses a longer path with a `System.error` line before it creates any directory.

The answer cache keys each answer by the engine, the Z3 build, and the question, so another release never finds an answer it did not write, and the cache needs no version.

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
- The launcher's JSON writer, which writes the lines the launcher prints itself (`Usage.arguments`, `System.error`, `Build.failed`, `Internal.error` and the converter's findings) in Gleam rather than through Lean's proved printer, though their kind names and keys come from Gleam files gen-dsl generates from Lean's table: on each push, one line of every such kind, built as the launcher builds it, passes the check the engine makes of its own lines.
- The Lean kernel checks every proof, and the Lean compiler and its library (`Init`, `Std` and `Lean`), with the native code it runs in place of some of its definitions, build the engine.
- The code that runs the solver jobs and hands each answer to its question, as TLAPS trusts its proof manager to send every obligation.
- The script printer, which writes a question as SMT-LIB text: its declarations, the numbers it gives datatypes in order of first use, the sorts of its `define-fun` lines, and the names it reads back from an answer. The theorems speak of the script as a Lean value and prove the text of its terms. `smt-check` tests the printer by having Z3 read every kind of script.
- Z3, for an unsat answer to the script it read. A sat answer is not trusted, because Lean decodes the solver's model and recomputes the counterexample or replays the run. The answer cache keys each answer by the SHA-256 of its script and of the Z3 build, so a cached answer is trusted the same way.
- The five official Z3 builds of the version the release pins, one per platform, giving the same answer to the same script. Each push samples this: every e2e golden runs on all five platforms, and the shop bench's search must match linux-x64's byte for byte.
- The answer cache directory, `build/tazuna/prove-cache` in the Gleam project. The engine reads an answer file there as Z3's answer to the script its name keys, and checks nothing else of it, so you trust that only the engine writes there.
- The engine's determinism. `prove` first looks an answer up by a key of the engine, the IR's printed text, the root module, the model and the question, without building the script, so it trusts the engine to build the same script from the same program. No two programs print the same text (`readProgram_print_inj`).
- SMT-LIB. Lean states the standard's meaning of each term, and you trust that Z3 implements it. Division by 0, a declared function, and a selector applied to another constructor are free in a model, as the standard leaves them. Strings hold code points up to U+2FFFF, the standard's string domain, and a spec's strings hold no other.
- SHA-256, which the engine computes itself.
- That nothing puts a symbolic link below a write target's root while a run writes there: tazuna checks each name of a path and then writes, in two steps.
- The release. You trust the release workflow, which publishes the engine and z3 that the checks ran and pins their SHA-256, as [Each run checks the engine and z3](#each-run-checks-the-engine-and-z3) describes. You also trust that nothing changes the two files in the user cache directory between those checks and the run. With `TAZUNA_ENGINE` set, you trust that engine instead.

## Limits

This section lists everything tazuna does not check or does not prove.

- `explore` reads a field's boundaries off the spec's source, from a comparison of the field with a literal: `<`, `<=`, `>`, `>=`, `==`, `!=`, or a literal in a `case` pattern, in a command's or query's `validates`, a command's `decide`, or a function they call. The literal side is a literal, an expression of literals, a constant, or a call of a function of no arguments that returns one. The field side is the payload itself in `validates`, `ctx.payload` in `decide`, a field or tuple item of either, a variable a `let` or a pattern binds to one of those, or a field of a value of a type the spec declares, such as `line.quantity` in `bag.all(input.lines, satisfying: fn(line) { line.quantity >= 1 })`. A function they call compares the field its call passes, so moving a comparison into a helper changes nothing. A field of a declared type takes the boundaries of every comparison of that field, wherever the type sits in the input. A computed value, such as `bag.size(input.lines) >= 1` or `string.length(input.email) >= 3`, a parameter of a function passed as a value, such as the item `bag.all` hands its predicate, unless the comparison reads a field of it, a comparison in a reaction, a machine or a source's events, and a Date or Duration comparison give none, so list such values in `tazuna.values`.
- Each service is checked alone. A subscribed event may hold any value of its topic's type, whatever the publishing service can emit, so a verdict about one service can rest on an event no publisher sends. No line checks that what one service publishes matches what another expects, nor any property that spans services.
- `explore` covers the times one step can tell apart, not those a later step can. A service that keeps an instant from one step to a later one lists `keptTimes` under the `coverage`'s `uncoveredTimes`, because a later step can need a time that sums several lengths, such as one between two stored due times. Every service with a timer or a deadline keeps one, since its data keep each due time. Where the coverage lists any `uncoveredTimes`, `explore`'s `looked` entries speak only of the runs it tried, and no line's kind changes.
- Which services compare times only with the instants they hold, moved by written lengths, is read off the spec's source. `explore` lists every other use, such as computing a time, under the `coverage`'s `uncoveredTimes`. No theorem ties that reading to the step, so the one-step coverage behind `explore`'s `looked` entries rests on it.
- `check` validates, rather than derives, a few facts of the program loading builds, such as that no two kept functions share a site. A program that breaks one prints `Internal.error`, a tazuna bug.
- No stage judges a run with a step past the model's bounds, and `explore` and `search` judge no run longer than the scope's `max_depth` and `max_steps`.
- `verify` does not check deadlines, and `search` does not look for a run that meets a deadline late. `explore` alone looks for one.
- `verify` does not check the three assumptions with `checkedBy` `recorder`. No trace can show them.
- For an example of a run that breaks a property other than a deadline and ends in an input other than a request, `verify` promises no line.
- A string holds code points up to U+2FFFF. `check` refuses a literal beyond that, and `verify` a trace string beyond it.
- Ids that cannot be guessed, authentication, and anything else outside the spec's values are the implementation's concern.
