# Guarantees

Lean definitions in `lean/Tazuna` give a spec its meaning, and Lean theorems prove what each command's output says about that meaning.
This page is that contract: what a run's lines claim together, what they assume, what you trust, and what tazuna does not check.
A verdict judges the service's own steps exactly and takes what comes from outside the service as any value of its type, as [Concepts](concepts.md) explains.
What else a verdict rests on, its line prints in `assumes`.

What one kind of line claims is in `explain <kind>`: its `contract`, its exit code, and in `basis` the theorems it rests on.
This page does not repeat it.
The build of tazuna fails in each of these cases:

- A theorem that a kind names is missing.
- A proof uses `sorry`.
- The kernel, run again on every declaration of tazuna, rejects a declaration or finds one that rests on an axiom beyond Lean's standard three.
- The engine links a declaration that is `unsafe`, `implemented_by`, `extern`, opaque (a `partial def`), or an initializer.

## Two stages answer one question per target

Every target asks whether a run from the initial state reaches it.
A target that a fault breaks, such as an invariant or an `ensures` rule, is a bug where a run reaches it, and so is a deadline that a run meets late.
An output kind, a class of `out` line such as the `accepted` response of one command, is also a target, and a run that reaches it gives a test input.
An own command or own query has no output kind: an implementation has no route to it from outside, so a trace that sent it from outside would judge only the adapter that writes the response.
Nor has an event variant that no `decide` or `on_response` builds, where none of them takes or captures an event: only a subscription's `wrap` can make it, and a step applies that event but writes no `out` line of it.

Two stages answer the question:

- `prove` by induction from one step, as TLAPS and Ivy do.
- `explore` by running the spec on inputs it picks, going on from states it reached before, as a coverage-guided fuzzer does. It finds runs and proves nothing.

The command `prove` runs the first stage. The command `explore` runs both, the second only on the targets that the first did not settle.
`prove` leaves each target in one of three states:

- settled: the target holds, or no step shows the output kind, at any depth.
- past the bounds: it holds, or no step shows it, only for runs whose steps stay within the bounds. Whether a step stays within them is a question of its own, which only lifts the target to settled. Where that question has a model or no answer, the target stays past the bounds.
- unsettled: a step's question about the target has a counterexample to induction or no answer, or, for an output kind, a step's question has a model or `prove` asks nothing about it.

`explore` looks for a run for each target that is past the bounds or unsettled.

A command prints one `Target` line per target, after its `Explore.tried` lines.
The line's kind is the answer, with the exit code in brackets:

| Target | no run exists, as `prove` showed | `explore` found a run | neither |
| --- | --- | --- | --- |
| a property: a target a fault breaks, or a deadline | `Target.holds` (0) | `Target.violated` (1) | `Target.undecided` (2) |
| an output kind | `Target.unreachable` (0) | `Target.reached` (0) | `Target.notFound` (0), or `Target.undecided` (2) where a question has no answer |

A run that `explore` found is never hidden.
A target past the bounds for which `explore` finds no run reads `Target.holds` or `Target.unreachable`, and its `assumes` lists `stepsWithinBounds` with `cause`.
The exit code stays 0.
`open` says why a target is undecided. Where such a target or one that is not found has `turns`, `explore` looked for a run that long and found none.

## Verdicts are scoped to the model

`prove` and `explore` check the root module's `spec()` in the model that `--model <name>` names, which both require.
The model holds no spec of its own, so every command judges the same `spec()`.

A verdict speaks only of states and inputs within the bounds that the scope writes as `bounds(max_items:, except:)`.
The doc comments of `bounds`, `bound`, and `instances_bound` say what each of them bounds.
`check` refuses a model whose bounds a value the spec writes is past: the initial data, a machine's `initial` or a caller that a command or a query lists (`Illegal.pastBounds`).
It tests them against the bounds as the model writes them, whatever the service's functions hold.
For a service with such a value it prints only these lines, and its other findings once the values are within the bounds.
A step from a state within the bounds that leaves a state past a bound goes past the bounds.
`prove` holds the requests that wait for a response to `max_items` too. `explore` and `generate` do not count them, so more may wait in a run of theirs.
Each line whose verdict rests on the bounds names the model and prints them as the scope writes them, under `bounds` with its `maxItems` and `except`.

A value a step computes on the way is held in the collection type's slots: the largest bound the scope gives a collection of that type, or the longest list literal in the service's functions that writes its items, or the longest value of it that a function captures, where one is longer.
What only a `query` runs counts for neither, as `prove` asks nothing about it.
A list type that no state or input holds, such as a list a step builds and folds, gets only its longest literal.
The values a pending request carries were computed when it was sent, so they are bounded by their types' slots too.
A step whose computed value has more items than its type's slots also goes past the bounds.

## What each stage adds

Each stage adds its own evidence to a verdict: `prove` an induction over one step, and `explore` the runs it found.
Before them, every command but `explain` runs `check`, which loads the IR and evaluates `spec()`, and stops at a finding.

`prove` asks, for each target, one question per group of steps: the steps of a command, of a response shape (one requester's request with one payload), of an event topic, of a clock line, and of a machine's timer, not per variant.
A question asks for a state where every invariant holds and an input of its group whose step breaks the target.
`prove` first tells z3 only part of what holds: the facts that speak of nothing but the values the target reads, such as an invariant about the same fields.
Where z3 finds no such state and input even so, there is none.
A state and input that z3 finds count only where the engine computes that they answer the whole question.
Where neither comes out, `prove` tells z3 every fact, and last sends the question as it stands.
Where a target stays undecided, its line's `open` holds an entry per input kind whose steps `prove` did not show keep the target.
An entry takes the weakest answer of the questions that cover its input kind's inputs, and its `question` names the question whose counterexample it shows or that it leaves undecided.
The target's line lists in `assumes`, as `invariantTaken`, each other invariant that this run did not prove, since a question may take it as holding.
The semantics discharges them itself, since a step that breaks an invariant faults and leaves the state as it was.
The list matters for an implementation that does not roll a faulting step back.

`explore` looks for a run that breaks or reaches each target that `prove` left it.
It keeps some of the states that its runs reach, and goes on from them for a few inputs at a time.
It keeps a state that holds, somewhere in its data, its machines or its waiting requests, something that no kept state held there before: an order in a new phase, another number, text or date, a time another distance from now, or one more item of a kind.
It looks at each number, text, date, time and id by itself, whatever stands beside it, and goes on from the places it went on from least.
At each turn it takes the kind of input it took least so far right after the last one, and of that kind an input whose outcome came up least.
It stops for a service once every target has a run, or after 8,000 turns in a row in which no output kind, broken rule or late deadline came up for the first time.
It shortens each run it finds.
Before a line names a run, the run is run again from the initial state: that the last step of this run breaks or reaches the target is proved.

What `explore` did not find, it says nothing about: it does not try every run of any length, so it can miss a run, a short one too.
The `turns` of the target's line and of the `Explore.tried` line count the turns it took.
The doc comment of `scope` says which values each input takes, and the `Explore.tried` line lists them under `values`, by the type of the field. Half of the time a field takes a value of its type that the data or a machine holds instead, which no line lists. Nor does one list the lengths of time that the service writes, or a date or an instant moved by what it writes.
`explore` goes on from no state past the bounds, as no verdict speaks of such a state. Nor does it go on from one that holds a number past 2^53 or a text of more than 10,000 characters, unless the service or the model writes one as large: a service that squares a number of its data would else make numbers without end.
It never stops by wall time, and its choices follow from the spec and the model alone.

Before it looks for a target, `explore` runs the inputs of each target's file in `examples/generated/` that an earlier run left.
Where they still break or reach the target in today's spec, with every input and every state before the last step within the bounds, that run counts as found and stays the target's example as it is, not shortened.
So an edit elsewhere in the spec does not lose it.
A file that does not read, or whose run shows its target no more or is past the bounds in one of those places, counts as none.

## generate judges nothing

`generate` is no stage: it answers no question about the spec and proves nothing.
It writes 50 runs of each service, 40 inputs each, as inputs for the tests of an implementation.
Every state of a run is within the model's bounds, and each input is one that `explore` would try in that state.
Each step takes the input kind that came least often after the one before it, and of that kind an input whose outcome came least often there.
So the runs bring many kinds right after many others, which is what the transition-pair criterion of model-based testing looks for (Chow's switch cover, 1978), but they do not promise every pair.
A run takes what is possible at that moment: a timer must be due, and a response needs a request that waits for it. A pair of kinds that needs a rare state may be in no run.
The `taken` of the `Generate.written` line counts what the files hold.
Its `left` lists what an input tried would have given and no run took, and its `kindsNotTaken` the input kinds that no run took.
`left` holds only what was tried and not taken. A pair of kinds in neither `taken` nor `left` never came up, and no line names it.
None of this says that no run can show what is missing. Another `--seed` gives other runs, and [Limits](#limits) says where else to look.
It is proved that each file is the text of a trace that `verify`'s comparison with the spec passes, unless the comparison uses up its limit of tries. What the line counts and lists is not proved.

## The assumptions a line prints

Each entry of `assumes` is an object: its `tag`, the fields that say what it is about, and `checkedBy`, which names what checks that the assumption holds.
A tool that reads the lines can keep or drop entries by tag or by `checkedBy`.
The entries are sorted in the order of the table below, timer entries by `machine` and `invariantTaken` entries by `machine`, then `rule`, so a line depends on no order the run took.

| `tag` | About | `checkedBy` | What checks it |
| --- | --- | --- | --- |
| `idsShownBeforeUse` | | `verify` | Ids the service made are used only after an `out` line showed them, and ids from outside are unrestricted. `verify` refuses a fresh id that no earlier `out` line showed. |
| `stepsTaken` | | `semantics` | No step of the run ends in fault or notEnabled. Such a step leaves the state as it was, and a fault is judged on the line of the target it breaks. |
| `timerLate` | `machine`, `lateBy` | `verify` | The machine fires each timer at most `lateBy` milliseconds after it is due. A line that judges steps or runs prints one entry per machine with timers, because the verdict holds only for an implementation that keeps the bound. `verify` reports a clock line past it. |
| `timerUnbounded` | `machine` | `verify` | The machine fires each timer once it is due, however late. `verify` reports a timer line that names a timer not yet due. |
| `invariantTaken` | `rule`, and `machine` for a machine's | `semantics` | An invariant the line took as holding before the step, which the run did not prove. It is a target, judged on its own line. |
| `traceFaithful` | | `recorder` | The trace is true to what crossed the service's boundary: an `in` line for every input the implementation received, none dropped, in the order received, and each line stating in the spec's terms what was received or sent. No trace can show it ([What a recorder must keep](traces.md#what-a-recorder-must-keep)). |
| `inputsOneAtATime` | | `recorder` | The implementation finishes an input before the trace's next `in` line. |
| `timeOnClockLines` | | `recorder` | Time moves only on clock lines, and a timer fires only on its timer line. |
| `stateDurable` | | `recorder` | The run starts in the spec's initial state, and the service holds its state unbroken to the end: no data from before the trace, no restart. |
| `stepsWithinBounds` | `cause` | `unchecked` | No step of the run goes past the model's bounds, which `prove` did not show: a step can (`pastBounds`), or the solver gave no answer (`noAnswer`). The line speaks only of runs within the bounds. |

## A run exits with the code of its worst line

Each kind of line has one exit code, which `explain <kind>` gives.
A run exits with the code of its worst line, in the order `internal`, `cannotRun`, `failure`, `undecided`, `ok`, from worst to best.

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
| `run` | the run as a whole, which no field names | `Internal.error`, `Usage.arguments`, `System.error`, `Build.failed` |
| `specPlace` | a place in the spec: a module's `file`, `line` and `col` | `Restricted.unreadSyntax`, `Restricted.float`, `Restricted.highCodePoint`, `Restricted.bitArray`, `Restricted.panic`, `Restricted.todo`, `Restricted.echo`, `Restricted.letAssert`, `Restricted.assert`, `Restricted.listSpread`, `Restricted.listPattern`, `Restricted.stringPrefixPattern`, `Restricted.external`, `Restricted.foreignFunction`, `Restricted.foreignType`, `Restricted.recursion`, `Restricted.recursiveType`, `Restricted.incomparable`, `Restricted.keptCapture`, `Restricted.keepingBuiltinValue`, `Restricted.structureValue`, `Restricted.functionChoice`, `Restricted.unqualifiedImport`, `Restricted.multiVariantUpdate`, `Restricted.variantField`, `Restricted.annotationNeeded`, `Restricted.typeAlias`, `Illegal.duplicateName`, `Illegal.caseName`, `Illegal.nameCharacters`, `Illegal.nameNotLiteral`, `Illegal.notFunctionBody`, `Illegal.duplicateDeclaration`, `Illegal.unknownTopic`, `Illegal.unknownHandle`, `Illegal.notPlain`, `Illegal.tableKey`, `Illegal.machineKey`, `Illegal.rejectionType`, `Illegal.initialInstances`, `Illegal.initialInvariant`, `Illegal.pastBounds`, `Illegal.minimum`, `Illegal.scopePerService`, `Illegal.notInService`, `Illegal.duplicateBound`, `Illegal.boundField` |
| `service` | one service, `service` | `Check.passed`, `Explore.tried`, `Generate.written` |
| `target` | one target of a service, `service` and `target` | `Target.holds`, `Target.violated`, `Target.undecided`, `Target.unreachable`, `Target.reached`, `Target.notFound` |
| `traceFile` | one trace file, `trace` | `Verify.passed`, `Verify.differs`, `Verify.fault`, `Verify.malformed`, `Verify.undecided` |
| `kind` | one kind of line, `explained` | `Explain.kind` |
<!-- gen-dsl: end -->

## Lines do not depend on the schedule

What a line of `prove` or `explore` says depends on the spec, the model, the engine and the Z3 version.
A line of `explore` also depends on the files in `examples/generated/`: a run they hold can settle a target that `explore` would miss without it.
Delete the directory first for lines that depend on nothing an earlier run left.
The Z3 version counts because the values that Z3 gives decide which further scripts the engine sends.
`--only` chooses which targets a run judges and changes none of their lines, but the `turns` of an `Explore.tried` line count only the turns taken for those targets.
No line depends on `--jobs`, on the machine's speed, or on the cache.
What `generate` writes, its line and its files, depends on the spec, the model, `--seed` and the engine, and starts no Z3.
A line about a service depends on that service, the externals it calls and its scope in the model, not on the spec's other services.
It names a declared type with its module, so moving a type to another module can change a line.

No flag bounds a run's wall clock, since which targets finish in time would depend on the machine.
A solver still running after ten minutes on one question ends the run in a `System.error` line, so no run hangs and no verdict rests on wall time.
Fewer questions at once (`--jobs`) or smaller bounds keep questions within it.

## Each run checks the engine and z3

On its first run, the launcher fetches the engine and z3 for your platform from the GitHub release of the package's version, and keeps them in the user cache directory.
The engine runs only the z3 beside it.
Each run makes these checks:

| What is checked | By | When | Against |
| --- | --- | --- | --- |
| The engine's SHA-256 | The launcher | Every run | The value the package pins. |
| The version the engine prints | The launcher | Every run | The package's version. |
| z3's SHA-256 | The engine | Every run of `prove` or `explore` | The official builds of the Z3 release that the engine was checked with, one per platform. |

A fetch that fails, a check that fails, or a missing z3 beside the engine ends the run in a `System.error` line, and nothing is judged.
With `TAZUNA_ENGINE` set to the path of an engine, the launcher runs that engine instead and skips the first check.
The launcher and the engine are one release: the engine reads only the IR that the launcher wrote for that run.

## tazuna writes only its write targets

tazuna creates, overwrites and deletes files only under these roots, its write targets:

- `examples/generated/` in the Gleam project, where `explore` writes traces. A run without `--only` replaces everything there, files tazuna did not write included, and removes a symbolic link itself rather than follow it. With `--only`, it writes or deletes the file of each target it judges, and keeps every other file.
- `examples/generated_runs/` in the Gleam project, where `generate` writes its runs. It replaces everything there, files tazuna did not write included.
- `build/tazuna/` in the Gleam project, where the launcher writes the IR and the engine keeps the answer cache in `prove-cache/`, each script it sends z3 in `scripts/`, deleted once z3 answers, and new files for `examples/` in `staged/` until they are complete.
- `tazuna/` in the user cache directory, which is `~/Library/Caches` on macOS, `%LOCALAPPDATA%` on Windows, and elsewhere `$XDG_CACHE_HOME`, or `~/.cache` where that is unset or empty. The launcher keeps the engine and z3 it fetched in `<version>/<platform>/` there.

### What a stopped run leaves

`explore` and `generate` change the two directories in `examples/` only once every run is made.
`generate`, and `explore` without `--only`, write all their files to `build/tazuna/staged/` first and then rename that directory into place.
So a run that is stopped, even killed, leaves the directory as it was or complete.
In the moment between two renames it can leave no directory there, and the old files are then in `build/tazuna/staged/`.
What a stopped run leaves in `staged/` stays until you delete it or run `gleam clean`.
`explore --only` writes each file whole and changes one target's file at a time, as if you had run it for fewer targets.

There are exceptions, where the files are written in place and a run killed in that moment can leave some of them:

- The directory is a symbolic link or a mount.
- `build/` is on another file system than `examples/`.
- On Windows, another program has the directory or one of its files open, or the path in `staged/` is too long.

Two Ctrl-C, a closed terminal or a SIGTERM to Erlang end the launcher, and with it the engine and every z3 it runs.
`gleam run` itself ignores a SIGTERM sent to it alone.
After two Ctrl-C its exit code is 0, as Erlang and Gleam set it, so read a run without its lines as no result.
When only the engine is killed, the launcher ends what it left and prints an `Internal.error` line.
On Windows, or when the launcher is killed too, a z3 can go on for up to eleven minutes, its own time limit.

### Links and paths

tazuna follows a root that is a symbolic link, as `gleam build` follows a linked `build/` and cargo a linked `target/`: you made the link, so its writes go where you chose.
Below a root, tazuna follows no symbolic link: a run that would create, overwrite or delete a file through one stops with a `System.error` line.

A file name that tazuna derives from the spec's names may be at most 255 bytes of UTF-8.
A whole path, with the working directory, may be at most 259 UTF-16 units on Windows, 1023 bytes on macOS, and 4095 bytes elsewhere.
tazuna refuses a longer path with a `System.error` line before it creates any directory.

The answer cache in `prove-cache/` keeps answers apart per Z3 build and finds each answer by the SHA-256 of the script it answers.
`prove` builds its questions about every kind of step, such as each command's, on each run, and sends z3 only the scripts whose answer the cache lacks.
So an edit asks z3 only the scripts it changed, and moving code or editing a comment changes none.
An `unknown` is kept only where z3 gave up at the resource limit or on a theory it is incomplete for, so a script it left unanswered for another reason, such as memory, is asked on every run.
A file there that does not read as an answer, such as one cut short, counts as missing: its script is asked again and the file written anew.
Another release takes an answer only to the very script it would send, so the cache needs no version.

Two programs that tazuna starts write files of their own.
`gleam build`, which the launcher runs on the spec's package first, writes `build/` as Gleam's build always does.
z3, which the engine runs, writes none: it reads a script the engine wrote, which names no output file, and its answer comes back on a pipe.

## Trusted base

You trust these programs and documents.
Everything between them is proved or checked.

- Gleam, as the language a spec is written in. The launcher runs `gleam build` on the spec's package before it reads the spec, so every spec tazuna converts passes Gleam's own checks, such as its types and an exhaustive `case`, and Lean elaborates the IR with its own types.
- Gleam on Erlang's meaning of the Gleam a spec writes, as the converter maps each construct to the IR and Lean defines it. Gleam has no formal semantics to prove Lean's against, so each push computes the cases of `gleam/dev/corpus/meaning.gleam` on BEAM and in the engine and compares them, such as Int `/` at a negative divisor and `case` with guards. A value or construct that no case covers is trusted. Where the Gleam language tour leaves a meaning unstated, such as Int `/` by 0, Lean follows what Gleam on Erlang does, as [Concepts](concepts.md#lean-alone-gives-a-spec-its-meaning) describes.
- glance. The converter parses each module with it. On every conversion, the converter prints the IR back as Gleam and compares what glance reads from that text with what it read from the source.
- The converter's IR writer, which puts each part of the program under the key Lean reads with the same meaning. The round trip through glance checks the converter's program against the source, and on every run the engine refuses an IR text that is not, byte for byte, the text Lean's proved printer writes for the program it reads, so what you trust is the step between them: a field swapped between two keys of the same shape would pass both. The meaning corpus tests that step on each push for every construct it uses.
- The launcher's JSON writer, which writes the lines the launcher prints itself (`Usage.arguments`, `System.error`, `Build.failed`, `Internal.error` and the converter's findings) in Gleam rather than through Lean's proved printer, though their kind names and keys come from Gleam files gen-dsl generates from Lean's table: on each push, one line of every such kind, built as the launcher builds it, passes the check the engine makes of its own lines.
- The Lean kernel checks every proof, and the Lean compiler and its library (`Init`, `Std` and `Lean`), with the native code it runs in place of some of its definitions, build the engine.
- The code that runs the solver jobs and hands each answer to its question, as TLAPS trusts its proof manager to send every obligation.
- The script printer, which writes a question as SMT-LIB text: its declarations, the numbers it gives datatypes in order of first use, the sorts of its `define-fun` lines, and the names it reads back from an answer. The theorems speak of the script as a Lean value and prove the text of its terms. `smt-check` tests the printer by having Z3 read every kind of script.
- Z3, for an unsat answer to the script it read. A sat answer is not trusted, because Lean decodes the solver's model and recomputes the counterexample or replays the run. A cached answer is trusted the same way, since the answer cache finds it by its script and Z3 build, as [tazuna writes only its write targets](#tazuna-writes-only-its-write-targets) describes.
- The five official Z3 builds of the version the release pins, one per platform, giving the same answer to the same script. Each push samples this: every e2e golden runs on all five platforms, and the shop bench's explore must match linux-x64's byte for byte.
- The answer cache directory, `build/tazuna/prove-cache` in the Gleam project. The engine reads an answer file there as Z3's answer to the script its name keys, and checks nothing else of it, so you trust that only the engine writes there.
- SMT-LIB. Lean states the standard's meaning of each term, and you trust that Z3 implements it. Division by 0, a declared function, and a selector applied to another constructor are free in a model, as the standard leaves them. Strings hold code points up to U+2FFFF, the standard's string domain, and [Limits](#limits) says how a spec's strings keep to it.
- SHA-256, which the engine computes itself, to give no two texts it hashes one value. The first 128 bits of a script's name its answer file, and the values also name the z3 build that answered and tell a type's declarations apart.
- That nothing puts a symbolic link below a write target's root while a run writes there: tazuna checks each name of a path and then writes, in two steps.
- The release. You trust the release workflow, which publishes the engine and z3 that the checks ran and pins their SHA-256, as [Each run checks the engine and z3](#each-run-checks-the-engine-and-z3) describes. You also trust that nothing changes the two files in the user cache directory between those checks and the run. With `TAZUNA_ENGINE` set, you trust that engine instead.

## Limits

This section lists everything tazuna does not check or does not prove.

- `explore` takes the values of its inputs from what the service's code writes and what its state holds, as the doc comment of `scope` describes. A value that only a computation from an input or the state gives is none of them, such as 21 where a rule says `n * 2 != 42`, or one more than the last number. List it in the scope's `values`: `[tazuna.ints([21])]`. Nor does it read what a waiting request carries, so it can miss a run where an answer must repeat an amount that only the request holds.
- Each service is checked alone, and a subscribed event may hold [any value of its type](concepts.md#what-comes-from-outside-is-any-value). No line checks that what one service publishes matches what another expects, nor any property that spans services.
- `explore` tries a choice of runs, never all of them. A target it found no run for may still have one. An edit of the spec changes what it picks, so without the files of `examples/generated/` it can miss a run it found before. For an output kind that it finds no run for, write the run by hand as an example.
- `explore` sees that one value is new, not that a combination of values is. A rule that breaks only where certain values stand together can be missed in a small service too: four numbers that are 3, 6, 5 and 4 at the same time, or a session that began three hours ago and was renewed a moment ago.
- The times `explore` tries come from the instants the state holds and the lengths of time the service writes, and from the present and one day later. `explore` can miss a run that needs another time, such as one between two stored due times, and no setting adds a time.
- `check` validates, rather than derives, a few facts of the program loading builds, such as that no two kept functions share a site. A program that breaks one prints `Internal.error`, a tazuna bug.
- No stage judges a run with a step past the model's bounds.
- No command says that a target has no run of up to some length. Only `prove` shows that no run exists, at any length.
- `verify` does not check deadlines.
- `verify` does not check the four assumptions with `checkedBy` `recorder`. No trace can show them.
- For an example of a run that breaks a property other than a deadline and ends in an input other than a request, `verify` promises no line.
- `generate` has no time limit, and no setting of the model gives it one. A spec whose numbers grow very large with each input can keep it busy for a long time.
- The runs of `generate` do not cover the spec. Their values come from the model, and a step that breaks a rule of the spec or leaves a state past the bounds is not written: run `prove` and `explore` for those.
- A string holds code points up to U+2FFFF. `check` refuses a literal beyond that, and `verify` a trace string beyond it.
- Ids that cannot be guessed, authentication, and anything else outside the spec's values are the implementation's concern.
