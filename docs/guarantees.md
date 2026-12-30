# Guarantees

Lean definitions in `lean/Tazuna` give a spec its meaning.
Lean theorems prove what a verdict claims about that meaning.
`explain <kind>` gives the `contract` of each kind of line, its exit code, and in `basis` the theorems it rests on.
This page says what the lines of a run claim together, what they assume, what you trust and what is not checked.
[Commands](commands.md) says what each command does, which files it writes and how it exits.

## What the build checks

The build of tazuna fails in each of these cases:

- A theorem that a kind of line names is missing.
- A proof uses `sorry`.
- Lean's kernel, run once more over every declaration of tazuna, rejects one. It also fails if one rests on an axiom beyond Lean's standard three.
- The engine links a declaration that is `unsafe`, `implemented_by`, `extern`, opaque (a `partial def`) or an initializer.

## Targets and their verdicts

A verdict judges the service's own steps exactly.
It takes what comes from outside as [any value of its type](concepts.md#what-comes-from-outside-is-any-value).

A target asks one question: does a run from the initial state reach it?

A property is an invariant, an `ensures` rule, a deadline, the cascade limit, or an own request that breaks its rules.
A run that reaches it breaks it, and that is a mistake in the spec.
A run that reaches an output kind is a test input.

Two things are no output kind:

- An own command or own query, because nothing outside the service can request it.
- An event variant that only a subscription's `wrap` can make, because a step writes no `out` line of it. This holds only where no `decide` and no `on_response` takes or captures an event. Where one does, every variant is an output kind.

### How prove and explore answer

`prove` answers by induction over one step, as TLAPS and Ivy do.
`explore` answers by running the spec on inputs that it picks, from states reached before, as a fuzzer led by coverage does.
`explore` finds runs and proves nothing.
`prove` asks nothing of a query, so the output kinds of a query stay open.

`prove` leaves a target in one of three ways:

- Settled for runs of any length.
- Settled only for runs whose steps all stay within the bounds.
- Open. A question had a counterexample to induction or no answer. For an output kind, open can also mean that some step may show it.

### The verdicts

The exit code stands in brackets.

| Target | `prove` showed it | `explore` found a run | Neither |
| --- | --- | --- | --- |
| A property | `Target.holds` (0), no run breaks it | `Target.violated` (1) | `Target.undecided` (2) |
| An output kind | `Target.unreachable` (0), no run shows it | `Target.reached` (0) | `Target.notFound` (0), or `Target.undecided` (2) where a question had no answer |

`explore` also looks for a run for a target that is settled only within the bounds.
A run that it finds always wins over that verdict.
If it finds none, the line reads `Target.holds` or `Target.unreachable`, with `stepsWithinBounds` in `assumes`.

`open` says why a target is undecided.
It has an entry for each kind of input whose steps `prove` did not show to keep the target.
`turns` says how many steps the runs of `explore` took, for all targets of the service.
It stands on a line that found no run, and on `Explore.tried`.

A run that `explore` names is run again from the initial state before the line is printed.
It is proved that its last step breaks or reaches the target.
Other runs may break or reach the target too.

## The bounds

`prove` and `explore` check the `spec()` of the root module within the model that `--model` names.
Every line that rests on the bounds names the model and prints them in `scope`.

`check` refuses a model whose bounds the spec's own values pass, with `Illegal.pastBounds`.
Those values are the initial data, the `initial` of a machine, and a caller that a command or query lists.
For such a service `check` prints only these lines.
It prints its other findings once the values fit.

A step from within the bounds may leave a state past them.
`prove` says nothing of such a step.
`explore` judges it as the last step of a run, and goes on from no state past the bounds.
`verify` knows no bounds.

Start with bounds of 2 or 3, so that two items can differ from each other, and raise one bound alone with `tazuna.bound` where a rule needs more items to go wrong, as a rule that allows at most three open orders needs four.
In one run each on a machine with 4 cores, the first `prove` of the todo sample took 1.1 to 1.2 seconds with `max_items` at 2, 3 or 5, 10 seconds at 20, and was stopped after 580 seconds at 50.
A spec with five services and 12 commands took 3.7 seconds with every bound at 2, 11 seconds at 3, 103 seconds at 5 and 124 seconds at 10.
At larger bounds, one or two more of its targets ended as `Target.undecided` than at 2.
Small bounds can miss an error that needs more items, because `prove` says nothing of what lies past them.

`prove` counts the requests that wait for a response in `max_items`.
`explore` and `generate` do not, so more requests may wait in a run of theirs.

The bounds also limit a list, bag or table that a step builds on the way and never stores, such as a list in `decide` with one item for each line of an order.
It has room for as many items as the largest bound of its type.
If the service's code writes a longer one of that type, it has room for that many.
A type that no state or input holds has only this second limit, so raising `max_items` does not help there.
A step that needs more room counts as past the bounds.
What only a query runs does not count.
The values in a waiting request were computed when it was sent, so the same holds for them.

While a target is judged, the other invariants are taken as true before the step.
Those that this run did not prove are listed as `invariantTaken`.
That is sound in the spec, where a step that breaks an invariant faults and leaves the state as it was.
It matters for an implementation that does not undo such a step.

## The assumptions a line prints

Each entry of `assumes` has a `tag`, fields that say what it is about, and `checkedBy`.
`checkedBy` says what checks that the assumption holds.
The entries are sorted in the order of this table, `timer` entries by `machine`, and `invariantTaken` by `machine` and then `rule`.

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

What you do depends on `checkedBy`:

| `checkedBy` | What you do |
| --- | --- |
| `verify` | Run `verify` on the traces of the implementation. |
| `semantics` | Nothing. Another line judges it. |
| `recorder` | Make sure that your recorder keeps it, because no command can. |
| `unchecked` | Raise the bounds if they are smaller than what you care about. |

## What verify and generate claim

`Verify.passed` says that the trace is a run of the spec, under the assumptions that `assumes` lists.
It speaks of this trace only.

`generate` answers no question about the spec.
It is proved that each file it writes is a trace that `verify` passes, unless the comparison uses up its limit of tries.
What its line counts and lists is counted, not proved.
A kind or a pair of kinds that is missing may still be one that a run can show.

Taking many kinds right after many others is the idea of the transition pair in model-based testing (Chow, 1978).
`generate` does not promise every pair.

## Limits

This is what tazuna does not check or does not prove.

### What explore can miss

- **Untried runs.** `explore` tries a choice of runs, never all, so a target without a run may still have one, even a short one. An edit of the spec changes what it picks. Without the files of `examples/generated/` it can miss a run that it found before. For an output kind without a run, write the run by hand as an example.
- **Values only calculations give.** `explore` takes values from what the service's code writes and what its state holds. It does not get 21 where a rule says `n * 2 != 42`, or one more than the last number. List such a value in `values`, as `[tazuna.ints([21])]`.
- **Values in waiting requests.** `explore` does not read what a waiting request carries. So it can miss a run in which an answer must repeat an amount that only the request holds.
- **Combinations of values.** `explore` sees that one value is new, not that several stand together for the first time. So it can miss a rule that breaks only where certain values meet, even in a small service. Take four numbers that are 3, 6, 5 and 4 at once, or a session begun three hours ago and renewed a moment ago.
- **Times it tries.** They come from the instants in the state, the lengths of time that the service writes, the present, and one day later. `explore` can miss a run that needs another time, such as one between two due times. No setting adds a time.

### What a verdict does not say

- **No bounded absence.** No command says that a target has no run up to some length. Only `prove` shows that no run exists, and then for any length.
- **One service at a time.** Each service is checked alone, and an event from another service may hold any value of its type. Nothing checks that what one service publishes is what another expects. Nothing checks a property over several services.
- **Outside the spec's values.** Ids that cannot be guessed, sign-in, speed, load and anything else outside the spec's values are the implementation's concern.

### What verify and generate leave out

- **Deadlines and recorder duties.** `verify` checks no deadline, and none of the four `recorder` assumptions.
- **Some broken runs.** Take the file of a run that breaks a property other than a deadline. If its last input is no request, `verify` promises no particular line for it.
- **Coverage of generated runs.** The runs of `generate` do not cover the spec. A step that breaks a rule of the spec or passes the bounds is never written, since finding those is what `prove` and `explore` are for.

### Text and the check itself

- **Code points in strings.** A string holds code points up to U+2FFFF. `check` refuses a literal with a higher one, and `verify` refuses such a trace.
- **Tested facts of check.** `check` tests, and does not prove, a few facts about the program that it built from the spec, such as that no two functions that the state or a request holds come from the same place in the source and are taken for one. If one is wrong, the run ends in `Internal.error`. That is a mistake in tazuna, so report it.

## Trusted base

This is what you trust without a proof or a full check.
Everything between these items is proved or checked.

### From your spec to the engine

- **Gleam as the language.** `gleam build` checks types and that each `case` is complete. Lean then gives the program its own types again.
- **The meaning of Gleam.** You trust that Lean's meaning of the Gleam that a spec uses is that of Gleam on Erlang, since Gleam has no formal meaning to prove it against. To lower the risk, every push computes the cases of `gleam/dev/corpus/meaning.gleam` on Erlang and in the engine and compares them. A value or a construct that no case covers is trusted. Where the Gleam tour leaves something open, Lean does what Erlang does.
- **The glance parser.** `glance` parses each module. Each time, the converter prints what it read as Gleam again, and compares what `glance` reads from the printed text with what it read from the source. So a mistake that `glance` makes in both is trusted.
- **Writing the converted program.** The engine refuses a text that is not, byte for byte, what Lean's proved printer writes for the program it reads. So you trust only that each part stands under the right key: two swapped fields of the same shape would pass. The cases of `meaning.gleam` test this for each construct in them.
- **The launcher's JSON writer.** The launcher writes the lines that it prints itself: `Usage.arguments`, `System.error`, `Build.failed`, `Internal.error` and what the converter finds. On every push, one line of each such kind passes the engine's own check.

### Lean and z3

- **Lean itself.** You trust the kernel that checks the proofs, and the compiler and library that build the engine, with the native code that they use in place of some definitions.
- **Asking z3.** You trust the code that sends the questions to z3 and gives each answer to its question.
- **Printing a question.** A printer writes each question as SMT-LIB text: declarations, the numbers of datatypes, sorts, and the names that it reads back. The theorems speak of the question as a Lean value and prove the text of its terms. `smt-check` tests the printer by letting z3 read every kind of script.
- **The answer unsat.** You trust z3 where it answers that there is no solution (`unsat`). Where it gives a solution, Lean computes the counterexample again or replays the run, so nothing is trusted. A kept answer is trusted in the same way.
- **Five builds of z3.** You trust that the builds, one for each platform, give the same answer to the same script. Each push samples this: every end-to-end test with a recorded output runs on all five, and the `explore` output of the shop benchmark must equal that of Linux x64 byte for byte.
- **Kept answers.** The engine takes a file in `build/tazuna/prove-cache` as z3's answer to the script in its name. You trust that only the engine writes there.
- **The SMT-LIB standard.** Lean states what each term of the standard means, and you trust that z3 does the same. Division by 0, a declared function and a selector used on another constructor may have any value, as the standard says. Strings go up to U+2FFFF, the range of the standard.

### Files and releases

- **Hashing with SHA-256.** The engine computes it itself, and you trust it to give no two texts the same value. The first 128 bits of a script's value name its answer file. SHA-256 also names the z3 build and tells the declarations of a type apart.
- **Symbolic links during a run.** tazuna checks each name and then writes, in two steps. You trust that nothing puts a symbolic link below a place where tazuna writes while a run writes there.
- **The release.** A workflow publishes the engine and z3 that passed the checks, and writes their SHA-256 into the package, which [each run checks](commands.md#each-run-checks-the-engine-and-z3). You also trust that nothing changes the two files between that check and the run. With `TAZUNA_ENGINE` you trust that engine instead.
