# Changelog

This file lists the changes a user of tazuna can see, in the form of [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
[Versions](https://github.com/natsuzora-dev/tazuna/blob/v0.10.2/README.md#versions) says what a version may break.

## [0.10.2] - 2027-01-02

### Changed

- While a rule is broken, `prove` asks again only what was proved with that rule. In a large spec, an edit that breaks a rule is answered in a few seconds, where it took as long as the first run. The answers are the same.
- Every command reads a spec of many modules in less time.

## [0.10.1] - 2027-01-02

### Fixed

- On Windows, one of several commands that ran at once in one project, or that fetched the engine at once, could end in `System.error` instead of its answer.
- On Windows, a command could seldom end without its last lines. None are lost now, on any system, and a run that is cut short always ends in `Internal.error`.

## [0.10.0] - 2027-01-01

Services and externals now rest on each other's promises and deadlines.
A proof is now for every size, no longer within a bound.
A spec says which ids are new, and what happens when a message comes late, twice or never.
The language is a new one, so a spec and its traces from 0.9.0 have to be written anew.

### Added

- A topic carries messages between services. `send` and `sends` say what is promised of each message, and `on_message` and `receives` hear it.
- `deadlines` of a service or an external are what others may rest on. `own_deadlines` are the service's own.
- An external states promises and deadlines, which are assumed and listed in `External.assumed`. `prove` checks that each of its deadlines can be met with its promises kept.
- A rule can ask what was sent with `sent`, what the service heard with `heard`, and what it did with `own_events`.
- `Rule.holdsIf` names the rules that a proof rests on.
- `verify` judges deadlines, and reports a message or a timer that came after its `late_by`.
- A spec may use type aliases, unqualified imports, list spreads, field access on variants and record updates of types with several variants.
- `table.merge` and `duration.days`.
- `duration.divide` makes a number of a length of time, such as the minutes to pay for.

### Changed

- `prove` gives one verdict for each rule: `Rule.holds`, `Rule.holdsIf` or `Rule.undecided`, and `explore` also `Rule.broken`. An undecided line shows a state from which a step breaks the rule, or says that a limit was reached.
- `prove` takes no `--model` and no `--only`, since a proof needs no bounds and judges every rule.
- `explore --only` takes the name of a rule or of something that can happen, or its first parts up to a dot.
- A message comes after it was sent, in any order and perhaps more than once. In 0.9.0, a subscribed event could hold any value at any time.
- A rule, an input and a deadline are named by the function that returns them.
- A rule only judges a step. In 0.9.0, a step that broke an invariant faulted and changed nothing.
- Two ids are equal or not, and neither is earlier. An id is one in the whole spec.
- `model` says how much each collection may hold while `explore` and `generate` look, and changes no proof.
- The files of `explore` stand directly in `examples/generated/`, each named after what it shows.
- The trace format is 2. Record each trace again.

### Removed

- Machines: the state of a thing is a row of the data, and `on_timer` fires for the rows that are due.
- Reactions, own commands, own queries and `cascade_limit`: what one step does is the list of events that its input gives.
- Commands and queries of externals, and their responses: a request and its answer are messages on two topics, and what you count on from the answer is written as a promise.
- Subscriptions and `wrap`: `on_message` takes a message and gives events.
- `callers` and `outside`: `allows` is a function that says who may ask.
- `validates`, `decide` and the context types: a command has `requires` and `events`, which get plain arguments.
- `Never` and `require`: a refusal is the `Error` of a `Result`, as anywhere in Gleam.
- `scope`, `bounds`, `bound` and `instances_bound`: a proof needs no bounds.
- `outside_id`: an id is made with `new_id` or comes from outside.
- `any_service`: services with different data types stand in one list as they are.
- The lines `Target.*`: rules have `Rule.*` lines, and `Explore.tried` lists what was seen.

### 0.9.0 and now

| | 0.9.0 | 0.10.0 |
| --- | --- | --- |
| A service | `service`, `any_service` | `service` |
| A command or query | `command`, `query`, `validates`, `decide` | `on_command`, `on_query`, `requires`, `events` |
| What a service does by itself | `own_command`, `own_query`, `reaction` | the events of an input, or a later `on_timer` |
| Time | `machine`, `timers`, `late_by_at_most`, `unbounded` | `on_timer`, `AtMost`, `NoLimit` |
| Hearing others | `topic`, `subscribe` | `topic`, `send`, `on_message` |
| Someone outside | `external_command`, `external_query` | `external`, `sends`, `receives` |
| Rules | `rule("name", ...)`, `invariants`, `ensures` | `rule`, `always`, `ensures`, `promises` |
| Deadlines | `deadlines`: one event after another | `deadlines`, `own_deadlines`, with `by` and `done` |
| The past, for rules | none | `sent`, `heard`, `own_events` |
| New ids | `fresh` | `new_id` |
| The model | `model`, `scope`, `bounds` | `model`, `limit` |
| `check`, `verify`, `explain` | the same flags | the same flags |
| `prove` | `--model`, `--only`, `--jobs` | `--jobs` |
| `explore` | `--model`, `--only`, `--jobs` | `--model`, `--only`, `--jobs` |
| `generate` | `--model`, `--seed` | `--model`, `--seed` |
| A rule that a run breaks | `Target.violated` | `Rule.broken` |
| Trace format | 1 | 2 |
| Inputs in a trace | `request`, `response`, `event`, `timer`, `clock` | `command`, `query`, `sent`, `arrival`, `timer`, `clock` |
| Who asks in a trace, and for what | `caller`, `payload` | `who`, `what` |
| An ask that is turned away | `"cause":"callers"`, `"cause":"rules"` | `"cause":"allows"`, `"cause":"requires"` |
| A command that is refused | `"outcome":"rejected"`, `rejection` | `"outcome":"refused"`, `refusal` |
| What goes to others in a trace | `"out":"request"` | `"out":"message"` |
| An id that the service made | `{"fresh":"id1"}` | `{"made":"id1"}` |

### Times

`test/bench/shop`: 5 services with 12 commands

| | 0.9.0 | 0.10.0 |
| --- | --- | --- |
| `check` | 0.77 s | 0.63 s |
| `prove`, the first run | 3.8 s | 2.1 s |
| `prove`, nothing changed | 1.1 s | 1.0 s |
| `prove`, after an edit that breaks no rule | 1.2 s | 1.1 s |
| `prove`, after an edit that breaks a rule | 1.3 s | 1.2 s |
| `explore` after `prove` | 5.0 s | 1.5 s |
| `explore` after `prove`, after an edit that breaks a rule | 4.8 s | 1.1 s |
| `generate` | 3.8 s | 1.1 s |
| What can happen, and how much of it `explore` shows | 105 of 105 | 164 of 164 |

`test/bench/large-shop`: 5 services with 52 commands

| | 0.9.0 | 0.10.0 |
| --- | --- | --- |
| `check` | 1.2 s | 0.86 s |
| `prove`, the first run | 13 s | 12 s |
| `prove`, nothing changed | 3.0 s | 2.7 s |
| `prove`, after an edit that breaks no rule | 3.2 s | 3.0 s |
| `prove`, after an edit that breaks a rule | 3.6 s | 11 s |
| `explore` after `prove` | 12 s | 11 s |
| `explore` after `prove`, after an edit that breaks a rule | 12 s | 9.2 s |
| `generate` | 4.0 s | 1.4 s |
| What can happen, and how much of it `explore` shows | 398 of 403 | 481 of 486 |

Each time is the median of three runs, to two digits.
The specs are the same services written in each language, and the edits are the same.
The edit that breaks a rule changes that rule. The other rules of its service rest on it, so in `large-shop` `prove` asks about most of that service again.
0.10.0 names more of what can happen, so the counts in the last row differ.
All runs used `--jobs 4` on one Linux x64 cloud machine with 4 cores (Intel Xeon, 2.30 GHz) and 16 GB of memory.

## [0.9.0] - 2026-12-30

`explore` now finds runs that need many inputs, `generate` is new, `search` is gone, and a model holds much less.
On a large spec, `explore` takes a fraction of the time, and so does `prove` after an edit. A `prove` with nothing changed takes a little longer.

`test/bench/shop`: 5 services with 12 commands

| | 0.8.0 | 0.9.0 |
| --- | --- | --- |
| `check` | 0.74 s | 0.74 s |
| `prove`, the first run | 17 s | 3.9 s |
| `prove`, nothing changed | 1.2 s | 1.1 s |
| `prove`, after one edit | 5.6 s | 1.9 s |
| `explore` after `prove` | 12 s | 4.8 s |
| `explore` after `prove`, after one edit | 13 s | 5.0 s |
| `generate` | - | 3.8 s |
| Targets that `explore` finds a run for | 113 | 113 |

`test/bench/large-shop`: 5 services with 52 commands

| | 0.8.0 | 0.9.0 |
| --- | --- | --- |
| `check` | 1.2 s | 1.1 s |
| `prove`, the first run | 170 s | 13 s |
| `prove`, nothing changed | 2.2 s | 2.9 s |
| `prove`, after one edit | 170 s | 9.4 s |
| `explore` after `prove` | 92 s | 12 s |
| `explore` after `prove`, after one edit | 96 s | 14 s |
| `generate` | - | 4.0 s |
| Targets that `explore` finds a run for | 320 | 398 |

Each time is the median of three runs, to two digits.
The rows "after one edit" show the slowest of the edits tried in one service, seven in `shop` and ten in `large-shop`.
For 0.9.0 that is a new invariant that does not hold, and for `explore` on `large-shop` a new field that an event changes.
For 0.8.0 it is a new field, and for `explore` on `shop` a new invariant.
`search` is gone, so it has no row. The entry of 0.8.0 has its times.
All runs used `--jobs 4` on one Linux x64 cloud machine with 4 cores (Intel Xeon, 2.30 GHz) and 16 GB of memory.
0.8.0 was measured again on this machine, so its times differ from those in its own entry.

### Upgrading from 0.8.0

1. Rewrite each model, because a model now holds only the bounds of each service and, seldom, a value to try. Then delete the imports that Gleam says are unused. Before:

   ```gleam
   tazuna.model(
     resource_limit: 50_000_000,
     try_limit: 100_000,
     budgets: tazuna.budgets(
       questions: option.None,
       states: option.None,
       steps_run: option.None,
     ),
     scopes: [
       tazuna.scope(
         service: counter(),
         bounds: tazuna.bounds(max_items: 1, except: []),
         explore: tazuna.explore(
           max_depth: 6,
           max_states: 1000,
           advances: [duration.minutes(5)],
           values: tazuna.values(ints: [1, 21], strings: [], dates: [], outside_ids: 1),
           except: [],
         ),
         search: tazuna.search(max_steps: 3),
       ),
     ],
   )
   ```

   After:

   ```gleam
   tazuna.model([
     tazuna.scope(
       service: counter(),
       bounds: tazuna.bounds(max_items: 1, except: []),
       values: [tazuna.ints([21])],
     ),
   ])
   ```

   `tazuna.values_for` and the functions that name an input, such as `tazuna.command_input`, are gone. A value in `values` goes to every field of its type. Every Id field now takes two outside ids without a setting, and `tazuna.outside_ids(1)` adds a third. In 0.8.0 the number was the total. Most services need no `outside_ids`. Keep a value only where a target has no run without it.

2. Delete `--model` from `verify`, which reads nothing of the model, and delete each call of `search`, which is gone. Before and after:

   ```text
   gleam run -m tazuna -- verify my_spec traces --model model
   gleam run -m tazuna -- verify my_spec traces
   ```

3. Move your own files out of `examples/generated_runs/`, because `generate` owns the directory and empties it each time.
4. Run `check`, which now refuses values past the bounds that it let pass (`Illegal.pastBounds`). Raise `max_items`, or write a shorter value. Each line now names one value (`role`, `name`, `field`) and the bound it is past (`maxItems`). Its `file`, `line` and `col` show where the value is written, not `bounds`. Before and after:

   ```text
   {"col":15,"file":"src/m.gleam","kind":"Illegal.initialBounds","line":27,"model":"model","service":"watcher"}
   {"col":3,"field":["seen"],"file":"src/m.gleam","kind":"Illegal.pastBounds","line":40,"maxItems":2,"model":"model","name":"watcher","role":"data","service":"watcher"}
   ```

5. Run `explore` without `--only` once and commit `examples/generated/`, because some of the files change. This also deletes the old `pairs/` directories, which your tests would go on reading. With `--only` it leaves them, so delete them yourself then.
6. Change the scripts that read lines:

   | Kind | What is gone or renamed | What stands there now |
   | --- | --- | --- |
   | `Explore.coverage` | The kind is renamed. | `Explore.tried`. |
   | `Explore.coverage` | The depth, the reason it stopped, the uncovered times, the pairs of input kinds, `states`, `stepsRun`, `assumes` and the values of each input kind apart. | Nothing. |
   | `Target.*` | `looked`. | `turns`, on a line that found no run. A line of `prove` has neither. |
   | `Target.violated`, `Target.reached` | `by`. | Nothing, as only `explore` finds a run. |
   | `Target.undecided` | `stage` and `resourceLimit` in an entry of `open`. | Nothing. |
   | `Verify.undecided` | `limits`. | Nothing. |
   | Any line with `assumes` | `stepsBeforeLastTaken` and `lastStepTaken`. | Nothing. |
   | `Budget.within`, `Budget.over` | The kinds. | Nothing. |
   | `Illegal.valuesMissing` | The kind. | Nothing, as every field has values. |
   | `Illegal.duplicateSetting` | The kind and `setting`. | `Illegal.duplicateBound`. |
   | `Illegal.notInService` | `setting`. | `machine`, the name of the machine that an `instances_bound` names. |
   | `Illegal.minimum` | `least`. | Nothing. Each number it speaks of may be 0 or more. |
   | `Illegal.initialBounds` | The kind. | `Illegal.pastBounds`, with other fields. See step 4. |

### Added

- `generate` writes long runs of each service to `examples/generated_runs/`, as inputs for the tests of your implementation. The same spec, model and `--seed` give the same files. See [What generate does](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/commands.md#what-generate-does).

### Changed

- **Breaking:** a model holds only bounds and values, and one that passes anything else does not compile (`Build.failed`). See step 1.
- **Breaking:** `values` is now a list, such as `[tazuna.ints([21])]`. `[]` is right for most services. [`scope`](https://hexdocs.pm/tazuna/tazuna.html#scope) says which values `explore` and `generate` try.
- **Breaking:** `advances`, `max_depth`, `max_states`, `resource_limit` and `try_limit` are gone. tazuna picks the times for the clock, and [decides when `explore` stops](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/commands.md#when-explore-stops). The limits of [each question to z3](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/commands.md#what-prove-does) and of [each trace](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/traces.md#how-verify-compares) are now fixed.
- **Breaking:** the command `search` is gone, so run `explore`, which can miss a run that `search` found. A value that only a computation gives, such as 21 where a rule says `n * 2 != 42`, must be listed in `values`, and no command says any more that a target has no run of up to some number of steps. See [Limits](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/guarantees.md#limits).
- **Breaking:** lines have other kinds and fields. See step 6.
- **Breaking:** `check` now always refuses a `machine`'s `initial` or a listed caller that holds more items than the bounds give. See step 4.
- **Breaking:** `verify` takes no `--model`. See step 2.
- `explore` now reaches runs that need many inputs, but it can miss one that 0.8.0 found. See [What explore does](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/commands.md#what-explore-does).
- `explore` first tries the runs in `examples/generated/`, so keep that directory in your repository. A run that it writes need not be the shortest. See [Runs from the last time](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/commands.md#runs-from-the-last-time).
- `explore` writes no short run for each pair of input kinds any more. `generate` takes its place in part.
- A run that you stop now ends the engine and z3 too. A SIGTERM to Erlang exits with 143, where it was 0, but after Ctrl-C twice the exit code of `gleam run` is still 0. See [Stopping a run](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/commands.md#stopping-a-run).
- `generate`, and `explore` without `--only`, now replace their directory only once all the new files are complete, but for the cases under [What a stopped run leaves](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/commands.md#what-a-stopped-run-leaves). `explore` prints its target lines after that.
- When the disk is full, `explore`, `prove` and `generate` print `System.error` and exit 3.
- A flag that a command does not take gets a message that names it, such as `verify takes no --model`.
- `next` of `Target.undecided` names the `values` of the scope first.
- `check` accepts more in the `validates` and `resolve` of a `query`, such as a function that a `case` picks.
- A list written in a `query` no longer gives the steps of the service room for more items. A verdict may now list [`stepsWithinBounds`](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/guarantees.md#the-assumptions-a-line-prints) under `assumes`.
- Every command reads a spec with a long chain of calls faster, such as many `|> table.insert(...)` steps. `table.from_list` is still the fastest way to write a large table.

### Fixed

- `explore` no longer runs out of memory where a model asks for very many `outside_ids`, such as a billion.
- On a spec that lists no service, `check`, `prove`, `explore` and `generate` now print `Usage.arguments` and exit 3, not `Internal.error`.
- `check` now reads three things that ended in `Internal.error`: `label:` for a function or a constant of the module, alternative patterns such as `Ok(n) | Error(n)` that alone give a value its type, and a definition written once for each `@target`. Of the last, tazuna reads the Erlang one.

## [0.8.0] - 2026-12-25

Every command is faster. A verdict means what it meant in 0.7.2, and the DSL, the commands and the flags are the same.

`test/bench/shop`: 5 services with 12 commands

| | 0.7.1 | 0.7.2 | 0.8.0 |
| --- | --- | --- | --- |
| `check` | 6.6 s | 4.9 s | 0.25 s |
| `prove`, the first run | 160 s | 47 s | 24 s |
| `prove`, nothing changed | 150 s | 9.7 s | 0.81 s |
| `explore` after `prove` | 350 s | 66 s | 18 s |
| `search` after `prove` | 430 s | 200 s | 38 s |

`test/bench/large-shop`: 5 services with 52 commands

| | 0.7.1 | 0.7.2 | 0.8.0 |
| --- | --- | --- | --- |
| `check` | 600 s+ | 600 s+ | 0.65 s |
| `prove`, the first run | 600 s+ | 600 s+ | 280 s |
| `prove`, nothing changed | 600 s+ | 600 s+ | 2.1 s |
| `explore` after `prove` | 600 s+ | 600 s+ | 130 s |
| `search` after `prove` | 600 s+ | 600 s+ | 600 s+ |

Each time is the median of three runs, to two digits. `600 s+` marks a command that takes more than 10 minutes. Every other command runs `check` first, so it takes at least as long as `check`.
All runs used `--jobs 4` on one Linux x64 cloud machine with 4 cores (Intel Xeon, 2.10 GHz) and 16 GB of memory.

### Upgrading from 0.7.2

- Run `check` first. It now refuses a construct that the solver has no terms for in a handler that nothing uses, too.
- If a model sets a `questions` budget, compare it with the `spent` that `prove` prints. The count can go up.
- Expect the first `prove` to take as long as one from an empty cache. It asks again what 0.7.2 kept.

### Added

- `Verify.passed` and `Verify.differs` lines list `traceFaithful` in `assumes`: the trace holds every input the implementation received, in order, and each line is true to what crossed the service's boundary.

### Changed

- After an edit, `prove` asks again only what the edit can change. After a blank line or a comment, it asks nothing again.
- `explore` runs as many steps at once as `--jobs` says.
- `prove` settles some targets that were `Target.undecided`.
- `check` reports every construct that the solver has no terms for, not only the first one in a handler. The line's `message` no longer names a model or a step.
- A `message` that names a declared type names its module too, as in `tazuna.Bound(Nil)`.
- The `digest` that tells apart two responses of one name has another value.
- `stateDurable` also says that the run starts in the spec's initial state. Every verdict already rested on it.
- The solver is Z3 5.4.2. The state that an `open` entry shows can be another one.
- On Linux x64, tazuna needs glibc 2.27 or later, where it needed 2.39.

### Fixed

- `check` prints a finding in a generic function once, not once for each type the function is used at.
- A finding at a capture's hole gives the column where the capture starts.

## [0.7.2] - 2026-12-15

### Changed

- `prove`, `explore` and `search` are faster on large specs. The tables under 0.8.0 give the times. Every output line is unchanged.

## [0.7.1] - 2026-12-14

### Fixed

- The package description on Hex names the commands tazuna has. It named a test command, which tazuna does not have.

## [0.7.0] - 2026-12-13

### Changed

- tazuna is rebuilt on Gleam, Lean 4, and Z3. Lean alone defines what a spec means, and Z3 proves what holds.
- A spec is a Gleam project that depends on the Hex package `tazuna`, and `gleam run -m tazuna -- <command> <root>` runs a command on it.
- The launcher fetches the engine and z3 for your platform from the GitHub release of the package's version, and checks both, as [Commands](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/commands.md#each-run-checks-the-engine-and-z3) describes.

### Removed

- The TypeScript DSL and the npm package `@natsuzora-dev/tazuna`. The last TypeScript release is 0.6.1, at the tag `v0.6.1`.

### Migrating from 0.6.1

- Rewrite the spec in Gleam. [The README](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/README.md) shows how to start a spec, and [the todo sample](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/samples/todo/README.md) takes one through every step.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/docs/guarantees.md) lists what each line claims and what tazuna does not check.

[0.10.2]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.10.2
[0.10.1]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.10.1
[0.10.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.10.0
[0.9.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.9.0
[0.8.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.8.0
[0.7.2]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.2
[0.7.1]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.1
[0.7.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.0
