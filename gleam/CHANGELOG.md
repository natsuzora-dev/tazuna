# Changelog

This file lists the changes a user of tazuna can see, in the form of [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
[Versions](https://github.com/natsuzora-dev/tazuna/blob/v0.9.0/README.md#versions) says what a version may break.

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

[0.9.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.9.0
[0.8.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.8.0
[0.7.2]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.2
[0.7.1]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.1
[0.7.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.0
