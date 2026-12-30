# Changelog

This file lists the changes a user of tazuna can see, in the form of [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
[Versions](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/README.md#versions) says what a version may break.

## [Unreleased]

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

2. Delete `--model` from `verify`, which reads nothing of the model, and delete each call of `search`, which is gone. Before and after:

   ```text
   gleam run -m tazuna -- verify my_spec traces --model model
   gleam run -m tazuna -- verify my_spec traces
   ```

3. Move your own files out of `examples/generated_runs/`, because `generate` owns the directory and empties it each time.
4. Run `check`, which now refuses values past the bounds that it let pass (`Illegal.pastBounds`). Raise `max_items`, or write a shorter value.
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
   | `Illegal.initialBounds` | The kind. | `Illegal.pastBounds`, with other fields, as shown under Changed. |

### Added

- `generate` writes 50 long runs of each service, 40 inputs each, to `examples/generated_runs/`, as inputs for the tests of your implementation. Its `Generate.written` line lists which input followed which, with what outcome, and the same `values` as `Explore.tried`. The same spec, model and seed give the same files, and `--seed` gives others.

### Changed

- **Breaking:** a model that still passes anything besides bounds and values does not compile, and tazuna prints `Build.failed`. See step 1. `tazuna.explore`, `tazuna.values`, `tazuna.values_for`, `tazuna.search`, `tazuna.budgets` and the functions that name an input, such as `tazuna.command_input`, are gone.
- **Breaking:** `values` is a list of `tazuna.ints`, `tazuna.strings`, `tazuna.dates` and `tazuna.outside_ids`, and `[]` is right for most services.
  - Without any, `explore` and `generate` try the numbers, texts, dates, outside ids and lengths of time that the service's code writes, a number also with the one below and above it. They also try the values that its data and machines hold, and a few more such as 0, 1 and `""`. The doc comment of `scope` lists them all.
  - A value that only a computation from an input gives is not found, so list that one.
  - A value you list is tried in every field of its type in every input of that service, answers from outside included.
  - Entries add up, so `ints` written twice lists the numbers of both, and `outside_ids(1)` gives three ids and not one.
  - Keep a value only if a target stays without a run once you delete it.
- **Breaking:** `advances` is gone. The clock goes to the instants that the state holds, each moved by the lengths of time that the service writes, and always to one day later.
- **Breaking:** `resource_limit` and `try_limit` are gone. They are the same for everyone now: 50,000,000 for each question to z3, and 100,000 tries for each trace. Where the ten-minute safety net on a question ends a run, use fewer `--jobs` or smaller bounds.
- **Breaking:** `verify` takes no `--model`. See step 2.
- **Breaking:** the command `search` is gone, so run `explore`. `explore` can miss a run that `search` found, such as one that needs the input 21 because a rule says `n * 2 != 42`. List such a value in the `values` of the scope: `[tazuna.ints([21])]`. No command says any more that a target has no run of up to some number of steps.
- **Breaking:** lines have other kinds and fields. See step 6. `turns` says how long `explore` looked. Before and after, with parts left out as `...`:

  ```text
  {"id":"counter/outputs/event.Added","kind":"Target.notFound","looked":[{"advances":[],"assumes":[],"maxDepth":6,"maxStates":1000,"tag":"explore"}],...}
  {"id":"counter/outputs/event.Added","kind":"Target.notFound",...,"turns":8160}
  ```

- **Breaking:** `Explore.tried` says what the inputs of a service take their values from, by the type of the field, and how many turns `explore` took. `stringLengths` lists the lengths for which it made texts, such as `"aaa"` and `"aab"` for 3. A list is empty where no input has a field of the type.

  ```text
  {"kind":"Explore.tried","scope":{"bounds":{"except":[],"maxItems":1},"model":"model"},"service":"counter","turns":160,"values":{"dates":[],"ints":[-1,0,1,2,21],"outsideIds":0,"stringLengths":[],"strings":[]}}
  ```

- **Breaking:** `check` always refuses a `machine`'s `initial`, or a caller that a `command` or a `query` lists, with more items than the bounds of the model give. See step 4.
  - Before, a longer list written in a function of the service, or a higher `bound` on a field of the same type, could let it pass. With `max_items: 1`, `initial: Box(["a", "b"])` passed where a function wrote a list of two.
  - `Illegal.pastBounds` prints one line for each value that is past the bounds and says which one it is: the initial data (by the field, where the data is of a custom type), a machine's `initial`, or a caller (by its place in what `outside` lists).
  - `maxItems` is the bound that the value is past.
  - `file`, `line` and `col` are those of the service, machine, command or query that writes the value. Before, they were those of `bounds`.
  - For a service with such a value, `check` prints only these lines. What else it refuses in that service comes out once the values are within the bounds. The other services print their lines in the same run.

  ```text
  {"col":15,"file":"src/m.gleam","kind":"Illegal.initialBounds","line":27,"model":"model","service":"watcher"}
  {"col":3,"field":["seen"],"file":"src/m.gleam","kind":"Illegal.pastBounds","line":40,"maxItems":2,"model":"model","name":"watcher","role":"data","service":"watcher"}
  ```

- `explore` looks for runs in another way. Before, it tried every input from every state, shortest runs first, up to `max_depth`. Now it goes on from the states that show something new, so it reaches runs that need many inputs. It does not try every run, so it can miss one that 0.8.0 found.

  On `test/bench/large-shop` it finds a run for 398 targets, where 0.8.0 found 320.

- `explore` first tries the runs that `examples/generated/` holds from the last run. One that still shows its target, and stays within the bounds of the model, stays the file of the target, so an edit elsewhere does not lose it. Keep the directory in your repository to have this in CI too.
- A run that `explore` writes is short, but need not be the shortest.
- `explore` writes no short run for each pair of input kinds any more. `generate` takes its place in part. A run takes what is possible at that moment, so a pair of kinds that needs a rare state may be in no run. `taken` lists what the runs took, `left` only what was tried and not taken, and a pair in neither never came up.
- `check` accepts more in the `validates` and `resolve` of a `query`: a function that a `case` or an `if` picks or that is read out of a value, such as a record's field, and a structure value, which is a value that describes a part of a spec, such as what `tazuna.bounds(...)` or `tazuna.rule(...)` returns. `prove` asks nothing of a query. `check` still refuses them everywhere else in a service: in `apply`, commands, own commands, own queries, subscriptions, `on_response` functions, machines, reactions, invariants and deadlines.
- A list written in a `query` no longer changes what `prove` says of the rest of the service. Before, a list of two in a query could give a step room for two items, so a verdict did not have to assume that the step stays within the bounds. That verdict now lists `stepsWithinBounds` under `assumes`, and it was right before too. Raise `max_items` if you want it without the assumption. After a change inside a query alone, `prove` answers from its cache.
- A run that you stop leaves nothing running.
  - Before, Ctrl-C twice, a closed terminal or a killed launcher left the engine at work to the end of the run, and a killed engine left a z3 that could go on for hours.
  - Now the engine and its z3s end at once with the launcher, and the z3s with the engine. Where nothing can do that, such as when the launcher and the engine are both killed, z3 ends itself after eleven minutes.
  - A SIGTERM to Erlang exits with 143, where it was 0. After Ctrl-C twice the exit code of `gleam run` is still 0.
- `generate`, and `explore` without `--only`, change `examples/generated_runs/` and `examples/generated/` in one go. Before, a run that was killed or met a full disk while it wrote left some files of the new run, and the earlier files were gone. Now the directory stays as it was until the new files are complete, but for a few cases that the commands page lists under "What a stopped run leaves". `explore` prints its target lines once all files are written.
- Every command reads a spec with a long chain of calls faster, such as a table written as many `|> table.insert(...)` steps. `table.from_list` is still the fastest way to write a large table.
- A command line with a flag that the command does not take gets a message that names the flag, such as `verify takes no --model`.
- `next` of `Target.undecided` names the `values` of the scope first, because a number that `open` shows and the code does not write may be all that `explore` lacks.
- When the disk is full, `explore`, `prove` and `generate` print `System.error` and exit 3. Before, a small file could be left empty with no error.

### Fixed

- `explore` ended in `Internal.error` for lack of memory where a model asks for very many `outside_ids`, such as a billion.
- `check`, `prove`, `explore` and `generate` ended in `Internal.error` on a spec that lists no service. Now every command prints `Usage.arguments` and exits 3, as there is nothing to judge.
- Three things that Gleam accepts ended in `Internal.error`, and `check` now reads them:
  - `label:` where the name is a function or a constant of the module, as in `tazuna.service(..., apply:, ...)`. Only a variable worked.
  - alternatives such as `Ok(n) | Error(n)` on a value whose type Gleam infers from that very pattern.
  - a definition written once with `@target(erlang)` and once with `@target(javascript)`. tazuna reads what Gleam builds for Erlang.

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
- The launcher fetches the engine and z3 for your platform from the GitHub release of the package's version, and checks both, as [Commands](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/commands.md#each-run-checks-the-engine-and-z3) describes.

### Removed

- The TypeScript DSL and the npm package `@natsuzora-dev/tazuna`. The last TypeScript release is 0.6.1, at the tag `v0.6.1`.

### Migrating from 0.6.1

- Rewrite the spec in Gleam. [The README](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/README.md) shows how to start a spec, and [the todo sample](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/samples/todo/README.md) takes one through every step.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/guarantees.md) lists what each line claims and what tazuna does not check.

[0.8.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.8.0
[0.7.2]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.2
[0.7.1]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.1
[0.7.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.0
