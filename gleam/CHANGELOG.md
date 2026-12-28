# Changelog

This file lists the changes a user of tazuna can see, in the form of [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
[Versions](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/README.md#versions) says what a version may break.

## [Unreleased]

### Added

- `generate` writes 50 long runs of each service, 40 inputs each, to `examples/generated_runs/`, as inputs for your implementation's tests. Its `Generate.written` line lists which input followed which, with what outcome. The same spec, model and seed give the same files; `--seed` gives others.

### Changed

- `explore` looks for runs in another way. Before, it tried every input from every state, shortest runs first, up to `max_depth`. Now it goes on from the states that show something new, so it reaches runs that need many inputs. On `test/bench/large-shop` it finds a run for 401 targets, where 0.8.0 found 320, in a fifth of the time. On none of the 35 specs we compared does it lose a target that 0.8.0 found. It does not try every run, so it can miss one on yours.
- `explore` first tries the runs that `examples/generated/` holds from the last run. One that still shows its target stays the target's example, so an edit elsewhere does not lose it. Keep the directory in your repository to have this in CI too.
- **Breaking:** `tazuna.explore` takes only `advances`, `values` and `except`. How deep to look and how many states to keep are no settings any more. A model that still passes them does not compile: `gleam build` says `Incorrect arity` at the call, and tazuna prints `Build.failed`. Delete these two lines from each scope:

  ```gleam
  max_depth: 6,
  max_states: 1000,
  ```

- **Breaking:** `Explore.coverage` has no `coverage` object and no `assumes`. Its `values` are under `scope`, and `turns` counts how far explore looked. The depth, the reason it stopped, the uncovered times and the pairs of input kinds are gone. In `looked`, explore's entry holds only `turns`.
- An example that `explore` writes is short, but need not be the shortest. Some examples change with this version. Run `explore` or `search` once and commit what it writes.
- `explore` writes no short run for each pair of input kinds any more.
- `generate` takes their place in part. A run takes what is possible at that moment, so a pair of kinds that needs a rare state may be in no run. `taken` lists what the runs took, and `left` only what was tried and not taken. A pair in neither never came up. Another `--seed` gives other runs.
- `explore` and `search` without `--only` delete the old `pairs/` directories in `examples/generated/`. With `--only` they leave them, so delete them yourself, or your tests go on reading them.
- tazuna owns `examples/generated_runs/` and empties it on each `generate`. Move your own files if you have any there.
- When the disk is full, `explore`, `search`, `prove` and `generate` print `System.error` and exit 3. Before, a small file could be left empty with no error.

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
- The launcher fetches the engine and z3 for your platform from the GitHub release of the package's version, and checks both, as [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/guarantees.md#each-run-checks-the-engine-and-z3) describes.

### Removed

- The TypeScript DSL and the npm package `@natsuzora-dev/tazuna`. The last TypeScript release is 0.6.1, at the tag `v0.6.1`.

### Migrating from 0.6.1

- Rewrite the spec in Gleam. [The README](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/README.md) shows how to start a spec, and [the todo sample](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/samples/todo/README.md) takes one through every step.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.8.0/docs/guarantees.md) lists what each line claims and what tazuna does not check.

[0.8.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.8.0
[0.7.2]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.2
[0.7.1]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.1
[0.7.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.0
