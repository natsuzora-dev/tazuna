# Changelog

This file lists the changes a user of tazuna can see, in the form of [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
[Versions](https://github.com/natsuzora-dev/tazuna/blob/v0.7.2/README.md#versions) says what a version may break.

## [Unreleased]

### Added

- `Verify.passed` and `Verify.differs` lines list `traceFaithful` in `assumes`: the trace holds every input the implementation received, in order, and each line is true to what crossed the service's boundary.

### Changed

- `prove`, `explore` and `search` write a handler of a service once in a question, as a function the question calls, instead of writing its body out at each use. The questions' text changes, so the answers an earlier version kept are asked again, and where the solver shows a state that is not inductive (`open`) or counts its questions (`spent`), it may give a different one. Verdicts are unchanged. `check` reports a construct the solver has no terms for in every handler, whether or not a question uses the handler, once for the spec, and its `Restricted` line's `message` no longer names a model or a step. Where a handler's parts do not depend on each other, such as the arguments of a call or the clauses of a `case`, `check` reports such a construct in each part, not only in the first.
- `prove`, `explore` and `search` read the events, rejections, requests, next machine state, machine instances, timers, deadline times, wrapped events and query results a handler returns from the handler's own branches, so a question no longer leaves the solver to find out which variant each of them is, and asks nothing about an event, rejection or request the branches cannot return. A handler called at a value of known variant, such as `apply` at such an event, is written as that variant's own function. On large specs the solver answers questions it left unknown, so a target that was `Target.undecided` can now hold or show a counterexample; where the solver shows a state that is not inductive (`open`) or counts its questions (`spent`), it may give a different one.
- `stateDurable` says that the run starts in the spec's initial state as well, with no data from before the trace. A verdict always rested on it, and no line said so.
- The `~` digest that tells apart types of one name, and the digest that tells apart responses of one name, read a declared type by its module, name and declaration, so namesakes in different modules always print apart.
- The solver is Z3 5.4.2, up from 5.4.1. It takes less time on a question that holds strings, so `prove` from an empty cache is faster on a large spec. The answers an earlier version kept are asked again, and an example that a line shows can be another one.
- On Linux x64 the release needs glibc 2.27 or later, where it needed 2.39.

## [0.7.2] - 2026-12-15

### Changed

- `prove`, `explore` and `search` are faster on large specs: their time now grows in proportion to the number of services and commands. On the shop bench, `prove` from a full answer cache takes 5.7 s instead of 57.6 s, and `explore` 35.7 s instead of 91.5 s. Every output line is unchanged.

## [0.7.1] - 2026-12-14

### Fixed

- The package description on Hex names the commands tazuna has. It named a test command, which tazuna does not have.

## [0.7.0] - 2026-12-13

### Changed

- tazuna is rebuilt on Gleam, Lean 4, and Z3. Lean alone defines what a spec means, and Z3 proves what holds.
- A spec is a Gleam project that depends on the Hex package `tazuna`, and `gleam run -m tazuna -- <command> <root>` runs a command on it.
- The launcher fetches the engine and z3 for your platform from the GitHub release of the package's version, and checks both, as [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.7.2/docs/guarantees.md#each-run-checks-the-engine-and-z3) describes.

### Removed

- The TypeScript DSL and the npm package `@natsuzora-dev/tazuna`. The last TypeScript release is 0.6.1, at the tag `v0.6.1`.

### Migrating from 0.6.1

- Rewrite the spec in Gleam. [The README](https://github.com/natsuzora-dev/tazuna/blob/v0.7.2/README.md) shows how to start a spec, and [the todo sample](https://github.com/natsuzora-dev/tazuna/blob/v0.7.2/samples/todo/README.md) takes one through every step.
- [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.7.2/docs/guarantees.md) lists what each line claims and what tazuna does not check.

[0.7.2]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.2
[0.7.1]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.1
[0.7.0]: https://github.com/natsuzora-dev/tazuna/releases/tag/v0.7.0
