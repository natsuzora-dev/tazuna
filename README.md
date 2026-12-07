<p align="center"><img src="docs/logo/logo.svg" alt="tazuna logo" width="128"></p>

# tazuna

tazuna checks a spec of a service against itself and against the service's implementation.
You write the spec in Gleam: the commands and queries a service takes, the events that change its records, its timers, and the invariants and deadlines it promises.
Lean 4 defines what a spec means, the Z3 solver proves what holds, and `explain` names the Lean theorems behind each kind of verdict.

The same spec is the test oracle for the implementation.
tazuna writes test inputs that aim at every kind of output the spec can give, and `verify` compares the implementation's log of those runs with what the spec says.

## The commands

| Command | Reports |
| --- | --- |
| `check` | the structure of the spec |
| `test` | each scenario's run against its snapshot |
| `prove` | what holds in every state within the model's bounds, by induction over one step |
| `explore` | runs that break what `prove` left open, by a breadth-first search, and test inputs for an implementation |
| `search` | the same for what `explore` left open, by the solver's search over runs up to a length |
| `verify` | whether an implementation's log matches the spec |
| `explain` | what one kind of output line means, what to do next, its exit code and the theorems behind it |

Each command prints JSON lines, one finding per line, and exits with the code of its worst line.
[Guarantees](docs/guarantees.md) states what a line claims and what it rests on.

## Install

You need Gleam 1.19.2 or later and Erlang/OTP 26 or later.
A spec is a Gleam project that depends on tazuna:

```sh
gleam new my_spec
cd my_spec
gleam add tazuna
gleam run -m tazuna -- check my_spec
```

On its first run, the launcher fetches the engine and z3 for your platform from the GitHub release of its version.
On every run, it refuses a file whose SHA-256 differs from the one the package pins.
Every release covers five platforms, on each of which its engine and z3 gave the same answers as on Linux x64: Linux x64 (glibc 2.39 or later), Linux arm64 (glibc 2.38 or later), macOS x64 and arm64 (macOS 13.3 or later), and Windows x64.

## Learn tazuna

1. [The todo sample](samples/todo/README.md) takes one small spec through every command and verifies an implementation's log.
2. [The shop sample](samples/shop/README.md) is three services and a web app, with what each command found while the spec was written.
3. [Concepts](docs/concepts.md) explains the model a spec describes and why its rules are what they are.
4. [Traces](docs/traces.md) is the format an implementation's log must have for `verify`.

The doc comments of `tazuna` and its modules say what each DSL function means.

## What 0.7.0 does not check

0.7.0 checks each service alone.
It does not check that what one service publishes matches what another service expects.
[Limits](docs/guarantees.md#limits) lists every limit and what is planned for each.

## Versions

Before 1.0, a minor version may break the DSL.
0.7.0 rebuilds tazuna on Gleam and Lean.
The last TypeScript release is 0.6.1, at the tag `v0.6.1`.
