<p align="center"><img src="docs/logo/logo.svg" alt="tazuna logo" width="128"></p>

# tazuna

tazuna checks a spec of a service against itself and against the service's implementation.
You write the spec in Gleam: the commands and queries a service takes, the events that change its data, its timers, and the invariants and deadlines it promises.
Lean 4 defines what a spec means, the Z3 solver proves what holds, and `explain` names the Lean theorems behind each kind of verdict.

The same spec is the test oracle for the implementation.
tazuna writes test inputs that aim at every kind of output the spec can give, and `verify` compares the implementation's log of those runs with what the spec says.

## The commands

| Command | Reports |
| --- | --- |
| `check` | the structure of the spec |
| `prove` | what holds in every state within the model's bounds, by induction over one step |
| `explore` | runs that break what `prove` left open, by a breadth-first search, and test inputs for an implementation |
| `search` | the same for what `explore` left open, by the solver's search over runs up to a length |
| `verify` | whether an implementation's log matches the spec |
| `explain` | what one kind of output line means, what to do next, its exit code and the theorems behind it |

Each command prints JSON lines, one finding per line, and exits with the code of its worst line.
[Guarantees](docs/guarantees.md) states what a line claims and what it rests on.

## Get started

<!-- scripts/toolchain: requirements -->
You need Gleam 1.19.2 or later and Erlang/OTP 28 or later.
Every release covers five platforms, on each of which its engine and z3 gave the same answers as on Linux x64: macOS arm64 and x64 (macOS 13.3 or later), Linux x64 (glibc 2.39 or later), Linux arm64 (glibc 2.38 or later), and Windows x64.
<!-- scripts/toolchain: end -->

<!-- scripts/check-get-started runs the blocks between these comments in CI and compares the json blocks with what they print. -->
<!-- get-started -->
A spec is a Gleam project that depends on tazuna:

```sh
gleam new my_spec
cd my_spec
gleam add tazuna
```

Replace the contents of `src/my_spec.gleam` with this spec of a counter.
A user adds a positive amount to the counter, so its count is never negative:

```gleam
//// A counter that users raise by a positive amount.

import gleam/option
import tazuna

pub type Data {
  Data(count: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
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
          max_depth: 3,
          max_states: 100,
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: [],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(count: 0),
    apply: fn(ctx: tazuna.ApplyContext(Data), event) {
      case event {
        Added(amount) -> Data(count: ctx.data.count + amount)
      }
    },
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("the_count_is_never_negative", fn(data: Data) {
        data.count >= 0
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn add() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("the_amount_is_positive", fn(amount) { amount > 0 }),
    ],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload)])
    },
    ensures: [],
  )
}
```

`spec()` says what the service means: its data, the event `Added` that changes it, the command `add` that a `User` sends, named by the function that defines it, and the invariant `the_count_is_never_negative`.
`model()` says how far `prove`, `explore`, `search` and `verify` look.

Check the structure of the spec:

```sh
gleam run -m tazuna -- check my_spec
```

On its first run, the launcher fetches the engine and z3 for your platform from the GitHub release of its version.
On every run, the launcher refuses an engine whose SHA-256 differs from the one the package pins, and the engine refuses a z3 that is not one of the official builds it holds the SHA-256 of.
`check` prints one line for the service:

```json
{"kind":"Check.passed","service":"counter"}
```

Prove the invariant:

```sh
gleam run -m tazuna -- prove my_spec --model model
```

`prove` checks that each kind of step, a run of `add` and a clock line, keeps the invariant from any state that keeps it; `check` already refused initial data that breaks it.
The run ends with one line per target, here the invariant:

```json
{"assumes":[{"checkedBy":"verify","tag":"idsShownBeforeUse"}],"id":"counter/properties/invariant.the_count_is_never_negative","kind":"Target.holds","scope":{"bounds":{"except":[],"maxItems":1},"model":"model"},"service":"counter","target":{"rule":"the_count_is_never_negative","tag":"invariant"}}
```

`Target.holds` says that no run of the counter within the model's bounds breaks the invariant, on the assumption its `assumes` lists: ids the service makes are used only after a line has shown them.
The output kinds, such as `counter/outputs/command.add/accepted`, read `Target.notFound`: `prove` alone looks for no run, and `explore` and `search` write runs that reach them.
<!-- /get-started -->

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

The package version covers everything you write against or read from tazuna: the DSL, the commands and flags, the kinds of output line and their fields, the exit codes and the `--only` keys.
Before 1.0, a minor version may break any of them, and a patch version breaks none.
The launcher, the engine and the IR between them are one release: the launcher runs only an engine that prints its version, and the engine reads only an IR its launcher stamped with that version.
The engine runs only the z3 beside it, and only an official build of the Z3 release it was checked with, whose SHA-256 it holds; it refuses any other with a `System.error` line.

A trace has its own format number, the `format` key of its header, because recorders and committed traces outlive a release.
The number moves only when a trace in the format would read differently, so every trace an earlier release with the same number wrote or verified still verifies.
A trace whose header names another number gets `Verify.malformed` with cause `otherFormat`.

The answer cache has no version: each answer is keyed by the engine, the Z3 build and the question, so another release's answers are never found.
0.7.0 rebuilds tazuna on Gleam and Lean.
The last TypeScript release is 0.6.1, at the tag `v0.6.1`.
