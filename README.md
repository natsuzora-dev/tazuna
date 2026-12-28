<p align="center"><img src="docs/logo/logo.svg" alt="tazuna logo" width="128"></p>

# tazuna

tazuna checks a spec of a service against itself and against the service's implementation.
You write the spec in Gleam: the commands and queries the service takes, the events that change its data, its timers, and the invariants and deadlines it promises.
Lean 4 defines what a spec means, and the Z3 solver proves what holds.
The same spec is the test oracle for the implementation.
tazuna writes a test input for each output kind that a run of the spec reaches, and long runs that mix the inputs, and `verify` compares the implementation's log of those runs with the spec.

## Get started

<!-- scripts/toolchain: requirements -->
You need Gleam 1.19.2 or later and Erlang/OTP 28 or later.
Every release covers five platforms, on each of which its engine and z3 gave the same answers as on Linux x64: macOS arm64 and x64 (macOS 13.3 or later), Linux x64 (glibc 2.27 or later), Linux arm64 (glibc 2.38 or later), and Windows x64.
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

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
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
`model()` says how far `prove`, `explore` and `search` look, and how many tries `verify` makes.

Check the structure of the spec:

```sh
gleam run -m tazuna -- check my_spec
```

On its first run, tazuna fetches its engine and z3 for your platform from the GitHub release of the package's version.
[Each run checks the engine and z3](docs/guarantees.md#each-run-checks-the-engine-and-z3) says how tazuna makes sure it runs exactly those.
`check` prints one line for the service:

```json
{"kind":"Check.passed","service":"counter"}
```

Prove the invariant:

```sh
gleam run -m tazuna -- prove my_spec --model model
```

`prove` checks that each kind of step, a run of `add` and a clock line, keeps the invariant from any state that keeps it.
`check` already refused initial data that breaks it.
The run prints one line per target. This is the invariant's line:

```json
{"assumes":[{"checkedBy":"verify","tag":"idsShownBeforeUse"}],"id":"counter/properties/invariant.the_count_is_never_negative","kind":"Target.holds","scope":{"bounds":{"except":[],"maxItems":1},"model":"model"},"service":"counter","target":{"rule":"the_count_is_never_negative","tag":"invariant"}}
```

`Target.holds` says that no run of the counter within the model's bounds breaks the invariant, on the assumption its `assumes` lists: ids the service makes are used only after a line has shown them.
The output kinds, such as `counter/outputs/command.add/accepted`, read `Target.notFound`: `prove` alone looks for no run, and `explore` and `search` write runs that reach them.
<!-- /get-started -->

## The workflow

You write the spec and a model, then run the commands in this order.
Each command prints JSON lines, one finding per line, and exits with the code of its worst line.

| Step | Command | What tazuna checks |
| --- | --- | --- |
| 1. check | `check <root>` | The spec and its models break no rule. |
| 2. verify the examples | `verify <root> examples/<dir> --model <name>` | Each example that you wrote by hand matches the spec, step by step. You can run it before you prove anything. |
| 3. prove | `prove <root> --model <name>` | Whether each property holds, and which output kinds no run can show, at any run length, by induction over one step. |
| 4. explore | `explore <root> --model <name>` | For each target that `prove` did not settle, a run that breaks it or reaches it, among the runs `explore` tries breadth first. |
| 5. search | `search <root> --model <name>` | For each target `explore` found no run for, such a run up to the model's step count. |
| 6. Write long runs for the implementation | `generate <root> --model <name>` | Nothing. It writes 50 long runs of each service, 40 inputs each, to feed to the implementation. |
| 7. Run the implementation's tests | your test command | Nothing. The tests feed the inputs in `examples/generated/` and `examples/generated_runs/` to the implementation, and a recorder writes its traces. |
| 8. verify the traces | `verify <root> <traces-dir> --model <name>` | Each trace matches the spec, step by step. |

Each command starts with `gleam run -m tazuna --`.
`explore` runs `prove` first, and `search` runs both. `generate` runs only `check`, so you can run it at any time.
`gleam run -m tazuna -- explain <kind>` says what a kind of line means and what to do next.

## Learn more

1. [The todo sample](samples/todo/README.md) is a tutorial. It takes one small spec through every step.
2. [The shop sample](samples/shop/README.md) shows how to read four lines that a larger spec and its implementation printed, and how each was fixed.
3. [The shop's web implementation](samples/shop/web/README.md) shows how to write a recorder for `verify`.
4. [Concepts](docs/concepts.md) explains the model a spec describes and why its rules are what they are.
5. [Guarantees](docs/guarantees.md) states what each line claims, what it rests on, and what tazuna does not check.
6. [Traces](docs/traces.md) is the reference for the log format that `verify` reads and that `explore`, `search` and `generate` write.

The doc comments of `tazuna` and its modules, on [HexDocs](https://hexdocs.pm/tazuna/), are the reference for the DSL, and `explain` is the reference for every kind of line.
The package also ships a skill for coding agents, which a spec project holds at `build/packages/tazuna/priv/skills/tazuna/SKILL.md`: copy it into your agent's skills directory, and it tells the agent the order of work and what to do on each line.

## Versions

The package version covers everything you write against or read from tazuna: the DSL, the commands and flags, the kinds of output line and their fields, the exit codes, and the target ids that `--only` matches.
Before 1.0, a minor version may break any of them, and a patch version breaks none.
A trace has its own format number, which [Traces](docs/traces.md#a-trace-is-a-header-then-in-and-out-lines) describes.
[The changelog](gleam/CHANGELOG.md) lists the changes in each version.
