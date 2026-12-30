<p align="center"><img src="docs/logo/logo.svg" alt="tazuna logo" width="128"></p>

# tazuna

tazuna checks the design of a service, and then whether your program follows it.
You describe the service in Gleam: its commands and queries, the events that change its data, its timers, and what must always hold (invariants) or happen in time (deadlines).
This is the spec.

## What tazuna answers

**Does what I promise always hold?**
`prove` shows it for runs of any length, or leaves it undecided.
A run is a series of steps from the start, and a step is one input and all that it causes.
`prove` uses a proof by induction and the Z3 solver, not tests.
The proof stays within the bounds, the most items a collection may hold, which your spec's model sets.

**If not, how does it break?**
`explore` looks for a run that breaks it, and prints that run as a file of inputs and outputs.
It tries many runs but not all, so finding none shows nothing.

**Does my program do what the spec says?**
Your tests feed your program the inputs that `explore` and `generate` write.
The program's log of what it did is a trace, and `verify` compares each trace with the spec.
The other pages call your program the implementation.

Lean 4, a language with machine-checked proofs, defines what a spec means, and what a verdict claims is a theorem there.

tazuna checks each service alone, says nothing about speed or load, and judges only what a trace holds.
See [its limits](docs/guarantees.md#limits).

## Get started

<!-- scripts/toolchain: requirements -->
You need Gleam 1.19.2 or later and Erlang/OTP 28 or later.
Every release covers five platforms, on each of which its engine and z3 gave the same answers as on Linux x64: macOS arm64 and x64 (macOS 13.3 or later), Linux x64 (glibc 2.27 or later), Linux arm64 (glibc 2.38 or later), and Windows x64.
<!-- scripts/toolchain: end -->

<!-- scripts/check-get-started runs the blocks between these comments in CI and compares the json blocks with what they print. -->
<!-- get-started -->

A spec lives in a Gleam project that depends on tazuna:

```sh
gleam new my_spec
cd my_spec
gleam add tazuna
```

The first spec is a counter to which a user adds positive amounts, so it is never negative.
Replace `src/my_spec.gleam` with this:

```gleam
//// A counter that users raise by a positive amount.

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
  tazuna.model([
    tazuna.scope(
      service: counter(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      values: [],
    ),
  ])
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

`spec()` returns what the service means: its data is a count, which the event `Added` changes.
A `User` sends the command `add`, named by the function that defines it, and the invariant is the promise.
`model()` says how far `prove` and `explore` look, here at most one item in a collection.
The empty lists are parts of a service that this counter does not have, such as machines, which hold timers, and reactions.

`check` reads the spec and refuses one that breaks a rule of the language.
It prints one line for each service it accepts:

```sh
gleam run -m tazuna -- check my_spec
```

```json
{"kind":"Check.passed","service":"counter"}
```

Your first command fetches tazuna's engine and z3 for your platform from the GitHub release of this version.
[The command reference](docs/commands.md#each-run-checks-the-engine-and-z3) says how tazuna makes sure that it runs exactly those files.

Now prove the invariant, with `--model model` to select the model that `model()` returns.

```sh
gleam run -m tazuna -- prove my_spec --model model
```

`prove` prints one line for each target.
A target is a property, such as an invariant, or an output kind.
An output kind is one kind of thing that the service can answer or send, such as `add` accepted, the event `Added` or a request to a mailer.
The invariant's line:

```json
{"assumes":[{"checkedBy":"verify","tag":"idsShownBeforeUse"}],"id":"counter/properties/invariant.the_count_is_never_negative","kind":"Target.holds","scope":{"bounds":{"except":[],"maxItems":1},"model":"model"},"service":"counter","target":{"rule":"the_count_is_never_negative","tag":"invariant"}}
```

`Target.holds` says that no run within the model's bounds breaks the invariant.
`assumes` lists what this verdict rests on: ids that the service makes are used only after a line has shown them.

`prove` shows the invariant by two facts:

- The starting data keeps it, or `check` would have refused the spec.
- Every kind of step keeps it, from any state that keeps it. Here the kinds of step are a request for `add` and a clock line, which moves time on.

So no number of steps can break it.

The other lines are about output kinds, such as `counter/outputs/command.add/accepted`.
They read `Target.notFound`, since `prove` looks for no run, but `explore` writes one for each kind it reaches.

<!-- /get-started -->

## Which command to run

Every command starts with `gleam run -m tazuna --`, prints JSON lines, and exits with the code of its worst line.
For the counter, `<root>` is `my_spec` and `<name>` is `model`.
An example is a trace you write by hand to show what a service must do.

| Command, in the usual order | What it is for |
| --- | --- |
| `check <root>` | Are the spec and its models well formed? Run it after each edit. |
| `verify <root> examples/<dir>` | Do your examples match the spec? Nothing has to be proved first. |
| `prove <root> --model <name>` | Which properties hold at any run length, and which output kinds can no run show? |
| `explore <root> --model <name>` | For each target that `prove` did not settle for runs of any length, is there a run that breaks or reaches it? It writes those runs to `examples/generated/`. |
| `generate <root> --model <name>` | Writes 50 long runs of each service, 40 inputs each, to `examples/generated_runs/`, and judges nothing. |
| Your own tests | They record your program's traces from those inputs. |
| `verify <root> <traces-dir>` | Does each trace match the spec, step by step? |

`explore` runs `prove` first and prints its verdicts too.

What a kind of line means, and what to do next:

```sh
gleam run -m tazuna -- explain <kind>
```

## Where to read on

- [Todo tutorial](samples/todo/README.md): start here. One small spec, every command.
- [Concepts](docs/concepts.md): before your own spec. What a service, step and state are, and why the rules are so.
- [Shop sample](samples/shop/README.md): how to decide what to fix from four lines that a larger spec and its implementation printed.
- [Traces](docs/traces.md): the trace format, and what your program must record.
- [Web recorder](samples/shop/web/README.md): code that writes traces, in a real web app.
- [Commands](docs/commands.md): each command, its flags, files and exit codes.
- [Guarantees](docs/guarantees.md): what each verdict claims and rests on, and what tazuna does not check.
- [HexDocs](https://hexdocs.pm/tazuna/): the language, function by function.

## Use it with a coding agent

A spec project holds a skill for coding agents at `build/packages/tazuna/priv/skills/tazuna/SKILL.md`.
Copy it to your agent's skills directory, and it gives the order of work and what to do on each line.

## Versions

The package version covers the language, the commands and flags, the kinds of line and their fields, the exit codes, and the target ids that `--only` matches.
Before 1.0, a minor version may break any of these, but a patch version breaks none.

[A trace has a format number of its own](docs/traces.md#a-trace-is-a-header-then-in-and-out-lines).
[The changelog](gleam/CHANGELOG.md) lists the changes of each version.
