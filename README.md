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

<!-- scripts/check-readme runs what stands between these comments, and compares each json block with what was printed. -->
<!-- run -->

A spec lives in a Gleam project that depends on tazuna:

```sh
gleam new my_spec
cd my_spec
gleam add tazuna
```

The first spec counts free seats.
Replace `src/my_spec.gleam` with this:

```gleam
//// Counts the free seats of a room with two. Each visitor takes one.

import tazuna

pub type Data {
  Data(free: Int)
}

pub type Event {
  Taken
}

pub type Refusal {
  SoldOut
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [seats()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 1, except: [], values: [])
}

fn seats() -> tazuna.Service {
  tazuna.service(
    "seats",
    start: Data(free: 2),
    apply: fn(data: Data, event: Event) {
      case event {
        Taken -> Data(free: data.free - 1)
      }
    },
    inputs: [take()],
    outputs: [],
    always: [free_is_never_negative()],
    deadlines: [],
    own_deadlines: [],
  )
}

fn take() -> tazuna.Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: tazuna.Ask(Nil, Nil)) { True },
    requires: [],
    events: fn(data: Data, _ask, _step) {
      case data.free >= 0 {
        True -> Ok([Taken])
        False -> Error(SoldOut)
      }
    },
    ensures: [],
  )
}

fn free_is_never_negative() -> tazuna.Rule(
  fn(Data, tazuna.OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, _past) { data.free >= 0 })
}
```

`Data` is what the service keeps, and `apply` says how an event changes it.
A visitor asks with the command `take`, which gives an event or refuses.
`always` holds what must be true after each step: the count is never negative.

`check` says whether the spec can be read:

```sh
gleam run -m tazuna -- check my_spec
```

```json
{"kind":"Check.passed","root":"my_spec","services":["seats"],"externals":[],"models":["small"]}
```

Your first command fetches tazuna's engine and z3 for your platform from the GitHub release of this version.
[The command reference](docs/commands.md#each-run-checks-the-engine-and-z3) says how tazuna makes sure that it runs exactly those files.

`explore` looks for a run that breaks a rule, and finds one:

<!-- exits 1 -->
```sh
gleam run -m tazuna -- explore my_spec --model small
```

```json
{"kind":"Rule.violated","rule":"seats.always.free_is_never_negative","trace":"examples/generated/seats.always.free_is_never_negative.jsonl","lastStep":{"state":{"now":0,"data":{"Data":{"free":0}},"sent":{},"events":[{"id":"event1","at":0,"value":{"Taken":{}}},{"id":"event2","at":0,"value":{"Taken":{}}}]},"input":{"in":"command","name":"take","id":"ask3","caller":null,"payload":null},"outputs":[{"out":"response","outcome":"accepted","to":"ask3"},{"out":"event","value":{"Taken":{}}}],"dataAfter":{"Data":{"free":-1}}}}
```

No seat is free (`state`), a visitor takes one, and then -1 are free (`dataAfter`).
`take` must ask for more than 0 free seats:

```diff
-      case data.free >= 0 {
+      case data.free > 0 {
```

`prove` shows that the rule holds now, however many visitors come:

```sh
gleam run -m tazuna -- prove my_spec
```

```json
{"kind":"Rule.holds","rule":"seats.always.free_is_never_negative"}
```

<!-- /run -->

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
