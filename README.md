<p align="center"><img src="docs/logo/logo.svg" alt="tazuna logo" width="128"></p>

# tazuna

tazuna checks the design of your services, and then whether your program follows it.
You write the design in Gleam. This is the spec.

## What you write

- A service: the data it keeps, what it reacts to (commands, queries, messages, timers), and the events that change the data.
- An external: a company or a system outside, such as a mail provider. You write what you count on from it.
- Rules: what must always be true, what a service promises about the messages it sends, and what must be done by a certain time.

## What tazuna answers

**Do my rules always hold?**
`prove` answers for each rule: it holds, it holds as long as some other rules do, or `prove` could not decide.
`holds` means that no run breaks the rule: however long it is, however much data there is, and in whatever order messages arrive.
A run is what happens from the start, one step after another.
It holds as long as externals keep their promises and deadlines, and messages and timers come no later than the spec says.

**If not, how does it break?**
`explore` looks for a run that breaks the rule, and writes that run down.
It tries many runs but not all, so finding none shows nothing.
Some mistakes show only when several values meet just so.
`explore` finds such a mistake only by luck.

**Does my program do what the spec says?**
Your program writes a log of what it did, called a trace.
`verify` compares each trace with the spec.
Your tests can feed the program the inputs that `explore` and `generate` write.

## Does it fit you?

tazuna fits services that keep data, react to commands, messages and timers, and have rules that must not break.
It matters most where several services or an external rely on each other, and a message can come late or twice.
Your program can be in any language that can write a trace.

tazuna does not see these:

- A rule that nobody wrote. Runs from `explore` and examples that you write by hand help you find it.
- Speed and load.
- What a trace does not hold.

Parts of the answers are trusted and not proved: the solver z3, and that tazuna reads your Gleam as Gleam runs it.
See [its limits](docs/guarantees.md#limits).

## Get started

tazuna's checks are done by a program of its own, the engine, which uses z3.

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

The first spec counts the free seats of a room with two.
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
The rule under `always` must hold after each step: the count is never negative.

`check` says whether the spec can be read:

```sh
gleam run -m tazuna -- check my_spec
```

```json
{"kind":"Check.passed","root":"my_spec","services":["seats"],"externals":[],"models":["small"]}
```

The first command also fetches tazuna's engine and z3 for your platform from the GitHub release of this version.
[The command reference](docs/commands.md#how-the-engine-and-z3-are-checked) says how tazuna makes sure that it runs exactly those files.

`explore` looks for a run that breaks a rule.
`--model small` names the function `small`, which says how far to look.

<!-- exits 1 -->
```sh
gleam run -m tazuna -- explore my_spec --model small
```

```json
{"kind":"Rule.violated","rule":"seats.always.free_is_never_negative","trace":"examples/generated/seats.always.free_is_never_negative.jsonl","lastStep":{"state":{"now":0,"data":{"Data":{"free":0}},"sent":{},"events":[{"id":"event1","at":0,"value":{"Taken":{}}},{"id":"event2","at":0,"value":{"Taken":{}}}]},"input":{"in":"command","name":"take","id":"ask3","caller":null,"payload":null},"outputs":[{"out":"response","outcome":"accepted","to":"ask3"},{"out":"event","value":{"Taken":{}}}],"dataAfter":{"Data":{"free":-1}}}}
```

No seat is free (`state`), a visitor takes one, and then -1 seats are free (`dataAfter`).
So `take` must ask for more than 0 free seats:

```diff
-      case data.free >= 0 {
+      case data.free > 0 {
```

`prove` now shows that the rule holds, however many visitors come:

```sh
gleam run -m tazuna -- prove my_spec
```

```json
{"kind":"Rule.holds","rule":"seats.always.free_is_never_negative"}
```

<!-- /run -->

## Which command to run

Every command starts with `gleam run -m tazuna --`.
It prints one JSON object on each line, and its exit code is that of the worst line.
`<root>` is the module that has `spec()`, here `my_spec`.
`<name>` is a function that returns a model, here `small`.

| When | Command | What it answers |
| --- | --- | --- |
| After each edit of the spec | `check <root>` | Can the spec be read? |
| When you have written examples: runs, by hand, of what a service must do | `verify <root> examples/<dir>` | Does the spec do what the examples say? |
| Then | `prove <root>` | Does each rule hold? |
| When a rule is not settled, or you want test inputs | `explore <root> --model <name>` | Is there a run that breaks it? It runs `prove` first and prints its lines too, and writes runs to `examples/generated/`. |
| When you test your program | `generate <root> --model <name>` | Nothing. It writes long runs to `examples/generated_runs/`. |
| After your tests recorded traces | `verify <root> <traces-dir>` | Does each trace match the spec? |

To learn what a line means and what to do next:

```sh
gleam run -m tazuna -- explain <kind>
```

## Where to read on

- [Todo tutorial](samples/todo/README.md): start here. One small spec, every command.
- [Concepts](docs/concepts.md): before you write your own spec. The parts and how they fit.
- [Shop sample](samples/shop/README.md): several services that rely on each other's promises.
- [Traces](docs/traces.md): the trace format, and what your program must record.
- [Web recorder](samples/shop/web/README.md): code that writes traces, in a web app.
- [Commands](docs/commands.md): each command, its flags, files and exit codes.
- [Guarantees](docs/guarantees.md): what each answer claims and rests on.
- [HexDocs](https://hexdocs.pm/tazuna/): the language, function by function.

## Use it with a coding agent

A spec project holds a skill for coding agents at `build/packages/tazuna/priv/skills/tazuna/SKILL.md`.
Copy it to your agent's skills directory.
It gives the order of work and what to do on each line.

## Versions

The package version covers the language, the commands and flags, the kinds of line and their fields, the exit codes, and the names that `--only` takes.
Before 1.0, a minor version may break any of these, but a patch version breaks none.

[A trace has a format number of its own](docs/traces.md).
[The changelog](gleam/CHANGELOG.md) lists the changes of each version.
