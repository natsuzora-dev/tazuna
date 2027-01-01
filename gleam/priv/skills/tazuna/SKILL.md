---
name: tazuna
description: Write a tazuna spec of a service in Gleam, run tazuna's commands on it, and act on each line they print. Use when a Gleam project depends on tazuna, or when asked to specify a service, prove or explore a spec, verify an implementation's log, or fix a line tazuna printed.
---

# tazuna

This skill gives the order of work on a spec, the order of the commands, and what never to do.
When you need more, read the source below instead of guessing:

| Source | What it answers |
| --- | --- |
| [Concepts](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/docs/concepts.md) | The parts of a spec, how they fit, and which rule to write. |
| [Todo tutorial](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/samples/todo/README.md) | One spec through every step, and [its source](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/samples/todo/src/todo_spec.gleam). |
| `build/packages/tazuna/src/tazuna.gleam` and `tazuna/` beside it | What each function takes. |
| [Traces](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/docs/traces.md) | The trace format and the recorder. |
| [Commands](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/docs/commands.md) | Flags, files and exit codes. |
| [Guarantees](https://github.com/natsuzora-dev/tazuna/blob/v0.10.0/docs/guarantees.md) | What a verdict claims. |
| `gleam run -m tazuna -- explain <kind>` | One kind of line, and what to do about it. |

## Ask before you write

A spec says what the person wants, so do not make it up.
Find out, from the person or from what they gave you:

- Who can ask for what, and when is the answer no?
- What must never happen? What must happen, and by what time?
- Where several could get something, who gets it?
- Who is outside, and what do they really promise?
- How late may a message arrive, and how late may a timer fire?

If you have no answer, ask. If you cannot ask, take the weaker choice, `NoLimit` and no promise, and say so.
Then write no deadline that needs the limit, and tell the person that `verify` will not find a message or a timer that never comes.

## Write the spec in this order

The spec is a module, such as `src/booking.gleam`, with a function `spec()`.

1. Write the types: the data, the events, the callers, the refusals of each command, and the messages.
2. Write the commands and queries, and `apply`.
3. Write the rules: `ensures` on a command, `always` about the data and the past, and `own_deadlines` for what this service must do in time.
4. Write what goes between services: topics, `send` with its promises, `on_message`, and `on_timer`.
5. Write each external: what it `receives` and `sends`, and only what it was said to promise.
6. Write the model, a function such as `small`.
7. Write one example trace by hand for each behavior, in `examples/by_hand/`.

The shape, with one command:

```gleam
pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [counter()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 2, except: [], values: [])
}

pub type Data {
  Data(count: Int)
}

pub type Event {
  Added
}

fn counter() -> tazuna.Service {
  tazuna.service(
    "counter",
    start: Data(count: 0),
    apply: apply,
    inputs: [add()],
    outputs: [],
    always: [never_below_zero()],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Added -> Data(count: data.count + 1)
  }
}

fn add() -> tazuna.Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: tazuna.Ask(Nil, Nil)) { True },
    requires: [],
    events: fn(_data, _ask, _step) -> Result(List(Event), Nil) { Ok([Added]) },
    ensures: [],
  )
}

fn never_below_zero() -> tazuna.Rule(
  fn(Data, tazuna.OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, _past) { data.count >= 0 })
}
```

Each input, rule, deadline and topic is a private function of its own, and the function names it.
Gleam warns of one that no list holds.

What the language does not have, and what to write instead:

- No recursion and no patterns on lists. Use a table or a bag, with the functions of `tazuna/table` and `tazuna/bag`.
- No order of ids. For a queue, give each entry a number that the data counts up, pick with `bag.min_by`, and write an `always` rule that no two have the same number and each is below the next one.
- No `Float`, and no clock to read. The time comes from `step.now`.

Ask of each state of a thing whether it can be left when the other side never answers, such as an order that waits for a payment.
tazuna does not tell you when it cannot, unless you write a deadline for it.

A rule or a deadline about something that happened needs a partner: an `always` rule that says what the data or the sent messages hold since then.

## Run the commands in this order

Start every command with `gleam run -m tazuna --`.
Each prints one JSON object per line and ends with the code of its worst line.
For each line that is not a success, run `explain <kind>` and do what its `next` says.

1. `check <root>` after every edit.
2. `verify <root> examples/by_hand` until your examples pass.
3. `prove <root>` until no line about a rule is `Rule.undecided` or `Rule.holdsIf` without a reason that you can give.
4. `explore <root> --model <name>`. Read `notSeen`: what should happen and is not seen is often a mistake in the spec.
5. `generate <root> --model <name>` once the spec is settled.
6. Run the tests of the program: give it the inputs of `examples/generated/` and `examples/generated_runs/`, and record its traces.
7. `verify <root> <traces-directory>`.

On `Rule.undecided` with a state in `brokenFrom`, ask first whether the service can be in that state.
If it cannot, the rule that is missing is the answer. Write it as an `always` rule, and `prove` judges it too.

When you are done, tell the person each rule that does not hold, what you assumed, and every choice that you made without them.

## Never

- Never delete a rule, a deadline, a promise, an example or a trace to get rid of a line, and never make one weaker. If it is wrong, say why and ask.
- Never add a promise or a deadline to an external without asking the person. tazuna believes it without proof.
- Never write a `late_by` or a promise that nobody confirmed.
- Never edit a file in `examples/generated/` or `examples/generated_runs/`: `explore` and `generate` replace them.
