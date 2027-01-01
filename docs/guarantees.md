# Guarantees

This page is for whoever asks how far to believe tazuna: what each verdict claims, what it counts on, and what is trusted without a proof.
[Commands](commands.md) says how to run it.

## In short

`Rule.holds` is a claim about every run of the spec: any number of steps, any amount of data, messages in any order.
No bound limits it.
It is a claim about the spec, not about your program.
`verify` compares the program with the spec, one recorded run at a time.

The claims rest on theorems that Lean checks.
They are about what a spec means, as written in [`lean/Tazuna/Meaning/`](../lean/Tazuna/Meaning).
Their statements about a verdict of `prove` stand in [`lean/Tazuna/Prove/Spec.lean`](../lean/Tazuna/Prove/Spec.lean).

## What each verdict claims

[The list of lines](tables/kinds.md) has every kind.
`explain <kind>` names the theorems of a kind and says what is not proved.

### `Rule.holds`

In every run in which the externals keep their promises and deadlines, the rule is never broken, whatever happens to the other rules (`holds_always`).
A run here is also one in which messages and timers come within their `late_by`.

In one step of such a run, it is not broken unless an external breaks a promise in that very step (`holds_in_step_if`).
A deadline that is missed in the step excuses nothing.

For a deadline of an external, whose name has `can_keep`, it says something else: whenever the deadline is due, there is a message that the external can send that meets it and breaks none of its promises (`word_if`).
It does not say that the real company sends it.

### Where every rule holds

Where every line about a rule is `Rule.holds`, there is more (`all_hold`):

- No rule is broken in any run of all the services together.
- Each external can meet each of its deadlines when it is due.
- Time can always go on: no run gets stuck where something must happen at once and cannot.

### `Rule.holdsIf`

The rule is never broken in any run in which the externals keep their word and the rules in `theseHold` are not broken (`holds_if`).
If one of those is broken, this one may be too.

### `Rule.broken`

There is a run of the service that breaks the rule, and `trace` holds it (`Broken.not_right`).
In that run, the other services and the externals are anyone who keeps their promises and deadlines.
Their code is not run, so your other services may never send what the run has them send.
If so, their promises do not rule it out, and this service needs a stronger one.

### `Rule.undecided`

Nothing is claimed about the rule.

With `brokenFrom`, one thing is known: from the state shown, the step shown breaks the rule (`open_not_true`).
Whether a run comes to that state is not known.
With `gaveUp`, a limit was reached, and nothing is known.

### `Explore.tried` and `Generate.written`

Each run that `explore` writes ends where a run of the spec can end (`Shown.reached`).
What happens at its end was found by running it.
A thing in `notSeen` may still be possible.

Each run that `generate` writes was passed by `verify` first (`verify_passed`).

### What `verify` says

| Line | It claims |
| --- | --- |
| `Verify.passed` | The trace tells of one run of the service in the spec, and that run breaks no rule of the service but perhaps those in `notJudged` (`verify_passed`). |
| `Verify.broken` | A rule that the line names is broken (`own_judges`, `other_judges`, `wait_judges`). That the trace agrees with the spec up to there was found by running the spec. |
| `Verify.differs` | No theorem. The spec was run on the inputs, and what came out was compared. |
| `Verify.undecided` | Nothing. |

### `Check.passed`

tazuna can read the spec.
It says nothing about the rules.

## What a claim counts on

These are assumed and not proved.
Nothing in tazuna can check them for you.

- **Externals keep their word.** Their promises and deadlines are taken as true. `External.assumed` lists them for each external that has any.
- **`late_by` is kept.** Your queue delivers a message, and your program fires a timer, no later than the spec says.
- **One step at a time.** A service takes one input, does all that it causes, and then takes the next. If your program works on several at once, the result must be the same as if it did not.
- **The data stays.** A run starts from the start state of the spec, and nothing is lost on the way.
- **The recorder is true.** A passing trace speaks of your program only if it holds [what happened](traces.md#what-your-recorder-must-keep).

## What is trusted and not proved

| Trusted | How it is checked instead |
| --- | --- |
| **z3's "unsat".** Where z3 says that there is no way to break a rule, tazuna believes it. | z3 means what the engine computes, tried on chosen values of each operator. Spec samples with planted mistakes must be found out. A state that z3 gives is run again, so no broken rule rests on z3 alone. |
| **z3 reads the question as meant.** | Each question is written as text, read back, and sent only if it reads back the same. |
| **tazuna reads Gleam as Gleam runs it.** Gleam has no formal meaning to prove this against. A spec means what it does on Erlang. | Test functions and spec parts are run on Erlang and by the engine, and compared. The same test plants wrong translations, which must show. What these do not use is not compared. |
| **The Gleam parser, `glance`.** | What it read is printed as Gleam, read again and compared. |
| **Lean.** Its kernel checks the proofs, and its compiler and library build the engine. | The build accepts no `sorry` and only the three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. |
| **Kept answers.** A proof kept in `build/tazuna/prove-cache/` means that z3 said "unsat" before. | The question is made again and must be the same. A kept state is run again. A file that does not read counts as none. |
| **The files.** The engine and z3 that run are those that were checked, and nobody else writes where tazuna writes while it runs. | Their SHA-256 [is checked](commands.md#how-the-engine-and-z3-are-checked). In the engine, only one module can write files. |
| **One answer on every machine.** | CI compares the answers of each platform with those of Linux x64, byte for byte, on its samples. |

What a theorem is about is also something to trust: that the definitions in `lean/Tazuna/Meaning/` are what you mean by a step, a message and a deadline.
[Concepts](concepts.md) says them in words.

## Limits

### What tazuna does not see

The README says [what tazuna does not see at all](../README.md#does-it-fit-you), and what [`explore` can miss](../README.md#what-tazuna-answers).
Also:

- **Data from before.** The claims start at the start state. They say nothing about data that an earlier version of your program left behind.
- **Restarts and lost data.** If your program can lose data, say so in the spec, as a message from an external.
- **The program.** `verify` speaks of the traces that it read, and of no other run.

### What our own checks do not try

- Stopping a run on Windows.
- Specs much larger than the [shop sample](../samples/shop/README.md): whether `prove` still answers them is not checked on each change.
- Gleam that no test function uses.
