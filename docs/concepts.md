# Concepts

This page explains why tazuna's rules are what they are, and the model a spec describes.
[Guarantees](guarantees.md) states what each command proves.
`gleam run -m tazuna -- explain <kind>` says what one kind of output line means.

## Lean alone gives a spec its meaning

You write a spec in Gleam.
The launcher converts its modules to an IR, and the Lean engine gives the IR its meaning.
It runs the IR for `test`, `verify`, `explore`, and `search`, and encodes it as SMT-LIB for `prove` and `search`.
Gleam never runs a spec's meaning, so the bodies of tazuna's built-ins only panic.
Trust flows one way, from Gleam to the IR to Lean to the solver, and no second interpreter can disagree with the definitions the theorems are about.

tazuna runs on Gleam's Erlang target, and where targets differ, Lean follows it.
An `Int` has no bound, division truncates, and `x / 0` is 0 (`Gleam.div_zero` and the other `Gleam.*` roots).

## tazuna owns only what it can run, encode exactly, and prove

A spec states what a service does at its boundary: the commands and queries it takes, its answers, the messages it exchanges with other services, and when each happens.
A construct belongs in a spec only if Lean can run it, encode it exactly as SMT, and prove the encoding.
Anything else is a `Restricted.*` line that names the construct, such as a `Float` or a recursive function: the converter reports what it reads off the syntax, and Lean what depends on types, such as `==` on a type that holds functions. Each reports every top-level definition's first such construct, not only the spec's first, as a compiler goes on to the next definition after an error.
The rule is about the data, not the subject.
Business rules are the usual content of a spec, and a lease or lock protocol fits as well, but prices computed in `Float` do not.

The knowledge a spec needs comes in three kinds, and each has one place:

- A rule fixed forever, such as calendar arithmetic, can be a library written in the spec language. A spec runs and proves it as its own code.
- Data that changes over time, such as a time zone, the holidays, or whether a mailbox exists, is the answer of an external. A value written into the spec would go wrong the day the world changes, so the spec states what the service does with each answer the external can give, and `prove` checks them all.
- The syntax of an input, such as an email address or a date written as text, is parsed at the app's boundary into a typed command, as an OpenAPI or Zod schema parses a request. A request that does not parse never reaches the service and is no input of it, so the spec sees only parsed values and holds no second copy of the format.

What Lean can run, encode, and prove shapes the values a spec holds:

- Numbers are integers. Hold an amount in its smallest unit, such as cents.
- An `Instant`, from `tazuna/instant`, is a point in time to the millisecond that a spec cannot write. It comes from a context's `now` or from an input, and `instant.add`, `instant.diff`, `instant.is_before` and `instant.is_after` move and compare it. So moving every instant by the same amount changes no outcome, and a record that has no instant at `init` holds an `Option(Instant)`.
- A `Duration`, from `tazuna/duration`, is a length of time. Only `duration.milliseconds`, `seconds`, `minutes` and `hours` make one from a number, so every length a spec writes names its unit, and `duration.add` sums two. `instant.add` moves an instant by a duration, `instant.diff` gives the duration between two, and `duration.to_milliseconds` reads one as an `Int`.
- A `Date`, from `tazuna/date`, is a day of the proleptic Gregorian calendar. `date.from_epoch_day` makes one from its day number since 1970-01-01, `date.add_days` moves it, and `date.days_between` counts the days between two.
- `tazuna/calendar` gives a date's weekday, year, month and day, the length of a month, leap years, and the date some months later. When the later month is too short for the day, the caller chooses: `add_months_clamped` takes the month's last day, and `add_months_exact` gives `None`. These rules are integer arithmetic that never changes, so the library is written in the spec language. Only the day number is the engine's.
- An instant falls on a date only in a time zone, and time zones and business days change over time. So a spec converts neither between instants and dates nor between time zones, and asks an external for these.
- A `String` supports `==`, `<>`, and `tazuna.length`, which counts code points. Its code points stop at U+2FFFF, as SMT strings do. A string that `prove` or `search` picks keeps only what the spec asks of it, so it may read as a literal of the spec with letters added.

## The spec writes every order

For the inputs of any log, the spec gives exactly one set of outputs.
That makes the spec a test oracle, and `verify` can compare an implementation's log with it.
If an outcome depended on an order nobody wrote, the spec and an implementation could disagree for a reason nobody wrote down.

So a spec cannot read an order it does not own:

- A `Bag` is a multiset and offers no order to read. `bag.min_by` and `bag.max_by` return `Error(Tie)` instead of picking one of two equal items.
- A `Table` maps keys to values, with at most one value per key.
- Out lines and pending requests are multisets, and ids are compared up to renaming.

The engine still computes in one fixed order: machines and reactions in the order of their names, a machine's instances by key, and own commands in queue order.
The order a spec writes a list of declarations, machines, reactions, services or externals in is no meaning: the engine reads each such list as a set, in the order of names, so reordering one changes no output.
`prove`'s commute lines check that no outcome depends on that order, and `explore` checks the ones `prove` leaves open on the cascades its runs reach.
Timers leave the engine no order to pick: a clock line fires one timer, the one it names, so timers due at one instant fire on separate clock lines in the order the log writes, as TLA+ makes each timer's firing its own action.
Two own effects whose orders differ, in a state a run reaches, are a bug in the spec, and the fix writes the order into the spec.

## Explicit over implicit

Everything a verdict depends on appears in the spec or in the output:

- Meaning and scope live apart. `spec()` holds only what the spec means. A model function beside it, such as `pub fn model() -> tazuna.Model`, holds no spec, only the scope `prove`, `explore` and `search` check it in: the slots, how deep `explore` looks and which values it tries, how long a run `search` unrolls gets, and the solver's resource limit. It also holds the run's budgets, the most a run may spend by measures such as the solver's questions, which never change a verdict; the measures leave out wall time, so a budget fails the same way on every machine, as a model's resource limit does. A root module may define any number of models, as a TLA+ spec has many `.cfg` files and an Alloy module many `run` commands, and `--model <name>` picks one. Every line whose verdict rests on the scope names the model and the values it read. No other flag changes the scope; `--only` leaves questions out, and `--timeout` only stops the run.
- A verdict prints what it assumes in `assumes`.
- An undecided line says why it has no verdict, such as the solver's answer or the limit a search hit.
- No counterexample within the bounds is a success, `Prove.withinBounds`, as Alloy reports no counterexample within its scope. Otherwise every spec with a growing table would exit 2.
- `explore` and `search` say unreached, never unreachable, of what they did not reach. `Prove.unreachable` says unreachable only where every input kind's code or one-step question proves that no reachable step shows the class. Where that holds only within the slots, the line is `Prove.unreachableWithinBounds` instead, as `Prove.withinBounds` is to `Prove.proved`, so a bound that keeps a target out of reach never reads as the spec doing so.
- A step that breaks a target from a state where every invariant holds is `Prove.unproved`, not a violation: the state may be one no run reaches. Only the initial state or a run from it is a violation, as TLC reports one only with a behavior and Dafny says "might not hold" of a failed one-step proof.

## Illegal states are unrepresentable

Types and structure come first, then proof, then tests.
`check` turns what Gleam's types cannot say into `Illegal.*` rules.
Gleam's types say what they can: a `Machine` carries its key and state types and a `Service` its records type, so a scenario's `step_timer` with a key of another type, or a scope whose create bounds read another service's records, does not compile.
A list that mixes them takes an explicit erase, `tazuna.erase` for a service's machines and `tazuna.erase_service` for a spec's services, as Swift's `AnyView` and Rust's `dyn` do.
A wire name is a string literal written once, a type that crosses the wire holds no function, and a machine's key type has an order the solver can encode.

tazuna applies the same rule to itself.
Every kind of output line is a constructor of one Lean type.
`explain` is total over it, the theorems it names must be roots of `Axioms.lean`, and `test/e2e` holds one case per kind.

## The spec model

A spec is a list of services and the externals they talk to.
A service has:

- records, starting at `init`, and events, which `apply` folds into the records at the step's time. Events are the only writes, so a time the records keep, such as a deadline, is written in `apply` from `ctx.now`.
- commands. `callers` lists who may send one: `Outside(caller)` for a request line from that caller, and `Own` for the service's own machines and reactions. An origin outside `callers`, or input that breaks an `accepts` rule, makes the request invalid. `decide` accepts with events or rejects with a reason, and `ensures` states what must hold after the events.
- queries, which answer from the records, write nothing, and make no ids.
- machines and reactions, which react to each event.
- invariants and responses, which `prove` checks. A response says "after each event `trigger`, an event that answers it within `within` ms". Its `deadline` reads the deadline the records keep for a trigger that waits for its answer, so `prove` checks the response step by step, as it checks an invariant. Whatever answers a trigger must change what `deadline` reads.
- `cascade`, the most internal steps one input may take, and scenarios.

A step takes one input and gives one outcome: accepted, answered, rejected, invalid, refused, or fault.
Invalid answers a request the service does not admit: `callers` does not list its origin (cause `callers`), or its input breaks `accepts` rules (cause `rules`).
Admission's own cause is no rule, so a rule named "callers" is never mistaken for it.
Refused is an input of another kind that the state does not enable: an answer to no pending request, an answer that breaks what its query ensures, a clock line that moves time back, one that comes past a firing bound, or one that names a timer that is not due.
Both leave the state as it was.
An invalid answer shows on the wire, while no correct outside sends a refused input, so `verify` reads one in a log as `Verify.differs` and a scenario step that is one as `Test.badStep`.
A fault is a bug in the spec, never a rejection: a broken invariant or `ensures` rule, more internal steps than `cascade`, or an own effect that asks for what its target does not accept.
A fault names every rule the step breaks, each by its owner and name, so no outcome depends on the order a spec lists its rules in.
A rule is written `#("name", holds)` with its name as a string literal, so every line, target and trace file can name it before the spec runs. The list may sit in a lambda or in the module function the definer names (`invariants: invariants`); a name the code computes is `Illegal.computedRuleName`, and two rules of one owner with one name are `Illegal.ruleName`.
A step that faults leaves the state as it was.

Inside a step the cascade runs to completion.
Each event is applied, then every machine instance and reaction reacts to it.
A request to an external goes out at once and waits as a pending request until an answer names it.
A command or query of the service's own waits in a queue and runs as one internal step.

A machine has one instance per key that its `instances` function returns from the records.
On each event an instance stays or enters a state.
`timer` is `tazuna.no_timer()` for a machine whose instances wait for no timer, or `tazuna.timer(due:, firing:)`, whose `due` gives the timer an instance waits for, read off its state and the records: a clock line at or after the timer's `at` that names the instance enters the timer's state.
A clock line names at most one timer, by its machine and its instance's key, and naming a timer that is not due is refused.
`due` sees no time, so a deadline is a time the records keep, and a timer whose time has passed stays due until a clock line names it.
Entering a state may start an effect.

No real scheduler fires a timer at its deadline, so a machine with timers says how late they fire, and `firing` has no default; a machine without timers has no firing to state.
`tazuna.late_by_at_most(duration)` says each timer fires somewhere between its deadline and its deadline plus the duration: a clock line that moves time past that point while the timer waits is refused, as Lamport's "Real Time is Really Simple" bounds `now` with `MaxTime` and UPPAAL bounds a location with an invariant.
A clock line that keeps the time is never refused for it, so a timer that starts already past its bound can still fire.
`tazuna.no_bound()` says nothing of when a timer fires, so time may pass a waiting deadline.
The bound is part of what the spec means, for every target alike: `prove`, `explore` and `search` judge invariants and responses on runs that keep it, each of their lines lists the firing of every machine with timers in `assumes`, `no_bound` included, and `verify` reads a log line that breaks one as `Verify.differs` with cause `timerLate`.
A response or an invariant that needs a timer of a `no_bound` machine to fire by some time is violated, and `explore` shows the run.
A response that a timer answers allows for the bound: its `deadline` and `within` reach the timer's deadline plus the bound.
A deadline that a command checks when it runs, by comparing `ctx.now` with a time the records keep, needs no machine and no bound.

A command makes new ids with `tazuna.fresh` from its context.
An `Id` compares with `==` only, and an id from outside the service comes by its name, which a spec or a scenario writes with `tazuna.outside_id("admin")`; a spec writes the name as a string literal.
Where `prove`, `explore` or `search` picks an id from outside, it names it by a number, in the order of ids: `0`, `7`, `~42`, and `-8` for one before `0`.
An external is a service outside the spec, known by the commands, queries, and events it declares.

A scenario is a list of steps from `init` at time 0, and `test` compares its run with a snapshot.

## Traces

Snapshots, the traces `explore` and `search` write, and `verify`'s input share one format of JSON lines.
A header line names the service.
Each later line is an input (`in`) or an output (`out`) of the service, with the service's time in milliseconds:

```json
{"service":"counter","trace":1}
{"caller":{"tag":"User"},"id":"1","in":"request","input":5,"name":"add","time":0}
{"out":"answer","outcome":"accepted","time":0,"to":"1"}
{"out":"event","time":0,"value":{"amount":5,"tag":"Added"}}
{"in":"clock","time":10}
{"in":"clock","key":0,"machine":"watch","time":10}
{"external":"mail","id":"r1","input":6,"name":"send","out":"request","time":10}
{"in":"answer","ok":null,"time":10,"to":"r1"}
```

The inputs are requests, answers to the service's requests, subscribed events, and clock lines.
A clock line moves time to its `time`, and one with `machine` and `key` also fires that instance's timer.
A custom type's value is an object whose `tag` names the variant.
A bag or a table is an array, and a date is its ISO 8601 label.
A number is an integer of at most 4300 digits, the bound Python puts on reading an integer from text, since reading one costs time quadratic in its digits.
It is read and written exactly, also past 2^53, where I-JSON (RFC 7493) asks for a string because readers that use doubles round it: a spec's `Int` has no bound, so a JavaScript reader needs a parser that keeps big integers.
Each kind of line has exactly the keys shown for it, and the header exactly `service` and `trace`; a value's object has exactly its variant's fields beside `tag`, and no object names a key twice.
`verify` reads any other key, or a key that holds another JSON type, as `Trace.invalid`, never as absent.
An id says where it comes from: an id from outside the service is its name as a string, and an id the service made is `{"fresh":"id1"}`.
The tag is written, not inferred, because an implementation's own ids and outside names can be the same strings, such as a ticket numbered `1` opened for user `1`.
A trace names fresh ids `id1`, `id2`, and the service's requests `r1`, `r2`, in the order they first appear.
An implementation names them its own way, and `verify` binds its names to the spec's ids.

The `out` lines after an `in` line, up to the next one, form its window.
`verify` compares each window as a multiset, so the order in which an implementation writes a window never decides the verdict.

## A counterexample is a decision about the spec

`prove` checks an invariant by induction.
It holds in the initial state, and each step from any state within the bounds where every invariant holds keeps it.
A response is checked the same way, one step at a time against the deadlines the records keep.
That second part also starts from states no run reaches, so a counterexample with `"from":"validState"` is one of two things:

- A real bug. Fix the behavior.
- A state no run reaches. State the fact that rules it out as another invariant.

## Each command reports one kind of mistake

- `check` reports the structure of the spec.
- `test` reports what a scenario's run shows against its snapshot.
- `prove` reports what holds in every state within the bounds.
- `explore` and `search` report runs that break a target `prove` left open, and write runs that reach each class of out line, for an implementation's tests. `explore` also writes a run for each pair of input kinds in a row, so the tests see both orders of any two kinds. Each runs the stages before it, so its output holds theirs.
- `verify` reports what an implementation's log shows.

Every command writes JSON lines to stdout, its errors included, because the usual reader is a program or a coding agent.
tazuna transforms a result only when a later step needs it, and never only for readability, so it does not shrink a counterexample.

## Exit codes

A command exits with the code of its worst line:

| Code | Meaning |
| --- | --- |
| 0 | Every line is a success. `Prove.withinBounds`, `Prove.unreachable`, `Prove.unreachableWithinBounds`, `Explore.unreached`, `Explore.notViolated`, `Explore.pairUnseen`, `Explore.inconclusive` and `Search.unreached` count. |
| 1 | A line is a violation: the initial state or a run from it breaks a target. |
| 2 | A line is not settled and none is a violation: undecided, `Prove.unproved` or `Search.unsettled`. |
| 3 | The command did not run as asked, for a usage or system error. The spec is not judged. |
| 4 | tazuna has a bug. A spec that reaches it has found one: report it. |
| 5 | The run's `--timeout` passed first, or a solver ran past the ten-minute safety net on one question. Its last line, `Run.unfinished`, says which of the two stopped it and lists the targets it left; a violation printed before it still stands. Codes 3 and 4 outrank it. |

`explain` prints each kind's exit code.
