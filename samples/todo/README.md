# The todo sample

In this tutorial, we take the spec of a small todo service through every step of the tazuna workflow.
We check the spec, verify an example we write by hand, prove what holds, write test inputs, and verify an implementation's traces against the spec.

The service keeps a list of open tasks.
A user adds a task and completes it, and an hour after a task is added, if it is still open, the service mails a reminder.
`spec/` holds the spec, a Gleam project, and `spec/src/todo_spec.gleam` is the whole spec.
`web/` holds an implementation of the same service, with a script that records its traces.

## Before you start

You need the Gleam and Erlang/OTP that [the README](../../README.md#get-started) lists, and Node 24 or later.

The sample's spec depends on the tazuna package of the repository it sits in, so clone the repository at the tag of a release:

```sh
git clone --branch v0.8.0 https://github.com/natsuzora-dev/tazuna.git
cd tazuna/samples/todo/spec
```

Run every command below from `spec/`.

## Check the spec

```sh
gleam run -m tazuna -- check todo_spec
```

`check` converts `src/todo_spec.gleam` and checks the structure of the spec.
It prints one line for the service:

```json
{"kind":"Check.passed","service":"todo"}
```

## Write an example by hand

Before we prove anything, we write down one run that the service must give, and let `verify` compare it with the spec.
`examples/handwritten/reminder.jsonl` is such an example, a trace in [the trace format](../../docs/traces.md):

```text
{"format":1,"service":"todo"}
{"caller":{"User":{}},"id":"a","in":"request","name":"add","payload":"Buy milk"}
{"out":"response","outcome":"accepted","to":"a"}
{"out":"event","value":{"Added":{"task":{"fresh":"milk"},"title":"Buy milk"}}}
{"advance":3600000,"in":"clock"}
{"in":"timer","key":{"fresh":"milk"},"machine":"reminder"}
{"out":"event","value":{"Reminded":{"task":{"fresh":"milk"},"title":"Buy milk"}}}
{"external":"mailer","id":"mail","name":"send","out":"request","payload":{"Mail":{"subject":"Buy milk"}}}
```

A user adds the task "Buy milk", and the service accepts it and applies `Added`.
An hour later, the reminder's timer fires, and the service applies `Reminded` and sends a mail request.
We name the new task `milk` and the mail request `mail`. `verify` binds our names to the ids the spec makes.

Verify the example:

```sh
gleam run -m tazuna -- verify todo_spec examples/handwritten --model model
```

The example passes:

```json
{"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"examples/handwritten/reminder.jsonl"}
```

Keep examples you write in a directory of `examples/` other than `examples/generated/` and `examples/generated_runs/`, which tazuna owns.

## Prove what holds

```sh
gleam run -m tazuna -- prove todo_spec --model model
```

`prove` checks the spec in the model that `model()` returns.
`spec()` says what the service means, and the model says how far `prove`, `explore` and `search` look, such as at most two open tasks.

The command exits 0, so every property reads `Target.holds`.
The run prints one `Target` line per target, with the `scope` and `assumes` that its verdict rests on.
This is the deadline's line:

```json
{"assumes":[{"checkedBy":"verify","tag":"idsShownBeforeUse"},{"checkedBy":"verify","lateBy":60000,"machine":"reminder","tag":"timerLate"},{"cause":"pastBounds","checkedBy":"unchecked","tag":"stepsWithinBounds"}],"id":"todo/properties/deadline.an_added_task_is_reminded_or_done_in_time","kind":"Target.holds","scope":{"bounds":{"except":[],"maxItems":2},"model":"model"},"service":"todo","target":{"deadline":"an_added_task_is_reminded_or_done_in_time","tag":"deadline","within":3660000}}
```

No step breaks the deadline within the model's bounds, but a step can grow the task table past the two tasks that `bounds` allows.
So the line's `assumes` lists `stepsWithinBounds` with the `cause` `pastBounds`, and its `scope` lists those bounds.
The reminder runs as a job that a deployment schedules once a minute, so the machine's timer says `lateness: tazuna.late_by_at_most(lateness_bound())`, and `assumes` lists it as `timerLate`.
The deadline's target carries the time it was checked against, `within`, in milliseconds: 61 minutes, not an hour.

The output kinds read `Target.notFound` with an empty `looked`, as `prove` alone looks for no run:

```json
{"id":"todo/outputs/command.add/accepted","kind":"Target.notFound","looked":[],"scope":{"bounds":{"except":[],"maxItems":2},"model":"model"},"service":"todo","target":{"command":"add","tag":"accepted"}}
```

## Write inputs for an implementation

```sh
gleam run -m tazuna -- search todo_spec --model model
```

`search` runs `prove`, then `explore`, then its own stage.
`explore` searches the states the service reaches within the bounds the model writes, breadth first, and tries every input from each state.
`add` takes the title `""`, from the rule `title_is_not_empty`, and `"Buy milk"`, which the model's `values` lists.
The search stops at the `max_depth` of `explore`, seven inputs.
Its `Explore.coverage` line, with parts left out as `...`, shows where each value came from and where the search stopped:

```json
{"coverage":{"depth":7,"stopped":"maxDepth","uncoveredTimes":["keptTimes"],"values":[{"inputFields":[{"boundaries":[""],"field":["payload"],"modelValues":["Buy milk"],"type":"String"}],"inputKind":{"name":"add","tag":"command"},"outsideIds":0},...]},"kind":"Explore.coverage",...}
```

`uncoveredTimes` lists `keptTimes`, because the data keeps each reminder's time for later steps to compare.
So `explore`'s `looked` entries speak only of the runs it tried.
[Limits](../../docs/guarantees.md#limits) says why.

`explore` writes one trace for each output kind it reaches to `examples/generated/todo/`:

```json
{"by":"explore","id":"todo/outputs/command.add/accepted","kind":"Target.reached","service":"todo","steps":1,"target":{"command":"add","tag":"accepted"},"trace":"examples/generated/todo/outputs/command.add/accepted.jsonl"}
```

The command exits 0, so no target is violated or undecided.

## Write long runs for an implementation

```sh
gleam run -m tazuna -- generate todo_spec --model model
```

A trace of `search` is the shortest run that shows one output kind.
`generate` writes runs that go on: 50 runs of the service with 40 inputs each, to `examples/generated_runs/todo/`.
Each input is one the spec takes in the state the run is in, and the runs bring as many input kinds as they can right after each other.

Its line, with parts left out as `...`, says what the runs hold:

```json
{"directory":"examples/generated_runs/todo","inputs":2000,"kind":"Generate.written","kindsNotTaken":[],"left":[],"runs":50,...,"seed":1,"service":"todo","taken":[...]}
```

`taken` lists which input kind followed which, what the service gave for it, and how many times.
`left` lists what was tried and not taken, and `kindsNotTaken` the input kinds that no run took. Both are empty here.
That does not mean that every kind came right after every other.
A run takes what is possible at that moment, so a pair of kinds that needs a rare state may be in no run.
With seed 1, no run has the reminder's timer right after `complete`, and no list names that pair.
The same spec, model and seed always give the same runs, and `--seed 2` gives others.
Git ignores the directory in this sample, since a run of `generate` writes it anew.

## Verify an implementation's traces

`web/todo.mjs` is the service as an implementation writes it, with its own names for tasks (`task-1`) and mail requests (`mail-1`).
`web/replay.mjs` feeds the `in` lines of each trace under a directory to the implementation and writes the implementation's own trace.

1. Replay the inputs:

   ```sh
   node ../web/replay.mjs examples/generated/todo traces
   node ../web/replay.mjs examples/generated_runs/todo traces/generated_runs
   ```

2. Compare the traces with the spec:

   ```sh
   gleam run -m tazuna -- verify todo_spec traces --model model
   ```

   Every trace passes:

   ```json
   {"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"traces/outputs/command.add/accepted.jsonl"}
   ```

<!-- scripts/check-breaks applies the break's patch and holds the text between these comments to what verify prints. -->
<!-- break web/late-reminder.patch -->
To see a failure, change `state.dueAt <= now` to `state.dueAt < now` in `web/todo.mjs`, which fires the reminder only after it is due, and run both steps again.
`verify` exits 1.
In this line, the spec gives `Reminded` and a mail request for the timer line, and the implementation wrote nothing:

```json
{"actual":[],"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"value\":{\"Reminded\":{\"task\":{\"fresh\":\"task-1\"},\"title\":\"Buy milk\"}}}","{\"external\":\"mailer\",\"id\":\"?r1\",\"name\":\"send\",\"out\":\"request\",\"payload\":{\"Mail\":{\"subject\":\"Buy milk\"}}}"],"kind":"Verify.differs","line":6,"trace":"traces/outputs/request.mailer.send.jsonl"}
```
<!-- /break -->

## Read a line you do not know

```sh
gleam run -m tazuna -- explain Target.holds
```

`explain` prints what a kind of line means, its exit code, its fields, and the theorems behind it:

```json
{"basis":{"backedBy":[...],"tag":"theorems"},...,"exit":0,"explained":"Target.holds","fields":{...},"kind":"Explain.kind","means":"The property holds in every run on inputs within the model's bounds, at any length, as `assumes` limits.",...}
```

Run it with no kind to list every kind.
