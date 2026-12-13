# The todo sample

In this tutorial, we take the spec of a small todo service through every step of the tazuna workflow.
We check the spec, verify an example we write by hand, prove what holds, write test inputs, and verify an implementation's traces against the spec.

The service keeps a list of open tasks.
A user adds a task and completes it, and an hour after a task is added, if it is still open, the service mails a reminder.
`spec/` holds the spec, a Gleam project, and `spec/src/todo_spec.gleam` is the whole spec.
`web/` holds an implementation of the same service, with a script that records its traces.

## Before you start

You need Gleam, Erlang/OTP, and Node.
To use an engine you built from this repository, set `TAZUNA_ENGINE` to its path, such as `lean/.lake/build/bin/tazuna-engine`, and put z3 beside that engine, as `scripts/z3` does.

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
`examples/by-hand/reminder.jsonl` is such an example, a trace in [the trace format](../../docs/traces.md):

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
gleam run -m tazuna -- verify todo_spec examples/by-hand --model model
```

The example passes:

```json
{"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"examples/by-hand/reminder.jsonl"}
```

Had we written an out line the spec does not give, `verify` would print `Verify.differs`, with the spec's out lines in `expected` and ours in `actual`.
Keep examples you write in a directory of `examples/` other than `examples/generated/`, which tazuna owns.

## Prove what holds

```sh
gleam run -m tazuna -- prove todo_spec --model model
```

`prove` checks the spec in the model that `model()` returns.
`spec()` says what the service means, and the model says how far `prove`, `explore` and `search` look, such as at most two open tasks.

The invariant and the deadline read `Target.holds`, and the command exits 0.
No step breaks its target while the state fits the model's slots, but a step can grow the task table past the two tasks that the model's `bounds` allow, so each line's `assumes` lists `stepsWithinBounds` with the reason `pastBounds`, and its `scope` lists those bounds.
The output kinds read `Target.notFound` with an empty `looked`, as `prove` alone looked for no run.

The reminder runs as a job that a deployment schedules once a minute, so the machine's timer says `lateness: tazuna.late_by_at_most(lateness_bound())`.
The deadline therefore promises 61 minutes, not an hour.
To see why, set `within` to `time_to_remind()` and let `at` return `option.Some(at)`.
The deadline then reads `Target.undecided`, and its `open` gives the clock line's counterexample, since a clock line may move time past the hour while the reminder still waits.

The run prints one `Target` line per target, with the `scope` and `assumes` its verdict rests on. A deadline's target carries the time it was checked against, `within`, in milliseconds:

```json
{"assumes":[{"checkedBy":"verify","tag":"idsShownBeforeUse"},{"checkedBy":"verify","lateBy":60000,"machine":"reminder","tag":"timerLate"},{"cause":"pastBounds","checkedBy":"unchecked","tag":"stepsWithinBounds"}],"id":"todo/properties/deadline.an_added_task_is_reminded_or_done_in_time","kind":"Target.holds","scope":{"bounds":{"except":[],"maxItems":2},"model":"model"},"service":"todo","target":{"deadline":"an_added_task_is_reminded_or_done_in_time","tag":"deadline","within":3660000}}
```

## Write inputs for an implementation

```sh
gleam run -m tazuna -- search todo_spec --model model
```

`search` runs `prove`, then `explore`, then its own stage.
`explore` searches the states the service reaches within the bounds the model writes, breadth first, and tries every input from each state.
`add` takes the title `""`, from the rule `title_is_not_empty`, and `"Buy milk"`, which the model's `values` lists.
The search stops at the `max_depth` of `explore`, seven inputs:

```json
{"assumes":[{"checkedBy":"semantics","tag":"lastStepTaken"},{"checkedBy":"verify","lateBy":60000,"machine":"reminder","tag":"timerLate"}],"coverage":{"depth":7,"stopped":"maxDepth","uncoveredTimes":["keptTimes"],"values":[{"inputFields":[{"boundaries":[""],"field":["payload"],"modelValues":["Buy milk"],"type":"String"}],"inputKind":{"name":"add","tag":"command"},"outsideIds":0},{"inputFields":[],"inputKind":{"name":"complete","tag":"command"},"outsideIds":1}]},"kind":"Explore.coverage","pairsCovered":[{"firstInput":{"name":"add","tag":"command"},"secondInput":{"name":"add","tag":"command"},"steps":2,"trace":"examples/generated/todo/pairs/command.add/command.add.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"name":"complete","tag":"command"},"steps":2,"trace":"examples/generated/todo/pairs/command.add/command.complete.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"name":"open_tasks","tag":"query"},"steps":2,"trace":"examples/generated/todo/pairs/command.add/query.open_tasks.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"steps":5,"trace":"examples/generated/todo/pairs/command.add/response.mailer.send.Ok.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"steps":5,"trace":"examples/generated/todo/pairs/command.add/response.mailer.send.Error.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"tag":"clock"},"steps":2,"trace":"examples/generated/todo/pairs/command.add/clock.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"machine":"reminder","tag":"timer"},"steps":4,"trace":"examples/generated/todo/pairs/command.add/timer.reminder.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"name":"add","tag":"command"},"steps":3,"trace":"examples/generated/todo/pairs/command.complete/command.add.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"name":"complete","tag":"command"},"steps":3,"trace":"examples/generated/todo/pairs/command.complete/command.complete.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"name":"open_tasks","tag":"query"},"steps":3,"trace":"examples/generated/todo/pairs/command.complete/query.open_tasks.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"steps":5,"trace":"examples/generated/todo/pairs/command.complete/response.mailer.send.Ok.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"steps":5,"trace":"examples/generated/todo/pairs/command.complete/response.mailer.send.Error.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"tag":"clock"},"steps":3,"trace":"examples/generated/todo/pairs/command.complete/clock.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"machine":"reminder","tag":"timer"},"steps":5,"trace":"examples/generated/todo/pairs/command.complete/timer.reminder.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"secondInput":{"name":"add","tag":"command"},"steps":5,"trace":"examples/generated/todo/pairs/response.mailer.send.Ok/command.add.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"secondInput":{"name":"complete","tag":"command"},"steps":5,"trace":"examples/generated/todo/pairs/response.mailer.send.Ok/command.complete.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"secondInput":{"name":"open_tasks","tag":"query"},"steps":5,"trace":"examples/generated/todo/pairs/response.mailer.send.Ok/query.open_tasks.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"steps":7,"trace":"examples/generated/todo/pairs/response.mailer.send.Ok/response.mailer.send.Ok.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"steps":7,"trace":"examples/generated/todo/pairs/response.mailer.send.Ok/response.mailer.send.Error.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"secondInput":{"tag":"clock"},"steps":5,"trace":"examples/generated/todo/pairs/response.mailer.send.Ok/clock.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"secondInput":{"machine":"reminder","tag":"timer"},"steps":6,"trace":"examples/generated/todo/pairs/response.mailer.send.Ok/timer.reminder.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"secondInput":{"name":"add","tag":"command"},"steps":5,"trace":"examples/generated/todo/pairs/response.mailer.send.Error/command.add.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"secondInput":{"name":"complete","tag":"command"},"steps":5,"trace":"examples/generated/todo/pairs/response.mailer.send.Error/command.complete.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"secondInput":{"name":"open_tasks","tag":"query"},"steps":5,"trace":"examples/generated/todo/pairs/response.mailer.send.Error/query.open_tasks.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"steps":7,"trace":"examples/generated/todo/pairs/response.mailer.send.Error/response.mailer.send.Ok.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"steps":7,"trace":"examples/generated/todo/pairs/response.mailer.send.Error/response.mailer.send.Error.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"secondInput":{"tag":"clock"},"steps":5,"trace":"examples/generated/todo/pairs/response.mailer.send.Error/clock.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"secondInput":{"machine":"reminder","tag":"timer"},"steps":6,"trace":"examples/generated/todo/pairs/response.mailer.send.Error/timer.reminder.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"name":"add","tag":"command"},"steps":3,"trace":"examples/generated/todo/pairs/clock/command.add.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"name":"complete","tag":"command"},"steps":3,"trace":"examples/generated/todo/pairs/clock/command.complete.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"name":"open_tasks","tag":"query"},"steps":3,"trace":"examples/generated/todo/pairs/clock/query.open_tasks.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"steps":6,"trace":"examples/generated/todo/pairs/clock/response.mailer.send.Ok.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"steps":6,"trace":"examples/generated/todo/pairs/clock/response.mailer.send.Error.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"tag":"clock"},"steps":3,"trace":"examples/generated/todo/pairs/clock/clock.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"machine":"reminder","tag":"timer"},"steps":3,"trace":"examples/generated/todo/pairs/clock/timer.reminder.jsonl"},{"firstInput":{"machine":"reminder","tag":"timer"},"secondInput":{"name":"add","tag":"command"},"steps":4,"trace":"examples/generated/todo/pairs/timer.reminder/command.add.jsonl"},{"firstInput":{"machine":"reminder","tag":"timer"},"secondInput":{"name":"complete","tag":"command"},"steps":4,"trace":"examples/generated/todo/pairs/timer.reminder/command.complete.jsonl"},{"firstInput":{"machine":"reminder","tag":"timer"},"secondInput":{"name":"open_tasks","tag":"query"},"steps":4,"trace":"examples/generated/todo/pairs/timer.reminder/query.open_tasks.jsonl"},{"firstInput":{"machine":"reminder","tag":"timer"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Ok"},"steps":4,"trace":"examples/generated/todo/pairs/timer.reminder/response.mailer.send.Ok.jsonl"},{"firstInput":{"machine":"reminder","tag":"timer"},"secondInput":{"external":"mailer","name":"send","tag":"response","variant":"Error"},"steps":4,"trace":"examples/generated/todo/pairs/timer.reminder/response.mailer.send.Error.jsonl"},{"firstInput":{"machine":"reminder","tag":"timer"},"secondInput":{"tag":"clock"},"steps":4,"trace":"examples/generated/todo/pairs/timer.reminder/clock.jsonl"},{"firstInput":{"machine":"reminder","tag":"timer"},"secondInput":{"machine":"reminder","tag":"timer"},"steps":5,"trace":"examples/generated/todo/pairs/timer.reminder/timer.reminder.jsonl"}],"pairsUncovered":[],"scope":{"advances":[3600000],"bounds":{"except":[],"maxItems":2},"maxDepth":7,"maxStates":10000,"model":"model"},"service":"todo","states":[1,1,13,30,113,132,176,346],"stepsRun":17063}
```

`uncoveredTimes` lists `keptTimes`, because the data keeps each reminder's time for later steps to compare.
So `explore`'s `looked` entries speak only of the runs it tried.
[Limits](../../docs/guarantees.md#limits) says why.

`explore` writes one trace for each class of output it reaches to `examples/generated/todo/`:

```json
{"by":"explore","id":"todo/outputs/command.add/accepted","kind":"Target.reached","service":"todo","steps":1,"target":{"command":"add","tag":"accepted"},"trace":"examples/generated/todo/outputs/command.add/accepted.jsonl"}
```

It also writes, for each pair of input kinds it covers, a run that takes the second right after the first, to `examples/generated/todo/pairs/`, such as `command.complete/timer.reminder.jsonl`, and lists the pair under the coverage line's `pairsCovered`.
Here `explore` reaches every output kind, so `search` has nothing left to look for, and the command exits 0.

## Verify an implementation's traces

`web/todo.mjs` is the service as an implementation writes it, with its own names for tasks (`task-1`) and mail requests (`mail-1`).
`web/replay.mjs` feeds the `in` lines of each trace under a directory to the implementation and writes the implementation's own trace.

1. Replay the inputs:

   ```sh
   node ../web/replay.mjs examples/generated/todo traces
   ```

2. Compare the traces with the spec:

   ```sh
   gleam run -m tazuna -- verify todo_spec traces --model model
   ```

   Every trace passes:

   ```json
   {"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"traces/outputs/command.add/accepted.jsonl"}
   ```

<!-- scripts/check-breaks applies the break's patch and holds the text between these comments to what verify prints. -->
<!-- break web/late-reminder.patch -->
To see a failure, change `state.dueAt <= now` to `state.dueAt < now` in `web/todo.mjs`, which fires the reminder only after it is due, and run both steps again.
The traces whose timer line fires the reminder exactly when it is due fail:

```json
{"actual":[],"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"value\":{\"Reminded\":{\"task\":{\"fresh\":\"task-1\"},\"title\":\"Buy milk\"}}}","{\"external\":\"mailer\",\"id\":\"?r1\",\"name\":\"send\",\"out\":\"request\",\"payload\":{\"Mail\":{\"subject\":\"Buy milk\"}}}"],"kind":"Verify.differs","line":6,"trace":"traces/outputs/request.mailer.send.jsonl"}
```
<!-- /break -->

## Read a line you do not know

```sh
gleam run -m tazuna -- explain Target.holds
```

`explain` prints what a kind of line means, its exit code, its fields, and the theorems behind it.
Run it with no kind to list every kind.
