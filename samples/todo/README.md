# The todo sample

In this sample, we take one small spec through every tazuna command, then compare an implementation's log with it.
`spec/` holds the spec, a Gleam project, and `web/` holds an implementation of the same service with a script that records its log.

The service keeps a list of open tasks.
A user adds a task and completes it, and an hour after a task is added, if it is still open, the service mails a reminder.
`spec/src/todo_spec.gleam` is the whole spec.

## Before you start

You need Gleam, Erlang/OTP, and Node.
To use an engine you built from this repository, set `TAZUNA_ENGINE` to its path, such as `lean/.lake/build/bin/tazuna-engine`, and put z3 beside that engine, as `scripts/z3` does.

Run every command below from `spec/`.

## Check the spec

```sh
gleam run -m tazuna -- check todo_spec
```

`check` converts `src/todo_spec.gleam` and checks the structure of the spec:

```json
{"kind":"Check.passed","service":"todo"}
```

## Prove what holds

```sh
gleam run -m tazuna -- prove todo_spec
```

`prove` checks the spec in the model that `model()` returns.
`spec()` says what the service means, and the model says how far `prove`, `explore` and `search` look, such as at most two open tasks.

The invariant and the response read `Target.holds`, and the command exits 0.
No step breaks its target while the state fits the model's slots, but a step can grow the task table past the two tasks that its `bound` allows, so each line's `assumes` lists `stepsWithinBounds` with the reason `pastBounds`, and its `scope` lists that bound.
The output kinds read `Target.notFound` with an empty `looked`, as `prove` alone looked for no run.

The reminder runs as a job that a deployment schedules once a minute, so the machine's timer says `firing: tazuna.late_by_at_most(firing_bound())`.
The response therefore promises 61 minutes, not an hour.
To see why, set `within` to `time_to_remind()` and let `deadline` return `Some(at)`.
The response then reads `Target.undecided`, and its `open` gives the two clock lines' counterexamples, since a clock line may move time past the hour while the reminder still waits.

The run prints one `Target` line per target, with the `scope` and `assumes` its verdict rests on. A response's target carries the time it was checked against, `within`, in milliseconds:

```json
{"assumes":[{"checkedBy":"verify","tag":"idsShownBeforeUse"},{"checkedBy":"verify","lateBy":60000,"machine":"reminder","tag":"timerLate"},{"checkedBy":"unchecked","tag":"stepsWithinBounds","why":"pastBounds"}],"kind":"Target.holds","only":"todo/violated/response an+added+task+is+reminded+or+done+in+time","scope":{"bounds":{"atMost":2,"except":[{"atMost":2,"field":["tasks"]}]},"model":"model"},"service":"todo","target":{"response":"an added task is reminded or done in time","tag":"response","within":3660000}}
```

## Test the scenario

```sh
gleam run -m tazuna -- test todo_spec --update
gleam run -m tazuna -- test todo_spec
```

The scenario `remind the open task` adds a task with an empty title, adds two tasks, completes one, asks `open tasks`, waits an hour, fires the reminder of the task that is still open, and answers the mailer.
`test --update` writes its trace to `snapshots/todo/remind the open task.jsonl`, and later runs compare the trace with that snapshot:

```json
{"kind":"Test.passed","scenario":"remind the open task","service":"todo"}
```

[Traces](../../docs/traces.md) shows the snapshot line by line.

## Write inputs for an implementation

```sh
gleam run -m tazuna -- search todo_spec inputs
```

`search` runs `prove`, then `explore`, then its own stage.
`explore` searches the states the service reaches within the bounds the model writes, breadth first, and tries every input from each state.
`add` takes the title `""`, from the rule `title is not empty`, and `"Buy milk"`, which the model's `values` lists.
The search stops at the `depth` of `explore`, six inputs:

```json
{"assumes":[{"checkedBy":"semantics","tag":"lastStepTaken"},{"checkedBy":"verify","lateBy":60000,"machine":"reminder","tag":"timerLate"}],"coverage":{"depth":6,"stopped":"exploreDepth","uncoveredTimes":["keptTimes"],"values":[{"inputFields":[{"boundaries":[""],"field":["input"],"modelValues":["Buy milk"],"type":"String"}],"inputKind":{"name":"add","tag":"command"},"outsideIds":0},{"inputFields":[],"inputKind":{"name":"complete","tag":"command"},"outsideIds":1}]},"kind":"Explore.coverage","pairsReached":[{"firstInput":{"name":"add","tag":"command"},"secondInput":{"name":"add","tag":"command"},"steps":2,"trace":"inputs/todo/pairs/command add then command add.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"name":"complete","tag":"command"},"steps":2,"trace":"inputs/todo/pairs/command add then command complete.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"name":"open tasks","tag":"query"},"steps":2,"trace":"inputs/todo/pairs/command add then query open+tasks.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"steps":4,"trace":"inputs/todo/pairs/command add then answer mailer.send Ok.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"steps":4,"trace":"inputs/todo/pairs/command add then answer mailer.send Error.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"tag":"clock"},"steps":2,"trace":"inputs/todo/pairs/command add then clock.jsonl"},{"firstInput":{"name":"add","tag":"command"},"secondInput":{"machine":"reminder","tag":"clock"},"steps":2,"trace":"inputs/todo/pairs/command add then clock firing reminder.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"name":"add","tag":"command"},"steps":3,"trace":"inputs/todo/pairs/command complete then command add.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"name":"complete","tag":"command"},"steps":3,"trace":"inputs/todo/pairs/command complete then command complete.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"name":"open tasks","tag":"query"},"steps":3,"trace":"inputs/todo/pairs/command complete then query open+tasks.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"steps":4,"trace":"inputs/todo/pairs/command complete then answer mailer.send Ok.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"steps":4,"trace":"inputs/todo/pairs/command complete then answer mailer.send Error.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"tag":"clock"},"steps":3,"trace":"inputs/todo/pairs/command complete then clock.jsonl"},{"firstInput":{"name":"complete","tag":"command"},"secondInput":{"machine":"reminder","tag":"clock"},"steps":4,"trace":"inputs/todo/pairs/command complete then clock firing reminder.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"secondInput":{"name":"add","tag":"command"},"steps":4,"trace":"inputs/todo/pairs/answer mailer.send Ok then command add.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"secondInput":{"name":"complete","tag":"command"},"steps":4,"trace":"inputs/todo/pairs/answer mailer.send Ok then command complete.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"secondInput":{"name":"open tasks","tag":"query"},"steps":4,"trace":"inputs/todo/pairs/answer mailer.send Ok then query open+tasks.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"steps":6,"trace":"inputs/todo/pairs/answer mailer.send Ok then answer mailer.send Ok.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"steps":6,"trace":"inputs/todo/pairs/answer mailer.send Ok then answer mailer.send Error.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"secondInput":{"tag":"clock"},"steps":4,"trace":"inputs/todo/pairs/answer mailer.send Ok then clock.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"secondInput":{"machine":"reminder","tag":"clock"},"steps":5,"trace":"inputs/todo/pairs/answer mailer.send Ok then clock firing reminder.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"secondInput":{"name":"add","tag":"command"},"steps":4,"trace":"inputs/todo/pairs/answer mailer.send Error then command add.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"secondInput":{"name":"complete","tag":"command"},"steps":4,"trace":"inputs/todo/pairs/answer mailer.send Error then command complete.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"secondInput":{"name":"open tasks","tag":"query"},"steps":4,"trace":"inputs/todo/pairs/answer mailer.send Error then query open+tasks.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"steps":6,"trace":"inputs/todo/pairs/answer mailer.send Error then answer mailer.send Ok.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"steps":6,"trace":"inputs/todo/pairs/answer mailer.send Error then answer mailer.send Error.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"secondInput":{"tag":"clock"},"steps":4,"trace":"inputs/todo/pairs/answer mailer.send Error then clock.jsonl"},{"firstInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"secondInput":{"machine":"reminder","tag":"clock"},"steps":5,"trace":"inputs/todo/pairs/answer mailer.send Error then clock firing reminder.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"name":"add","tag":"command"},"steps":3,"trace":"inputs/todo/pairs/clock then command add.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"name":"complete","tag":"command"},"steps":3,"trace":"inputs/todo/pairs/clock then command complete.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"name":"open tasks","tag":"query"},"steps":3,"trace":"inputs/todo/pairs/clock then query open+tasks.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"steps":5,"trace":"inputs/todo/pairs/clock then answer mailer.send Ok.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"steps":5,"trace":"inputs/todo/pairs/clock then answer mailer.send Error.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"tag":"clock"},"steps":3,"trace":"inputs/todo/pairs/clock then clock.jsonl"},{"firstInput":{"tag":"clock"},"secondInput":{"machine":"reminder","tag":"clock"},"steps":3,"trace":"inputs/todo/pairs/clock then clock firing reminder.jsonl"},{"firstInput":{"machine":"reminder","tag":"clock"},"secondInput":{"name":"add","tag":"command"},"steps":3,"trace":"inputs/todo/pairs/clock firing reminder then command add.jsonl"},{"firstInput":{"machine":"reminder","tag":"clock"},"secondInput":{"name":"complete","tag":"command"},"steps":3,"trace":"inputs/todo/pairs/clock firing reminder then command complete.jsonl"},{"firstInput":{"machine":"reminder","tag":"clock"},"secondInput":{"name":"open tasks","tag":"query"},"steps":3,"trace":"inputs/todo/pairs/clock firing reminder then query open+tasks.jsonl"},{"firstInput":{"machine":"reminder","tag":"clock"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Ok"},"steps":3,"trace":"inputs/todo/pairs/clock firing reminder then answer mailer.send Ok.jsonl"},{"firstInput":{"machine":"reminder","tag":"clock"},"secondInput":{"external":"mailer","name":"send","tag":"answer","variant":"Error"},"steps":3,"trace":"inputs/todo/pairs/clock firing reminder then answer mailer.send Error.jsonl"},{"firstInput":{"machine":"reminder","tag":"clock"},"secondInput":{"tag":"clock"},"steps":3,"trace":"inputs/todo/pairs/clock firing reminder then clock.jsonl"},{"firstInput":{"machine":"reminder","tag":"clock"},"secondInput":{"machine":"reminder","tag":"clock"},"steps":4,"trace":"inputs/todo/pairs/clock firing reminder then clock firing reminder.jsonl"}],"pairsUnreached":[],"scope":{"bounds":{"atMost":2,"except":[{"atMost":2,"field":["tasks"]}]},"exploreDepth":6,"exploreStates":10000,"itemsAtMost":2,"model":"model","waits":[3600000]},"service":"todo","states":[1,1,14,40,138,154,203],"transitions":25592}
```

`uncoveredTimes` lists `keptTimes`, because the records keep each reminder's time for later steps to compare.
So `explore`'s `looked` entries speak only of the runs it tried.
[Limits](../../docs/guarantees.md#limits) says why.

`explore` writes one trace for each class of output it reaches to `inputs/todo/`:

```json
{"by":"explore","kind":"Target.reached","only":"todo/add accepted","service":"todo","steps":1,"target":{"command":"add","tag":"accepted"},"trace":"inputs/todo/add accepted.jsonl"}
```

It also writes, for each pair of input kinds it reaches, a run that takes the second right after the first, to `inputs/todo/pairs/`, such as `command complete then clock firing reminder.jsonl`, and lists the pair under the coverage line's `pairsReached`.
Here `explore` reaches every output kind, so `search` has nothing left to look for, and the command exits 0.

## Verify an implementation's log

`web/todo.mjs` is the service as an implementation writes it, with its own names for tasks (`task-1`) and mail requests (`mail-1`).
`web/replay.mjs` feeds the `in` lines of each trace under a directory to the implementation and writes the implementation's own trace.

1. Replay the inputs and the snapshot:

   ```sh
   node ../web/replay.mjs inputs/todo traces
   node ../web/replay.mjs snapshots/todo traces
   ```

2. Compare the traces with the spec:

   ```sh
   gleam run -m tazuna -- verify todo_spec traces
   ```

   Every trace passes:

   ```json
   {"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"traces/remind the open task.jsonl"}
   ```

<!-- scripts/check-breaks applies the break's patch and holds the text between these comments to what verify prints. -->
<!-- break web/late-reminder.patch -->
To see a failure, change `state.dueAt <= now` to `state.dueAt < now` in `web/todo.mjs`, which fires the reminder only after its deadline, and run both steps again.
The traces whose clock line fires the reminder exactly at its deadline fail:

```json
{"actual":[],"assumes":[{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"time\":3600000,\"value\":{\"tag\":\"Reminded\",\"task\":{\"fresh\":\"task-2\"},\"title\":\"Call the bank\"}}","{\"external\":\"mailer\",\"id\":\"?r1\",\"input\":{\"subject\":\"Call the bank\",\"tag\":\"Mail\"},\"name\":\"send\",\"out\":\"request\",\"time\":3600000}"],"kind":"Verify.differs","line":16,"trace":"traces/remind the open task.jsonl"}
```
<!-- /break -->

## Read a line you do not know

```sh
gleam run -m tazuna -- explain Target.holds
```

`explain` prints what a kind of line means, its exit code, its fields, and the theorems behind it.
Run it with no kind to list every kind.
