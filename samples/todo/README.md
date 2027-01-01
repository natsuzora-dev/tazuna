# The todo sample

A user adds a task and later completes it.
A task that is still open an hour after it was added gets one reminder by mail.

- `src/todo_spec.gleam` is the spec.
- `examples/by_hand/` holds one run that the service must be able to make.
- `web/todo.mjs` is a program that does what the spec says, and `web/replay.mjs` writes down what it does.
- `patches/` holds the changes that this page tries.

## Before you start

You need the [Gleam and Erlang/OTP of the README](../../README.md#get-started), and Node 24 or later.
The sample uses the tazuna of the repository it lies in, so clone the repository at the tag of a release:

```sh
git clone --branch v0.9.0 https://github.com/natsuzora-dev/tazuna.git
cd tazuna/samples/todo
```

Every command below runs in `samples/todo`.

<!-- scripts/check-readme runs what stands between these comments, and compares each json block with what was printed. -->
<!-- run -->

## Can the spec be read?

```sh
gleam run -m tazuna -- check todo_spec
```

```json
{"kind":"Check.passed","root":"todo_spec","services":["todo"],"externals":["mail_provider"],"models":["small"]}
```

## Does it say what we mean?

A run written by hand: "Buy milk" is added, an hour goes by, the reminder is sent, and the task is completed.

```sh
cat examples/by_hand/reminder.jsonl
```

```json
{"format":2,"service":"todo"}
{"in":"command","name":"add","id":"first","caller":{"User":{}},"payload":"Buy milk"}
{"out":"response","outcome":"accepted","to":"first"}
{"out":"event","value":{"Added":{"task":{"made":"milk"},"title":"Buy milk","remind_at":3600000}}}
{"in":"clock","advance":3600000}
{"in":"timer","name":"remind","key":{"made":"milk"}}
{"out":"event","value":{"Reminded":{"task":{"made":"milk"},"title":"Buy milk"}}}
{"out":"message","topic":"mails","value":{"Mail":{"subject":"Buy milk"}}}
{"in":"command","name":"complete","id":"second","caller":{"User":{}},"payload":{"made":"milk"}}
{"out":"response","outcome":"accepted","to":"second"}
{"out":"event","value":{"Completed":{"task":{"made":"milk"}}}}
```

`in` is what reaches the service, `out` is what it does then. Times are in milliseconds.

```sh
gleam run -m tazuna -- verify todo_spec examples/by_hand
```

```json
{"kind":"Verify.passed","trace":"examples/by_hand/reminder.jsonl","service":"todo"}
```

## Do the rules always hold?

```sh
gleam run -m tazuna -- prove todo_spec
```

```json
{"kind":"Rule.holds","rule":"todo.always.no_title_is_empty"}
{"kind":"Rule.holds","rule":"todo.always.a_task_waits_until_completed_or_reminded"}
{"kind":"Rule.holds","rule":"todo.ensures.complete.the_task_is_gone"}
{"kind":"Rule.holds","rule":"todo.own_deadlines.a_task_is_completed_or_reminded_in_time"}
{"kind":"Rule.holds","rule":"todo.late_by.remind"}
{"kind":"Rule.holds","rule":"todo.time_goes_on"}
```

Nobody wrote the last two: no reminder stays due for longer than a minute, and the clock never gets stuck.

### When `prove` cannot tell

The rule `a_task_waits_until_completed_or_reminded` was not there at first. Take it out:

```sh
git apply patches/no-waiting-rule.patch
```

<!-- exits 2 -->
```sh
gleam run -m tazuna -- prove todo_spec
```

```json
{"kind":"Rule.undecided","rule":"todo.own_deadlines.a_task_is_completed_or_reminded_in_time","brokenFrom":[{"state":{"now":3660000,"data":{"Data":{"tasks":[]}},"sent":{},"events":[{"id":"event1","at":0,"value":{"Added":{"task":"task1","title":"a","remind_at":3660000}}}]},"input":{"in":"clock","advance":1},"late":[{"of":"event1","by":3660000}],"waitingFor":[]}]}
```

In `state`, a task was added 61 minutes ago, and it was neither completed nor reminded of. But `tasks` is empty.
Can this happen? No: a task stays in the list until it is completed.
`prove` does not know that until a rule says it. Put the rule back:

```sh
git apply -R patches/no-waiting-rule.patch
```

## What can happen?

`--model small` names the function `small` of the spec.

```sh
gleam run -m tazuna -- explore todo_spec --model small
```

```json
{"kind":"Explore.tried","service":"todo","model":"small","newRuns":16,"steps":320,"seen":["todo.on_command.add.Ok",...,"todo.met.a_task_is_completed_or_reminded_in_time"],"notSeen":[]}
```

Each thing in `seen` has a run of its own in `examples/generated/`.

### A mistake in the spec

The program looks for due reminders every five minutes, and no longer every minute:

```sh
git apply patches/slow-reminders.patch
```

<!-- exits 1 -->
```sh
gleam run -m tazuna -- explore todo_spec --model small
```

```json
{"kind":"Rule.violated","rule":"todo.own_deadlines.a_task_is_completed_or_reminded_in_time","trace":"examples/generated/todo.own_deadlines.a_task_is_completed_or_reminded_in_time.jsonl","lastStep":{"state":{"now":3660000,"data":{"Data":{"tasks":[[{"made":"task1"},{"Task":{"title":"a","reminder":{"Waiting":{"until":3600000}}}}]]}},"sent":{},"events":[{"id":"event1","at":0,"value":{"Added":{"task":{"made":"task1"},"title":"a","remind_at":3600000}}}]},"input":{"in":"clock","advance":1},"late":[{"of":"event1","by":3660000}],"waitingFor":[{"rule":"todo.late_by.remind","of":{"made":"task1"},"by":3900000}]}}
```

The deadline allows 61 minutes (`late`), and the reminder may now come after 65 (`waitingFor`).
Here the minute was right:

```sh
git apply -R patches/slow-reminders.patch
```

## Does the program do what the spec says?

`generate` writes 50 long runs:

```sh
gleam run -m tazuna -- generate todo_spec --model small
```

```json
{"kind":"Generate.written","service":"todo","model":"small","seed":1,"directory":"examples/generated_runs/todo","runs":50,"inputs":2000,"notTaken":["todo.on_command.complete.invalid"]}
```

Play their inputs to the program, and compare what it did with the spec:

```sh
node web/replay.mjs examples/generated_runs/todo traces
gleam run -m tazuna -- verify todo_spec traces
```

```json
{"kind":"Verify.passed","trace":"traces/01.jsonl","service":"todo"}
```

All 50 pass.

### A mistake in the program

`complete` forgets to take away the reminder:

```sh
git apply patches/reminder-kept.patch
```

```sh
node web/replay.mjs examples/generated_runs/todo traces
```

<!-- exits 1 -->
```sh
gleam run -m tazuna -- verify todo_spec traces
```

```json
{"kind":"Verify.differs","trace":"traces/01.jsonl","service":"todo","line":20,"now":3660000,"input":{"in":"timer","name":"remind","key":{"made":"task-2"}},"cause":"notDue"}
```

The program sent a reminder of `task-2` where none was due: the task was completed before.

```sh
git apply -R patches/reminder-kept.patch
```

## What does a line mean?

```sh
gleam run -m tazuna -- explain Verify.differs
```

```json
{"kind":"Explain.kind","name":"Verify.differs","exit":1,...}
```

<!-- /run -->

## Where to go next

- [Concepts](../../docs/concepts.md): before your own spec.
- [Shop sample](../shop/README.md): several services.
