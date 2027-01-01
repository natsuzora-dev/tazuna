# The todo sample

A user adds a task and later completes it.
A task that is still open an hour after it was added gets one reminder by mail.

This page takes that from a spec to a mistake found in a program:

- `src/todo_spec.gleam` is the spec.
- `examples/by_hand/` holds one run that the service must be able to make.
- `web/todo.mjs` is a program that does what the spec says, and `web/replay.mjs` writes down what it does.
- `patches/` holds the changes that this page tries.

## Before you start

You need the [Gleam and Erlang/OTP of the README](../../README.md#get-started), and Node 24 or later.
The sample uses the tazuna of the repository that it is in, so clone the repository at the tag of a release:

```sh
git clone --branch v0.9.0 https://github.com/natsuzora-dev/tazuna.git
cd tazuna/samples/todo
```

Every command below runs in `samples/todo`.

## The spec in short

The service keeps a table of tasks.
Events change it, and `apply` says how:

```gleam
fn apply(data: Data, event: Event) -> Data {
  case event {
    Added(task:, title:, remind_at:) -> {
      let new = Task(title:, reminder: Waiting(until: remind_at))
      Data(tasks: table.insert(data.tasks, task, new))
    }
    Completed(task:) -> Data(tasks: table.delete(data.tasks, task))
    Reminded(task:, title:) -> {
      let reminded = Task(title:, reminder: Sent)
      Data(tasks: table.insert(data.tasks, task, reminded))
    }
  }
}
```

The user asks with two commands, in the functions `add` and `complete`.
A command gives events, or a reason to refuse.
The reminder is a timer, in `remind`: it fires when the time that a task holds has come.
A reminder may be sent up to a minute late.

A rule says what must be true.
This one is a deadline: 61 minutes after a task was added, it is completed or reminded of.

```gleam
fn a_task_is_completed_or_reminded_in_time() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event: Event, at: Instant) {
      case event {
        Added(..) -> Some(instant.add(at, duration.minutes(61)))
        Completed(..) | Reminded(..) -> None
      }
    },
    done: fn(added: Event, past: OwnPast(Event)) {
      is_completed_or_reminded(added.task, past)
    },
  )
}
```

The mail provider is an external: the spec only says that it receives the mails.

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

An example is a run that you write by hand to show what the service must do.
Here "Buy milk" is added, an hour goes by, the reminder is sent, and the task is completed.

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

`in` is what reaches the service, and `out` is what the service does then.
Times are in milliseconds.
`{"made":"milk"}` is an id that the service made.

`verify` asks whether the spec does the same:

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

The first four are rules of the spec.
Nobody wrote the last two: tazuna [adds them for a timer](../../docs/concepts.md#rules-that-nobody-wrote).

### When `prove` cannot tell

The spec holds the rule `a_task_waits_until_completed_or_reminded`.
To see why, take it out:

```sh
git apply patches/no-waiting-rule.patch
```

<!-- exits 2 -->
```sh
gleam run -m tazuna -- prove todo_spec
```

```json
{"kind":"Rule.undecided","rule":"todo.own_deadlines.a_task_is_completed_or_reminded_in_time","brokenFrom":[{"state":{"now":3660000,"data":{"Data":{"tasks":[]}},"sent":{},"events":[{"id":"event1","at":0,"value":{"Added":{"task":"task1","title":"a","remind_at":3660000}}}]},"input":{"in":"clock","advance":1},"late":[{"of":"event1","by":3660000}]}]}
```

`state` shows a task that was added 61 minutes ago and was neither completed nor reminded of.
Yet `tasks` is empty.
From there, one millisecond more breaks the deadline.

Can the service ever be in that state? No: a task stays in the table until it is completed.
But `prove` does not look for how a state came to be. It knows only what the rules say about it.
So write the rule that says no, here by putting it back:

```sh
git apply -R patches/no-waiting-rule.patch
```

## What can happen?

`explore` looks for runs from the start.
`--model small` names the function `small` of the spec, which says how far to look.

```sh
gleam run -m tazuna -- explore todo_spec --model small
```

```json
{"kind":"Explore.tried","service":"todo","model":"small","newRuns":17,"steps":321,"seen":["todo.on_command.add.Ok",...,"todo.met.a_task_is_completed_or_reminded_in_time"],"notSeen":[]}
```

Before this line, it prints the lines of `prove`.
Each thing in `seen` has a run of its own in `examples/generated/`.
If something that should happen is in `notSeen`, look for what keeps the service from it.

### A mistake in the spec

The deadline leaves one minute after the hour for the reminder.
Say the spec let the reminder be five minutes late:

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

The deadline passes at 61 minutes (`late`), and the reminder may come as late as 65 (`waitingFor`).
`trace` is the file with the whole run.
Here one minute was right, so take the change back:

```sh
git apply -R patches/slow-reminders.patch
```

## Does the program do what the spec says?

`generate` writes 50 long runs:

```sh
gleam run -m tazuna -- generate todo_spec --model small
```

```json
{"kind":"Generate.written","service":"todo","model":"small","seed":1,"directory":"examples/generated_runs/todo","runs":50,"inputs":2000,"notTaken":[]}
```

`web/replay.mjs` gives the inputs of each run to the program and writes what the program did to `traces/`, one trace for each run.
Then `verify` compares that with the spec:

```sh
node web/replay.mjs examples/generated_runs/todo traces
gleam run -m tazuna -- verify todo_spec traces
```

```json
{"kind":"Verify.passed","trace":"traces/01.jsonl","service":"todo"}
```

All 50 pass.

### A mistake in the program

Let `complete` forget to take away the reminder:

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
{"kind":"Verify.differs","trace":"traces/01.jsonl","service":"todo","line":33,"now":10860000,"input":{"in":"timer","name":"remind","key":{"made":"task-2"}},"cause":"notDue"}
```

Line 33 of the trace has the program send a reminder of `task-2` that was not due: the task was completed before.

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

The line says what the kind claims, what to do next, and what each field means.

<!-- /run -->

## Where to go next

- [Concepts](../../docs/concepts.md): before you write your own spec.
- [Shop sample](../shop/README.md): several services.
- [Traces](../../docs/traces.md): what your own program must write down.
