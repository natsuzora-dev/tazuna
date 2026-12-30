# The todo tutorial

We take one small spec through every command, in the usual order, and then find a mistake in a program.

## The service

The service keeps a list of open tasks.
A user adds a task and later completes it, and if a task is still open an hour after it was added, the service mails a reminder.

`spec/` is the spec, a Gleam project, all in `spec/src/todo_spec.gleam`.
`web/` is a program that does the same work in JavaScript, with a script that records its traces.

The spec makes these promises:

- No open task has an empty title.
- A task that was just added is open.
- A completed task is gone.
- An added task is reminded of or completed within 61 minutes.
- A reminder whose timer has fired has gone out. The machine `reminder` makes this promise, as `a_due_reminder_went_out`.

In the file, the types come first, then `spec()` and `model()`.
Further down there is one function for each command, then the machine `reminder`, which holds the timer, and after it the deadline.

## Before you start

You need the [Gleam and Erlang/OTP of the README](../../README.md#get-started), and Node 24 or later.
The sample uses the tazuna of the repository it lies in, so clone the repository at the tag of a release:

```sh
git clone --branch v0.9.0 https://github.com/natsuzora-dev/tazuna.git
cd tazuna/samples/todo/spec
```

Every command below runs in `spec/`.

## Is the spec well formed?

`check` reads the spec and looks for anything that breaks a rule of the language:

```sh
gleam run -m tazuna -- check todo_spec
```

```json
{"kind":"Check.passed","service":"todo"}
```

The spec is accepted.

## Does the spec say what we mean?

Before we prove anything, we write down one run that the service must give, and let `verify` compare it with the spec.
Such a trace is an example, and ours is `examples/handwritten/reminder.jsonl`:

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

An `in` line is what reaches the service, and the `out` lines after it are what the service must do.
[Traces](../../docs/traces.md) describes the format.

In this run a user adds "Buy milk", and the service accepts it and records `Added`.
An hour later (3,600,000 milliseconds) the timer fires, so the service records `Reminded` and asks the mailer to send a mail.
The names `milk`, `mail` and `a` are ours, and `verify` matches them with the ids that the spec makes.

```sh
gleam run -m tazuna -- verify todo_spec examples/handwritten
```

```json
{"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"examples/handwritten/reminder.jsonl"}
```

The example passes.
`assumes` lists what no trace can show, such as that the inputs came one at a time.
Whoever wrote the trace answers for these points.

Put your own examples in a directory of `examples/` other than `examples/generated/` and `examples/generated_runs/`, because tazuna deletes what it finds in these two.

`verify` checks no deadline.
It checks that each step gives what the spec gives, and that no timer is later than its `lateness`.

## Do the promises always hold?

```sh
gleam run -m tazuna -- prove todo_spec --model model
```

`--model model` names the function `model()`, which says how far to look: here at most two open tasks at a time.
The command exits 0, and it prints one line for each property, all of which read `Target.holds`.
The deadline's line:

```json
{"assumes":[{"checkedBy":"verify","tag":"idsShownBeforeUse"},{"checkedBy":"verify","lateBy":60000,"machine":"reminder","tag":"timerLate"},{"cause":"pastBounds","checkedBy":"unchecked","tag":"stepsWithinBounds"}],"id":"todo/properties/deadline.an_added_task_is_reminded_or_done_in_time","kind":"Target.holds","scope":{"bounds":{"except":[],"maxItems":2},"model":"model"},"service":"todo","target":{"deadline":"an_added_task_is_reminded_or_done_in_time","tag":"deadline","within":3660000}}
```

`kind` is the verdict, `id` and `target` say what it is about, and `scope` names the model and its bounds.

`within` is 3,660,000 milliseconds, which is 61 minutes and not an hour.
The reminder is a job that runs once a minute, so the spec lets the timer be up to a minute late (`lateness`).
`assumes` lists that as `timerLate`.

`assumes` also has `stepsWithinBounds`, with the cause `pastBounds`.
A step can add a third task, which is past the bounds of two in `scope()`, so the verdict speaks only of runs that stay within two tasks.
To cover more, raise `max_items`.

The output kinds read `Target.notFound`, because `prove` looks for no run:

```json
{"id":"todo/outputs/command.add/accepted","kind":"Target.notFound","scope":{"bounds":{"except":[],"maxItems":2},"model":"model"},"service":"todo","target":{"command":"add","tag":"accepted"}}
```

## Can each output happen?

```sh
gleam run -m tazuna -- explore todo_spec --model model
```

`explore` runs `prove` first, then looks for a run for each target that `prove` did not settle for runs of any length.
So here it looks for runs that reach the output kinds.
It also looks for a run that breaks a property that holds only within the bounds, such as the deadline.
It goes on from states that show something new.

```json
{"id":"todo/outputs/command.add/accepted","kind":"Target.reached","service":"todo","steps":1,"target":{"command":"add","tag":"accepted"},"trace":"examples/generated/todo/outputs/command.add/accepted.jsonl"}
```

It found a run where `add` is accepted, in one step, and wrote it to the file that `trace` names, below `examples/generated/`.
These files are test inputs for a program.
The command exits 0.

```json
{"kind":"Explore.tried","scope":{"bounds":{"except":[],"maxItems":2},"model":"model"},"service":"todo","turns":8160,"values":{"dates":[],"ints":[],"outsideIds":2,"stringLengths":[0,1],"strings":["","task"]}}
```

`turns` says how many steps the runs of `explore` took: it stopped about 8,000 steps after the last new find.
`values` lists the values from the code, the model and the fixed ones, but not those taken from the state, nor lengths of time.
The model lists no values, so `explore` took `"task"` from the spec's code.
It also has `""` of its own, which the rule `title_is_not_empty` refuses.

`explore` does not try every run, so a target without a run [may still have one](../../docs/guarantees.md#limits).

<!-- break spec/without-title-rule.patch -->

### A mistake in the spec

The patch `spec/without-title-rule.patch` removes the rule `title_is_not_empty` from `add`, so `add` takes an empty title.
Apply it in `spec/`:

```sh
git apply without-title-rule.patch
```

Run `explore` again.
It exits 1 and prints this line:

```json
{"id":"todo/properties/invariant.no_title_is_empty","kind":"Target.violated","outcome":{"cause":"invariant","rules":[{"rule":"no_title_is_empty"}],"tag":"fault"},"service":"todo","steps":1,"target":{"rule":"no_title_is_empty","tag":"invariant"},"trace":"examples/generated/todo/properties/invariant.no_title_is_empty.jsonl"}
```

The run is one step, in the file that `trace` names:

```json
{"format":1,"service":"todo"}
{"caller":{"User":{}},"id":"1","in":"request","name":"add","payload":""}
```

The file ends with the request, because a step that breaks an invariant gives no answer.
`Target.violated` means that a run breaks the promise.
`Target.undecided` would mean that neither `prove` nor `explore` knows, as with a [counterexample to induction](../../docs/concepts.md#a-counterexample-to-induction-is-a-decision-about-the-spec).

Decide whether the promise or the behavior is wrong.
Here the promise is right, so put the rule back, and run `explore` again, which removes the file:

```sh
git apply -R without-title-rule.patch
```

<!-- /break -->

## What happens after many inputs?

A run of `explore` is short and shows one thing, but a program can also fail only after many inputs.

```sh
gleam run -m tazuna -- generate todo_spec --model model
```

This writes 50 runs of 40 inputs each to `examples/generated_runs/todo/`, and varies which kind of input follows which.
Its line, with parts left out as `...`:

```json
{"directory":"examples/generated_runs/todo","inputs":2000,"kind":"Generate.written","kindsNotTaken":[],"left":[],"runs":50,...,"seed":1,"service":"todo","taken":[...],"values":{...}}
```

`kindsNotTaken` is empty, so every kind of input is in some run.
Not every kind comes right after every other, because a run takes only what is possible at that moment.
With seed 1, no run has the reminder's timer right after `complete`, and no list in the line names that pair.
When your program depends on an order that no run has, try another `--seed` or write that run by hand.

The same spec, model and seed give the same runs, and `--seed 2` gives others.
The sample's Git ignores this directory, since the command writes it anew.

## Does the program follow the spec?

`web/todo.mjs` is the program, and it has names of its own for tasks (`task-1`) and mails (`mail-1`).
`web/replay.mjs` feeds it the `in` lines of each trace and writes what it did as a trace of its own.

1. Replay the inputs:

   ```sh
   node ../web/replay.mjs examples/generated/todo traces
   node ../web/replay.mjs examples/generated_runs/todo traces/generated_runs
   ```

2. Compare the program's traces with the spec:

   ```sh
   gleam run -m tazuna -- verify todo_spec traces
   ```

   Every trace passes, as this one does:

   ```json
   {"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"kind":"Verify.passed","trace":"traces/outputs/command.add/accepted.jsonl"}
   ```

### A mistake in the program

<!-- scripts/check-breaks applies the break's patch and holds the text between these comments to what verify prints. -->
<!-- break web/late-reminder.patch -->

In `web/todo.mjs`, change `state.dueAt <= now` to `state.dueAt < now`.
The program now misses a reminder that is due at this very moment.
Run both steps again, and `verify` exits 1:

```json
{"actual":[],"assumes":[{"checkedBy":"recorder","tag":"traceFaithful"},{"checkedBy":"recorder","tag":"inputsOneAtATime"},{"checkedBy":"recorder","tag":"timeOnClockLines"},{"checkedBy":"recorder","tag":"stateDurable"}],"cause":"window","expected":["{\"out\":\"event\",\"value\":{\"Reminded\":{\"task\":{\"fresh\":\"task-1\"},\"title\":\"task\"}}}","{\"external\":\"mailer\",\"id\":\"?r1\",\"name\":\"send\",\"out\":\"request\",\"payload\":{\"Mail\":{\"subject\":\"task\"}}}"],"kind":"Verify.differs","line":18,"trace":"traces/generated_runs/48.jsonl"}
```

At line 18 of that trace the spec gives `Reminded` and a mail (`expected`), and the program did nothing (`actual`).
So the program is wrong, not the spec.
An id such as `"?r1"` in this line is one that the spec made and that no line of the trace has matched yet.

Change `<` back to `<=` and run both steps again, and every trace passes.

<!-- /break -->

## What does a line mean?

`explain` prints what a kind of line means, its exit code, its fields and the theorems behind it:

```sh
gleam run -m tazuna -- explain Target.holds
```

```json
{"basis":{"backedBy":[...],"tag":"theorems"},...,"exit":0,"explained":"Target.holds","fields":{...},"kind":"Explain.kind","means":"The property holds in every run on inputs within the model's bounds, at any length, as `assumes` limits.",...}
```

Without a kind, it lists every kind.

## Where to go next

- [Shop sample](../shop/README.md): for lines that are no success.
- [Concepts](../../docs/concepts.md): for writing your own spec.
