# The todo sample

This sample takes one small spec through every tazuna command, then compares an implementation's log with it.
`spec/` holds the spec, a Gleam project.
`web/` holds an implementation of the same service and a script that records its log.

The service keeps a list of open tasks.
A user adds a task with `add` and completes it with `complete`, which removes it.
The query `open tasks` answers how many tasks are open.
An hour after a task is added, if it is still open, the `reminder` machine runs the service's own command `remind`, and the `mail` reaction asks the external `mailer` to send a reminder.

The sample is user documentation.
tazuna's own tests never read it.

## Before you start

You need Gleam, Erlang/OTP, and Node for the harness in `web/`.
On its first run the launcher fetches the engine and z3 for its version.
To use an engine you built from this repository instead, set `TAZUNA_ENGINE` to its path, such as `lean/.lake/build/bin/tazuna-engine`, and put z3 on `PATH`.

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

`prove` checks the spec in the model that `model()` returns, beside `spec()`.
`spec()` says what the service means; the model says how far `prove`, `explore` and `search` look: at most two open tasks, two items in every other collection, explore runs of up to six inputs, and search runs of up to three.
A root module can define more models, such as a larger one for a nightly run, and `--model <name>` picks one.

`prove` prints one line per target and input kind.
The targets here are the invariant `every title is not empty`, the reminder's invariant `a due reminder went out`, each `ensures` rule, the `cascade` bound, the effect `remind`, the order of two `remind` effects, and the response.
The first line says that the initial records keep the invariant:

```json
{"assumes":[],"kind":"Prove.proved","service":"todo","step":"init","target":{"rule":"every title is not empty","tag":"invariant"}}
```

The other 33 step lines read `Prove.withinBounds`, and the command exits 0.
No step breaks its target while the state fits the model's slots, but a step can grow the task table past the two tasks that `creates` allows.
Each line's `scope` names the model and lists those bounds.

The reminder runs as a job that a deployment schedules once a minute, so it goes out up to a minute after its time.
The machine's timer says so with `firing: tazuna.late_by_at_most(duration.minutes(1))`, and every line about the service lists that bound in `assumes`.
A clock line that moves time more than a minute past a waiting reminder's time is refused, so `prove` and `explore` look only at runs that keep the bound, and `verify` reads a log that breaks it as a mismatch.

The response `an added task is reminded or done within 61 minutes` reads `Prove.withinBounds` as well, at each input kind.
It promises 61 minutes, not an hour: the reminder's time is an hour after the task was added, and the job may run a minute after that.
Its `deadline` reads a task's `remind_at` plus that minute until the reminder goes out, which `apply` writes down as `reminded`; `prove` checks each step against it, so the line holds for runs of any length within the slots.
With an hour and a `deadline` of `remind_at`, the clock lines read `Prove.unproved`: a clock line may move time past the hour while the reminder still waits.

The run ends with one `Target.final` line per target, its verdict across every input kind:

```json
{"kind":"Target.final","service":"todo","target":{"response":"an added task is reminded or done within 61 minutes","tag":"response"},"verdict":"Prove.withinBounds"}
```

## Test the scenario

```sh
gleam run -m tazuna -- test todo_spec --update
gleam run -m tazuna -- test todo_spec
```

The scenario `remind the open task` adds a task with an empty title to show an invalid answer, adds two tasks, completes one, asks `open tasks`, waits an hour, fires the reminder of the task that is still open, and answers the mailer.
`test --update` writes its trace to `snapshots/todo/remind the open task.jsonl`.
Later runs compare the trace with that snapshot:

```json
{"kind":"Test.passed","scenario":"remind the open task","service":"todo"}
```

In the snapshot, `open tasks` answers `1` after the completion.
At 3600000 it shows two clock lines. The first only moves time; the second names the reminder it fires, `{"in":"clock","key":{"fresh":"id2"},"machine":"reminder","time":3600000}`, and is followed by one `ReminderDue` event and one request to `mailer`.

## Write inputs for an implementation

```sh
gleam run -m tazuna -- search todo_spec inputs
```

`search` runs three stages, and each stage takes only the targets the stages before it left open.
First it prints the `prove` lines above.
Then `explore` searches the states the service reaches from its initial state breadth first, as TLC does, trying every input from each state.
`add` takes the titles the model's `values` list, `""` and `"Buy milk"`; every id field takes the ids the state holds, and `complete` also the one outside id its `values` ask for, `0`, which names no task.
Wherever a time enters a step, explore tries the instants the state holds (each reminder's time, that time plus its minute of lateness, the end of each waiting response), each plus and minus each length of time the spec writes (an hour, a minute, 61 minutes) and the model's wait, with the millisecond before and after; a clock line goes to these times and to the state's time plus the wait.
A clock line that fires a timer names one reminder that is due, so reminders due at one time fire on clock lines of their own.
The search stops at `explore_depth`, six inputs:

```json
{"kind":"Explore.covered","scope":{"depth":6,"exploreDepth":6,"exploreStates":10000,"model":"model","othersAtMost":2,"stopped":"exploreDepth","uncoveredTimes":["keptTimes"],"untried":[],"values":[{"dates":[],"input":"command add","ints":[],"outsideIds":0,"strings":["","Buy milk"]},{"dates":[],"input":"command complete","ints":[],"outsideIds":1,"strings":[]}],"waits":[3600000]},"service":"todo","states":[1,1,17,58,344,1541,7448],"transitions":140358}
```

`uncoveredTimes` lists `keptTimes`: the records keep each reminder's time, set from the time of the step that added the task, and later steps compare it with their own time; the theorems cover each step, not those later comparisons (see Not guaranteed in docs/guarantees.md).
So for a target it finds no run of, `explore` prints `Explore.inconclusive`, which judges nothing: a line saying it found none would rest on times it never tried.

`explore` reaches every class of output, such as `add accepted` or `request mailer.send`, and writes one trace for each to `inputs/todo/`:

```json
{"file":"todo/add accepted.jsonl","kind":"Explore.reached","service":"todo","steps":1,"target":{"command":"add","tag":"accepted"}}
```

It also writes, for each pair of input kinds, a run that takes the second right after the first, to `inputs/todo/pairs/`, such as `command complete then clock firing reminder.jsonl`, so an implementation sees both orders of any two kinds.
All 42 pairs read `Explore.pairReached`.

`remind` lists only `tazuna.Own` in `callers`, so only the service itself runs it, through the `reminder` machine.
Its one target, `remind invalid (not in callers)`, is an outside request that the implementation must refuse.

The seven targets a fault or a late answer breaks read `Prove.withinBounds`, so `explore` also looks for runs past the slots that break them.
It finds none and prints `Explore.inconclusive` for them, so their `Target.final` stays `Prove.withinBounds`.

The third stage asks the solver for runs of up to `steps` inputs within the slots, for the targets `explore` did not reach and `prove` did not settle.
Here no target is left for it, so `search` prints no `Search` line.
`explore todo_spec found` runs the first two stages only.

## Verify an implementation's log

`web/todo.mjs` is the service as an implementation writes it, with its own names for tasks (`task-1`) and mail requests (`mail-1`).
`web/replay.mjs` reads the `in` lines of each trace under a directory, feeds them to the implementation, and writes the implementation's own trace.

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
   {"kind":"Verify.passed","trace":"traces/remind the open task.jsonl"}
   ```

The trace keeps the implementation's names, as [Traces](../../docs/concepts.md#traces) allows.
The replay script maps names the other way, because an input `search` wrote refers to tasks and requests by the spec's names.

To see a failure, change `state.dueAt <= now` to `state.dueAt < now` in `web/todo.mjs`, which fires the reminder only after its deadline, and run both steps again.
33 traces fail, most of them pair traces, because the clock line that fires the reminder is at its deadline exactly:

```json
{"actual":[],"cause":"window","expected":["{\"out\":\"event\",\"time\":3600000,\"value\":{\"tag\":\"ReminderDue\",\"task\":{\"fresh\":\"task-2\"},\"title\":\"Call the bank\"}}","{\"external\":\"mailer\",\"id\":\"?r1\",\"input\":{\"subject\":\"Call the bank\",\"tag\":\"Mail\"},\"name\":\"send\",\"out\":\"request\",\"time\":3600000}"],"kind":"Verify.differs","line":16,"trace":"traces/remind the open task.jsonl"}
```

## Read a line you do not know

```sh
gleam run -m tazuna -- explain Prove.withinBounds
```

`explain` prints what a kind of line means, its exit code, its fields, and the theorems behind it.
Run it with no kind to list every kind.
