# Traces

This page is for whoever writes a recorder: the part of your program, or of its tests, that writes down what the program did.
It also shows a [player](#a-player), which gives your program the inputs of a run.
`verify` compares what it wrote with the spec.
The spec language is on the [concepts](concepts.md) page.

## A trace

A trace is one run of one service, from its start, as a file of JSON lines.
The first line names the service and the number of the format.
Each later line is an input (`"in"`) or an output (`"out"`).

In this trace of the [todo sample](../samples/todo/README.md), a task is added, an hour goes by, the reminder is sent, and the task is completed:

```json
{"format":2,"service":"todo"}
{"in":"command","name":"add","id":"a1","who":{"User":{}},"what":"Buy milk"}
{"out":"response","outcome":"accepted","to":"a1"}
{"out":"event","value":{"Added":{"task":{"made":"t-7"},"title":"Buy milk","remind_at":3600000}}}
{"in":"clock","advance":3600000}
{"in":"timer","name":"remind","key":{"made":"t-7"}}
{"out":"event","value":{"Reminded":{"task":{"made":"t-7"},"title":"Buy milk"}}}
{"out":"message","topic":"mails","value":{"Mail":{"subject":"Buy milk"}}}
{"in":"command","name":"complete","id":"a2","who":{"User":{}},"what":{"made":"t-7"}}
{"out":"response","outcome":"accepted","to":"a2"}
{"out":"event","value":{"Completed":{"task":{"made":"t-7"}}}}
```

[The list of lines](tables/trace.md) shows each kind of line and its keys.
A line has exactly those keys.

## What to write

Write an `in` line, then let your program work, then write what it did as `out` lines, before the next `in` line.
The `out` lines of one input may stand in any order.
Each `id` that you give names one command, query or message, and no other.

| What happens | `in` line | `out` lines after it |
| --- | --- | --- |
| A caller asks a command | `command`, with an `id` of your own | one `response`, then one `event` for each event and one `message` for each message sent |
| A caller asks a query | `query` | one `response`: `resolved` with the result, or `invalid` |
| Others send messages | `sent` | none: the service does not see them yet |
| One of them reaches the service | `arrival` | its events and messages |
| A timer fires | `timer`, with the name of its function and the key of the row | its events and messages |
| Time goes by | `clock` | none |

`name` of a command or query is the name of its function in the spec.
`topic` is the name of the topic.

Your program must say what it did in the terms of the spec, its events too, even if it stores no events itself.
A command that is turned away has the outcome `invalid`, with `allows` or `requires` as its `cause`.
One that is refused has the outcome `refused`, with the reason in `refusal`.

Write a `timer` line each time your program acts on a due row, also when nothing comes of it.

## How values are written

| In Gleam | In a trace |
| --- | --- |
| A variant of a custom type | `{"Added":{...}}`: its name, with its fields. Without fields, `{"User":{}}`. |
| A field without a label | Its position is the key: `{"Some":{"0":3}}`. |
| `Bool`, `String`, `Int` | Plain JSON. A number is whole. |
| `Nil` | `null` |
| A tuple, a list, a `Bag` | An array |
| A table | An array of `[key, value]` pairs |
| An instant | Milliseconds from the start of the trace |
| A duration | Milliseconds |
| A date | Days from 1970-01-01 |

Numbers can be large, and are read exactly.
Make sure that your JSON library does not round them.
A text may hold characters up to U+2FFFF.

## Ids

An id that this service made, with `new_id` in the spec, is written as `{"made":"t-7"}`, where `t-7` is the id that your program gave it.
Any other id is a plain text, such as `"o1"` for an order that another service made.

Use the ids that your program has.
`verify` matches them with the ids of the spec, one to one.
An id that the service made must show up in an event or a message of the service before any `in` line uses it.

## Time

A trace starts at time 0.
Only a `clock` line moves time, by `advance` milliseconds.
Write one before an `in` line when time has gone by since the last one.
Any instant of your program's clock can be time 0.

`verify` can tell that something is late only when `clock` lines pass its time.
So let time go on at the end of a trace, as far as your latest deadline.

## Messages: late, twice, never

A `sent` line says that another service or an external sent messages.
`by` is its name in the spec, and `ago` says how many milliseconds before this line it sent them.
Messages that were sent together, in one step of the sender, stand in one line.
Each message has an `id` that you give it, its `topic` and its `value`.

An `arrival` line names one message by its `id`.
For example, a library's mail service hears that a loan is overdue and sends a letter (made up):

```json
{"format":2,"service":"mail"}
{"in":"sent","by":"lending","ago":0,"messages":[{"id":"n2","topic":"news","value":{"BookOverdue":{"loan":"L","book":"b","member":"m"}}}]}
{"in":"arrival","of":"n2"}
{"out":"message","topic":"letters","value":{"Letter":{"loan":"L","book":"b","member":"m"}}}
{"out":"event","value":{"LetterNeeded":{"loan":"L","book":"b","member":"m"}}}
{"in":"arrival","of":"n2"}
```

- A message that comes late: write `clock` lines as time goes by, and `arrival` when it comes. Messages may arrive in any order.
- A message that comes twice: write a second `arrival` with the same `id`. Here the service does nothing the second time.
- A message that never comes: write no `arrival`. If the spec says that it comes within a time, `verify` reports it as late once `clock` lines pass that time.

If you do not know when a message was sent, write `"ago":null`.
`verify` then cannot tell whether it came in time, and counts the time from the `sent` line.
The line lists these in `delayNotKnown`.

## Two services in one program

Each service has its own traces.
What `lending` sends is a `message` line in the trace of `lending`, and a `sent` line with an `arrival` line in the trace of `mail`.
An id that `lending` made is `{"made":...}` in its own trace, and a plain text in the trace of `mail`.

## What verify compares

For each `in` line, `verify` asks the spec what happens, and compares it with your `out` lines: the responses, the events and the messages.
It stops at the first line of a file where they differ, or where a rule of the service is broken.

It does not compare:

- The data that your program stores. Only what comes out of it counts.
- Whether others keep their promises.
- What happens after the last line.

Some rules ask about messages that the trace of one service may lack.
`Verify.passed` lists these in `notJudged`, and the deadlines that it judged only for the messages in the trace in `judgedOnlyForLoggedMessages`.

## What your recorder must keep

A passing trace speaks of your program only if the trace is true.
`verify` cannot check this.

- Every input and every output is there, in the order in which it happened.
- The service takes one input at a time: all the `out` lines of an input come before the next `in` line. If your program works on several at once, let your recorder take one at a time.
- `clock` lines say how much time went by.
- The run starts from the start state of the spec, and no data is lost on the way.

## A player

A player gives the inputs of a run that tazuna wrote to your program, while your recorder writes down what the program does.
`verify` then compares the new trace with the spec.

Give your program the runs of both commands:

- `explore` writes one for each thing that can happen, to `examples/generated/`.
- `generate` writes long ones, to `examples/generated_runs/<service>/`.

This is the player of the [todo sample](../samples/todo/README.md).
It takes the lines of one run and returns the lines of the new trace.
`createTodo` makes the program, which calls `record` with each `out` line, and with a `timer` line when it sends a reminder.

```js
function replay([header, ...lines]) {
  const trace = [header];
  let now = 0;
  const todo = createTodo({ now: () => now, record: (line) => trace.push(line) });
  // For each id that the spec made, the one that the program made.
  const ids = new Map();
  const own = (id) => (id.made ? { made: ids.get(id.made) } : id);
  let lastAdded;
  for (const line of lines) {
    if (line.in === "clock") {
      trace.push(line);
      now += line.advance;
      todo.sendDueReminders();
    } else if (line.in === "command" && line.name === "add") {
      trace.push(line);
      lastAdded = todo.add(line.id, line.what);
    } else if (line.in === "command" && line.name === "complete") {
      const task = own(line.what);
      trace.push({ ...line, what: task });
      todo.complete(line.id, task.made ?? task);
    } else if (line.in === "timer" && trace.some((each) => each.in === "timer" && each.key.made === own(line.key).made)) {
      // The program sent this reminder by itself when its time came.
    } else if (line.in) {
      throw new Error(`Not done: ${JSON.stringify(line)}`);
    } else if (line.value?.Added) {
      ids.set(line.value.Added.task.made, lastAdded);
    }
  }
  return trace;
}
```

**Give every input, and stop at one that the player does not know.**
Say that the player passes over `timer` lines in silence, and that the program never sends a reminder.
If `late_by` of that timer is `NoLimit`, every trace still passes.
So at a `timer` line, let the program do what is due, or make sure that it has done so.

**Keep a table of ids.**
`{"made":"task1"}` in an input is an id that the service made earlier in the run, and your program made another one for it.
The `out` lines of the run show where the service made it: here, in `Added`.
Give your program its own id, and write that one in the new trace.
Look for such an id wherever an input has an `Id`: all ids are of one type, so a run may have the id of a task where you expect that of a user.

**Keep a made id and a plain one apart.**
`{"made":"task1"}` and `"task1"` are two ids, and one run may have both.
So let your program make ids that no plain id of a run is equal to, such as `task-1` here.

The [shop](../samples/shop/web/README.md) has a player for three services.

## Traces written by hand

You can also write a trace by hand, as an example of what your service must do, and check the spec with it.
Put it in a directory of its own, such as `examples/by_hand/`, and give that directory to `verify`.
`verify` reads every `.jsonl` file below the directory.
