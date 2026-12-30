# Traces

A trace is a run of one service, written as JSON lines.
Three sources write traces:

- `explore` and `generate` write them as inputs for tests.
- The recorder of the implementation writes what the implementation did.
- You write them by hand, as examples of what a service must do.

`verify` compares each trace with the spec.

## A trace is a header, then in and out lines

This is a trace that `explore` wrote for the [todo tutorial](../samples/todo/README.md), `samples/todo/spec/examples/generated/todo/outputs/request.mailer.send.jsonl`:

```json
{"format":1,"service":"todo"}
{"caller":{"User":{}},"id":"1","in":"request","name":"add","payload":"b"}
{"out":"response","outcome":"accepted","to":"1"}
{"out":"event","value":{"Added":{"task":{"fresh":"id1"},"title":"b"}}}
{"advance":3600001,"in":"clock"}
{"in":"timer","key":{"fresh":"id1"},"machine":"reminder"}
{"out":"event","value":{"Reminded":{"task":{"fresh":"id1"},"title":"b"}}}
{"external":"mailer","id":"r1","name":"send","out":"request","payload":{"Mail":{"subject":"b"}}}
```

The first line is the header.
It names the service, and `format` holds the number of the trace format, which is 1 for what this page describes.
Another number gives `Verify.malformed` with the cause `otherFormat`, which names both numbers.
The number changes only when a trace would be read differently.
So a trace that an earlier release of the same number wrote or verified still verifies.

Each later line is an input (`in`) or an output (`out`).
The inputs are requests, responses to the service's requests, events of subscribed topics, clock lines and timer lines.

### Responses

A response names in `to` the request that it answers.
This line answers the mail request of the trace above:

```text
{"in":"response","ok":null,"to":"r1"}
```

### Events

An event input has the topic in `name`, the service or external that lists the topic in `declaredBy`, and the event in `value`.
This one is from the [shop sample](../samples/shop/README.md):

```text
{"declaredBy":"orders","in":"event","name":"order_events","value":{"PaymentDue":{"amount":1,"order":"0"}}}
```

`declaredBy` is always there, however many topics share a name.
The same holds for `external` on every request to an external.

A subscription's `wrap` turns the event into an event of the service.
That event is on no line, since it follows from the spec and this line.
The `out` lines after it are the rest of what the service did.

### Time

A trace starts at time 0.
A clock line moves time on by `advance`, in milliseconds.
No other line moves time or holds a time.
A timer line fires the timer of the instance that `machine` and `key` name, at the time that the clock lines have brought.

## Values

| Value | How a line writes it |
| --- | --- |
| A custom type | An object with one key, the variant's name, which holds an object of exactly its fields. |
| A variant without fields | The same, and its object is `{}`. |
| Bool or String | Plain JSON. |
| `Nil` | `null`. |
| A tuple, a list or a bag | An array. |
| A table | An array of `[key, value]` pairs. |
| A duration | A number of milliseconds. |
| An instant | A number of milliseconds, counted from the start of the trace. |
| A field without a label | Its position is the key, as in `{"Some":{"0":3}}`. |
| A date | Its day number. |
| A number | An integer of any length. |

`Option` and `Result` inside a value are custom types like any other.
A value with fields and one without look like this:

```text
{"Added":{"task":{"fresh":"id1"},"title":"Buy milk"}}
{"User":{}}
```

Day 0 is 1970-01-01, and earlier days are negative.
It is the day at which JavaScript's `Date.now` starts, so a recorder writes a date and reads it back like this:

```js
const day = Date.UTC(y, m - 1, d) / 86_400_000;
const date = new Date(day * 86_400_000);
```

Day 0 is fixed because a spec names days with `date.from_epoch_day`, and `tazuna/calendar` reads weekdays from them.
Time 0 of a trace may be any instant of the recorder's clock, since no outcome depends on where time starts.
A trace holds no calendar text.

Numbers are read and written exactly, past 2^53 too.
So a JavaScript recorder needs a JSON parser that keeps big integers.

## The keys of each line

The header has exactly the keys `format` and `service`.
Every other line has exactly the keys of its kind:

<!-- gen-dsl: line kinds -->
| Kind | Other keys |
| --- | --- |
| `"in":"clock"` | `advance` |
| `"in":"timer"` | `key`, `machine` |
| `"in":"request"` | `caller`, `id`, `name`, `payload` |
| `"in":"response"` | `ok`, `to` |
| `"in":"response"` | `error`, `to` |
| `"in":"event"` | `declaredBy`, `name`, `value` |
| `"out":"response"`, `"outcome":"accepted"` | `to` |
| `"out":"response"`, `"outcome":"resolved"` | `result`, `to` |
| `"out":"response"`, `"outcome":"rejected"` | `rejection`, `to` |
| `"out":"response"`, `"outcome":"invalid"`, `"cause":"callers"` | `to` |
| `"out":"response"`, `"outcome":"invalid"`, `"cause":"rules"` | `rules`, `to` |
| `"out":"event"` | `value` |
| `"out":"request"` | `external`, `id`, `name`, `payload` |
<!-- gen-dsl: end -->

No object has a key twice.
Any other key, a missing key or a value of another JSON type gives `Verify.malformed`.
So do a negative `advance` and an empty line.

## Ids

An id from outside the service is a string, such as `"0"` for an order that another service made.
An id that the service made is written as `{"fresh":"id1"}`.
The key `fresh` is there so that nobody has to guess, because both kinds can have the same text, such as ticket `1` opened for user `1`.

In the traces that tazuna writes, fresh ids are `id1`, `id2` and so on, and requests are `r1`, `r2` and so on, in the order in which they first appear.
The implementation uses its own names, and `verify` matches them with the spec's.

## How verify compares

The `out` lines from one `in` line to the next are the window of that input.
`verify` gives each `in` line to the spec, and compares the window with the spec's `out` lines, in any order.

It matches each fresh id and request id of the spec with one name of the trace, one to one, from the first `out` line that has it.
It compares an id from outside as text.
An id such as `"?r1"` in a `Verify.differs` line is one that the spec made and that no line of the trace has matched yet.

Names can sometimes match in several ways, and then the trace passes if one way fits every window.
Otherwise the line speaks of the way that got furthest, and at the same line a fault counts before a difference.
`verify` tries at most 100,000 times for each trace, and past that it prints `Verify.undecided`.

Two kinds of line say that a trace is wrong:

- `Verify.malformed`: the trace alone shows the mistake. Such mistakes are a name that the service does not list, a fresh id or request id that no `out` line has shown yet, and a trace with no line after the header, which would compare nothing.
- `Verify.differs`: only the spec shows the mistake. A window differs, or the state does not allow the `in` line, such as a response to a request that no longer waits, or a timer that is not due.

If a run breaks a property at a request, the file that `explore` writes ends with that request and no response, and `verify` prints `Verify.fault` for it.

## What a recorder must keep

To start a recorder, write the header.
Then do this for each input:

1. Write its `in` line, with your own ids.
2. Move your clock, or call the code that takes the input.
3. Write what came out.

The small version of a recorder is [the todo's `replay.mjs`](../samples/todo/web/replay.mjs), and the full one is [the shop's](../samples/shop/web/README.md).

A run in the spec asks four things of the implementation that no trace can show.
Every `Verify.passed` and `Verify.differs` line lists them in `assumes`, with `checkedBy` `recorder`.
No command can check them, so your recorder has to keep them.

### `traceFaithful`

The trace is true to what crossed the service's boundary.
It has an `in` line for every input received, none left out, in the order received.
Each line says in the spec's terms what was received or sent.
If you leave out an input together with its outputs, or a line says something else than what happened, the trace can still pass.

### `inputsOneAtATime`

The implementation finishes an input before the next `in` line, so all the `out` lines of the input come before that line.
If the implementation works concurrently, its recorder lets one input at a time into each service.

### `timeOnClockLines`

Time moves only on clock lines, and a timer fires only on its own timer line.
The recorder writes how far its clock moved since the last clock line.
Timers that are due at the same instant get a line each.

### `stateDurable`

The run starts in the spec's initial state, and the service keeps its state to the end.
So there is no data from before the first line, and no restart.
To specify a restart that loses state, write the loss as an event of an external that the spec declares.

## Examples by hand

An example is a trace that shows what the service must do.
Write it in a directory of `examples/`, such as `examples/handwritten/`, and give that directory to `verify`.
Do not use `examples/generated/` or `examples/generated_runs/`, which belong to tazuna.
Do not give `verify` the whole of `examples/`, because it reads every `.jsonl` file below the directory that you give it.
The [todo tutorial](../samples/todo/README.md) shows an example.

## The traces that tazuna writes

| What the trace is | Its file | Where a line names it |
| --- | --- | --- |
| A run that breaks a property or reaches an output kind | `examples/generated/<target id>.jsonl` | `trace` of the `Target.violated` or `Target.reached` line |
| A long run of a service | `examples/generated_runs/<service>/<number>.jsonl`, with numbers from `01` to `50` | Below the `directory` of the `Generate.written` line |

A target id has the kind of target under `outputs/` or `properties/`, as in `todo/outputs/command.add/accepted`.
A kind and its names are joined by `.`, and an owner stands a level above what it owns.
Names stand as the spec writes them.
No two targets share a file: `check` refuses two variants that differ only by case, and other names have only lower-case letters, digits and `_`.

tazuna owns both directories whole and [deletes what is in them](commands.md#tazuna-writes-only-its-write-targets).

### What verify says about them

Each run of `generate` passes, if `verify` can read it within its limit of tries.

The file of a run that breaks a property other than a deadline gives `Verify.fault` if the run ends in a request.
If it ends in another input, no line is promised.

A run that meets a deadline late gives `Verify.passed`, because `verify` checks no deadline.
[Guarantees](guarantees.md#limits) lists what else is not checked.
