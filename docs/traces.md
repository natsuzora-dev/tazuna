# Traces

A trace is a log of one run of one service, as JSON lines.
`explore` and `search` write traces as test inputs, an implementation's recorder writes traces of its runs, and a trace you write by hand is an example of what the service must do.
`verify` compares each of them with the spec.
This page is the reference for the format and for how `verify` compares a trace with the spec.

## A trace is a header, then in and `out` lines

This is a test input of the todo sample, `samples/todo/spec/examples/generated/todo/pairs/command.complete/response.mailer.send.Ok.jsonl`:

```json
{"format":1,"service":"todo"}
{"caller":{"User":{}},"id":"1","in":"request","name":"add","payload":"Buy milk"}
{"out":"response","outcome":"accepted","to":"1"}
{"out":"event","value":{"Added":{"task":{"fresh":"id1"},"title":"Buy milk"}}}
{"advance":3600000,"in":"clock"}
{"in":"timer","key":{"fresh":"id1"},"machine":"reminder"}
{"out":"event","value":{"Reminded":{"task":{"fresh":"id1"},"title":"Buy milk"}}}
{"external":"mailer","id":"r1","name":"send","out":"request","payload":{"Mail":{"subject":"Buy milk"}}}
{"caller":{"User":{}},"id":"2","in":"request","name":"complete","payload":{"fresh":"id1"}}
{"out":"response","outcome":"accepted","to":"2"}
{"out":"event","value":{"Completed":{"task":{"fresh":"id1"}}}}
{"in":"response","ok":null,"to":"r1"}
```

The header names the service, and its `format` is the number of the format the trace is in, 1 for the format this page describes.
A trace whose header names another number gets `Verify.malformed` with cause `otherFormat`, which names both numbers.
The number moves only when a trace in the format would read differently, so every trace that an earlier release with the same number wrote or verified still verifies.

Each later line is an input of the service (`in`) or an output (`out`).
The inputs are requests, responses to the service's requests, events of subscribed topics, clock lines and timer lines.
An event input names the service or external that lists its topic in `declaredBy`, the topic in `name`, and carries the event, as in `{"declaredBy":"orders","in":"event","name":"order_events","value":{"PaymentDue":{"amount":1,"order":"0"}}}` from the shop sample.
Every event input writes `declaredBy`, as every request to an external writes `external`, so an event input reads the same however many topics of one name the service subscribes to.
The event the subscription's `wrap` makes of the value follows from the spec and the line, so no line writes it.
The `out` lines after an event input hold the rest of what the service did about it, such as the events its own commands applied and the requests it sent.
A trace starts at time 0.
A clock line moves time on by its `advance`, a count of milliseconds, and no other line moves it or holds a time.
A timer line fires the timer of the instance its `machine` and `key` name, at the time the clock lines brought.

## Every value is written exactly

- A custom type's value is an object with one key, the variant's name, which holds an object of exactly the variant's fields, as in `{"Added":{"task":{"fresh":"id1"},"title":"Buy milk"}}`. A variant without fields holds `{}`, as in `{"User":{}}`.
- A bag or a table is an array.
- A date is its day number. Day 0 is 1970-01-01, and a day before it is negative.
  - Day 0 starts at the instant from which JavaScript's `Date.now` counts milliseconds, so a recorder whose clock gives those milliseconds writes `Date.UTC(y, m - 1, d) / 86_400_000` for a day and reads one back with `new Date(day * 86_400_000)`.
  - A trace's time 0 may be any instant of the recorder's clock, because no outcome depends on where time starts. Day 0 is fixed, because a spec names days with `date.from_epoch_day` and `tazuna/calendar` reads their weekdays.
  - A trace writes no calendar label. Printing one is the logging adapter's job, so no calendar sits in the trusted base.
- A number is an integer of any length. It is read and written exactly, also past 2^53, so a JavaScript recorder needs a JSON parser that keeps big integers.
- Each kind of line has exactly the keys the table below lists, and the header has exactly `format` and `service`. No object names a key twice.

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

`verify` reads any other key, or a key that holds another JSON type, as `Verify.malformed`, never as absent.
A negative `advance` and an empty line are `Verify.malformed` too: no line moves time back, and none is skipped.

## An id says where it comes from

An id from outside the service is its name as a string, such as `"0"` for an order another service made.
An id the service made is `{"fresh":"id1"}`.
The `fresh` key is written, not inferred, because an implementation's own ids and outside names can be the same strings, such as a ticket numbered `1` opened for user `1`.

A trace that tazuna writes names fresh ids `id1`, `id2`, and the service's requests `r1`, `r2`, in the order they first appear.
An implementation names them its own way, and `verify` binds its names to the spec's.

## verify compares each window as a multiset

The `out` lines after an `in` line, up to the next `in` line, form its window.
`verify` replays each `in` line as the spec's input and compares the window with the spec's `out` lines as a multiset, so the order in which an implementation writes one window never decides the verdict.
One binding, one to one, names the spec's fresh ids and request ids by the trace's names, each from its first appearance on an `out` line.
An outside id compares as its string and needs no binding.
Where the names bind more than one way, `verify` passes the trace if one binding reads every window, and otherwise reports the furthest line a binding reaches, a fault there over a difference.
A trace whose last line is a request with no response after it, as `explore` and `search` write for a fault at a request, cannot pass, so the first binding that faults at that request decides it.

`Verify.malformed` is for a line the trace alone shows wrong, such as a name the service does not list, a fresh id no `out` line showed yet, or a response to a request id no `out` line showed, and for a trace with no line after its header, which compares nothing.
`Verify.differs` is for what only the spec's state shows wrong: a window unlike the spec's `out` lines, or an `in` line the state does not enable, such as a response to a request that is no longer pending or a timer line whose timer is not due, since the implementation did what the spec refuses.

## What a recorder must keep

The spec's model of a run asks four things of the implementation, which no trace can show. Every `Verify.passed` and `Verify.differs` line lists them in its `assumes` as `traceFaithful`, `inputsOneAtATime`, `timeOnClockLines` and `stateDurable`, with `checkedBy` `recorder`:

- The trace is true to what crossed the service's boundary. It has an `in` line for every input the implementation received, none dropped, in the order received, and each line states in the spec's terms what the implementation received or sent. `verify` reads only the trace, so an input dropped with its `out` lines, or a line that misstates what crossed, can leave a trace that still replays.
- The implementation finishes an input before the next `in` line, so all of an input's `out` lines come before it. A recorder that takes inputs concurrently lets one input at a time into each service.
- Time moves only on clock lines, and a timer fires only on its timer line. A recorder writes how far its clock moved since the last clock line, and timers due at one instant fire on separate timer lines.
- The run starts in the spec's initial state, and the service holds its state unbroken to the end. The implementation keeps no data from before the trace's first line and does not restart. To specify a restart that loses state, write the loss as an event from a declared external.

## Examples are traces you write or tazuna writes

An example is a trace that shows what the service must do: its `in` lines, and the `out` lines the spec must give for each.
Both kinds of example are traces in this format, and `verify` takes the directory that holds them as `<traces-dir>`.

You write an example by hand in a directory of `examples/` other than `examples/generated/`, such as `examples/handwritten/`.
Pass that directory to `verify`, not `examples/`, since `verify` reads every `.jsonl` file below the directory it is given.
[The todo sample](../samples/todo/README.md#write-an-example-by-hand) shows one.

`explore` and `search` write their examples in `examples/generated/` of the Gleam project, which no argument names:

| Example | Path | The line that names it |
| --- | --- | --- |
| A run that breaks a property or reaches an output kind | `examples/generated/<target id>.jsonl` | The `trace` of `Target.violated` or `Target.reached`. |
| A run that takes a pair of input kinds in a row | `examples/generated/<service>/pairs/<first>/<second>.jsonl` | A `trace` in the `pairsCovered` of `Explore.coverage`. |

A target id puts a target's kind under `outputs/` or `properties/`, as in `todo/outputs/command.add/accepted`.
A path joins a kind and its names by `.` and puts an owner a level above what it owns.
It holds each name as the spec writes it. A handle's name has only lower-case letters, digits, and `_`, and a variant's name keeps its case: `check` refuses two variants that differ only by case.
In a pair's path, each input kind is written as `command.<command>`, `query.<query>`, `response.<external>.<name>`, `event.<declaredBy>.<topic>`, `clock`, or `timer.<machine>`, with `.<variant>` added for a kind split by variant.
For example, `todo/pairs/command.add/response.mailer.send.Ok.jsonl` takes a request for `add` and then an `Ok` response from the mailer.
No two targets or pairs share a file.

tazuna owns the whole of `examples/generated/`, and [tazuna writes only its write targets](guarantees.md#tazuna-writes-only-its-write-targets) says what each run deletes there.

`verify` reads an example of a run that breaks a property as follows, and [Limits](guarantees.md#limits) lists what `verify` does not check:

| Example | Line |
| --- | --- |
| A run that breaks a property other than a deadline, ending in a request for a command or query | `Verify.fault` |
| A run that breaks a property other than a deadline, ending in another input | No line is promised. |
| A run that meets a deadline late | `Verify.passed` |
