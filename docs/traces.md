# Traces

A trace is a log of one run of one service, as JSON lines.
`test` writes a scenario's trace as its snapshot, `explore` and `search` write traces as test inputs, and `verify` reads an implementation's traces.
This page is the format an implementation's recorder writes and the way `verify` compares it with the spec.

## A trace is a header, then in and out lines

This is the snapshot of the todo sample's scenario, `samples/todo/spec/snapshots/todo/remind the open task.jsonl`:

```json
{"service":"todo","trace":1}
{"caller":{"tag":"User"},"id":"1","in":"request","input":"","name":"add","time":0}
{"cause":"rules","out":"answer","outcome":"invalid","rules":["title is not empty"],"time":0,"to":"1"}
{"caller":{"tag":"User"},"id":"2","in":"request","input":"Buy milk","name":"add","time":0}
{"out":"answer","outcome":"accepted","time":0,"to":"2"}
{"out":"event","time":0,"value":{"tag":"Added","task":{"fresh":"id1"},"title":"Buy milk"}}
{"caller":{"tag":"User"},"id":"3","in":"request","input":"Call the bank","name":"add","time":0}
{"out":"answer","outcome":"accepted","time":0,"to":"3"}
{"out":"event","time":0,"value":{"tag":"Added","task":{"fresh":"id2"},"title":"Call the bank"}}
{"caller":{"tag":"User"},"id":"4","in":"request","input":{"fresh":"id1"},"name":"complete","time":0}
{"out":"answer","outcome":"accepted","time":0,"to":"4"}
{"out":"event","time":0,"value":{"tag":"Completed","task":{"fresh":"id1"}}}
{"caller":{"tag":"User"},"id":"5","in":"request","input":null,"name":"open tasks","time":0}
{"out":"answer","outcome":"answered","output":1,"time":0,"to":"5"}
{"in":"clock","time":3600000}
{"in":"clock","key":{"fresh":"id2"},"machine":"reminder","time":3600000}
{"out":"event","time":3600000,"value":{"tag":"Reminded","task":{"fresh":"id2"},"title":"Call the bank"}}
{"external":"mailer","id":"r1","input":{"subject":"Call the bank","tag":"Mail"},"name":"send","out":"request","time":3600000}
{"in":"answer","ok":null,"time":3600000,"to":"r1"}
```

The header names the service.
Each later line is an input of the service (`in`) or an output (`out`), with the service's time in milliseconds.
The inputs are requests, answers to the service's requests, events of subscribed sources, and clock lines.
An event input names its source and carries the event, as in `{"in":"event","name":"order","time":0,"value":{"amount":1,"order":"0","tag":"PaymentRequested"}}` from the shop sample.
Where a service subscribes to two sources of one name, which two owners may list with other event types, the line names each as `<owner>.<name>`, such as `orders.order`, as `explore` and `search` name an event's kind.
The event the subscription's `wrap` makes of the value follows from the spec and the line, so no line writes it.
The `out` lines after an event input hold the rest of what the service did about it, such as the events its own commands applied and the requests it sent.
A clock line moves time to its `time`, and a clock line with `machine` and `key` also fires that instance's timer.

## Every value is written exactly

- A custom type's value is an object whose `tag` names the variant, with exactly the variant's fields beside it.
- A bag or a table is an array.
- A date is its day number, negative before day 0, 1970-01-01. It counts days from the instant JavaScript's `Date.now` counts milliseconds from, so a recorder whose clock gives those milliseconds writes `Date.UTC(y, m - 1, d) / 86_400_000` for a day and reads one back with `new Date(day * 86_400_000)`. A line's `time` may start anywhere, because no outcome depends on where time starts, but day 0 is fixed, because a spec names days with `date.from_epoch_day` and `tazuna/calendar` reads their weekdays. A trace writes no calendar label: printing one is the logging adapter's job, so no calendar sits in the trusted base.
- A number is an integer of any length. It is read and written exactly, also past 2^53, so a JavaScript recorder needs a JSON parser that keeps big integers.
- Each kind of line has exactly the keys the table below lists, and the header has exactly `service` and `trace`. No object names a key twice.

<!-- gen-dsl: line kinds -->
| Kind | Other keys |
| --- | --- |
| `"in":"clock"` | `time` |
| `"in":"clock"` | `key`, `machine`, `time` |
| `"in":"request"` | `caller`, `id`, `input`, `name`, `time` |
| `"in":"answer"` | `ok`, `time`, `to` |
| `"in":"answer"` | `error`, `time`, `to` |
| `"in":"event"` | `name`, `time`, `value` |
| `"out":"answer"`, `"outcome":"accepted"` | `time`, `to` |
| `"out":"answer"`, `"outcome":"answered"` | `output`, `time`, `to` |
| `"out":"answer"`, `"outcome":"rejected"` | `rejection`, `time`, `to` |
| `"out":"answer"`, `"outcome":"invalid"`, `"cause":"callers"` | `time`, `to` |
| `"out":"answer"`, `"outcome":"invalid"`, `"cause":"rules"` | `rules`, `time`, `to` |
| `"out":"event"` | `time`, `value` |
| `"out":"request"` | `external`, `id`, `input`, `name`, `time` |
<!-- gen-dsl: end -->

`verify` reads any other key, or a key that holds another JSON type, as `Verify.invalid`, never as absent.

## An id says where it comes from

An id from outside the service is its name as a string, such as `"0"` for an order another service made.
An id the service made is `{"fresh":"id1"}`.
The tag is written, not inferred, because an implementation's own ids and outside names can be the same strings, such as a ticket numbered `1` opened for user `1`.

A trace that tazuna writes names fresh ids `id1`, `id2`, and the service's requests `r1`, `r2`, in the order they first appear.
An implementation names them its own way, and `verify` binds its names to the spec's.

## verify compares each window as a multiset

The `out` lines after an `in` line, up to the next `in` line, form its window.
`verify` replays each `in` line as the spec's input and compares the window with the spec's `out` lines as a multiset, so the order in which an implementation writes one window never decides the verdict.
One binding, one to one, names the spec's fresh ids and request ids by the trace's names, each from its first appearance on an `out` line.
An outside id compares as its string and needs no binding.
Where the names bind more than one way, `verify` passes the trace if one binding reads every window, and otherwise reports the furthest line a binding reaches, a fault there over a difference.
A trace whose last line is a request with no answer after it, as `explore` and `search` write for a fault at a request, cannot pass, so the first binding that faults at that request decides it.

An `in` line the state does not enable, such as an answer to no pending request or a clock line that names a timer that is not due, is `Verify.differs`, since the implementation did what the spec refuses.
`Verify.invalid` is for a line that cannot be read, such as a name the service does not list or a fresh id no `out` line showed yet, and for a trace with no line after its header, which compares nothing.
A header's `trace` is the number of the format the trace is in, 1 for the format this page describes. A trace whose header names another number gets `Verify.invalid` with cause `otherFormat`, which names both numbers.

A trace's times carry only their differences.
`verify` reads a trace from the initial state at the time of its first line, so a recorder writes its own clock's values as they are.

## What a recorder must keep

The spec's model of a run asks three things of the implementation, which no trace can show. Every `Verify.passed` and `Verify.differs` line lists them in its `assumes` as `inputsOneAtATime`, `timeOnClockLines` and `stateDurable`, with `checkedBy` `recorder`:

- The implementation finishes an input before the next `in` line, so all of an input's `out` lines come before it. A recorder that takes inputs concurrently lets one input at a time into each service.
- Time moves and timers fire only on clock lines. A clock line fires at most one timer, so timers due at one instant fire on separate clock lines.
- State is durable. A run has no restart. To specify a restart that loses state, write the loss as an event from a declared external.
