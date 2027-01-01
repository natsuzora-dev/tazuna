# Concepts

Read this before you write your own spec.
It says what the parts of a spec are, how they fit, and where each thing you know belongs.
It builds on the [todo tutorial](../samples/todo/README.md).
[HexDocs](https://hexdocs.pm/tazuna/) says what each function takes.

## The parts on one map

The language has 19 functions:

| To say | Use |
| --- | --- |
| The whole, and who is in it | `spec`, `service`, `external` |
| What someone asks a service | `on_command`, `on_query` |
| What else a service reacts to | `on_message`, `on_timer` |
| What goes from one to others | `topic`, `send` |
| What an external hears and sends | `receives`, `sends` |
| Give a new thing an id | `new_id` |
| What must be true, or done in time | `rule`, `deadline` |
| What has happened, for a rule to ask | `sent`, `heard`, `own_events` |
| How far `explore` looks | `model`, `limit` |

Tables, bags, dates and times have modules of their own, such as `tazuna/table`.

Each input, rule, deadline and topic is returned by a function of its own, and that function names it in the lines that tazuna prints.
Lists such as `inputs` or `always` hold calls of those functions.
Make these functions private (`fn`), since Gleam then warns of one that no list holds.
A service and an external take their name as text.
Every field is written, an empty one as `[]`.

## A spec is services and externals

A service has data that only its own events change.
What other services keep, it cannot read.
It learns of them only through their messages.

An external is someone outside, such as a mail provider or a card company (made up).
You have no code for it, so you write only what you count on: the topics that it `receives`, the topics that it `sends`, what it promises about them, and what it must do by what time.
tazuna assumes all of this and never proves it.

It does check that the external can keep all of it.
For a deadline such as "the card company answers within five minutes", `prove` asks whether, when it is due, there is an answer that breaks none of the company's promises.
The line has `can_keep` in the name of its rule.
Without such an answer the clock would have to stop there, and every later deadline would hold for nothing.

Write a part as a service when you decide what it does.
Write it as an external when someone else does.

## What happens in a step

A step is one input and all that it causes.
An input is one of these:

- a command,
- a message that arrives,
- a timer that fires,
- messages that another service or an external sends,
- time going by.

The first three are what a service reacts to.
It gives events, and `apply` changes the data with them, one after the other, in the order of the list.
Each event may send messages, as the `messages` of a `send` say.
Then the rules are judged.

A command can be turned away before it is a step: when `allows` does not let the caller ask, or what is asked breaks a rule in `requires`.
A command can also be refused: `events` returns `Error` with the reason.
A query only gives an answer and changes nothing.

The state is all there is at one moment: the data, the time, the events so far, and the messages sent and heard.
Only rules can ask about the past.
`events` is given the data, so a service must keep in its data whatever it needs to decide.

## Data, event or message

| Kind | What it is | In the todo |
| --- | --- | --- |
| Data | What the service must keep to decide what to do next | the table of tasks |
| Event | Something that happened in this service. It is the only thing that changes data. | `Added`, `Completed`, `Reminded` |
| Message | What others may hear. A service makes it from an event. | the `Mail` to the mail provider |

Others never see an event.
Put into a message only what its hearers need, and make the message from the event in `send`.

A topic carries messages of one type.
One service or external sends on it, and at least one must hear it.
A service hears a topic in one `on_message`, and never a topic that it sends on itself.
Topics and message types stand in a module that the services share.

## Messages on the way

A message arrives late, and in any order, across topics too.
It may arrive more than once, and each arrival runs `events` again.
`late_by: AtMost(...)` says that it arrives at least once, and no later than that after it was sent.
`NoLimit` says that it may come after any time, or never.
Then no deadline can rest on it, and `verify` cannot say that it never came. The same is true of a timer.

So a service keeps in its data what tells a copy apart: an id, a number, or a status.
For example, a library's mail service keeps the loans for which it already wrote a letter (made up).

`AtMost` must be longer than zero.

## Time

A spec reads no clock and cannot write an instant.
It gets one from the step (`step.now`), from a message with its time, or by moving another by a duration.

So a time to act is data.
In the todo, `apply` stores the time of the reminder with the task.
`on_timer` reads it from each row, and fires when it has come.

No scheduler fires at the exact time, so a timer says how late it may be: `late_by`.
With `NoLimit`, it may fire any time after it is due, or never.

`duration.divide` makes a number of a length of time, such as the minutes of a ride to pay for.

Dates have no time zone, and no calendar is built in beyond `tazuna/calendar`.
A time zone or a list of holidays changes over the years, so let it come from outside, as a command or a message.

## Ids and order

`new_id(step, "task")` makes a new id.
The same step and label give the same id, so two new things in one step need two labels.
Two ids are equal or not. None is earlier or later than another.

The spec writes every order that matters.
Events are a list, applied in order.
Messages of one step are a `Bag`, which has no order, and no rule can depend on one.
Messages from different steps arrive in any order.
`bag.min_by` returns `Error(Tie)` where two items are equal, and picks neither.
The order in which you list services or inputs means nothing.

## Rules that nobody wrote

A `late_by` has a name in the lines that tazuna prints, `<service>.late_by.<function>`, after the `on_message` or `on_timer` that has it.
For a message it is something that tazuna counts on: `verify` reports a message that came later.

For a timer with a limit, `prove` also judges it as a rule: no step makes a row that is already overdue by more than the limit.
`prove` judges one more rule for a service with such a timer, `<service>.time_goes_on`.
When the timer fires, its events must not leave the row due again at once, or the clock could never move on.
So they remove the row, or give it a later time, or change it so that `due` gives `None`.

## Which rule to write

| Rule | Where | Judged | It sees | Others may rest on it |
| --- | --- | --- | --- | --- |
| `always` | `always` of a service | at the start and after every step | the data and the past | no |
| `ensures` | `ensures` of a command | after the command was accepted | the data before and after, who asked for what, the step | no |
| Promise | `promises` of `send` or `sends` | when the message is sent | the message, its time, what was sent before it and with it | yes |
| Deadline | `deadlines` | once, at the time that `by` gives | the message, what was sent | yes |
| Own deadline | `own_deadlines` of a service | the same | the message or event, its own past | no |

Ask these:

- Must it be true at every moment? `always`.
- Is it about what one command does? `ensures`.
- Does someone else rely on it about a message? A promise.
- Must something happen by a time? A deadline, and `own_deadlines` if only this service cares.

A deadline's `by` gets the message or event and the time, and returns the time when `done` is judged, or `None` for nothing owed.
`done` must be true at that time, so it often asks what has happened: "the task was completed or reminded of".

A rule about a past event often needs a partner: an `always` rule that ties the event to the data.
The todo's deadline needs "a task stays in the table until it is completed or reminded of".

## What others may rest on

tazuna checks each service against the others' promises and deadlines, not their code.
If your service counts on something from another, that other must promise it.
Two services may rest on each other's promises.

## When `prove` says undecided

`prove` does not follow runs.
It takes any state in which the rules hold and asks whether one step from there can break a rule.
`Rule.undecided` says that it has neither a proof nor a run that breaks the rule.
There are two reasons, and the line shows which:

- `brokenFrom`: `prove` found a state and a step that breaks the rule from there. The rules may not say enough about the state.
- `gaveUp`: `prove` reached a limit before it had an answer.

For a deadline of an external, the line may have `noMessageFound`: `prove` found no message with which the external could keep it.

### The rules do not say enough

`prove` knows of a state only what the rules say about it.
Ask whether the service can ever be in the state that it shows.
If it cannot, write the rule that says so, as an `always` rule: `prove` judges it like any other.
If it can, the spec is wrong: change the service, or the rule that breaks.
`explore` helps if you do not know, since a run that breaks the rule settles it.
Do not make a rule weaker only to get rid of the line.

The todo tutorial shows [a case from start to end](../samples/todo/README.md#when-prove-cannot-tell).

### `prove` gave up

A billing service (made up) keeps each invoice with its lines and with what was paid, and the sum that is open over all invoices.
One rule says that no invoice is paid more than its lines ask.
Another says what `open` is:

```gleam
fn the_open_is_that_of_the_rows() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    data.open
    == bag.sum(table.values(data.invoices), of: fn(row) {
      total(row.lines) - row.paid
    })
  })
}

fn total(lines: List(Line)) -> Int {
  bag.sum(bag.from_list(lines), of: fn(line) { line.price })
}
```

Here is a sum within a sum: over the invoices, and inside it over the lines of each.
`prove` gives up on it:

```json
{"kind":"Rule.undecided","rule":"billing.always.the_open_is_that_of_the_rows","gaveUp":[{"input":{"in":"command","name":"issue"},"why":"z3 gave no answer within its limit of 10000000"}]}
```

So keep the inner sum in the data.
`Invoice` gets a field `asked`, which `apply` fills with `total(lines)`.
An `always` rule says what the field is, and the rule above adds up the field:

```gleam
fn asked_is_the_total_of_the_lines() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.invoices, satisfying: fn(_invoice, row) {
      row.asked == total(row.lines)
    })
  })
}

fn the_open_is_that_of_the_rows() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    data.open
    == bag.sum(table.values(data.invoices), of: fn(row) {
      row.asked - row.paid
    })
  })
}
```

Now all hold.

### A rule that holds as long as others do

`Rule.holdsIf` means that the rule holds as long as the rules in `theseHold` do. Settle those.
`gleam run -m tazuna -- explain Rule.undecided` says what to do with each field of an undecided line.

## A model says how far to look

`spec()` says what the services mean.
A model is a function beside it, such as `small`, and says how far `explore` and `generate` look.
It changes nothing of what the spec means, and `prove` takes none.

`at_most` is how much each table, bag or list of the data may hold.
`limit` changes that for one of them.
Small numbers are a good start, as long as two things can differ.
`values` adds numbers, texts or dates that `explore` would not find in the spec.

## What Gleam a spec may use

A spec is Gleam, but not all of Gleam.
From Gleam's own library, most of `gleam/bool`, `gleam/int`, `gleam/option` and `gleam/result` can be used, and of `gleam/list` these: `all`, `any`, `append`, `contains`, `count`, `filter`, `filter_map`, `flat_map`, `flatten`, `length`, `map` and `reverse`.
A function may not call itself, and a `Float` is not allowed: count cents or milliseconds in an `Int`.
`check` prints a line for each such place and says what to write instead.

## Next

- [Guarantees](guarantees.md): what each answer claims.
- [Commands](commands.md): each command.
- [Traces](traces.md): how a program writes down what it did.
- [Shop sample](../samples/shop/README.md): promises between services.
