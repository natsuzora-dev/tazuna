| Kind | Exit code | About | What it claims | What to do next |
| --- | --- | --- | --- | --- |
| `Rule.holds` | 0 | a rule | In every run in which the externals keep their promises and deadlines, and messages and timers come within their `late_by`, the rule is never broken, whatever happens to the other rules of the spec. For a name with `can_keep`: whenever this deadline of the external is due, there is a message that it can send to keep the deadline, and that breaks none of its promises. Where every rule of the spec holds, time can also go on from each moment of such a run. | Nothing. |
| `Rule.holdsIf` | 2 | a rule | The rule holds as long as the rules in `theseHold` do. In every run in which the externals keep their promises and deadlines, and messages and timers come within their `late_by`, and in which none of those is broken, this one is never broken. In the step that breaks one of them it may be broken too. For a name with `can_keep`, `Rule.holds` says what it means that it holds. | Settle the rules in `theseHold`. Each has a line of its own. |
| `Rule.undecided` | 2 | a rule | Neither a proof nor a run that breaks the rule was found. From each state in `brokenFrom`, one step breaks it, and all that is known of every state holds there; whether any run comes to that state is not known. Of a kind of step that is not named here, it is shown that it keeps the rule, or keeps it as long as the other rules hold. `noMessageFound` does not say that there is no such message. | If the line has `brokenFrom`: look at `state`, and ask whether the service can ever be in it.<br>If it cannot, write an `always` rule that says so, and run `prove` again.<br>If it can, the spec is wrong. Change the service or the rule.<br>If you do not know, run `explore`. It looks for a run that breaks the rule.<br>If the line has `noMessageFound`: let the external promise less, or give it more time.<br>If the line has `gaveUp`: split the rule in two, or write what the step needs as an `always` rule of its own.<br>If the line has `gaveUp` and the rule adds up sums: keep each inner sum in the data, with an `always` rule that says what it is, and add up what is kept. |
| `Rule.violated` | 1 | a rule | The run in `trace` begins at the start of the service. The other services and the externals keep their promises and deadlines before its last step, and their promises in it. The last step breaks the rule. | Read `lastStep`, and then the run.<br>Change the service or the rule.<br>Run `explore` again. |
| `External.assumed` | 0 | an external | Nothing. It says what every claim about a rule counts on. | Make sure that the external really promises this.<br>Watch whether it keeps to it once the program runs. |
| `Explore.tried` | 0 | a service | Each thing in `seen` happens at the end of a run of this service, in the file with its name in `examples/generated`. Nothing is claimed of what is in `notSeen`: these runs did not show it, and another run may. | For each thing in `notSeen`, ask whether it should happen.<br>If it should, look for what keeps the service from it.<br>If nothing does, give the model more `values` or more room. |
| `Generate.written` | 0 | a service | Each file in `directory` is a run of the service from its start, and `verify` passes it. | Play the inputs of each run to your program, and record what it does.<br>Run `verify` on what was recorded. |
| `Verify.passed` | 0 | a trace | The trace tells of one run of the service, from its start on: each input can happen then, and what comes out is what the spec does. No rule of the service is broken in it, but perhaps those in `notJudged`. Whether the other services and the externals keep their promises in it is not looked at. All this is true of the real program as long as its recorder writes down every input and output, one input after the other, writes down the time that goes by, and the program loses none of its data. | Nothing. |
| `Verify.differs` | 1 | a trace | Up to this line the trace agrees with the spec. Here the trace says one thing and the spec another. | Decide which of the two is right, and change the other.<br>If `cause` is `late` and its `rule` has `late_by` in it: the program was slower than the spec lets it be. |
| `Verify.broken` | 1 | a trace | Up to this line the service did what the spec says, and by doing so it breaks these rules here. | See whether the other services and the externals kept their promises in this trace.<br>If they did, the spec is wrong and not the program. Run `prove`. |
| `Verify.malformed` | 1 | a trace | This line cannot stand in a trace of this spec. Nothing is said of the program. | Change what records the trace, as `message` says. |
| `Verify.undecided` | 2 | a trace | Nothing. tazuna reached its limit at this line before it knew which name of the trace is which id of the spec. | Record a shorter trace. |
| `Check.passed` | 0 | the spec | The spec can be read, and its parts fit together. Nothing is said of its rules. | Run `prove`. |
| `Restricted.unreadSyntax` | 1 | a place in the code | Gleam takes this code, and the parser that tazuna reads specs with does not. | Write that code in another way. What older Gleam takes is read. |
| `Restricted.float` | 1 | a place in the code | The spec uses a Float. Two machines can round one differently, so nothing exact can be proved of it. | Count in an Int of the smallest unit, such as cents or milliseconds. |
| `Restricted.highCodePoint` | 1 | a place in the code | A text has a character above U+2FFFF, which z3 has no text for. | Write another character. |
| `Restricted.bitArray` | 1 | a place in the code | The spec uses a bit array, which has no meaning in a proof. | Keep the value as an Int, a String or a type of your own. |
| `Restricted.panic` | 1 | a place in the code | The spec calls `panic`. A spec gives an answer in every case. | Give an answer for this case too, such as an `Error`. |
| `Restricted.todo` | 1 | a place in the code | The spec has a `todo`, so a part of it is not written. | Write that part. |
| `Restricted.echo` | 1 | a place in the code | The spec uses `echo`, and a spec does nothing but give a value. | Take the `echo` away. |
| `Restricted.letAssert` | 1 | a place in the code | The spec uses `let assert`, which stops where the pattern does not match. A spec never stops. | Use `case`, and give an answer for the other values too. |
| `Restricted.assert` | 1 | a place in the code | The spec uses `assert`, which stops where it is not true. A spec never stops. | Write what must hold as a rule. |
| `Restricted.listPattern` | 1 | a place in the code | A list is taken apart. How many items it has shows only when the spec runs, and a proof is about every length. | Ask of all items with `list.any` or `list.all`, or keep them in a `Table` or a `Bag`. |
| `Restricted.stringPrefixPattern` | 1 | a place in the code | A text is taken apart by a pattern, which a proof cannot follow. | Keep what the text says as a type of your own. |
| `Restricted.external` | 1 | a place in the code | A function of the spec is written in another language, so nothing says what it gives. | Write in Gleam what a proof needs to know of it. |
| `Restricted.foreignFunction` | 1 | a place in the code | A function of a library is used that has no meaning in a spec. | Use the function that `message` names, or write it in the spec. |
| `Restricted.foreignType` | 1 | a place in the code | A type of a library is used that says nothing of what it holds. | Define a type of your own that does. |
| `Restricted.recursion` | 1 | a place in the code | A function calls itself, or two call each other, and a proof cannot follow that to an end. | Ask of a whole collection at once, with `list.any`, `bag.sum` or `table.filter`. |
| `Restricted.recursiveType` | 1 | a place in the code | A type holds itself, so its values can be of any depth. | Keep the parts in a `Table` by id, and let one name another by its id. |
| `Restricted.incomparable` | 1 | a place in the code | Two functions are compared, and nothing can tell whether two functions are the same. | Compare what they give. |
| `Restricted.functionInData` | 1 | a place in the code | A function is kept in a value. | Keep a value that says which function is meant, and choose with `case` where it is used. |
| `Restricted.structureValue` | 1 | a place in the code | A part of the spec, such as an input or a rule, is used as a value or is chosen with `case`. | Return each part from a function of its own, and write its call in the list where the part belongs. |
| `Restricted.annotationNeeded` | 1 | a place in the code | Nothing says what type something has. | Write the type. |
| `Restricted.unwrittenEvents` | 1 | a place in the code | How many events a step gives shows only when it runs. A proof goes through them one by one. | Let one event hold the whole list, or write the events out. |
| `Illegal.noSpec` | 1 | a place in the code | The root module has no function `spec`. | Write `pub fn spec() -> tazuna.Spec`, or name another module. |
| `Illegal.notFunctionBody` | 1 | a place in the code | A part of the spec is written in place, so it has no name for a verdict to use. | Write a function that returns it, and call that function here. |
| `Illegal.nameNotLiteral` | 1 | a place in the code | A name or a label is computed. Which one it is has to stand in the text. | Write it as a text between quotes. |
| `Illegal.nameCharacters` | 1 | a place in the code | A name is not in snake case, as the names of functions are that stand beside it in a verdict. | Use small letters, digits and `_`, and a letter first. |
| `Illegal.duplicateName` | 1 | a place in the code | Two things have one name, or names that a disk may take for one. A verdict could not say which of them it speaks of. | Rename one of them. |
| `Illegal.tableKey` | 1 | a place in the code | The key of a table holds a list, a table or a bag. Two such keys can be equal without being alike. | Use an id for the key, or a type without those. |
| `Illegal.notPlain` | 1 | a place in the code | A `Step` is kept in data, an event, a message or an ask. Ids made from it later would not be new. | Keep the id itself, or the time. |
| `Illegal.duplicateSender` | 1 | a place in the code | A topic is sent by more than one output, so nobody could tell whose promises its messages have. | Give each sender a topic of its own. |
| `Illegal.heardTwice` | 1 | a place in the code | A service hears one topic in two inputs. A message reaches a service once. | Do both in one input. |
| `Illegal.hearsItself` | 1 | a place in the code | A service hears a topic that it sends on. | Do it in the step that sends, or later by a timer. |
| `Illegal.nobodyHears` | 1 | a place in the code | Messages are sent on a topic, and no service and no external hears them. | Add the missing `on_message` to a service, or write in an external that it `receives` them. |
| `Illegal.nobodySends` | 1 | a place in the code | A topic is heard, received by an external or waited for by a deadline, and no service and no external sends on it. What is said of its messages holds for none. | Add the missing `send` to a service, or write in an external that it `sends` them. Or take away what waits for them. |
| `Illegal.unheard` | 1 | a place in the code | A rule asks what was heard on a topic that the service has no `on_message` for. | Add the input, or ask `history`. |
| `Illegal.otherEvent` | 1 | a place in the code | An own deadline after `own_events` takes them for events of another type than those of its service. | Take the type of the service's events, or let the deadline be after a topic. |
| `Illegal.noDelay` | 1 | a place in the code | A message has to be heard in the instant it is sent. Two services that answer each other would stop the clock. | Give `late_by` a duration above zero. |
| `Illegal.minimum` | 1 | a place in the code | A number is below the least that it can be. | Write the number that `message` names, or more. |
| `Illegal.startBreaks` | 1 | a place in the code | What a service starts with breaks a rule, before anything has happened. | Start with other data, or change the rule. |
| `Illegal.limit` | 1 | a place in the code | A `limit` of a model is not on one collection of the data of a service, two are on the same one, or `OutsideIds` stands twice. | Read one field in it and nothing else, and write one limit for each collection and one `OutsideIds`. |
| `Illegal.pastBounds` | 1 | a place in the code | What a service starts with is more than the model lets it have. | Raise `at_most`, or give that collection a `limit`. |
| `Build.failed` | 1 | the run of tazuna | `gleam build` refused the code. What it says is on the standard error output. | Change what Gleam names.<br>Run the command again. |
| `Usage.arguments` | 3 | the run of tazuna | The command cannot be run as it was written. Nothing was judged. | Do what `message` says. |
| `System.error` | 3 | the run of tazuna | A file, a program or a download that the command needs was refused, or z3 took ten minutes for one question. Lines printed before this one stand. | Do what `message` says. |
| `Internal.error` | 4 | the run of tazuna | tazuna has a bug. Lines printed before this one stand. | Report it, with the spec and the command, at github.com/natsuzora-dev/tazuna/issues. |
| `Explain.kind` | 0 | a kind of line | What a line of the kind `name` says. | Nothing. |

## `Rule.holds`

| Field | What it says |
| --- | --- |
| `rule` | the name of the rule. tazuna itself adds three. `late_by.<timer>`: no row is ever overdue by more than the timer may be late. `time_goes_on`: a timer that fires does not leave its row due at once again. `can_keep.<deadline>`: the external can meet this deadline and keep its promises |

## `Rule.holdsIf`

| Field | What it says |
| --- | --- |
| `rule` | the name of the rule. tazuna itself adds three. `late_by.<timer>`: no row is ever overdue by more than the timer may be late. `time_goes_on`: a timer that fires does not leave its row due at once again. `can_keep.<deadline>`: the external can meet this deadline and keep its promises |
| `theseHold` | the names of the rules that it needs |

## `Rule.undecided`

| Field | What it says |
| --- | --- |
| `rule` | the name of the rule. tazuna itself adds three. `late_by.<timer>`: no row is ever overdue by more than the timer may be late. `time_goes_on`: a timer that fires does not leave its row due at once again. `can_keep.<deadline>`: the external can meet this deadline and keep its promises |
| `brokenFrom` | states in which every rule holds, and from which a step breaks this one. An id with `made` is one that this step makes. Any other is a text, also where the service made it before |
| `brokenFrom.state` | all that the service has before the step |
| `brokenFrom.state.now` | the time, in milliseconds as all times are |
| `brokenFrom.state.data` | the data of the service |
| `brokenFrom.state.sent` | every message sent so far, by topic |
| `brokenFrom.state.sent.id` | what the other fields call this message |
| `brokenFrom.state.sent.at` | when it was sent |
| `brokenFrom.state.sent.value` | the message |
| `brokenFrom.state.sent.heard` | whether it has reached the service; only for a topic that the service hears |
| `brokenFrom.state.events` | every event of the service so far |
| `brokenFrom.state.events.id` | what the other fields call this event |
| `brokenFrom.state.events.at` | when it happened |
| `brokenFrom.state.events.value` | the event |
| `brokenFrom.input` | the one thing that happens, as a line of a trace |
| `brokenFrom.outputs` | what the service does then, as lines of a trace; not there where time goes by or another sends |
| `brokenFrom.dataAfter` | the data after the step |
| `brokenFrom.late` | for a deadline or a timer, what was not done in time |
| `brokenFrom.late.of` | the `id` of the message or the event, or the key of the row, that this is about |
| `brokenFrom.late.by` | the last instant at which it was in time |
| `brokenFrom.waitingFor` | where the clock breaks a deadline, what may still come in time; not there where nothing may |
| `brokenFrom.waitingFor.rule` | the name of what says how long it may take |
| `brokenFrom.waitingFor.of` | the `id` of the message or the event, or the key of the row, that this is about |
| `brokenFrom.waitingFor.by` | the last instant for it; not there where there is no limit |
| `noMessageFound` | states in which a message of the external is due, and none was found that keeps its promises. Each id is a text |
| `noMessageFound.state` | what the external sees: the time, and all that was sent |
| `noMessageFound.state.now` | the time, in milliseconds as all times are |
| `noMessageFound.state.sent` | every message sent so far, by topic |
| `noMessageFound.state.sent.id` | what the other fields call this message |
| `noMessageFound.state.sent.at` | when it was sent |
| `noMessageFound.state.sent.value` | the message |
| `noMessageFound.state.sent.heard` | whether it has reached the service; only for a topic that the service hears |
| `noMessageFound.due` | what is due now by this deadline |
| `noMessageFound.due.of` | the `id` of the message or the event, or the key of the row, that this is about |
| `noMessageFound.due.by` | the last instant at which it was in time |
| `gaveUp` | steps of which tazuna found out nothing |
| `gaveUp.input` | the kind of step that was asked about |
| `gaveUp.why` | the limit that was reached |
| `noRunFound` | `true` where `explore` looked for a run too; it does not say that there is none |

## `Rule.violated`

| Field | What it says |
| --- | --- |
| `rule` | the name of the rule. tazuna itself adds three. `late_by.<timer>`: no row is ever overdue by more than the timer may be late. `time_goes_on`: a timer that fires does not leave its row due at once again. `can_keep.<deadline>`: the external can meet this deadline and keep its promises |
| `trace` | the file with the run |
| `lastStep` | the step that breaks the rule |
| `lastStep.state` | all that the service has before the step |
| `lastStep.state.now` | the time, in milliseconds as all times are |
| `lastStep.state.data` | the data of the service |
| `lastStep.state.sent` | every message sent so far, by topic |
| `lastStep.state.sent.id` | what the other fields call this message |
| `lastStep.state.sent.at` | when it was sent |
| `lastStep.state.sent.value` | the message |
| `lastStep.state.sent.heard` | whether it has reached the service; only for a topic that the service hears |
| `lastStep.state.events` | every event of the service so far |
| `lastStep.state.events.id` | what the other fields call this event |
| `lastStep.state.events.at` | when it happened |
| `lastStep.state.events.value` | the event |
| `lastStep.input` | the one thing that happens, as a line of a trace |
| `lastStep.outputs` | what the service does then, as lines of a trace; not there where time goes by or another sends |
| `lastStep.dataAfter` | the data after the step |
| `lastStep.late` | for a deadline or a timer, what was not done in time |
| `lastStep.late.of` | the `id` of the message or the event, or the key of the row, that this is about |
| `lastStep.late.by` | the last instant at which it was in time |
| `lastStep.waitingFor` | where the clock breaks a deadline, what may still come in time; not there where nothing may |
| `lastStep.waitingFor.rule` | the name of what says how long it may take |
| `lastStep.waitingFor.of` | the `id` of the message or the event, or the key of the row, that this is about |
| `lastStep.waitingFor.by` | the last instant for it; not there where there is no limit |

## `External.assumed`

| Field | What it says |
| --- | --- |
| `external` | the name of the external |
| `rules` | the names of what it promises |

## `Explore.tried`

| Field | What it says |
| --- | --- |
| `service` | the name of the service |
| `model` | the name of the model |
| `newRuns` | how many runs were tried, beside those of an earlier `explore` that still serve |
| `steps` | how many steps they had in all |
| `seen` | what happened in a run. `met.<deadline>`: the time of this deadline came, and it was met |
| `notSeen` | what happened in none |
| `stoppedBy` | rules that a run broke; no run goes on after that, so more may be in `notSeen` than should be |

## `Generate.written`

| Field | What it says |
| --- | --- |
| `service` | the name of the service |
| `model` | the name of the model |
| `seed` | the number that the runs were drawn from |
| `directory` | where the files are |
| `runs` | how many runs there are |
| `inputs` | how many inputs they have in all |
| `notTaken` | what happens in none of them, so a test that plays them says nothing of it. Some of it may be what never happens |

## `Verify.passed`

| Field | What it says |
| --- | --- |
| `trace` | the file that was read |
| `service` | the name of the service |
| `notJudged` | rules that ask about messages of others that this trace may lack; nothing is said of them |
| `judgedOnlyForLoggedMessages` | deadlines after messages of others; a message that is not in the trace may be past its deadline |
| `delayNotKnown` | the lines `sent` that do not say how long before them it was sent; whether those came in time is not known |

## `Verify.differs`

| Field | What it says |
| --- | --- |
| `trace` | the file that was read |
| `service` | the name of the service |
| `line` | the line of the trace, the first is 1 |
| `now` | the time before this line, in milliseconds |
| `input` | what the line says |
| `cause` | what differs: `outputs`, `notDue`, `late`, `notPossible` |
| `onlyInSpec` | what the spec does here and the trace has not |
| `onlyInTrace` | what the trace has here and the spec does not do |
| `due` | when this row is due; not there where the timer has no such row |
| `late` | what was not done in time |
| `late.rule` | the name of what says so |
| `late.of` | the `id` of the message or the event, or the key of the row, that this is about |
| `late.by` | the last instant at which it was in time |

## `Verify.broken`

| Field | What it says |
| --- | --- |
| `trace` | the file that was read |
| `service` | the name of the service |
| `line` | the line of the trace, the first is 1 |
| `now` | the time before this line, in milliseconds |
| `input` | what the line says |
| `rules` | the names of the rules |
| `late` | for a deadline or a timer, what was not done in time |
| `late.rule` | the name of what says so |
| `late.of` | the `id` of the message or the event, or the key of the row, that this is about |
| `late.by` | the last instant at which it was in time |

## `Verify.malformed`

| Field | What it says |
| --- | --- |
| `trace` | the file that was read |
| `line` | the line of the trace, the first is 1 |
| `message` | what is wrong, and what to do |

## `Verify.undecided`

| Field | What it says |
| --- | --- |
| `trace` | the file that was read |
| `service` | the name of the service |
| `line` | the line of the trace, the first is 1 |

## `Check.passed`

| Field | What it says |
| --- | --- |
| `root` | the module with the function `spec` |
| `services` | the names of its services |
| `externals` | the names of its externals |
| `models` | the names that `--model` takes |

## `Restricted.unreadSyntax`

| Field | What it says |
| --- | --- |
| `file` | the file |
| `line` | the line in it, the first is 1 |
| `column` | the character in the line, the first is 1 |
| `message` | what is wrong, and what to do |

## `Build.failed`

It has no fields but `kind`.

## `Usage.arguments`

| Field | What it says |
| --- | --- |
| `message` | what is wrong, and what to do |

## `System.error`

| Field | What it says |
| --- | --- |
| `message` | what is wrong, and what to do |

## `Internal.error`

| Field | What it says |
| --- | --- |
| `message` | what is wrong, and what to do |

## `Explain.kind`

| Field | What it says |
| --- | --- |
| `name` | the name of the kind |
| `exit` | the exit code that a run has for it, where no line is worse |
| `about` | what such a line is about |
| `claims` | all that such a line claims |
| `next` | what to do then, one thing after the other |
| `fields` | each field with what it says; a dot stands before a field within another |
| `theorems` | the theorems in tazuna's Lean code that say what it claims |
| `notProved` | what no theorem says, and why it is claimed all the same |
