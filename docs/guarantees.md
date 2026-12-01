# Guarantees

Lean definitions in `lean/Tazuna` give a spec its meaning, and Lean theorems prove what each command's output says about that meaning.
This page is that contract.
It states what each verdict claims, what it assumes, and what you trust.
Each claim names its theorem as `lean/Tazuna/Axioms.lean` lists the roots.
The build fails when a root is missing, when a proof uses `sorry`, or when a declaration rests on an axiom beyond Lean's standard three.

For what one kind of line means, run `gleam run -m tazuna -- explain <kind>`; this page does not repeat it.
Its `basis` says what backs the kind: the theorems in `backedBy`, a Lean definition that computes what the line says, nothing because the line judges nothing, or no theorem yet, which [Not guaranteed](#not-guaranteed) lists.
[Concepts](concepts.md) explains why the rules are what they are.

## One question per target

Every target asks whether a run from the initial state reaches it.
A target that a fault breaks (an invariant, an `ensures` rule, `effect <name> accepted`, `cascade bound`) is a bug where a run reaches it, and so is a response that a run answers late.
A behavior target, a class of out line, gives a test input where a run reaches it.
So does a pair of input kinds, a run that takes the two kinds in a row ([explore: pairs of inputs](#explore-pairs-of-inputs)).

Three stages answer it, as the TLA+ tools do: `prove` by induction from one step, as TLAPS and Ivy do; `explore` by a breadth-first search over concrete states, as TLC does; `search` by the solver's bounded search over runs within the slots, as Apalache does.
Each stage takes only the targets the stages before it left open, and each command runs the stages up to its own, as a build tool's phases do: `prove` the first, `explore` the first two, `search` all three.
So `explore` prints what `prove` prints and then its own lines, and `search` prints what `explore` prints and then its own.

`prove` leaves each target in one of three states (`Leaves`):

- settled: its lines end it. A target a fault breaks or a response reads proved (every input kind's lines read proved, or no kind's step can break it, and no step can leave the slots), the initial state breaks it, or a behavior target no step shows at any depth (`Prove.unreachable`).
- past the slots: it holds, or no step shows it, only within the slots (`Prove.withinBounds`, `Prove.unreachableWithinBounds`). `explore`'s states have no slots; `search`'s runs stay within them.
- open: a step line has a counterexample or no answer, a bound question it reads has no answer, `--only` left a question out, the initial state breaks another invariant so the service has no step line, or `prove` asks nothing about it (a behavior target some step may show, a pair of input kinds).

The target's kind and that state decide which stage ends it (`Target.route`):

| Target | settled | past the slots | open |
| --- | --- | --- | --- |
| a target a fault breaks | `prove` | `explore` | `explore`, then `search` where `explore` finds no run |
| a response | `prove` | `explore` | `explore` |
| a behavior target | `prove` | `explore` | `explore`, then `search` where `explore` finds no run |
| a commute target | | `explore` | `explore` |
| a pair of input kinds | | | `explore` |

`search` encodes no response, no commute target and no pair of input kinds.
`explore` and `search` print exactly one line for each target they take.
On a service whose explore scope lists `uncoveredTimes`, `explore`'s times are not shown to cover every run (Not guaranteed), so a line saying it found no run would rest on no theorem (`judgesUnmet`).
There `explore` prints `Explore.inconclusive` for a target it finds no run of, which judges nothing; its lines that find a run still end their targets.
Such a target goes on to `search` where the table sends it there, and `search` treats time symbolically, within `steps`.
A command runs the stages up to its own, so a target's final line is the last line of the last stage it runs that takes the target: under `prove` a target `explore` would take ends at its `prove` lines, and under `explore` one `search` would take ends at `explore`'s.
An earlier stage's line stays as what that stage showed, and the exit code reads every line, so a target whose step line reads `Prove.unproved` keeps exit 2 unless a run breaks it.

Each command ends with one `Target.final` line per target a stage it ran judged or `explore` took, naming the target and its verdict: the kind every input kind's lines come to for a `prove` verdict, else the stage's one line's kind (`finalKind`).
`Explore.inconclusive` judges nothing, so a target keeps an earlier verdict over it, such as `Prove.withinBounds`, and ends with it only where no stage judged it, as for a pair of input kinds.
A behavior target `prove` cannot rule out and a pair of input kinds get none under `prove`; a target `--only` kept only some lines of, or the run left unfinished, gets none.

`Prove.unproved` is a counterexample to induction: a state where every invariant holds and a step from it that breaks the target, which no run may reach.
Only the initial state, or a run from it that Lean runs and `verify` replays, makes a target violated.
Where every input kind's question whether its step breaks a target is unsat, `search` asks no cube and prints `Search.unsettled` over its `steps`, as for any target it finds no run of.

## Verdicts are scoped to the model

`prove`, `explore` and `search` check the root module's `spec()` in a model: a function of the root module that takes nothing and returns `tazuna.model(scopes:, resource_limit:, budgets:)`.
A model holds no spec of its own, so `prove`, `explore`, `search`, `test` and `verify` all judge the same `spec()`: the model's program extends `spec()`'s own, so the two give `spec()` one value (`loadModel_spec`).
`--model <name>` picks it; with one model function it is the one, and with none or several and no flag the command stops with `Usage.arguments`.
`check` checks every model function, and the model's own rules are `Illegal.model`. Every number the spec or a model writes that has a least value, a bound, a cap, a wait, a time limit or the resource limit, is checked by one rule, `Illegal.minimum`, whose `explain` lists each with its least value.
The model gives each service a scope, and the Z3 solver gets a fixed number of slots per collection from it:

- `creates` gives the slots of each table field of the records.
- `others_at_most` gives the slots of every other bag and table: bags anywhere, tables inside values, each machine's table of instances, and the pending requests. It also gives the slots of every list a value from outside or a kept value can hold: the records, the caller, an input, an answer, a subscribed event, a machine's key or state. A spec has no function that builds a list, so a list no such value holds is one the spec writes as a literal.
- Every collection type gets at least as many slots as the longest list literal in the spec that writes its items: a list type its own, `Bag(a)` that of `List(a)`, and `Table(k, v)` that of `List(#(k, v))`, as `bag.from_list` and `table.from_list` take them. So every value the spec writes fits, and the line names such a type's bound `longest literal`. A scenario's literals count for none: they change neither a service's slots nor its scripts.
- `steps` limits the inputs of a run that `search` unrolls.
- `resource_limit` is Z3's deterministic resource limit per question, so one Z3 build gives the same answer on every machine.
- `explore_depth`, `explore_states`, `waits` and `values` are `explore`'s: how deep it searches, how many states it keeps, lengths of time it spreads instants by besides those the spec writes, and the Ints, Strings and Dates an input kind's fields take.

`budgets` bounds what a run of the model spends, never what it checks: `tazuna.questions(at_most:)` the scripts its questions send the solver, `tazuna.script_bytes(at_most:)` their bytes together, `tazuna.largest_script_bytes(at_most:)` the bytes of the largest one, `tazuna.states(at_most:)` the states `explore` keeps over every service and depth (the sum of `Explore.covered`'s `states`), `tazuna.transitions(at_most:)` the transitions it runs and checks over every service (the sum of its `transitions`), and `tazuna.undecided(at_most:)` its `Undecided` lines.
Each measure depends on the spec, the model, `--only` and the engine, not on the machine, the schedule or the cache: an answer the cache keeps counts as sent, as a run from an empty cache sends it.
Wall time is not a budget for that reason.
A run prints one `Budget.within` or `Budget.over` line for each budget it measures, before its `Target.final` lines: `prove` measures all but `states` and `transitions`, `explore` and `search` all six, and a run left unfinished prints none.
`Budget.over` exits 1, as the spec or the model must change, or the budget.
`budgets: []` sets none; a measure listed twice is `Illegal.model`, and a budget below 0 is `Illegal.minimum`.

A service's `cascade`, the most internal steps one input may take, is part of what the spec means, so it stays in `service`: an input that needs more faults in every command.

A verdict speaks only of steps whose evaluation stays within the slots: the state, the input, and every list, bag and table the step builds on the way.
`Prove.withinBounds`, `Prove.unreachableWithinBounds`, `Search.unreached` and `Search.unsettled` carry a `scope` that names the model and lists in `bounds` every bound a step of the service can go past; `search`'s lines also give the `steps` they searched.
That list is the service's static scope, the same in every run.
`Undecided.unknown` names the model, its `resourceLimit`, and in `cause` the solver's reason from a fixed list: `resourceLimit` where the limit ran out, so a larger limit may decide the question, `incomplete` where its theories could not decide it, and `other` for any other text the solver gives. The list, not z3's own wording, is printed, as that wording differs between z3 builds.

## Lines do not depend on the schedule

What a line of `prove`, `explore` or `search` says depends on the spec, the model, the solver's resource limit and seeds, `--only`, and the cache only through answers that are the same either way.
`--only <prefix>` asks only the questions whose line, named `<service>/<target>/<step>`, starts with the prefix, and every bound question: a step line's `assumes` then lists the invariants it left out, and a target it kept only some lines of goes on as open.
It does not depend on `--jobs`, on the machine's speed, or on `--timeout`.
Which stage takes a target depends only on the earlier stages' lines, so it does not either.
`--timeout <seconds>` bounds the whole run's wall clock and never changes a question.
When it passes, no solver starts and the running ones are killed.
A solver still running after ten minutes on one question, a hundred times what the resource limit takes on a laptop, stops the run the same way, with or without the flag, so no run hangs and no question gets an answer that depends on the machine's speed.
The run then prints the lines of every finished target as a run without the flag prints them, and one `Run.unfinished` line that lists the rest and names in `cause` which stopped the run, `timeout` or `safetyNet`, and exits 5.
A target the deadline left at one stage goes to no later one.
Which targets finish in time depends on the machine; what a printed line says does not.
A `prove` line reads every question of its service (the bound questions, and which invariants are proved for `assumes`), so a service with a question left prints no line, and all of its targets are listed.
`explore` prints a service's lines once its search is done, so a service the deadline cut off prints none, nor does any service after it.
A `search` line reads only its own target's search, so every finished target prints.
`explore` and `search` leave the file of an unfinished target as it was.

## check

`check` loads the IR and evaluates `spec()`.
Every command but `explain` runs `check` first and stops at a finding.

`wireTys_wire`: when `check` finds nothing, every type that crosses the wire holds no function and no fresh-id source.
The other rules have no theorem beyond their definition in `Tazuna.Ir.Illegal`.
`Illegal.callers` reads the sends in the spec's source, so a send whose handle it cannot pin down (a handle passed as a value) can still reach a command or query without `Own`, which is `Fault.invalidEffect` at run time.

## test

`test` evaluates each scenario's steps in the semantics, from `init` at time 0, to the inputs they name, and compares their trace with `snapshots/<service>/<scenario>.jsonl` line by line as text.
A step that faults is a `Fault.*` line; a step that names no input the state takes, or whose input carries an id the service made that no out line has shown yet, is `Test.badStep`.
The trace is written by `traceOf`, the writer of every trace explore and search write.

`scenarioTrace_reads`: a scenario's trace reads as the spec from the initial state.
`TraceFile.read_wires`: reading a written trace back gives its header and lines back.
So with `replayAt_iff` (see verify), a snapshot that `test` wrote or passed is one `verify` passes unless it runs out of tries.

## prove: invariants, ensures, and the cascade (T4)

`prove` asks about each target of each service: every service and machine invariant, each `ensures` rule, `cascade bound` (no input takes more internal steps than `cascade`), and `effect <name> accepted` (no own effect asks for what its target does not accept).
It prints one `init` line per service invariant, from evaluating the initial state.
For each target it prints one line per input kind whose step can break it: each command, each answer to a pending request, each subscribed event, a clock line that names no timer (`clock`), and, per machine with a timer, a clock line that names one of its timers (`clock firing <machine>`). A machine declared with `no_timer()` has no such line: a clock line naming its instance is refused, so it breaks nothing.
The step's structure decides which targets a kind can break: every invariant and the cascade bound, since every step that ends checks them; its own command's `ensures` rules; and the `ensures` rules and acceptance of each own command or query its cascade can queue, read off the code it runs (the cone of influence of its effects).
A question whose goal is false by its terms needs no solver; its line reads as an unsat answer does.

A step line asks the solver for a state of the right shape where every invariant holds, and an input, whose step breaks the target.
The right shape includes that every id the service made in the state's records and machine instances is below its counter, so an id the step makes is new.
It says nothing of the ids a pending request holds, so a counterexample may hold, in a pending request, an id no run has made yet: such a line reads `Prove.unproved` where every run is safe.
`run_supp` proves every state a run reaches on inputs that satisfy `validInputs` has that shape, which is why step lines print it in `assumes`.
The right shape also includes that each machine has an instance for exactly the keys its `instances` gives at the records.
`run_keys` proves every state a run reaches has it with no assumption on the inputs, because check requires that `instances` gives no key at the initial records (`Illegal.initialInstances`).
With no such solver model, the line reads `Prove.proved` or `Prove.withinBounds`.
With one, it reads `Prove.unproved`, and an `init` line whose initial state breaks the invariant reads `Prove.violated`.

A target is a rule with its owner: an invariant of the service or of a named machine, an `ensures` rule of a named command.
A fault names every rule the step breaks, so a step that breaks two rules breaks both targets, whichever the spec lists first.
The targets are read off the declarations: each rule name of every invariant and `ensures`, a string literal as check requires (`Illegal.computedRuleName`), the cascade bound, and the acceptance of each own command or query a send names.
`faultTargets_cover`: every rule a step's fault names, and the cascade bound, is one of them, so every fault a run meets is some target's; an own effect's acceptance is one where a send names its handle, which [check](#check) reads off the source.
A target no input kind's step can break gets no step line; its verdict reads every kind's bound question alone.

A target's verdict reads every input kind's question about it and every kind's bound question (`faultVerdict`).
A bound question with no answer leaves the verdict undecided, though the step lines still read within the bounds: unknown whether the steps stay within the slots, the verdict is neither proved nor within the bounds.
`faultVerdict_proved` and `faultVerdict_within` prove that reading names exactly the hypotheses of the two theorems below.

`proved_sound` (T4): where every input kind's lines about a target read proved, and every input and the initial state fit the slots, no step of any run from the initial state on inputs that satisfy `validInputs` faults with a fault that names the target's rule.
A line reads proved only where both fit; otherwise it reads `Prove.withinBounds`.
`run_within` gives its induction over the run: each step from a state within the slots leaves a state within them, and an answer that fits no slot names no pending request of its type, so it changes nothing.
`fault_sound` (T4): where every input kind's lines about a target read proved or within the bounds, no step of a run from the initial state on inputs that satisfy `validInputs` faults with a fault that names the target's rule, wherever the step's evaluation stays within the slots (`StepFits`).
Both proofs are by induction, so they also need the initial state's invariants to hold, which the `init` lines check: where one reads `Prove.violated`, the service prints no step line.
A refused input is no fault and no target: it leaves the state as it was.

A step line's `assumes` lists `validInputs` and the invariants the induction took as holding that this run did not prove: the unproved ones, the undecided ones, and the ones `--only` left out.
The semantics discharges them itself: a step that breaks an invariant faults and leaves the state as it was, so every state a run reaches keeps every invariant (`run_invariants`). The list matters for an implementation that does not roll a faulting step back.

`cti_sound`, for `Prove.unproved`: the state keeps the step invariant and every invariant, and the step Lean computes from it is the one the solver's terms describe.
`step_settled`: `after` is the state the step reaches before its invariant check.

## prove: dead targets

For each behavior target, `prove` asks per input kind whether a step from a state of the right shape where every invariant holds shows the target's class, the same question as a T4 step line with that goal in place of a broken rule.
It prints a line only where every input kind's question is unsat, and nothing otherwise: a solver model's state may be one no run reaches.
Before asking, `prove` reads the code, and a kind whose step cannot show the class gets no question (`Step.step_events`).
A step applies only events built by a constructor written in a function it runs: the input's own (`decide`, `wrap`, an `on_answer` of the answer's type) and the cascade's (every machine's `effect`, every reaction, every command the service runs as `Own`).
A request's `on_answer` runs when its answer comes, so its constructors count for that answer, not for the step that sends the request.
So a kind whose functions write no constructor of the target's event cannot show it, and a kind that applies no event and is no clock line sends no request.
A query, and a command that no outside caller may send, applies no event and sends nothing.
This reading holds only where no value a step starts from can hold an event: the records, the callers, the machines' keys and states, the commands' inputs and rejections, the queries' outputs, the subscriptions' events and the values the kept functions captured.
Where one can, every kind is asked.
A target's questions run in the input kinds' order and stop at the first answer that is not unsat, since that answer already rules the line out.
A target that only a query's answer shows gets no question, since no step question is about a query.
Nor does any target of a service whose initial state breaks an invariant or one of whose input kinds is refused.

- `Prove.unreachable`, `unshown_sound`: where every bound question reads proved and every input and the initial state fit the slots, no step of any run from the initial state, on inputs that satisfy `validInputs`, that faults nowhere shows the class.
- `Prove.unreachableWithinBounds`, `unshown_within`: otherwise, the same for every step within the slots, and the line's `scope` names the bounds as a `Prove.withinBounds` line's does. A run past them may show the class, so the target can be one only the bounds keep out of reach.
- Neither, where a bound question has no answer: the target stays open, as where a question about it has a model or no answer.

Both rest on `run_invariants` and `run_supp`: every state such a run reaches has the shape the question assumes, whether or not the invariants were proved.
The line exits 0, like a compiler warning, because a defensive branch may be meant never to run.
A target whose question has a solver model, from a state no run reaches, gets no such line, and `explore` and `search` may still find no run to it (`Explore.unreached`, `Search.unreached`).

## prove: order of own steps (T5)

Commute lines check that no outcome depends on the order in which the semantics runs own steps ([Concepts](concepts.md#the-spec-writes-every-order)).
Timers leave no order to check: a clock line fires one timer, the one it names, and starts at most one effect, so no two effects a clock line starts wait together.

- A commute line, `<first> and <second> commute`, asks for a state and two waiting own effects whose two orders end differently under every renaming of the ids the two effects made, as the semantics compares them: a kept function, such as an `on_answer`, by where it is written and the values it captured, as Erlang compares two funs.
  Each of the two is an own kind, named by what its send writes: the command or query, then the literal parts of the payload, or `(_)` where the payload has none: `own command cancel for reason (NotPaidInTime)`, `own command start charge (_)`. A kind is its content: the request, the payload and the `on_answer` with what it captures, with helper functions inlined and variables numbered by first use, as Unison names a definition by a hash of what it says. Sends of one content are one kind's target wherever they are written. Where kinds of other content share a label, each label ends with a short digest of the kind's content, as long as it takes to tell it from the others, as git abbreviates a hash: `own command write (_) ~0899`, `own command write (_) ~48c1`. No source line, column or place among other sends is part of a name, so a blank line, a comment, an import, another order of declarations, case clauses or list entries, or a helper extracted or inlined changes no line.
  The question compares the first order with the other order run twice, once with each effect making the ids it makes in the first order and once with the two effects' counters swapped, and reads events, requests and queued own effects as multisets, a request without its wire id. So it searches no renaming, and an unsat answer covers every renaming the semantics allows.
  Its two effects hold only ids made before their step, as every waiting effect of a run does.
  Where no input kind's step can have an effect of each kind waiting together, the line reads as if its target question were unsat, and no question is asked. Where the two kinds share their `on_answer`, the bound question is still asked, since it also bounds the step one such effect runs.
  An input kind's cascade queues only the own effects whose `on_answer` the events it can apply, and the machine states it can enter, can write.
  An event line applies one event, so each reaction runs once on it: a `case` takes one clause, and a list written in place holds each item once. So two effects that different clauses start, or two of an effect that one clause starts once, never wait together, unless the cascade's own steps can start one of them again. The events those steps can apply decide that: the ones the cascade's functions build and the ones an `on_answer` returns.
  The target question asks only about inputs the two effects' sends can build: the constructors and integer literals that the `send_command` or `send_query` writes in its input, as an event line's reactions or a clock line's machines start it. A send that the cascade's own steps can start again, or that the function does not write in place in the list or option it returns, can have any input.

`run_lines` (T5): take a run from the initial state whose inputs satisfy `validInputs`, and a cascade that one of its steps starts at a state and an input within the slots.
Where every state the cascade reaches in any order fits the slots, and every step line and commute line reads proved or within the bounds, every order of the cascade ends as the semantics' order does, up to renaming the ids the cascade made, or both orders fault.
`run_within` keeps the states between inputs within the slots, but no theorem yet keeps the states of a cascade's other orders there, so a commute line whose question is unsat reads `Prove.withinBounds`, and its `scope` lists every bound of the service. `explore` then checks the target on the cascades it runs, below.
The proof composes the commutation of one step with another, so two effects whose orders meet again only after later steps reads as not commuting.

A commute line's `widened` names an own kind that a send with no handle or `on_answer` written in place makes.

A commute line with a counterexample reads `Prove.unproved`, since its state is any state of the right shape. Lean reruns the two orders from it and compares them as the question does, so every model the solver returns is a counterexample and the kind does not depend on which one it returns. Where one order faults or disables the other step and the other order does not, or both orders finish and still differ with the two effects' counters swapped, the wire ids the two effects sent compared without their numbers, `violated` says `steps do not commute`, and the line rests on `commute_violates`: those are every renaming `Same` allows (`same_meets`), so the two effects do not commute from that state. Where the two orders end with the same data and keep functions written at different sites or capturing different values, `violated` says so too.

### explore: commute targets on reached cascades

A commute target `prove` leaves within the bounds or open goes to `explore`, which checks it on the states a run reaches, as TLC checks a property on the states it reaches.
At every accepted transition it runs from a state it keeps, `explore` runs the step's cascade in the semantics' order and, at each step in progress the cascade passes, reruns every two waiting own effects of the target's kinds in both orders with `commuteOrders`, the reading `prove`'s commute lines use.
The two orders must end the same, as the question asks; orders that meet again only after later steps still read as not commuting.

- `Explore.violated` writes the run to `<dir>/<service>/violated/commute <first> and <second>.jsonl`. `commute_trace`: the written trace reads as the spec, its run faults nowhere, and the cascade its last step starts passes two waiting own effects of the target's kinds whose orders Lean reads as not commuting, which `commute_violates` says they do not. A run reaches that state, so the outcome depends on the order the semantics picks, and the fix writes the order into the spec. The commute line `prove` printed earlier stays as it was.
- `Explore.notViolated` names the coverage. `explore_commute_covers`: from every state a run of the scope's inputs reaches within the coverage, kept or not, no accepted transition's cascade breaks the target. Such a state renames, by a chain of the renamings `step_ren` takes, to a state `explore` kept, whose accepted transitions all had their cascades checked, and related transitions break the same targets: their cascades pass related steps in progress, and `commuteOrders` reads related steps in progress and effects alike (`commuteOrders_ren`).

## prove: responses (T7)

A response states "after each event `trigger` satisfying `after`, an event satisfying `then(trigger, event)` within `within` ms".
Its `deadline` reads the deadline the records keep for a trigger while it waits for its answer, and none once it waits no more.
`prove` proves a response by induction over steps, as Lamport's "Real Time is Really Simple" (2005, sec 3.3) proves a bounded response from an invariant on a deadline variable.

A response is a target, with one line per input kind and two questions per line.
The bound question asks the solver for a state of the right shape where every invariant holds, an input, and a trigger value, whose step makes one of the response's functions miss its slots.
The target question asks for such a state, input and trigger, with the response's functions within their slots, whose step does one of three things:

1. The step applies a trigger, no event of the same step answers it, and after the step its deadline is missing or later than the step's time plus `within`.
2. The trigger had the deadline `d` before the step, no event of the step answers it, and after the step its deadline is missing or later than `d`. This part is asked only where every machine's `instances` fits the slots at the records, so the instance shape holds in full.
3. The step is a clock line the step takes that moves the time past the trigger's deadline `d`; one that keeps the time passes no deadline. The step refuses a clock line that moves time past a waiting timer's deadline plus its machine's `late_by_at_most` bound, and a refused line moves no time, so a response a timer answers holds when its deadline allows for the bound. A machine with `no_bound` lets time pass, so this part finds the clock line that does. This part also needs `instances` to fit.

A response is judged per step, so a `then` event in the same step as its trigger counts.

- `Prove.proved`: `response_holds` (T7): where every kind's target question, response bound question and step bound question is unsat, and every input and the initial state fit the slots, no run from the initial state on inputs that satisfy `validInputs` violates the response, at any length.
- `Prove.withinBounds`: `response_scoped` (T7): where every kind's target question is unsat, the same of every run whose steps stay within the slots, the response's functions included.
- A bound question, the response's or a step's, with no answer leaves the response undecided, as it does a target a fault breaks.
- `Prove.unproved`: the step breaks one of the three parts, recomputed in Lean from the solver model's state, input and trigger; every model of the target question breaks one (`resp_cti`). Like a step line's counterexample, it comes from a state of the right shape, which no run may reach; another invariant can rule it out (a machine invariant may read `now`). `search` looks for no run for it, and `explore` watches it on concrete runs: a reachable state that breaks a part violates the response only once a later step passes the trigger's time plus `within` unanswered.

`not_violated` (`Semantics/Response.lean`) turns the three facts into the run's: after the trigger's step its deadline is at most its time plus `within`; each later step that does not answer keeps the deadline no later; and time moves only on clock lines, which pass no waiting deadline.
A step within the slots ends with every machine's `instances` fitting at the records it leaves (the bound question asks it), so parts 2 and 3 hold at every step after the trigger's.

The proof reads only the records, so whatever answers a trigger must change the records the deadline reads. An event that `apply` folds into nothing cannot close a trigger: write down in the records that it happened.

## Behavior targets

`explore` and `search` aim at each class of out line a service can show: `<command> accepted`, `<command> rejected <Variant>`, `<request> invalid (not in callers)`, `<request> invalid <rule>`, `<query> answered`, `event <Variant>`, and `request <external>.<name>`.
Answers are to request lines, which come from outside, so the targets follow `callers`.
A command or query that lists no `Outside` caller has only `<request> invalid (not in callers)`: an outside request must be refused.
That target is left out when `callers` lists `Outside` of every value of a caller type whose variants have no fields, since no request line can then be refused for its caller.
It is its own class, not a rule, so no rule's target is ever it.
A command gets `<command> rejected <Variant>` only for the constructors its `decide` may return.
Where `decide`, a lambda or the module function it names (`decide: decide_add`), writes every rejection in place as a constructor, in `require`, `lookup` or `Error(..)`, through `let` and `case`, those are the constructors it names (`Expr.rejects_sound`); anywhere else, such as a rejection held in a variable or returned by a helper function, every constructor of the rejection type stays a target.
`targets_cover`: every class of out line a step can show is aimed at by one of these targets.

A run that reaches a behavior target is written to `<dir>/<service>/<target>.jsonl`, one that breaks a target to `<dir>/<service>/violated/<target>.jsonl`, up to the last step's `in` line, and one that takes a pair of input kinds to `<dir>/<service>/pairs/<a> then <b>.jsonl`.
A commute target's own kind reads `own command <name>`, with `in <function>` where another own kind has the name, and `~` and its digest where that function sends the name more than once: `violated/commute own command write in m%2Ecopy ~946a and own command write in m%2Ecopy ~a43c.jsonl`.
The file's words name the target, each name in them form-encoded, and a word a name could spell kept apart.
`traceFile_inj`: two targets never share a file, so no written trace overwrites another's.
It is proved for exact strings; on a file system that folds case, as macOS and Windows do by default, `Illegal.caseName` keeps apart the names a path holds side by side, and a name that is `event`, `then` or `and` once case is folded. No proof covers folded paths.
`reach_trace` (T6): a written trace that reaches its target reads as the spec from the initial state, so `verify` replays it as passed unless it runs out of tries, and the last step of its run shows the target.
`break_trace`: the run of a written trace that breaks its target, in Lean, faults nowhere before its last step and faults there by a fault the target covers, and `verify` replays the trace to such a fault at its last line.
A run with no `--only` owns its directory: it first removes every `.jsonl` file under it, so the directory then holds exactly the runs its lines name, and no trace of a target the spec renamed or removed stays for `verify` to replay.
Keep the directory for these traces alone.
With `--only`, a run removes the file of each target it ran and ended without a run, and leaves every other file.

## explore

`explore <root> <dir>` runs `prove`, then, for each service with a target `prove` left or a pair of input kinds, searches the states the service reaches from its initial state breadth first, as TLC searches a TLA+ spec, on the inputs the scope generates.
From each state it tries every command, query, answer to a pending request and subscribed event over the values its types allow, and clock lines.
Wherever a time enters a step, in a clock line or in an instant field, explore takes its times by one rule.
The instants a node holds are the instants in its state's data, each timer's deadline and that plus its machine's firing bound, and the end of `within` for each trigger a response waits on.
Each is spread by every length of time the spec writes as a duration of a literal amount (`Defs.spans`; an amount written as arithmetic on literals counts) and every wait, plus and minus, and each of those points is tried with the millisecond before and the millisecond after.
An instant field adds the state's time to the instants it spreads, since the step compares the field with it.
A clock line's time becomes the state's time, so its step compares it with what the state holds and with the time it keeps, not with the time before plus a length: it adds only the state's time and that time plus each wait, and a time before the state's moves to it.
At each of these times explore tries a clock line that names no timer and one that names each timer due then.
`times_cover` and `clockTimes_cover`: for any time, one of the tried times lies on the same side of every such point, or at it, as the regions of a timed automaton do (Alur and Dill, 1994).
So a step that reads a time only by comparing it, or it plus a written length, with what the state holds or its time cannot tell an untried time from a tried one.
The theorems cover one step: a later step that compares instants the state kept, each moved by a length, with each other or with its own time can tell apart two times an earlier step took that explore treats as one.
Every scoped explore line lists under `uncoveredTimes` the ways the service computes with times beyond one step's comparisons, from its calls of the time built-ins and the types it keeps; Not guaranteed below says what a listed one leaves open.
Where it lists one, `explore` prints no `Explore.unreached`, `Explore.notViolated` or `Explore.pairUnseen` line for the service ([One question per target](#one-question-per-target)).
An Int, String or Date field takes the kind's `values` of its type, and a Duration field the kind's Ints as milliseconds.
A kind whose `values` give none of a leaf type never takes an input that holds a field of that type, and every scoped explore line lists such kinds under `untried`, with the types.
An id field takes an id the service made that an out line showed and the state still holds, an outside id the state holds, every outside id the spec names, and the kind's `outside_ids`: that many code names, `0`, `1` and on, skipping the names the spec writes, the same from every state.
The spec names an outside id by a string literal in `outside_id` (check refuses any other, `Illegal.outsideIdName`), so the named ids are known before any run, and a branch only the admin takes is tried from every state.
A kind with no `outside_ids` takes no outside id the spec does not name unless the state holds it, and `untried` lists it with `Id`.
A state holds an id in its records, its machines' instances and its pending requests' senders and values, and the values its closures captured.
A list, bag or table field takes at most `others_at_most` items.
A state is kept once per key: two states share a key when they are the same once the counters their ids came from and the wire ids of their pending requests are renamed and every instant is read relative to the state's time.
A counter below the next one a step takes is renamed to its rank among those the state holds, and one from there on keeps its distance from it; wire ids likewise.
A step cannot tell such states apart, since no spec writes an instant or a counter and the canonical order compares fresh ids by their counters' order alone: `step_ren` proves that from states related by a renaming that keeps the counters' order and moves every instant alike, related inputs step to related results, faulting by the same fault where one faults.
`key_link` proves that two states explore reaches with equal keys are related by such a renaming, and `link_move` that from related states each input explore tries has a related one it tries, whose transition shows the same classes, the same fault and the same broken responses and reaches related states.
Outside ids keep their names in the key, so states that differ only in which of the kind's `outside_ids` they hold stay apart.
The canonical order compares outside ids by name, so a step can tell such states apart: a table keyed by user ids lists its keys in name order.
A renaming that keeps that order maps a fixed set of names only to itself, so none merges them; TLC's symmetry sets assume the spec cannot tell their values apart and leave that to the user to check.
A faulted step ends its run.
The search stops after `explore_depth` inputs or once it keeps `explore_states` states, never by wall time, so its lines are a function of the spec and the model.
`Explore.covered` gives the states first reached at each depth, and every scoped line names the coverage: `depth`, every run of at most that many inputs, and `stopped`, why the search stopped: `exhausted`, every state the inputs reach was seen, so runs of the scope's inputs of any length are covered; or the cap that stopped it, named as the scope names it: `exploreStates`, a level reached `explore_states` before `explore_depth`, or `exploreDepth`, it reached `explore_depth` with states left.

- `Explore.reached` and `Explore.violated` write the first run found, one of the fewest inputs, so `reach_trace` and `break_trace` hold of them. A response's trace is `response_trace`'s: its run violates the response as the semantics defines it.
- `Explore.unreached` and `Explore.notViolated` speak of every run the line's coverage names, on a service whose scope lists no `uncoveredTimes`; `times_cover` and `clockTimes_cover` relate its tried times to every time a step can take. `explore_sound`: every transition of a run of the scope's inputs whose steps before it fault nowhere, from a state reached within `depth` inputs, or at any depth where it stopped `exhausted`, shows only classes and faults the search kept, so a target none of them breaks is broken by no such run.
- `explore_response_sound`: no run of the scope's inputs within the coverage, faulting nowhere, violates a response as `ResponseV.Violated` defines it unless the search saw it broken. The search watches each trigger a step applies and does not answer until a step answers it or comes past its deadline, and `watchBreaks_of` shows that watch misses no violation.

## explore: pairs of inputs

One shortest run per class of out line shows each kind of input in one order only.
A trace may refund a charge that the gateway took before the order was cancelled, and never one it took after.
So `explore` also writes, for each pair of input kinds `a then b`, a run that takes an input of kind `b` right after one of kind `a`.
This is the transition-pair criterion of model-based testing (Chow's switch cover, 1978; Offutt et al.'s transition-pair coverage, 2003): every two transitions in a row, so an implementation sees both orders of any two kinds.

An input's kind is what the spec's code tells inputs apart by: the function that takes it, and, where its value is of a custom type with more than one constructor, the constructor, since the code goes on by a `case` on it.
The kinds of a service are `command <name>` and `query <name>` for each command and query an outside caller may send, `answer <external>.<request>` for each request some sender can send, `event <source>` for each subscription, `clock`, and `clock firing <machine>` for each machine with a timer, each followed by the constructor where there is one to name: `event order OrderCancelled`, `answer payment gateway.charge Ok`.
A command or query that no outside caller may send is no kind, since every input of it is refused for its caller whatever came before.
The pairs are every first kind but a query, each with every kind.

The first input of a pair must be accepted and change the state.
One that leaves the state as it was, up to the renaming that explore's keys read, is no transition, as TLA+ reads a stuttering step, so `b` after it is `b` alone.
The key also holds which ids out lines showed and which triggers a response waits on, so an input that changes only those counts as changing the state.
An event the service ignores never changes the state, so its pairs read `Explore.pairUnseen`.
The second input may leave the state as it was, because a refusal or a query's answer after `a` is what the pair checks.
Neither input may fault.

`explore` finds the pairs on the transitions it runs anyway, with no solver.
A transition of kind `a` counts for the kept state it reaches, a state already kept included, and each transition from that state that does not fault adds its kind as a `b`.
Of the runs that take a pair, it writes the one whose first input leaves the earliest state, so one of the fewest inputs.
Its last input is the first of kind `b`, in the order explore tries inputs, that changes the state, or the first that does not fault where none of its kind changes it.

- `Explore.pairReached` writes the run to the pair's file. `pair_trace`: the written trace reads as the spec, so `verify` replays it as passed unless it runs out of tries, its run faults nowhere, and its last two inputs are an accepted input of kind `a` and one of kind `b`.
- `Explore.pairUnseen` names explore's coverage, as an `Explore.unreached` line does, and removes the pair's file. `explore_pairs_sound`: no run of the scope's inputs within the coverage, faulting nowhere, takes an accepted input of kind `a` that changes the state and right after it an input of kind `b`. A state counts as changed when no chain of the renamings `step_ren` takes relates it to the one before, so the theorem rests on `key_link` and on `Link.symm`, which reads a renaming backwards.

## search (T6)

`search <root> <dir>` runs `prove` and `explore`, then searches runs from the initial state for each target they left to it, one input longer each time, up to `steps` inputs.
It splits each length into cubes that fix the input kinds of the last steps: one cube per kind of the last step, and a cube the solver leaves undecided splits again on the step before (cube and conquer).
Cubes are asked four at a time, in split order, and the first of a batch with a solver model wins, even over an earlier cube of the batch that would split; so the questions and the trace do not depend on `--jobs`, but a different batch size could find another run of the same length.
A cube needs no question where the code rules out that its last step's kinds show the target.

- `Search.reached` writes the trace of the shortest run it found. `reach_trace` is its root: the solver's model is decoded to inputs and the run is replayed in Lean, as CBMC and Kani re-run a counterexample, and only a run whose replay reaches the target is written. A model whose replay misses the target (the goal read Z3's own values for division by zero, a declared function or a selector on another constructor, where Lean reads defaults) leaves its cube open, so it splits again or the target prints `Undecided.limit` with the reason.
- `Search.unreached`: `reachCert_sound` (T6b): no run of at most `steps` inputs within the slots, on which the line's `assumes` hold, shows the target's class at any step. Every input's kind is one a split lists, so cubes with no model at a length leave no run of that length whose last step shows the class (`noModel_cubes`), and a step of a longer run is the last of its prefix's run.
  The line does not rest on the search's own code being right. The search writes a certificate of each length's cubes, saying which the solver answered unsat, which needed no question and which split; a small checker in Lean recomputes every cube from it and accepts it only where the cubes cover the length (`certOk_cover`), as a SAT solver's unsat answer rests on a DRAT proof a checker reads. A certificate the checker rejects prints `Internal.engine`, a tazuna bug.

For a target a fault breaks, `search` looks for a run whose steps fault nowhere until the last, which faults by a fault the target covers.
The last step of every cube takes only the input kinds whose step question, whether a step from a state where every invariant holds breaks the target, is not unsat.
One question per kind first asks whether its step breaks any target a fault breaks, so most kinds need no question per target.

- `Search.violated` writes the run's trace.
- `Search.unsettled`: `breakCert_sound`: no run of at most `steps` inputs within the slots, on valid inputs, whose steps before the last fault nowhere, faults at its last step by a fault the target covers. It rests on the checked certificate as `Search.unreached` does; a last step's kinds that need no cube are read from each kind's answers (`breakDead_dead`).

## verify

`verify <root> <dir>` replays each `.jsonl` trace in the directory and its subdirectories against the spec, so `verify <root> inputs` reads what `search <root> inputs` wrote.
Each `in` line runs as the spec's input.
An `in` line the state does not enable (an answer to no pending request, a clock line that moves time back or names a timer that is not due, an answer that breaks what its query ensures) is `Verify.differs` with its `cause`: the implementation did what the spec refuses, so the trace is not consistent with the spec, as TLA+ trace validation reports it.
`Trace.invalid` is left for a line that cannot be read: no JSON, other keys than its kind's, a name the service does not list, a value not of its type, a fresh id no `out` line showed (`unshownId`), or a time the clock lines did not bring.
The `out` lines up to the next `in` line form its window, which must hold the spec's `out` lines in some order.
The implementation names its fresh ids and request ids its own way.
One binding, one to one, names the spec's fresh ids by the trace's names, each from its first appearance on an `out` line.
An id from outside the service is its name on the wire and compares as that string, so it needs no binding.
`Verify.differs` of a window shows all of the spec's `out` lines and all of the window's, the spec's with the binding's names, and an id or request id no line has named yet as `?id1` or `?r1`, numbered by first appearance in those lines.

A trace's times carry only their differences: `verify` reads the trace from the initial state at the time of its first line, so an implementation's recorder writes its own clock's values as they are.
The initial state holds no instant but its time, and a step reads no origin of time (`step_shift`), so this is the reading from time 0 of the trace with every time moved back by its first.
A trace explore, search or test writes starts at time 0, where the initial state at that time is `State.init` itself, unless its run starts with a clock line that moves time.

`replayAt_iff`: unless `verify` runs out of tries, it prints `Verify.passed` exactly when some binding reads every window as the spec's from the initial state at the trace's first time.
After 100,000 tries it prints `Undecided.limit`.

## Assumptions

Three assumptions appear in `assumes`, in these words.
`Assumption.text` in `Semantics/Valid.lean` defines each text beside its meaning (`Assumption.Holds`), so the two cannot part.
Every line that judges steps or runs of a service also prints, for each of its machines with timers, how late that machine fires them (`ServiceV.firingTexts`): `machine <name> fires each timer at most <n> ms after its deadline` for `late_by_at_most`, and `machine <name> fires each timer with no bound on how late after its deadline` for `no_bound`.
The step refuses a clock line that breaks a bound, so the bound is part of what the spec means rather than an assumption about the run, and the line names it because the verdict holds only for an implementation that keeps it, which `verify` checks.
The line names a `no_bound` timer too, so it shows every timing its verdict rests on; a machine declared with `no_timer` fires nothing and is not named.

| Text in `assumes` | Lines that print it |
| --- | --- |
| `ids the service made are used only after they appeared on an out line` | step lines, commute lines, responses, `Prove.unreachable`, `Prove.unreachableWithinBounds`, `Search.unreached`, `Search.unsettled`, `Explore.unreached`, `Explore.notViolated` |
| `no step of the run faults or is refused` | `Prove.unreachable`, `Prove.unreachableWithinBounds`, `Search.unreached`, `Explore.unreached`, `Explore.notViolated` of a response |
| `no step before the last faults or is refused` | `Search.unsettled` and `Explore.notViolated` of a target a fault breaks, since its run ends in the fault |
| `machine <name> fires each timer ...` | every line that judges steps or runs of a service, once per machine with timers |

The first leaves ids from outside the service unrestricted.

The semantics itself assumes more, and no line prints it:

- An implementation finishes an input before the next `in` line, so all of an input's `out` lines come before it. Inside a step, the cascade runs to completion.
- Time moves and timers fire only on clock lines (`{"in":"clock"}`). A clock line fires at most one timer, the one it names by its machine and its instance's key (`{"in":"clock","key":{"fresh":"id1"},"machine":"payment deadline","time":900000}`), so timers due at one instant fire on separate clock lines, in the order the log writes them.
- State is durable. The inputs are requests, answers, events, and clock lines, with no restart. To specify a restart that loses state, write the loss as an event from a declared external.

Moving every instant of a state and of an input by one amount moves every instant of the step's result by the same amount and changes nothing else, so no outcome depends on where time starts (`step_shift`, `Semantics/StepSame.lean`).

## Trusted base

You trust these programs and documents.
Everything between them is proved or checked.

- Gleam. `gleam build` type-checks the spec before the converter reads it.
- glance. The converter parses each module with it. On every conversion, the converter prints the IR back as Gleam and compares what glance reads from that text with what it read from the source.
- The Lean kernel checks every proof, and the Lean compiler builds the engine. Where compiled code uses a faster form, a root proves the two equal: `SExp.print_eq_printFast`, `Term.denote_eq_denoteFast`, `Term.beq_eq_beqFast`, and `Defs.add_eq_addFast`.
- Lean's JSON printer and parser stand between wire values and a trace's text.
- The collection of answers. A target a fault breaks reads proved or within the bounds from `faultVerdict`, whose theorems take each question's status as that question's answer; the code that runs the jobs and hands each answer to its status is trusted, as TLAPS trusts its proof manager to send every obligation. A response's, a commute target's and a dead target's verdict is the conjunction of its own questions' answers, read by code with no theorem.
- Z3. An unsat answer is trusted, for the text it read: one writer writes every script, a search's cube as its shared prefix and then its goal, and `TypedScript.exact_text` and `TypedScript.abs_text` prove that text is the text of the question's whole script or of its abstract variant. The text declares only the datatypes the script reads, numbered by their first use in it, so an unsat answer for it is one for the script: neither renaming sorts nor leaving out those no term reads changes whether a model exists. A sat answer is not, because Lean decodes the solver's model and recomputes the counterexample or replays the run. The answer cache, keyed by the SHA-256 of the script in a directory per Z3 build (the SHA-256 of its executable and of the version it prints), holds answers you trust in the same way. It also keeps an unknown answer, which the resource limit and seeds written in the script decide. Output that does not read as an answer, such as a crash's, is never kept and prints `Internal.engine`, never an undecided line. prove first looks a question up by a key of what builds its script, as Bazel keys an action by the digests of its inputs: the SHA-256 of the engine executable, of the program the engine loaded, and which question it is. The program is the one the engine loads for the model, `spec()` beside the model function, after elaboration, written as a canonical text with names, positions and declaration order already resolved away, so it holds the model and everything the engine computes a script from, and a rename that changes no meaning keeps every key. That key never reads the script, so it trusts the engine to build the same script from the same program, as it is deterministic. Another engine, Z3 or program misses it, and the script's own key still finds every unchanged answer.
  Where that script holds strings, Z3 first reads an abstract variant of it: every string is an Int code, each literal a variable kept in the literals' order, `str.<` is `<`, and `str.++` and `str.len` are functions Z3 may choose freely. `abs_model` proves that a model of the script gives a model of the variant, so an unsat answer to the variant is the script's too. A sat answer to the variant may come from codes that no strings realize, so it is never read. Z3 is asked the script again with the variant's model fixed, first with each code as a string in the codes' order, then with only the values that are not strings, and Lean reads that answer as any other. Where neither finds a model, the script itself answers.
- SHA-256. The engine computes it itself (`Tazuna.Sha256`), checked against the FIPS 180-4 examples and messages of several blocks. Two inputs with one digest would share a cached answer, which for SHA-256 no one has found.
- The release. On first run the launcher fetches the engine and z3 from the GitHub release of its own version and refuses any file whose SHA-256 differs from the one the Hex package pins, so you trust the release workflow that built and pinned them. With `TAZUNA_ENGINE` set you trust that engine instead, and the z3 on PATH.
- SMT-LIB. `Term.denote` states the standard's meaning of each term, and you trust that Z3 implements it. Division and remainder by 0 are free in the model, as the standard leaves them, and so is a declared function, any function from Ints to an Int. Strings hold code points up to U+2FFFF, the standard's string domain. Every string Lean holds, a spec's value or a model's, is a `Tazuna.Str`, which holds no other, so the models `Smt.Unsat` quantifies over are exactly those of that domain, and an unsat answer covers every string a value can hold.
  An SMT-LIB model holds only values of their sorts, including a selector applied to a value of another constructor, which the standard leaves open, and the items of a collection's free slots. `Smt.Unsat` quantifies only over models that do so (`WellSorted`), and Z3 answers only scripts that are well sorted and whose datatypes hold values. So every model `Smt.Unsat` rules out is one Z3 searched, and the claim says no more than the answer.

## Not guaranteed

<!-- Kinds no theorem backs yet: generated from lean/Tazuna/Cli/Explain.lean by `lake exe gen-dsl --write ..` in lean/. -->
<!-- End of the generated kinds. -->
- No theorem yet says that a commute question's counterexample is one whose orders Lean finds different as the question compares them. Where Lean finds them the same, the engine reports a bug.
- No theorem yet shows that a step reads a time only as `times_cover` covers it, nor that a run's later steps cannot tell apart the times its earlier steps took. `explore`'s scope lists in `uncoveredTimes` each way the service computes with times beyond one step comparing its time with the state's: `duration.to_milliseconds`, a duration whose amount is no literal, `instant.diff` (two differences compared tell apart times `explore` treats as one), `instant.add` on an instant other than a context's `now` (an input's instant moved by one length and compared with the state's time moved by another sits two lengths from it), an input that carries two instants, which a step can compare with each other, and `keptTimes`, a state that can keep an instant to a later step (in its records, a machine's key or state, a pending request, or an event a response waits on). For `keptTimes`: an earlier step's time fixes what the state keeps, and whether a later comparison of kept instants moved by lengths can hold turns on that time against points that sum several lengths, which `explore` never tries. For example, a step at time 0 stores `now + 1000 ms`, a clock line goes to `t`, a step stores `now + 50 ms`, and a later step needs its time `y` with `y + 30 ms` after the second instant, `y + 10 ms` before it, `y + 200 ms` before the first and `y + 210 ms` after it: that holds only for `t` from 752 to 778, where `explore` tries no time though every step adds only to `now`, and `search` reaches it at `t` = 752. Where it lists one, `explore` may not try a time that tells two runs apart, so it prints `Explore.inconclusive` instead of a line that says it found no run, and such a target is judged by `search` within `steps`, or keeps `prove`'s verdict where it has one. The list is read off the calls of the time built-ins in the functions the service's steps run and the definitions they call, without a response's `deadline`, which only `prove` reads, and off the types the service keeps, so it can name a use the cover handles, such as `instant.diff` compared with a written duration, or `keptTimes` for a state whose kept instants no later step compares.
- A written trace whose run starts with a clock line that moves time is read by `verify` from that line's time, where the line keeps the time instead of moving it from 0. No theorem shows that the two readings agree; the initial state holds no instant and no machine instance that such a line could act on.
- The `bounds` list in `scope` over-states lists. A list type no value from outside or kept value holds appears with its longest literal, though only literals build it, so it cannot grow.
- Ids that cannot be guessed, authentication, and anything else outside the spec's values are the implementation's concern.
- `check` validates, rather than derives, a few facts of the program loading builds: no two kept functions share a site, the types of the state, events and callers have SMT values, the pending table's entries have plain keys, and every wire type has a wire form and the canonical order. A program that breaks one prints `Internal.engine`, a tazuna bug.
