//// The text of the tazuna modules in src/, which the converter reads as
//// those modules. `lake exe gen-dsl --write ..` in lean/ writes this file.

/// Each module's name, path under src/ and text.
pub const modules = [
  #(
    "tazuna",
    "tazuna.gleam",
    "//// The tazuna DSL: a spec's services, the externals they talk to, and their scenarios. The repository's docs/concepts.md explains the model a spec describes, such as steps, the cascade and clock lines; docs/guarantees.md says what a verdict claims; and `explain <kind>` says what one kind of output line means.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.
////
//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`
//// in lean/. DO NOT EDIT.

import gleam/option.{type Option}
import tazuna/bag.{type Bag}
import tazuna/date.{type Date}
import tazuna/duration.{type Duration}
import tazuna/instant.{type Instant}
import tazuna/internal/launch
import tazuna/table.{type Table}

/// `gleam run -m tazuna -- <command> <root> [...]` checks the spec whose
/// root module is `src/<root>.gleam`.
pub fn main() -> Nil {
  launch.main()
}

/// An identifier a step makes fresh, or one from outside the service; ids compare with `==` only. Where tazuna needs an order (machine keys), fresh ids come in the order they were made, by step and then label, before outside ids, which come by name.
pub type Id

/// The services a spec defines and the externals they talk to.
pub type Spec

/// A service: its records, the events that write them, what it reacts to, and its scenarios.
pub type Service(records)

/// A request that may write records through events. `reach` is `Sendable` when the service may send it itself, else `OutsideOnly`.
pub type Command(records, event, caller, input, rejection, reach)

/// A request that answers from the records and writes nothing. `reach` is `Sendable` when the service may send it itself, else `OutsideOnly`.
pub type Query(records, caller, input, output, reach)

/// Who may run a command or query: `outside`, `own` or `outside_and_own` makes one, and `reach` says whether `Own` is among them.
pub type Callers(caller, reach)

/// State kept per instance; an instance lives while its key is among the machine's instances.
pub type Machine(records, event, key, state)

/// How late a machine's timer may fire after its deadline: a bound the spec states, or none.
pub type Firing

/// Effects for each event, without state of its own.
pub type Reaction(records, event)

/// A service outside the spec, known by what it accepts and sends.
pub type External

/// A command an external accepts. `owner` is the external's owner type, so only that external's list takes it.
pub type ExternalCommand(owner, input, output, rejection)

/// A query an external answers. `owner` is the external's owner type, so only that external's list takes it.
pub type ExternalQuery(owner, input, output)

/// Events of one name that a service or an external sends. `owner` is the service's records type or the external's owner type, so only that owner's list takes it.
pub type Source(owner, event)

/// A command, query or source as its owner lists it. A service's carry its records, event and caller; an external's carry its owner type and `External` twice, so no list takes another owner's.
pub type Declared(owner, event, caller)

/// A request to an external or to a command or query of the same service; its answer becomes events. A request to an external goes out at once; an own command or query waits its turn in the step's cascade.
pub type Effect(event)

/// Another service's event, received as one of this service's.
pub type Subscription(event)

/// The scope prove, explore and search check the root module's `spec()` in. The scope changes which answers they can give, never what the spec means.
pub type Model

/// How far prove, explore and search look in one service: the bounds of its collections, what explore covers, and how far search runs.
pub type Scope

/// The values `explore` tries for one input kind's fields besides their boundaries, by leaf type.
pub type Values(records)

/// The values of one leaf type that `explore` tries: Ints, Strings or Dates.
pub type Domain

/// At most how much of one measure a run of the model may spend.
pub type Budget

/// The most items each collection of a service's state and inputs holds in what prove and search consider.
pub type Bounds(records)

/// At most how many items one collection of a service's state holds at any time.
pub type Bound(records)

/// A collection of a service's state that a bound names: a table, bag or list field of the records, or a machine's table of instances.
pub type Collection(records)

/// After one event, another within a time, by a deadline the records keep.
pub type Response(records, event)

/// Steps a service takes from its initial records, compared with a snapshot.
pub type Scenario(records, event, caller)

/// One step of a scenario.
pub type Step(records, event, caller)

/// What sent a request to an external: a machine instance or a reaction.
pub type Requester

/// Where a command's new ids come from.
pub type Fresh

/// A service with its records type erased, so that a spec lists services of different records: `any_service` makes one.
pub type AnyService

/// A machine with its key and state types erased, so that a service lists machines of different keys and states: `any_machine` makes one.
pub type AnyMachine(records, event)

/// Whether a machine's instances wait for timers, and if they do, the timer each waits for and how late it fires: `timers` or `no_timers` makes one.
pub type Timers(records, key, state)

/// A kind of input a service takes, as a value set names it: a command or query of its own, a source it subscribes to, or an external command or query whose answers it receives.
pub type InputKind(records)

/// What `explore` covers in one service: its caps, the most items of an input's collections, the waits it tries and the values of each input kind.
pub type Explore(records)

/// What `search` covers in one service: the most inputs of a run it unrolls.
pub type Search

/// A named rule: `rule(name, holds)` makes one, and it holds of a subject where `holds` gives True.
pub type Rule(subject)

/// What `decide` and `ensures` see: the records before the command's events, its caller and input, the time of the step that runs it, own commands included, and the source of the ids it makes fresh.
pub type CommandContext(records, caller, input) {
  CommandContext(
    records: records,
    caller: Origin(caller),
    input: input,
    now: Instant,
    fresh: Fresh,
  )
}

pub type Next(state) {
  Stay
  Enter(state)
}

/// A timer an instance waits for: a clock line at or after `at` that names the instance fires it, one timer per clock line, and the instance enters the state `enter`. A timer whose `at` has passed stays due until a clock line names its instance.
pub type Timer(state) {
  Timer(at: Instant, enter: state)
}

/// What a machine's functions see of one instance: the records, its key and state, and the time of the step. `on` and `effect` see the records after the event is applied; `invariants` see them once the step's cascade ends.
pub type MachineContext(records, key, state) {
  MachineContext(records: records, key: key, state: state, now: Instant)
}

/// What `react` sees: the records after the event is applied, and the time of the step.
pub type ReactionContext(records) {
  ReactionContext(records: records, now: Instant)
}

/// What `resolve` sees: the records, its caller and input, and the time of the step that runs it.
pub type QueryContext(records, caller, input) {
  QueryContext(
    records: records,
    caller: Origin(caller),
    input: input,
    now: Instant,
  )
}

/// A type with no values. As a command's rejection type it says the command never rejects: `decide` can return no `Error`, and no rejected outcome exists to reach.
pub type Never

/// Who runs a command or query: `Outside(caller)` for a request line from outside, whose `caller` is the value the line names, or `Own` for the service itself, through a machine's or reaction's `send_command` or `send_query`. `ctx.caller` is the one that ran.
pub type Origin(caller) {
  Outside(caller)
  Own
}

/// What `apply` sees: the records before the event, and the time of the step that applies it.
pub type ApplyContext(records) {
  ApplyContext(records: records, now: Instant)
}

/// What `due` sees of one instance: its key and state and the records, but no time, so a timer it gives cannot move on with the clock.
pub type TimerContext(records, key, state) {
  TimerContext(records: records, key: key, state: state)
}

/// The `reach` of a command or query whose callers include `Own`: only such a one goes to `send_command` or `send_query`.
pub type Sendable

/// The `reach` of a command or query only outside callers may send: `send_command` and `send_query` take no such one.
pub type OutsideOnly

/// What a command's `ensures` rules see: the command's context, and the records right after its events are applied.
pub type After(records, caller, input) {
  After(ctx: CommandContext(records, caller, input), records: records)
}

/// `use <- tazuna.require(holds, or: rejection)`: the rest of the block when it holds, else the rejection.
pub fn require(
  _holds: Bool,
  or _rejection: e,
  then _then: fn() -> Result(a, e),
) -> Result(a, e) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A rule named `name` that holds of a subject where `holds` gives True. A fault, a refusal, a target and a trace file name the rule by its name, which the structure gives when the spec is built, so no step can compute one.
pub fn rule(_name: String, _holds: fn(subject) -> Bool) -> Rule(subject) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The spec: its services and the externals they talk to.
pub fn spec(
  services _services: List(AnyService),
  externals _externals: List(External),
) -> Spec {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A service. `apply` folds an event into the records: events are the only writes, so a time the records keep, such as a deadline, is written there from `ctx.now`. The service owns the commands, queries and sources it declares, and its scenarios run from `initial` at time 0. `cascade` is the most own commands and queries one step may run, each started by a `send_command` or `send_query` effect, the same bound for every input; a step that runs more faults with `Fault.cascadeLimit`. Own commands and queries run first in, first out: one that an event starts waits behind every one already started. The effects of one event start in the order `machines` lists the machines, each machine's instances in the order of their keys, and then in the order `reactions` lists the reactions, so reordering either list can change an outcome. Once the step's cascade ends, `invariants` and every machine instance's are checked, and a broken rule faults the step with `Fault.invariant`. A step that faults leaves the state as it was.
pub fn service(
  name _name: String,
  initial _initial: records,
  apply _apply: fn(ApplyContext(records), event) -> records,
  declarations _declarations: List(Declared(records, event, caller)),
  subscriptions _subscriptions: List(Subscription(event)),
  machines _machines: List(AnyMachine(records, event)),
  reactions _reactions: List(Reaction(records, event)),
  invariants _invariants: List(Rule(records)),
  responses _responses: List(Response(records, event)),
  cascade _cascade: Int,
  scenarios _scenarios: List(Scenario(records, event, caller)),
) -> Service(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The service with its records type erased, for a spec's list of services, whose records differ.
pub fn any_service(_service: Service(records)) -> AnyService {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A command, named by a string literal: an origin `callers` does not list or input breaking `accepts` makes it Invalid; `decide` accepts with events or rejects. tazuna counts as the rejections `decide` can return the variants it reads off the source: one written in `Error(..)`, each `case` branch, a block's last expression, the rest of the block after `require` or `lookup`, and what a named helper function it calls can return, read the same way; anything else anywhere makes them undecidable, and every variant of the rejection type counts. An Invalid request from outside gets an answer that says why and changes nothing; an Invalid own command faults the step with `Fault.invalidEffect`. `ensures` is checked only when `decide` accepts, on the records right after the command's events are applied and before the own commands and queries they start run; a broken rule faults the step with `Fault.ensures`. `callers` names the outside callers that may send it and whether the service sends it itself (`outside`, `own` or `outside_and_own`); only a command whose callers include `Own` goes to `send_command`. The service that lists it owns it.
pub fn command(
  name _name: String,
  callers _callers: Callers(caller, reach),
  accepts _accepts: List(Rule(input)),
  decide _decide: fn(CommandContext(records, caller, input)) ->
    Result(List(event), rejection),
  ensures _ensures: List(Rule(After(records, caller, input))),
) -> Command(records, event, caller, input, rejection, reach) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A query, named by a string literal: it answers from the records, writes nothing and makes no ids, so `resolve` sees no source of fresh ids. `callers` works as a command's does, with `send_query`. The service that lists it owns it.
pub fn query(
  name _name: String,
  callers _callers: Callers(caller, reach),
  accepts _accepts: List(Rule(input)),
  resolve _resolve: fn(QueryContext(records, caller, input)) -> output,
) -> Query(records, caller, input, output, reach) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Callers: `first` and each of `others`, and not `Own`.
pub fn outside(
  _first: caller,
  _others: List(caller),
) -> Callers(caller, OutsideOnly) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Callers: `Own` alone, so only the service's own `send_command` or `send_query` runs it.
pub fn own() -> Callers(caller, Sendable) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Callers: `first` and each of `others`, and `Own`.
pub fn outside_and_own(
  _first: caller,
  _others: List(caller),
) -> Callers(caller, Sendable) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine: after each event a step applies, the keys `instances` gives, each once, are its live instances. A key that appears starts an instance at `initial`, and so does a key that comes back after it left; every other live instance reacts to the event with `on`, `Stay` or `Enter`. A timer's firing applies no event, so it runs no `on`. `timers` says whether instances wait for timers: `no_timers()` or `timers(due:, firing:)`. Each entry into a state, the start and a timer's firing included, runs `effect` once, and the effects it returns start in list order; `Stay` runs nothing, and `Enter` of the current state runs it again. `invariants` hold for every live instance, checked with the service's. The engine runs a machine's instances in the order of their keys, which decides the order their effects start in; the solver must encode that order, so the key type is Int, String, Date, Id, Bool, an enumeration, or a tuple or one-variant record of these, and check reports any other as `Illegal.machineKey`.
pub fn machine(
  name _name: String,
  instances _instances: fn(records) -> Bag(key),
  initial _initial: state,
  on _on: fn(MachineContext(records, key, state), event) -> Next(state),
  timers _timers: Timers(records, key, state),
  effect _effect: fn(MachineContext(records, key, state)) -> List(Effect(event)),
  invariants _invariants: List(Rule(MachineContext(records, key, state))),
) -> Machine(records, event, key, state) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The machine with its key and state types erased, for a service's list of machines, whose keys and states differ.
pub fn any_machine(
  _machine: Machine(records, event, key, state),
) -> AnyMachine(records, event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine's instances wait for timers: `due` gives the `Timer` an instance waits for, read off its state and the records, and `firing` states how late after its deadline the timer fires (`late_by_at_most` or `no_bound`): no real scheduler fires on time, so the spec says what its implementation meets. `due` sees no time, so a deadline is a time the records keep, which `apply` writes.
pub fn timers(
  due _due: fn(TimerContext(records, key, state)) -> Option(Timer(state)),
  firing _firing: Firing,
) -> Timers(records, key, state) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine's instances wait for no timer, so no clock line names them and the machine states no firing bound.
pub fn no_timers() -> Timers(records, key, state) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine's timers each fire at most `bound` after their deadline: no clock line moves time past a waiting timer's deadline plus `bound` without firing it, and a clock line that keeps the time may still fire it. Every verdict of prove, explore and search speaks only of runs that keep the bound, and verify reads a log that breaks it as differing from the spec.
pub fn late_by_at_most(bound _bound: Duration) -> Firing {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine's timers may fire any time after their deadline: a clock line may move time past a waiting timer's deadline without firing it, so a response or invariant that needs the timer to fire by some time is violated.
pub fn no_bound() -> Firing {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A reaction: effects for each event, without state of its own. `react` runs once for each event a step applies, and the effects it returns start in list order.
pub fn reaction(
  name _name: String,
  react _react: fn(ReactionContext(records), event) -> List(Effect(event)),
) -> Reaction(records, event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// An external service: the commands, queries and sources it declares. `owner` is a value of the external's owner type, a custom type of the spec's own that is no other external's owner type and no service's records type, such as `pub type Gateway { Gateway }`. Each of its handles carries that type, so its list takes no other owner's.
pub fn external(
  owner _owner: owner,
  name _name: String,
  declarations _declarations: List(Declared(owner, External, External)),
) -> External {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A command of an external, named by a string literal. The external whose owner type it carries lists it; check requires one to, and refuses the handle where an external of another owner type lists a command of its name and types.
pub fn external_command(
  name _name: String,
) -> ExternalCommand(owner, input, output, rejection) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A query of an external, named by a string literal; `ensures` says what its answers satisfy, as a function of the input and the answer. The external whose owner type it carries lists it; check requires one to, and refuses the handle where an external of another owner type lists a query of its name and types.
pub fn external_query(
  name _name: String,
  ensures _ensures: fn(input, output) -> Bool,
) -> ExternalQuery(owner, input, output) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Events named by the string literal `name`, of the service or external that declares the source, whose owner type it carries: a service's records type or an external's owner type. check refuses the handle where a service or external of another owner type declares a source of its name and event type. Define a service's source in the module that defines its records, beside the event types the source carries, and the service's own event type, which wraps the events it subscribes to, and `apply` in another module: a subscriber then imports only that module, and services that subscribe to each other import no cycle. The declaration gives subscribers only a name and an event type; tazuna does not check the declarer's own events against it.
pub fn source(name _name: String) -> Source(owner, event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The command, for the declarations of the service that owns it. A value set names it with `command_input`.
pub fn declare_command(
  _command: Command(records, event, caller, input, rejection, reach),
) -> Declared(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The query, for the declarations of the service that owns it. A value set names it with `query_input`.
pub fn declare_query(
  _query: Query(records, caller, input, output, reach),
) -> Declared(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The source, for the declarations of the service or external that owns it. A value set of a subscriber names it with `source_input`.
pub fn declare_source(
  _source: Source(owner, source),
) -> Declared(owner, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The command, for the declarations of the external that owns it. A value set of a service that asks it names it with `external_command_input`.
pub fn declare_external_command(
  _command: ExternalCommand(owner, input, output, rejection),
) -> Declared(owner, External, External) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The query, for the declarations of the external that owns it. A value set of a service that asks it names it with `external_query_input`.
pub fn declare_external_query(
  _query: ExternalQuery(owner, input, output),
) -> Declared(owner, External, External) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// An effect: the request to an external's command, and the events its answer becomes. The request waits as pending until an answer names it, at any later step, in any order among the pending requests, or never; the answer's step applies the events `on_answer` gives, and their cascade follows.
pub fn request_command(
  command _command: ExternalCommand(owner, input, output, rejection),
  input _input: input,
  on_answer _on_answer: fn(Result(output, rejection)) -> List(event),
) -> Effect(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// An effect: the request to an external's query, and the events its answer becomes. It waits for its answer as `request_command`'s does. An answer that breaks the query's `ensures` is refused, and the request stays pending.
pub fn request_query(
  query _query: ExternalQuery(owner, input, output),
  input _input: input,
  on_answer _on_answer: fn(output) -> List(event),
) -> Effect(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// An effect: the service runs its own command within the same step, as `Own`, as one of the step's cascade; `on_answer` gets Ok(Nil) once the command's events are applied, or its rejection, and the step applies the events it gives.
pub fn send_command(
  command _command: Command(records, event, caller, input, rejection, Sendable),
  input _input: input,
  on_answer _on_answer: fn(Result(Nil, rejection)) -> List(event),
) -> Effect(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// An effect: the service runs its own query within the same step, as `Own`, as one of the step's cascade, and applies the events `on_answer` makes of the answer.
pub fn send_query(
  query _query: Query(records, caller, input, output, Sendable),
  input _input: input,
  on_answer _on_answer: fn(output) -> List(event),
) -> Effect(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Receives the events of another service's or an external's source as this service's events. tazuna checks each service alone, so an event may hold any value of the source's type: nothing ties it to what the source's owner does.
pub fn subscribe(
  to _to: Source(owner, source),
  wrap _wrap: fn(source) -> event,
) -> Subscription(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A model: the scope prove, explore and search check each service of the root module's `spec()` in, and the solver's resource limit per question, z3's deterministic `rlimit`, with which one z3 version decides the same answers on every machine; a question z3 cannot decide within it leaves its target `Target.undecided`, the question named in `open`. A model function is a function of the root module that takes nothing and returns a `Model`; `--model <name>` picks one, and with a single one it is the one. Each line whose verdict rests on the scope names the model and the values it rests on. `budgets` bounds measures of what a run spends, each at most once: prove, explore and search print one Budget line for each measure they take (`questions`, `script_bytes`, `largest_script_bytes` and `undecided`; explore and search also `states` and `transitions`), and a measure over its budget fails the run. An empty list sets none. `tries` is verify's limit, as `resource_limit` is the solver's: at most this many tries `verify` makes on one trace to bind its names to the spec's ids, a try deciding one id where a line needs it, and a trace it cannot read within them gets `Undecided.tryLimit`. It is no budget: running out fails no run and prints no Budget line. verify reads the model for it alone.
pub fn model(
  resource_limit _resource_limit: Int,
  tries _tries: Int,
  budgets _budgets: List(Budget),
  scopes _scopes: List(Scope),
) -> Model {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// How far prove, explore and search look in `service`: the most items of each collection they consider (`bounds`), what `explore` covers (`explore`), and how far `search` runs (`search`).
pub fn scope(
  service _service: Service(records),
  bounds _bounds: Bounds(records),
  explore _explore: Explore(records),
  search _search: Search,
) -> Scope {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The most items of each collection in a scope's service that prove and search consider: `at_most` items in every bag, list and table of the records, values and inputs, each machine's table of instances and the pending requests, except a collection one of `except` names (`bound`). A step that would go past one is neither cut nor a violation: the verdicts of prove and search speak only of steps that stay within the bounds, and each line that rests on them names every bound a step can go past, a machine's table by the machine. explore checks a step into a state past them but keeps no such state.
pub fn bounds(
  at_most _at_most: Int,
  except _except: List(Bound(records)),
) -> Bounds(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// What `explore` covers in a scope's service. It stops after `depth` inputs or once it keeps `states` states; neither fails the run, and each explore line's coverage says which stopped it. A time an input carries takes the state's time and each instant the state holds, its timers' deadlines included, each moved forward and back by each duration the spec writes and each of `waits`, with the millisecond before and after. A clock line goes to each instant the state holds, moved so, and to the state's time plus each of `waits`, with the millisecond before and after, naming no timer or each timer due then; so `waits` moves the clock from the state's time to where no instant the state holds lies. A list, bag or table an input carries holds at most `items_at_most` items, and an input kind's Int, String, Date and Id fields take the values `values` says.
pub fn explore(
  depth _depth: Int,
  states _states: Int,
  items_at_most _items_at_most: Int,
  waits _waits: List(Duration),
  values _values: List(Values(records)),
) -> Explore(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// What `search` covers in a scope's service: it unrolls runs of up to `steps` inputs, at least 1.
pub fn search(steps _steps: Int) -> Search {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The values `explore` tries for an input of the kind `of` besides its fields' boundaries, one entry per leaf type in `try`: every Int field of the input takes the Ints, every String field the Strings, and every Date field the Dates. A field's boundaries are the values on both sides of each literal the kind's `accepts`, a command's `decide`, or a function they call compares the field with, such as 10 and 11 for `line.quantity <= 10`, so `try` lists no value at a limit the spec writes. A Duration field takes the Ints as milliseconds. An Id field takes the ids the service's out lines showed, the outside ids the state holds and those the spec names, and as many others as `outside_ids` says. `Explore.coverage` lists every field's values by source under `values`. check refuses a model that leaves a field of an input kind with no value, or an Id field without `outside_ids` (`Illegal.valuesMissing`): explore would try no input of the kind.
pub fn values(
  of _of: InputKind(records),
  try _try: List(Domain),
) -> Values(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the command, which the scope's service declares.
pub fn command_input(
  _command: Command(records, event, caller, input, rejection, reach),
) -> InputKind(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the query, which the scope's service declares.
pub fn query_input(
  _query: Query(records, caller, input, output, reach),
) -> InputKind(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the events of the source, which the scope's service subscribes to; check requires it to.
pub fn source_input(_source: Source(owner, event)) -> InputKind(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the answers to the external's command, which the scope's service asks; check requires it to.
pub fn external_command_input(
  _command: ExternalCommand(owner, input, output, rejection),
) -> InputKind(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the answers to the external's query, which the scope's service asks; check requires it to.
pub fn external_query_input(
  _query: ExternalQuery(owner, input, output),
) -> InputKind(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The Ints `values` tries.
pub fn ints(_values: List(Int)) -> Domain {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The Strings `values` tries.
pub fn strings(_values: List(String)) -> Domain {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The Dates `values` tries.
pub fn dates(_values: List(Date)) -> Domain {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// How many outside ids the spec does not name `values` tries in each Id field, the same ones from every state: explore names them `0`, `1`, and so on, skipping the names the spec gives `outside_id`.
pub fn outside_ids(_count: Int) -> Domain {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A budget: at most this many scripts the run's questions send the solver, prove's included where explore and search run it first, each answer the answer cache keeps counted as sent, so the count is the same from an empty cache and a full one.
pub fn questions(at_most _at_most: Int) -> Budget {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A budget: at most this many bytes in the scripts `questions` counts, together.
pub fn script_bytes(at_most _at_most: Int) -> Budget {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A budget: at most this many bytes in the largest one of the scripts `questions` counts.
pub fn largest_script_bytes(at_most _at_most: Int) -> Budget {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A budget: at most this many states `explore` keeps, over every service and depth together. A run over it fails, where a scope's explore `states` only stops explore in that service.
pub fn states(at_most _at_most: Int) -> Budget {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A budget: at most this many transitions `explore` runs and checks, over every service together. A transition is one run of a step from a state on an input.
pub fn transitions(at_most _at_most: Int) -> Budget {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A budget: at most this many Target.undecided lines in the run: targets the run left with no verdict.
pub fn undecided(at_most _at_most: Int) -> Budget {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// At most `at_most` items in the collection `of` at any time, in place of the `at_most` of the scope's `bounds`. It bounds what prove and search consider, as `bounds` says, and states no rule of the service: a cap the service keeps is a rule in `accepts`, `decide` or `invariants`.
pub fn bound(
  of _of: Collection(records),
  at_most _at_most: Int,
) -> Bound(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The table field of the records that the function reads, written `fn(r) { r.field }`.
pub fn table_field(_field: fn(records) -> Table(k, v)) -> Collection(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The bag field of the records that the function reads, written `fn(r) { r.field }`.
pub fn bag_field(_field: fn(records) -> Bag(item)) -> Collection(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The list field of the records that the function reads, written `fn(r) { r.field }`.
pub fn list_field(_field: fn(records) -> List(item)) -> Collection(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The machine's table of instances, one per key its `instances` gives; check requires the scope's service to have the machine.
pub fn machine_instances(
  _machine: Machine(records, event, key, state),
) -> Collection(records) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// After each event `trigger` satisfying `after`, an event satisfying `then(trigger, event)` within the duration `within`, the deadline included: an answer exactly `within` after the trigger is in time, one a millisecond later is not. A response that does not tie the two ignores `trigger`. `deadline` reads the deadline the records keep for a trigger while it waits for its answer, and none once it waits no more. An event satisfying `then` in the trigger's own step answers it, so a trigger its step answers needs no deadline, and a response always answered so can give none. prove checks each step against it: a trigger the step does not answer has a deadline within `within` after it, a waiting deadline ends or moves later only with its answer, and a clock line passes no waiting deadline. Together these hold the response on runs of any length.
pub fn response(
  name _name: String,
  after _after: fn(event) -> Bool,
  then _then: fn(event, event) -> Bool,
  within _within: Duration,
  deadline _deadline: fn(records, event) -> Option(Instant),
) -> Response(records, event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A scenario of the service that lists it: its steps, at least one, run from the initial records at time 0, and `test` compares the trace, each step's in line and then its out lines (its answer, the events it applied and the requests it sent), with snapshots/<service>/<name>.jsonl. A step that faults ends the scenario, and `test` prints the fault.
pub fn scenario(
  name _name: String,
  steps _steps: List(Step(records, event, caller)),
) -> Scenario(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A step: the caller sends the command.
pub fn step_command(
  command _command: Command(records, event, caller, input, rejection, reach),
  caller _caller: caller,
  input _input: input,
) -> Step(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A step: the caller sends the command, and `then` gives the steps after it. `then` receives the source of the command's new ids, so `fresh(source, label)` is the id the command made with `fresh(ctx.fresh, label)`; written with `use`, the source is a variable gleam checks.
pub fn step_command_then(
  command _command: Command(records, event, caller, input, rejection, reach),
  caller _caller: caller,
  input _input: input,
  then _then: fn(Fresh) -> List(Step(records, event, caller)),
) -> Step(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A step: the caller sends the query. The scenario states no expected answer: `test` checks the answer as a line of the trace it compares with the snapshot.
pub fn step_query(
  query _query: Query(records, caller, input, output, reach),
  caller _caller: caller,
  input _input: input,
) -> Step(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A step: time moves on by the duration. No timer fires: `step_timer` fires one. A wait past a waiting timer's deadline plus its machine's `late_by_at_most` bound: `test` reports the step as `Test.badStep`.
pub fn step_wait(for _duration: Duration) -> Step(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A step: a clock line at the scenario's time fires the timer of the machine's instance whose key is `key`. A timer not due then: `test` reports the step as `Test.badStep`.
pub fn step_timer(
  machine _machine: Machine(records, event, key, state),
  key _key: key,
) -> Step(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A step: the external answers the one pending request to `command` that `requester` sent. Where no pending request or more than one matches, `test` reports the step as `Test.badStep`.
pub fn step_answer_command(
  command _command: ExternalCommand(owner, input, output, rejection),
  requester _requester: Requester,
  with _with: Result(output, rejection),
) -> Step(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A step: the external answers the one pending request to `query` that `requester` sent, matched as `step_answer_command` matches.
pub fn step_answer_query(
  query _query: ExternalQuery(owner, input, output),
  requester _requester: Requester,
  with _with: output,
) -> Step(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A step: the service receives an event of a source it subscribes to.
pub fn step_event(
  source _source: Source(owner, source),
  value _value: source,
) -> Step(records, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The instance of the machine whose key is `key`, as the requester of a request its `effect` sent to an external.
pub fn from_machine(
  machine _machine: Machine(records, event, key, state),
  key _key: key,
) -> Requester {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The reaction, as the requester of a request its `react` sent to an external.
pub fn from_reaction(
  reaction _reaction: Reaction(records, event),
) -> Requester {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The new id that `label` names in this run of the command, such as `fresh(ctx.fresh, \"order\")`: ids from different runs of commands, own ones included, or from different labels differ, and one label is one id however often the run writes it. check requires each label to be a string literal written in one `fresh` call: a spec that needs the id in several places, such as `decide`, `ensures` and a scenario, calls one function that holds that call.
pub fn fresh(_source: Fresh, _label: String) -> Id {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The id from outside the service named `name`, as a trace writes it: one name is one id, and no id a step makes fresh is one. A scenario step names with it an id a caller or another service brings.
pub fn outside_id(_name: String) -> Id {
  panic as \"tazuna's built-ins run only in the engine\"
}
",
  ),
  #(
    "tazuna/bag",
    "tazuna/bag.gleam",
    "//// Bags: multisets, whose items have no order.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.
////
//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`
//// in lean/. DO NOT EDIT.

/// A multiset: two bags are equal when each value occurs as often in both. Where tazuna puts values in an order the spec does not write, it uses Erlang term order, the order Gleam's Erlang target compares values in; a bag compares as the list of its items in ascending order.
pub type Bag(a)

pub type PickError {
  Empty
  Tie
}

/// A bag of the list's items.
pub fn from_list(_items: List(a)) -> Bag(a) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The bag with one more occurrence of the item.
pub fn insert(_bag: Bag(a), _item: a) -> Bag(a) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The number of items, counting each occurrence.
pub fn size(_bag: Bag(a)) -> Int {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The items that satisfy the predicate.
pub fn filter(_bag: Bag(a), keeping _keeping: fn(a) -> Bool) -> Bag(a) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Each item transformed, occurrences kept.
pub fn map(_bag: Bag(a), with _with: fn(a) -> b) -> Bag(b) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The number of items that satisfy the predicate.
pub fn count(_bag: Bag(a), where _where: fn(a) -> Bool) -> Int {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The sum of the function over the items.
pub fn sum(_bag: Bag(a), of _of: fn(a) -> Int) -> Int {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Whether some item satisfies the predicate.
pub fn any(_bag: Bag(a), satisfying _satisfying: fn(a) -> Bool) -> Bool {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Whether every item satisfies the predicate.
pub fn all(_bag: Bag(a), satisfying _satisfying: fn(a) -> Bool) -> Bool {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Whether the item occurs in the bag.
pub fn contains(_bag: Bag(a), _item: a) -> Bool {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The one item with the least key; Empty or Tie when there is not exactly one.
pub fn min_by(_bag: Bag(a), by _by: fn(a) -> Int) -> Result(a, PickError) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The one item with the greatest key; Empty or Tie when there is not exactly one.
pub fn max_by(_bag: Bag(a), by _by: fn(a) -> Int) -> Result(a, PickError) {
  panic as \"tazuna's built-ins run only in the engine\"
}
",
  ),
  #(
    "tazuna/table",
    "tazuna/table.gleam",
    "//// Tables: finite maps from keys to values.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.
////
//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`
//// in lean/. DO NOT EDIT.

import tazuna/bag.{type Bag}

/// A finite map from keys to values; at most one value per key. A table in the records, a machine state, a type that crosses the wire or what a kept function that returns data, such as an on_answer, captures has a plain key: Int, String, Date, Id, or a custom type or tuple of these.
pub type Table(k, v)

/// The table without keys.
pub fn new() -> Table(k, v) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A table of the pairs; a later pair replaces an earlier one's value.
pub fn from_list(_pairs: List(#(k, v))) -> Table(k, v) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The table with the key mapped to the value, replacing any value it had.
pub fn insert(_table: Table(k, v), _key: k, _value: v) -> Table(k, v) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The table without the key.
pub fn delete(_table: Table(k, v), _key: k) -> Table(k, v) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The key's value, if the table has the key: `Error(Nil)` if not, as `gleam/dict.get` gives.
pub fn get(_table: Table(k, v), _key: k) -> Result(v, Nil) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The number of keys.
pub fn size(_table: Table(k, v)) -> Int {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The keys.
pub fn keys(_table: Table(k, v)) -> Bag(k) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The values, one occurrence per key.
pub fn values(_table: Table(k, v)) -> Bag(v) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The entries that satisfy the predicate.
pub fn filter(
  _table: Table(k, v),
  keeping _keeping: fn(k, v) -> Bool,
) -> Table(k, v) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Each value transformed, keys kept.
pub fn map_values(
  _table: Table(k, v),
  with _with: fn(k, v) -> w,
) -> Table(k, w) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The number of entries that satisfy the predicate.
pub fn count(_table: Table(k, v), where _where: fn(k, v) -> Bool) -> Int {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Whether some entry satisfies the predicate.
pub fn any(
  _table: Table(k, v),
  satisfying _satisfying: fn(k, v) -> Bool,
) -> Bool {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Whether every entry satisfies the predicate.
pub fn all(
  _table: Table(k, v),
  satisfying _satisfying: fn(k, v) -> Bool,
) -> Bool {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// `use value <- table.lookup(table, key, or: rejection)`: the rest of the block with the key's value, else the rejection.
pub fn lookup(
  _table: Table(k, v),
  _key: k,
  or _rejection: e,
  then _then: fn(v) -> Result(a, e),
) -> Result(a, e) {
  panic as \"tazuna's built-ins run only in the engine\"
}
",
  ),
  #(
    "tazuna/date",
    "tazuna/date.gleam",
    "//// Dates: days numbered from 1970-01-01. `tazuna/calendar` reads them.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.
////
//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`
//// in lean/. DO NOT EDIT.

/// A day of the proleptic Gregorian calendar, held as its day number since 1970-01-01. A spec makes one from its day number, adds days and counts the days between two dates; `tazuna/calendar` reads its year, month, day and weekday.
pub type Date

/// The date that many days after 1970-01-01 (before it when negative).
pub fn from_epoch_day(_days: Int) -> Date {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The date that many days later (earlier when negative).
pub fn add_days(_date: Date, _days: Int) -> Date {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The days from the first date to the second: negative when it is earlier.
pub fn days_between(from _from: Date, to _to: Date) -> Int {
  panic as \"tazuna's built-ins run only in the engine\"
}
",
  ),
  #(
    "tazuna/duration",
    "tazuna/duration.gleam",
    "//// Durations: lengths of time, each written with its unit.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.
////
//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`
//// in lean/. DO NOT EDIT.

/// A length of time, to the millisecond. Only `milliseconds`, `seconds`, `minutes` and `hours` make one from a number, so every length a spec writes names its unit; `add` sums two.
pub type Duration

/// That many milliseconds.
pub fn milliseconds(_amount: Int) -> Duration {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// That many seconds.
pub fn seconds(_amount: Int) -> Duration {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// That many minutes.
pub fn minutes(_amount: Int) -> Duration {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// That many hours.
pub fn hours(_amount: Int) -> Duration {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The sum of two durations.
pub fn add(_left: Duration, _right: Duration) -> Duration {
  panic as \"tazuna's built-ins run only in the engine\"
}
",
  ),
  #(
    "tazuna/instant",
    "tazuna/instant.gleam",
    "//// Instants: points in time a spec cannot write, only move and compare.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.
////
//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`
//// in lean/. DO NOT EDIT.

import tazuna/duration.{type Duration}

/// A point in time, to the millisecond. No spec can write one: it comes from a context's `now`, from an input, or from moving another by a duration.
pub type Instant

/// The instant the duration later (earlier when it is negative).
pub fn add(_instant: Instant, _duration: Duration) -> Instant {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The duration from the first instant to the second: negative when it is earlier.
pub fn diff(from _from: Instant, to _to: Instant) -> Duration {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Whether the first instant is earlier than the second.
pub fn is_before(_instant: Instant, _other: Instant) -> Bool {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Whether the first instant is later than the second.
pub fn is_after(_instant: Instant, _other: Instant) -> Bool {
  panic as \"tazuna's built-ins run only in the engine\"
}
",
  ),
  #(
    "tazuna/string",
    "tazuna/string.gleam",
    "//// Strings: what a spec reads of one beyond `==` and `<>`.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.
////
//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`
//// in lean/. DO NOT EDIT.

/// The number of code points, where `gleam/string.length` counts graphemes.
pub fn length(_string: String) -> Int {
  panic as \"tazuna's built-ins run only in the engine\"
}
",
  ),
]

/// Each library's name, path under src/ and text. A library is written in
/// the spec language, so it converts as a spec's own module.
pub const libraries = [
  #(
    "tazuna/calendar",
    "tazuna/calendar.gleam",
    "//// Civil-calendar rules on dates, in the proleptic Gregorian calendar: the
//// weekday, the year, month and day, month lengths, leap years and adding
//// months. The formulas are Howard Hinnant's days_from_civil and
//// civil_from_days.

import gleam/option.{type Option, None, Some}
import tazuna/date.{type Date, days_between, from_epoch_day}

/// A day of the week, Monday first, as ISO 8601 orders them.
pub type Weekday {
  Monday
  Tuesday
  Wednesday
  Thursday
  Friday
  Saturday
  Sunday
}

pub type Month {
  January
  February
  March
  April
  May
  June
  July
  August
  September
  October
  November
  December
}

/// A date written as its year, month and day of the month.
pub type YearMonthDay {
  YearMonthDay(year: Int, month: Month, day: Int)
}

/// 1970-01-01, the day dates count from, was a Thursday: index 3 from Monday.
const epoch_weekday = 3

pub fn weekday(date: Date) -> Weekday {
  case floor_mod(epoch_day(date) + epoch_weekday, 7) {
    0 -> Monday
    1 -> Tuesday
    2 -> Wednesday
    3 -> Thursday
    4 -> Friday
    5 -> Saturday
    _ -> Sunday
  }
}

pub fn year_month_day(date: Date) -> YearMonthDay {
  let z = epoch_day(date) + 719_468
  let era = floor_div(z, 146_097)
  let day_of_era = z - era * 146_097
  let leap_days = day_of_era / 1460 - day_of_era / 36_524 + day_of_era / 146_096
  let year_of_era = { day_of_era - leap_days } / 365
  let day_of_year =
    day_of_era - { 365 * year_of_era + year_of_era / 4 - year_of_era / 100 }
  let from_march = { 5 * day_of_year + 2 } / 153
  let day = day_of_year - { 153 * from_march + 2 } / 5 + 1
  let year = year_of_era + era * 400
  case from_march < 10 {
    True -> YearMonthDay(year:, month: month_of(from_march + 3), day:)
    False -> YearMonthDay(year: year + 1, month: month_of(from_march - 9), day:)
  }
}

/// The date with this year, month and day, or `None` when the month has no
/// such day.
pub fn date(year: Int, month: Month, day: Int) -> Option(Date) {
  case day >= 1 && day <= days_in_month(year, month) {
    True -> Some(from_valid(year, month, day))
    False -> None
  }
}

pub fn days_in_month(year: Int, month: Month) -> Int {
  case month {
    February ->
      case is_leap_year(year) {
        True -> 29
        False -> 28
      }
    April | June | September | November -> 30
    _ -> 31
  }
}

pub fn is_leap_year(year: Int) -> Bool {
  year % 4 == 0 && { year % 100 != 0 || year % 400 == 0 }
}

/// The date that many months later (earlier when negative), on the last day of
/// its month when the month is shorter than the date's day: January 31 plus a
/// month is the last day of February.
pub fn add_months_clamped(date: Date, months: Int) -> Date {
  let ymd = year_month_day(date)
  let #(year, month) = shift_month(ymd, months)
  let last = days_in_month(year, month)
  case ymd.day <= last {
    True -> from_valid(year, month, ymd.day)
    False -> from_valid(year, month, last)
  }
}

/// The date that many months later (earlier when negative) on the same day of
/// the month, or `None` when that month has no such day: January 31 plus a
/// month is `None`.
pub fn add_months_exact(start: Date, months: Int) -> Option(Date) {
  let ymd = year_month_day(start)
  let #(year, month) = shift_month(ymd, months)
  date(year, month, ymd.day)
}

fn shift_month(ymd: YearMonthDay, months: Int) -> #(Int, Month) {
  let index = ymd.year * 12 + number_of(ymd.month) - 1 + months
  #(floor_div(index, 12), month_of(floor_mod(index, 12) + 1))
}

fn from_valid(year: Int, month: Month, day: Int) -> Date {
  let m = number_of(month)
  let #(y, from_march) = case m > 2 {
    True -> #(year, m - 3)
    False -> #(year - 1, m + 9)
  }
  let era = floor_div(y, 400)
  let year_of_era = y - era * 400
  let day_of_year = { 153 * from_march + 2 } / 5 + day - 1
  let day_of_era =
    year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year
  from_epoch_day(era * 146_097 + day_of_era - 719_468)
}

fn epoch_day(date: Date) -> Int {
  days_between(from: from_epoch_day(0), to: date)
}

fn number_of(month: Month) -> Int {
  case month {
    January -> 1
    February -> 2
    March -> 3
    April -> 4
    May -> 5
    June -> 6
    July -> 7
    August -> 8
    September -> 9
    October -> 10
    November -> 11
    December -> 12
  }
}

fn month_of(number: Int) -> Month {
  case number {
    1 -> January
    2 -> February
    3 -> March
    4 -> April
    5 -> May
    6 -> June
    7 -> July
    8 -> August
    9 -> September
    10 -> October
    11 -> November
    _ -> December
  }
}

fn floor_div(a: Int, b: Int) -> Int {
  case a >= 0 {
    True -> a / b
    False -> { a - b + 1 } / b
  }
}

fn floor_mod(a: Int, b: Int) -> Int {
  a - b * floor_div(a, b)
}
",
  ),
]

/// The functions of the modules that are built-ins; a spec calls no other.
pub const builtins = [
  "tazuna/string.length",
  "tazuna/bag.from_list",
  "tazuna/bag.insert",
  "tazuna/bag.size",
  "tazuna/bag.filter",
  "tazuna/bag.map",
  "tazuna/bag.count",
  "tazuna/bag.sum",
  "tazuna/bag.any",
  "tazuna/bag.all",
  "tazuna/bag.contains",
  "tazuna/bag.min_by",
  "tazuna/bag.max_by",
  "tazuna/table.new",
  "tazuna/table.from_list",
  "tazuna/table.insert",
  "tazuna/table.delete",
  "tazuna/table.get",
  "tazuna/table.size",
  "tazuna/table.keys",
  "tazuna/table.values",
  "tazuna/table.filter",
  "tazuna/table.map_values",
  "tazuna/table.count",
  "tazuna/table.any",
  "tazuna/table.all",
  "tazuna/date.from_epoch_day",
  "tazuna/date.add_days",
  "tazuna/date.days_between",
  "tazuna/duration.milliseconds",
  "tazuna/duration.seconds",
  "tazuna/duration.minutes",
  "tazuna/duration.hours",
  "tazuna/duration.add",
  "tazuna/instant.add",
  "tazuna/instant.diff",
  "tazuna/instant.is_before",
  "tazuna/instant.is_after",
  "tazuna.require",
  "tazuna/table.lookup",
  "tazuna.rule",
  "tazuna.spec",
  "tazuna.service",
  "tazuna.any_service",
  "tazuna.command",
  "tazuna.query",
  "tazuna.outside",
  "tazuna.own",
  "tazuna.outside_and_own",
  "tazuna.machine",
  "tazuna.any_machine",
  "tazuna.timers",
  "tazuna.no_timers",
  "tazuna.late_by_at_most",
  "tazuna.no_bound",
  "tazuna.reaction",
  "tazuna.external",
  "tazuna.external_command",
  "tazuna.external_query",
  "tazuna.source",
  "tazuna.declare_command",
  "tazuna.declare_query",
  "tazuna.declare_source",
  "tazuna.declare_external_command",
  "tazuna.declare_external_query",
  "tazuna.request_command",
  "tazuna.request_query",
  "tazuna.send_command",
  "tazuna.send_query",
  "tazuna.subscribe",
  "tazuna.model",
  "tazuna.scope",
  "tazuna.bounds",
  "tazuna.explore",
  "tazuna.search",
  "tazuna.values",
  "tazuna.command_input",
  "tazuna.query_input",
  "tazuna.source_input",
  "tazuna.external_command_input",
  "tazuna.external_query_input",
  "tazuna.ints",
  "tazuna.strings",
  "tazuna.dates",
  "tazuna.outside_ids",
  "tazuna.questions",
  "tazuna.script_bytes",
  "tazuna.largest_script_bytes",
  "tazuna.states",
  "tazuna.transitions",
  "tazuna.undecided",
  "tazuna.bound",
  "tazuna.table_field",
  "tazuna.bag_field",
  "tazuna.list_field",
  "tazuna.machine_instances",
  "tazuna.response",
  "tazuna.scenario",
  "tazuna.step_command",
  "tazuna.step_command_then",
  "tazuna.step_query",
  "tazuna.step_wait",
  "tazuna.step_timer",
  "tazuna.step_answer_command",
  "tazuna.step_answer_query",
  "tazuna.step_event",
  "tazuna.from_machine",
  "tazuna.from_reaction",
  "tazuna.fresh",
  "tazuna.outside_id",
]
