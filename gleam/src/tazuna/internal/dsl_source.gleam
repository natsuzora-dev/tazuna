//// The text of the tazuna modules in src/, which the converter reads as
//// those modules. `lake exe gen-dsl --write ..` in lean/ writes this file.

/// Each module's name, path under src/ and text.
pub const modules = [
  #(
    "tazuna",
    "tazuna.gleam",
    "//// The tazuna DSL: a spec's services and the externals they talk to. The repository's docs/concepts.md explains the model a spec describes, such as steps, the cascade and clock lines; docs/guarantees.md says what a verdict claims; and `explain <kind>` says what one kind of output line means.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.
////
//// Generated from lean/Tazuna/Ir/Builtin.lean by `lake exe gen-dsl --write ..`
//// in lean/. DO NOT EDIT.

import gleam/option
import tazuna/bag
import tazuna/date
import tazuna/duration
import tazuna/instant
import tazuna/internal/launch

/// `gleam run -m tazuna -- <command> <root> [...]` checks the spec whose
/// root module is `src/<root>.gleam`.
pub fn main() -> Nil {
  launch.main()
}

/// An identifier a step makes fresh, or one from outside the service; ids compare with `==` only. Where tazuna needs an order (machine keys), fresh ids come in the order they were made, by step and then label, before outside ids, which come by name.
pub type Id

/// The services a spec defines and the externals they talk to.
pub type Spec

/// A service: its data, the events that write it, and what it reacts to.
pub type Service(data)

/// A request from outside the service that may write the data through events.
pub type Command(data, event, caller, payload, rejection)

/// A request from outside the service that returns a result from the data and writes nothing.
pub type Query(data, caller, payload, result)

/// A request that only the service itself makes, from a machine or a reaction, and that may write the data through events.
pub type OwnCommand(data, event, payload, rejection)

/// A request that only the service itself makes, from a machine or a reaction, and that returns a result from the data.
pub type OwnQuery(data, payload, result)

/// The outside callers that may make a command or query: `outside` makes one.
pub type Callers(caller)

/// State kept per instance; an instance lives while its key is among the machine's instances.
pub type Machine(data, event)

/// How late a machine's timer may fire after its due time: a bound the spec states, or none.
pub type Lateness

/// Requests for each event, without state of its own.
pub type Reaction(data, event)

/// A service outside the spec, known by what it accepts and sends.
pub type External

/// A command an external accepts.
pub type ExternalCommand(payload, result, rejection)

/// A query an external resolves.
pub type ExternalQuery(payload, result)

/// Events of one name that a service or an external sends.
pub type Topic(event)

/// A command, query or topic as its owner lists it: the service or external whose list holds it owns it. A service's carry its data, event and caller; an external's carry `External` three times, so neither list takes the other's.
pub type Declared(data, event, caller)

/// A request to an external or to a command or query of the same service; its response becomes events. A request to an external goes out at once; an own command or query waits its turn in the step's cascade.
pub type Request(event)

/// Another service's event, received as one of this service's.
pub type Subscription(event)

/// The scope prove, explore and search check the root module's `spec()` in. The scope changes which answers they can give, never what the spec means.
pub type Model

/// How far prove, explore and search look in one service: the bounds of its collections, what explore covers, and how far search runs.
pub type Scope

/// The values `explore` tries for an input's fields besides their boundaries, by leaf type.
pub type Values

/// The values `explore` tries for one input kind of a service, in place of the scope's.
pub type ValuesFor(data)

/// A model's limit on each measure a run spends.
pub type Budgets

/// The most items each collection of a service's state and inputs holds in what prove and search consider.
pub type Bounds(data)

/// At most how many items one collection of a service's state holds at any time: a table, bag or list field of the data (`bound`) or a machine's table of instances (`instances_bound`).
pub type Bound(data)

/// After one event, another within a time, by a due time the data keeps.
pub type Deadline(data, event)

/// Where a command's new ids come from.
pub type Fresh

/// A service with its data type erased, so that a spec lists services of different data types: `any_service` makes one.
pub type AnyService

/// Whether a machine's instances wait for timers, and if they do, the timer each waits for and how late it fires: `timers` or `no_timers` makes one.
pub type Timers(data, key, state)

/// A kind of input a service takes, as `values_for` names it: a command or query of its own, a topic it subscribes to, or an external command or query whose responses it receives.
pub type InputKind(data)

/// What `explore` covers in one service: its caps, the advances of the clock it tries and the values of its inputs' fields.
pub type Explore(data)

/// What `search` covers in one service: the most inputs of a run it unrolls.
pub type Search

/// A named rule: `rule(name, holds)` makes one, and it holds of a subject where `holds` gives True.
pub type Rule(subject)

/// What a command's `decide` and `ensures` see: the data before the command's events, the outside caller that made it and its payload, the time of the step, and where the ids it makes fresh come from.
pub type CommandContext(data, caller, payload) {
  CommandContext(
    data: data,
    caller: caller,
    payload: payload,
    now: instant.Instant,
    fresh: Fresh,
  )
}

pub type Next(state) {
  Stay
  Enter(state)
}

/// A timer an instance waits for: a timer line at or after `at` that names the instance fires it, one timer per line, and the instance enters the state `enter`. A timer whose `at` has passed stays due until a timer line names its instance.
pub type Timer(state) {
  Timer(at: instant.Instant, enter: state)
}

/// What a machine's functions see of one instance: the data, its key and state, and the time of the step. `on` and `entry` see the data after the event is applied; `invariants` see it once the step's cascade ends.
pub type MachineContext(data, key, state) {
  MachineContext(data: data, key: key, state: state, now: instant.Instant)
}

/// What `react` sees: the data after the event is applied, and the time of the step.
pub type ReactionContext(data) {
  ReactionContext(data: data, now: instant.Instant)
}

/// What a query's `resolve` sees: the data, the outside caller that made it and its payload, and the time of the step.
pub type QueryContext(data, caller, payload) {
  QueryContext(
    data: data,
    caller: caller,
    payload: payload,
    now: instant.Instant,
  )
}

/// A type with no values. As a command's rejection type it says the command never rejects: `decide` can return no `Error`, and no rejected outcome exists to reach.
pub type Never

/// What an own command's `decide` and `ensures` see: the data before the command's events, its payload, the time of the step that runs it, and where the ids it makes fresh come from. The service made it, so no caller is among them.
pub type OwnCommandContext(data, payload) {
  OwnCommandContext(
    data: data,
    payload: payload,
    now: instant.Instant,
    fresh: Fresh,
  )
}

/// What `apply` sees: the data before the event, and the time of the step that applies it.
pub type ApplyContext(data) {
  ApplyContext(data: data, now: instant.Instant)
}

/// What `due` sees of one instance: its key and state and the data, but no time, so a timer it gives cannot move on with the clock.
pub type TimerContext(data, key, state) {
  TimerContext(data: data, key: key, state: state)
}

/// What an own query's `resolve` sees: the data, its payload, and the time of the step that runs it.
pub type OwnQueryContext(data, payload) {
  OwnQueryContext(data: data, payload: payload, now: instant.Instant)
}

/// What an own command's `ensures` rules see: the command's context, and the data right after its events are applied.
pub type OwnAfter(data, payload) {
  OwnAfter(ctx: OwnCommandContext(data, payload), data: data)
}

/// What a command's `ensures` rules see: the command's context, and the data right after its events are applied.
pub type After(data, caller, payload) {
  After(ctx: CommandContext(data, caller, payload), data: data)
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

/// A service. `apply` folds an event into the data: events are the only writes, so a time the data keeps, such as a due time, is written there from `ctx.now`. The service owns the commands, queries and topics it declares, and every run starts from `initial` at time 0. `cascade_limit` is the most own commands and queries one step may run, each started by a `request_command` or `request_query` request, the same limit for every input; a step that runs more faults with the fault `cascadeLimit`. Own commands and queries run first in, first out: one that an event starts waits behind every one already started. The requests of one event start in the order `machines` lists the machines, each machine's instances in the order of their keys, and then in the order `reactions` lists the reactions, so reordering either list can change an outcome. Once the step's cascade ends, `invariants` and every machine instance's are checked, and a broken rule faults the step with the fault `invariant`. A step that faults leaves the state as it was.
pub fn service(
  name _name: String,
  initial _initial: data,
  apply _apply: fn(ApplyContext(data), event) -> data,
  declarations _declarations: List(Declared(data, event, caller)),
  subscriptions _subscriptions: List(Subscription(event)),
  machines _machines: List(Machine(data, event)),
  reactions _reactions: List(Reaction(data, event)),
  invariants _invariants: List(Rule(data)),
  deadlines _deadlines: List(Deadline(data, event)),
  cascade_limit _cascade_limit: Int,
) -> Service(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The service with its data type erased, for a spec's list of services, whose data types differ.
pub fn any_service(_service: Service(data)) -> AnyService {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A command from outside the service. The call is the whole body of a function without parameters, and that function is the command: its name is the command's name, as `fn add()` defines the command `add`. A caller `callers` does not list or a payload breaking `validates` makes it Invalid, and the response says why and changes nothing; `decide` accepts with events or rejects. `ensures` is checked only when `decide` accepts, on the data right after the command's events are applied and before the own commands and queries they start run; a broken rule faults the step with the fault `ensures`. A machine or a reaction cannot request it: a command the service requests itself is an `own_command`. The service that lists it owns it.
pub fn command(
  callers _callers: Callers(caller),
  validates _validates: List(Rule(payload)),
  decide _decide: fn(CommandContext(data, caller, payload)) ->
    Result(List(event), rejection),
  ensures _ensures: List(Rule(After(data, caller, payload))),
) -> Command(data, event, caller, payload, rejection) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A query from outside the service, named by the function whose whole body the call is, as a command is: it returns a result from the data, writes nothing and makes no ids, so `resolve` gets nothing to make fresh ids from. `callers` and `validates` work as a command's do. The service that lists it owns it.
pub fn query(
  callers _callers: Callers(caller),
  validates _validates: List(Rule(payload)),
  resolve _resolve: fn(QueryContext(data, caller, payload)) -> result,
) -> Query(data, caller, payload, result) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A command only the service itself makes, through a machine's or a reaction's `request_command`, named by the function whose whole body the call is, as a command is. No request line from outside names it. A payload breaking `validates` faults the step with the fault `invalidOwnRequest`; `decide` and `ensures` work as a command's do. The service that lists it owns it.
pub fn own_command(
  validates _validates: List(Rule(payload)),
  decide _decide: fn(OwnCommandContext(data, payload)) ->
    Result(List(event), rejection),
  ensures _ensures: List(Rule(OwnAfter(data, payload))),
) -> OwnCommand(data, event, payload, rejection) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A query only the service itself makes, through a machine's or a reaction's `request_query`, named by the function whose whole body the call is, as a command is. A payload breaking `validates` faults the step with the fault `invalidOwnRequest`. The service that lists it owns it.
pub fn own_query(
  validates _validates: List(Rule(payload)),
  resolve _resolve: fn(OwnQueryContext(data, payload)) -> result,
) -> OwnQuery(data, payload, result) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Callers: `first` and each of `others`.
pub fn outside(_first: caller, _others: List(caller)) -> Callers(caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine, named by the function whose whole body the call is, as a command is: after each event a step applies, the keys `instances` gives, each once, are its live instances. A key that appears starts an instance at `initial`, and so does a key that comes back after it left; every other live instance reacts to the event with `on`, `Stay` or `Enter`. A timer's firing applies no event, so it runs no `on`. `timers` says whether instances wait for timers: `no_timers()` or `timers(due:, lateness:)`. Each entry into a state, the start and a timer's firing included, runs `entry` once, and the requests it returns start in list order; `Stay` runs nothing, and `Enter` of the current state runs it again. `invariants` hold for every live instance, checked with the service's. The engine runs a machine's instances in the order of their keys, which decides the order their requests start in; the solver must encode that order, so the key type is Int, String, Date, Id, Bool, an enumeration, or a tuple or one-variant record of these, and check reports any other as `Illegal.machineKey`.
pub fn machine(
  instances _instances: fn(data) -> bag.Bag(key),
  initial _initial: state,
  on _on: fn(MachineContext(data, key, state), event) -> Next(state),
  timers _timers: Timers(data, key, state),
  entry _entry: fn(MachineContext(data, key, state)) -> List(Request(event)),
  invariants _invariants: List(Rule(MachineContext(data, key, state))),
) -> Machine(data, event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine's instances wait for timers: `due` gives the `Timer` an instance waits for, read off its state and the data, and `lateness` states how late after its due time the timer fires (`late_by_at_most` or `unbounded`): no real scheduler fires on time, so the spec says what its implementation meets. `due` sees no time, so a due time is a time the data keeps, which `apply` writes.
pub fn timers(
  due _due: fn(TimerContext(data, key, state)) -> option.Option(Timer(state)),
  lateness _lateness: Lateness,
) -> Timers(data, key, state) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine's instances wait for no timer, so no timer line names them and the machine states no lateness.
pub fn no_timers() -> Timers(data, key, state) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine's timers each fire at most `duration` after their due time: no clock line moves time past a waiting timer's due time plus `duration`, so its timer line comes by then. Every verdict of prove, explore and search speaks only of runs that keep this limit, the runs generate writes keep it, and verify reads a log that breaks it as differing from the spec.
pub fn late_by_at_most(_duration: duration.Duration) -> Lateness {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A machine's timers may fire any time after their due time: a clock line may move time any length past a waiting timer's due time, so a deadline or invariant that needs the timer to fire by some time is violated.
pub fn unbounded() -> Lateness {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A reaction, named by the function whose whole body the call is, as a command is: requests for each event, without state of its own. `react` runs once for each event a step applies, and the requests it returns start in list order.
pub fn reaction(
  react _react: fn(ReactionContext(data), event) -> List(Request(event)),
) -> Reaction(data, event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// An external service: the commands, queries and topics it declares.
pub fn external(
  name _name: String,
  declarations _declarations: List(Declared(External, External, External)),
) -> External {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A command of an external, named by the function whose whole body the call is, as a command is. The external that lists it owns it; check requires one to, and refuses two that list it.
pub fn external_command() -> ExternalCommand(payload, result, rejection) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A query of an external, named by the function whose whole body the call is, as a command is; `ensures` says what its results satisfy, as a function of the payload and the result. The external that lists it owns it; check requires one to, and refuses two that list it.
pub fn external_query(
  ensures _ensures: fn(payload, result) -> Bool,
) -> ExternalQuery(payload, result) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Events of the service or external that declares the topic, named by the function whose whole body the call is, as a command is; check refuses two that declare it. The declaration gives subscribers only a name and an event type; tazuna does not check the declarer's own events against it.
pub fn topic() -> Topic(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The command, for the declarations of the service that owns it. A `values_for` names it with `command_input`.
pub fn declare_command(
  _command: Command(data, event, caller, payload, rejection),
) -> Declared(data, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The query, for the declarations of the service that owns it. A `values_for` names it with `query_input`.
pub fn declare_query(
  _query: Query(data, caller, payload, result),
) -> Declared(data, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The own command, for the declarations of the service that owns it.
pub fn declare_own_command(
  _command: OwnCommand(data, event, payload, rejection),
) -> Declared(data, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The own query, for the declarations of the service that owns it.
pub fn declare_own_query(
  _query: OwnQuery(data, payload, result),
) -> Declared(data, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The topic, for the declarations of the service or external that owns it. A `values_for` of a subscriber names it with `topic_input`.
pub fn declare_topic(_topic: Topic(topic)) -> Declared(data, event, caller) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The command, for the declarations of the external that owns it. A `values_for` of a service that requests it names it with `external_command_input`.
pub fn declare_external_command(
  _command: ExternalCommand(payload, result, rejection),
) -> Declared(External, External, External) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The query, for the declarations of the external that owns it. A `values_for` of a service that requests it names it with `external_query_input`.
pub fn declare_external_query(
  _query: ExternalQuery(payload, result),
) -> Declared(External, External, External) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A request to an external's command, and the events its response becomes. The request waits as pending until a response names it, at any later step, in any order among the pending requests, or never; the response's step applies the events `on_response` gives, and their cascade follows.
pub fn request_external_command(
  command _command: ExternalCommand(payload, result, rejection),
  payload _payload: payload,
  on_response _on_response: fn(Result(result, rejection)) -> List(event),
) -> Request(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A request to an external's query, and the events its response becomes. It waits for its response as `request_external_command`'s does. A response that breaks the query's `ensures` is notEnabled (responseBreaks), and the request stays pending.
pub fn request_external_query(
  query _query: ExternalQuery(payload, result),
  payload _payload: payload,
  on_response _on_response: fn(result) -> List(event),
) -> Request(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A request to the service's own command: the service runs it within the same step, as one of the step's cascade; `on_response` gets Ok(Nil) once the command's events are applied, or its rejection, and the step applies the events it gives.
pub fn request_command(
  command _command: OwnCommand(data, event, payload, rejection),
  payload _payload: payload,
  on_response _on_response: fn(Result(Nil, rejection)) -> List(event),
) -> Request(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A request to the service's own query: the service runs it within the same step, as one of the step's cascade, and applies the events `on_response` makes of the result.
pub fn request_query(
  query _query: OwnQuery(data, payload, result),
  payload _payload: payload,
  on_response _on_response: fn(result) -> List(event),
) -> Request(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// Receives the events of another service's or an external's topic as this service's events. tazuna checks each service alone, so an event may hold any value of the topic's type: nothing ties it to what the topic's owner does.
pub fn subscribe(
  to _to: Topic(topic),
  wrap _wrap: fn(topic) -> event,
) -> Subscription(event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A model: the scope prove, explore and search check each service of the root module's `spec()` in, and the solver's resource limit per question, z3's deterministic `rlimit`, with which one z3 version decides the same answers on every machine; a question z3 cannot decide within it leaves its target `Target.undecided`, the question named in `open`. A model function is a function of the root module that takes nothing and returns a `Model`; every run of prove, explore, search, generate and verify names one with `--model <name>`. Each line whose verdict rests on the scope names the model and the values it rests on. `budgets` bounds each measure of what a run spends: prove, explore and search print one Budget line for each measure they take (`questions`; explore and search also `states` and `steps_run`) whose budget is `Some`, none for a `None` one, and a measure over its budget fails the run. `try_limit` is verify's limit, as `resource_limit` is the solver's: at most this many tries `verify` makes on one trace to bind its names to the spec's ids, a try deciding one id where a line needs it, and a trace it cannot read within them gets `Verify.undecided`. It is no budget: running out fails no run and prints no Budget line. verify reads the model for it alone.
pub fn model(
  resource_limit _resource_limit: Int,
  try_limit _try_limit: Int,
  budgets _budgets: Budgets,
  scopes _scopes: List(Scope),
) -> Model {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// How far prove, explore and search look in `service`: the most items of each collection they consider (`bounds`), what `explore` covers (`explore`), and how far `search` runs (`search`). generate keeps every state of its runs within the same `bounds`, and its inputs' values and times from the same `explore`.
pub fn scope(
  service _service: Service(data),
  bounds _bounds: Bounds(data),
  explore _explore: Explore(data),
  search _search: Search,
) -> Scope {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The most items of each collection in a scope's service that prove and search consider: `max_items` items in every bag, list and table of the data, values and inputs, each machine's table of instances and the pending requests, except a collection one of `except` names (`bound`, `instances_bound`). The inputs `explore` and `generate` try hold at most `max_items` items in each list, bag and table too. A step that would go past one is neither cut nor a violation: the verdicts of prove and search speak only of steps that stay within the bounds, and each line that rests on them names every bound a step can go past, a machine's table by the machine. explore checks a step into a state past them but keeps no such state, and every state of a run of generate is within them.
pub fn bounds(
  max_items _max_items: Int,
  except _except: List(Bound(data)),
) -> Bounds(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// What `explore` covers in a scope's service, and what the inputs of `generate` are made of. explore stops after `max_depth` inputs or once it keeps `max_states` states; neither fails the run, and each explore line's coverage says which stopped it. A time an input carries takes the state's time and each instant the state holds, its timers' due times included, each moved forward and back by each duration the spec writes and each of `advances`, with the millisecond before and after. A clock line goes to each instant the state holds, moved so, and to the state's time plus each of `advances`, with the millisecond before and after, naming no timer or each timer due then; so `advances` moves the clock from the state's time to where no instant the state holds lies. A list, bag or table an input carries holds at most the `max_items` of the scope's `bounds`, and an input's Int, String, Date and Id fields take the values `values` says, except an input of a kind one of `except` names (`values_for`).
pub fn explore(
  max_depth _max_depth: Int,
  max_states _max_states: Int,
  advances _advances: List(duration.Duration),
  values _values: Values,
  except _except: List(ValuesFor(data)),
) -> Explore(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// What `search` covers in a scope's service: it unrolls runs of up to `max_steps` inputs, at least 1.
pub fn search(max_steps _max_steps: Int) -> Search {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The values `explore` and `generate` try for an input besides its fields' boundaries: every Int field of the input takes `ints`, every String field `strings`, and every Date field `dates`. A field's boundaries are the values on both sides of each literal the kind's `validates`, a command's `decide`, or a function they call compares the field with, such as 10 and 11 for `line.quantity <= 10`, so the lists hold no value at a limit the spec writes. A comparison is `<`, `<=`, `>`, `>=`, `==`, `!=`, or a literal in a `case` pattern. Its literal side is a literal, an expression of literals, a constant, or a call of a function of no arguments that returns one. Its field side is the payload in `validates`, `ctx.payload` in `decide`, a field or tuple item of either, a variable that a `let` or a pattern binds to one of those, or a field of a value of a type the spec declares, such as `line.quantity` in `bag.all(input.lines, satisfying: fn(line) { line.quantity >= 1 })`; such a field takes the boundaries of every comparison of it, wherever its type sits in the input. A function they call compares the field its call passes, so moving a comparison into a helper changes nothing. These give no boundaries: a computed value, such as `bag.size(input.lines) >= 1` or `string.length(input.email) >= 3`; a parameter of a function passed as a value, such as the item `bag.all` hands its predicate, unless the comparison reads a field of it; a comparison in a reaction, a machine or a subscription's `wrap`; and a Date or Duration comparison. List the values they need here. A Duration field takes the Ints as milliseconds. An Id field takes the ids the service's out lines showed, the outside ids the state holds and those the spec names, and `outside_ids` others, the same ones from every state: they are named `0`, `1`, and so on, skipping the names the spec gives `outside_id`. `Explore.coverage` lists every field's values, by where each comes from, under `values`. check refuses a model that leaves a field of an input kind with no value, or an Id field without `outside_ids` (`Illegal.valuesMissing`): no run would take an input of the kind.
pub fn values(
  ints _ints: List(Int),
  strings _strings: List(String),
  dates _dates: List(date.Date),
  outside_ids _outside_ids: Int,
) -> Values {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The values `explore` and `generate` try for an input of the kind `of`, in place of the `values` of the scope's `explore`: the kind takes `values` whole and nothing of the scope's.
pub fn values_for(
  of _of: InputKind(data),
  values _values: Values,
) -> ValuesFor(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the command, which the scope's service declares.
pub fn command_input(
  _command: Command(data, event, caller, payload, rejection),
) -> InputKind(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the query, which the scope's service declares.
pub fn query_input(
  _query: Query(data, caller, payload, result),
) -> InputKind(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the events of the topic, which the scope's service subscribes to; check requires it to.
pub fn topic_input(_topic: Topic(event)) -> InputKind(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the responses to the external's command, which the scope's service requests; check requires it to.
pub fn external_command_input(
  _command: ExternalCommand(payload, result, rejection),
) -> InputKind(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The input kind of the responses to the external's query, which the scope's service requests; check requires it to.
pub fn external_query_input(
  _query: ExternalQuery(payload, result),
) -> InputKind(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A model's budgets, one for each measure a run spends, each `Some(n)`, which fails a run spending more than `n` of the measure, or `None`, which sets no limit: `questions`, the scripts the run's questions send the solver, prove's included where explore and search run it first, each answer the answer cache keeps counted as sent, so the count is the same from an empty cache and a full one; `states`, the states `explore` keeps over every service and depth together, where a scope's explore `max_states` only stops explore in that service; and `steps_run`, the steps `explore` runs and checks over every service together, one for each run of a step from a state on an input.
pub fn budgets(
  questions _questions: option.Option(Int),
  states _states: option.Option(Int),
  steps_run _steps_run: option.Option(Int),
) -> Budgets {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// At most `max_items` items at any time in the table, bag or list field of the data that `of` reads, written `fn(d: Data) { d.field }`, in place of the `max_items` of the scope's `bounds`. It bounds what prove and search consider, as `bounds` says, and states no rule of the service: a cap the service keeps is a rule in `validates`, `decide` or `invariants`. check refuses a function of another form and a field that is no table, bag or list (`Illegal.boundField`).
pub fn bound(
  of _of: fn(data) -> collection,
  max_items _max_items: Int,
) -> Bound(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// At most `max_items` instances at any time in the table of instances of the machine `of`, one per key its `instances` gives, in place of the `max_items` of the scope's `bounds`, as `bound` is for a field of the data; check requires the scope's service to have the machine.
pub fn instances_bound(
  of _of: Machine(data, event),
  max_items _max_items: Int,
) -> Bound(data) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// A deadline, named by the function whose whole body the call is, as a command is: after each event `trigger` satisfying `after`, an event satisfying `then(trigger, event)` within the duration `within`, the due time included: an event exactly `within` after the trigger is in time, one a millisecond later is not. A deadline that does not tie the two ignores `trigger`. `at` reads the due time the data keeps for a trigger while it waits for its event, and none once it waits no more. An event satisfying `then` in the trigger's own step meets it, so a trigger its step meets needs no due time, and a deadline always met so can give none. prove checks each step against it: a trigger the step does not meet has a due time within `within` after it, a waiting due time ends or moves later only when its event comes, and a clock line passes no waiting due time. Together these hold the deadline on runs of any length.
pub fn deadline(
  after _after: fn(event) -> Bool,
  then _then: fn(event, event) -> Bool,
  within _within: duration.Duration,
  at _at: fn(data, event) -> option.Option(instant.Instant),
) -> Deadline(data, event) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The new id that `label` names in this run of the command, such as `fresh(ctx.fresh, \"order\")`: ids from different runs of commands, own ones included, or from different labels differ, and one label is one id however often the run writes it. check requires each label to be a string literal written in one `fresh` call: a spec that needs the id in several places, such as `decide` and `ensures`, calls one function that holds that call.
pub fn fresh(_fresh: Fresh, _label: String) -> Id {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The id from outside the service named `name`, as a trace writes it: one name is one id, and no id a step makes fresh is one.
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

import tazuna/bag

/// A finite map from keys to values; at most one value per key. A table in the data, a machine state, a type that crosses the wire or what a kept function whose result holds no structure value, such as an on_response, captures is keyed by an Int, String, Date or Id, or by a custom type or tuple of these.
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
pub fn keys(_table: Table(k, v)) -> bag.Bag(k) {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The values, one occurrence per key.
pub fn values(_table: Table(k, v)) -> bag.Bag(v) {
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

import tazuna/duration

/// A point in time, to the millisecond. No spec can write one: it comes from a context's `now`, from an input, or from moving another by a duration.
pub type Instant

/// The instant the duration later (earlier when it is negative).
pub fn add(_instant: Instant, _duration: duration.Duration) -> Instant {
  panic as \"tazuna's built-ins run only in the engine\"
}

/// The duration from the first instant to the second: negative when it is earlier.
pub fn diff(from _from: Instant, to _to: Instant) -> duration.Duration {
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

import gleam/option
import tazuna/date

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
const epoch_weekday: Int = 3

pub fn weekday(date: date.Date) -> Weekday {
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

pub fn year_month_day(date: date.Date) -> YearMonthDay {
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
pub fn date(year: Int, month: Month, day: Int) -> option.Option(date.Date) {
  case day >= 1 && day <= days_in_month(year, month) {
    True -> option.Some(from_valid(year, month, day))
    False -> option.None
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
pub fn add_months_clamped(date: date.Date, months: Int) -> date.Date {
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
pub fn add_months_exact(
  start: date.Date,
  months: Int,
) -> option.Option(date.Date) {
  let ymd = year_month_day(start)
  let #(year, month) = shift_month(ymd, months)
  date(year, month, ymd.day)
}

fn shift_month(ymd: YearMonthDay, months: Int) -> #(Int, Month) {
  let index = ymd.year * 12 + number_of(ymd.month) - 1 + months
  #(floor_div(index, 12), month_of(floor_mod(index, 12) + 1))
}

fn from_valid(year: Int, month: Month, day: Int) -> date.Date {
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
  date.from_epoch_day(era * 146_097 + day_of_era - 719_468)
}

fn epoch_day(of: date.Date) -> Int {
  date.days_between(from: date.from_epoch_day(0), to: of)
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
  "tazuna.own_command",
  "tazuna.own_query",
  "tazuna.outside",
  "tazuna.machine",
  "tazuna.timers",
  "tazuna.no_timers",
  "tazuna.late_by_at_most",
  "tazuna.unbounded",
  "tazuna.reaction",
  "tazuna.external",
  "tazuna.external_command",
  "tazuna.external_query",
  "tazuna.topic",
  "tazuna.declare_command",
  "tazuna.declare_query",
  "tazuna.declare_own_command",
  "tazuna.declare_own_query",
  "tazuna.declare_topic",
  "tazuna.declare_external_command",
  "tazuna.declare_external_query",
  "tazuna.request_external_command",
  "tazuna.request_external_query",
  "tazuna.request_command",
  "tazuna.request_query",
  "tazuna.subscribe",
  "tazuna.model",
  "tazuna.scope",
  "tazuna.bounds",
  "tazuna.explore",
  "tazuna.search",
  "tazuna.values",
  "tazuna.values_for",
  "tazuna.command_input",
  "tazuna.query_input",
  "tazuna.topic_input",
  "tazuna.external_command_input",
  "tazuna.external_query_input",
  "tazuna.budgets",
  "tazuna.bound",
  "tazuna.instances_bound",
  "tazuna.deadline",
  "tazuna.fresh",
  "tazuna.outside_id",
]
