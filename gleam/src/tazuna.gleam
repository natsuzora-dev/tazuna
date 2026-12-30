//// The tazuna language: a spec's services and the externals they talk to.
////
//// The repository's `docs/concepts.md` explains the model of a service that a spec describes, such as steps, the cascade and clock lines.
//// `docs/commands.md` says what each command does.
//// `docs/guarantees.md` says what a verdict claims.
//// `explain <kind>` says what one kind of output line means.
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

/// `gleam run -m tazuna -- <command> <root> [...]` runs one command of tazuna on the spec whose root module is `src/<root>.gleam`.
pub fn main() -> Nil {
  launch.main()
}

/// An identifier that a step makes fresh, or one from outside the service.
///
/// Ids compare with `==` only.
///
/// Where tazuna needs an order, as for machine keys, fresh ids come before outside ids.
/// Fresh ids come in the order in which they were made, by step and then by label.
/// Outside ids come by name.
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

/// State that is kept per instance: an instance lives while its key is among the machine's instances.
pub type Machine(data, event)

/// How late a machine's timer may fire after its due time: a bound that the spec states, or none.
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

/// A command, query or topic as its owner lists it: the service or external whose list holds it owns it.
///
/// The entries of a service carry its data, event and caller types.
/// The entries of an external carry `External` three times, so neither list takes the other's.
pub type Declared(data, event, caller)

/// A request to an external, or to a command or query of the same service.
///
/// Its response becomes events.
///
/// A request to an external goes out at once.
/// An own command or query waits its turn in the step's cascade.
pub type Request(event)

/// Another service's event, received as one of this service's.
pub type Subscription(event)

/// How far `prove` and `explore` look when they check the `spec()` of the root module.
///
/// This changes which answers they can give, never what the spec means.
pub type Model

/// What `prove` and `explore` look at in one service.
///
/// It holds the bounds of the service's collections, and values that its inputs take besides those tazuna always tries.
pub type Scope

/// Values of one type that `explore` and `generate` try besides those they always try: `ints`, `strings`, `dates` or `outside_ids` makes one.
pub type Values

/// The most items each collection of a service's state and inputs holds in what prove considers.
pub type Bounds(data)

/// The most items that one collection of a service's state holds at any time: a table, bag or list field of the data (`bound`), or a machine's table of instances (`instances_bound`).
pub type Bound(data)

/// After one event, another within a time, by a due time the data keeps.
pub type Deadline(data, event)

/// Where a command's new ids come from.
pub type Fresh

/// A service with its data type erased, so that a spec lists services with different data types: `any_service` makes one.
pub type AnyService

/// Whether a machine's instances wait for timers, and for which.
///
/// If they do, it says which timer each instance waits for and how late that timer fires.
///
/// `timers` or `no_timers` makes one.
pub type Timers(data, key, state)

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

/// What a machine's instance does after an event: `Stay` in its state, or `Enter` a state.
pub type Next(state) {
  Stay
  Enter(state)
}

/// A timer that a machine's instance waits for.
///
/// A timer line at or after `at` that names the instance fires it, one timer per line.
/// The instance then enters the state `enter`.
///
/// A timer whose `at` has passed stays due until a timer line names its instance.
pub type Timer(state) {
  Timer(at: instant.Instant, enter: state)
}

/// What a machine's functions see of one instance.
///
/// They see the data, the instance's key and state, and the time of the step.
///
/// `on` and `entry` see the data after the event is applied.
/// `invariants` see it once the step's cascade ends.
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

/// A type with no values.
///
/// As a command's rejection type, it says that the command never rejects.
/// `decide` can then return no `Error`, and there is no rejected outcome to reach.
pub type Never

/// What an own command's `decide` and `ensures` see: the data before the command's events, its payload, the time of the step that runs it, and where the ids it makes fresh come from.
///
/// The service made the command, so there is no caller.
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

/// `use <- tazuna.require(holds, or: rejection)` runs the rest of the block when `holds` is True.
///
/// Otherwise the result is the rejection.
pub fn require(
  _holds: Bool,
  or _rejection: e,
  then _then: fn() -> Result(a, e),
) -> Result(a, e) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A rule named `name` that holds of a subject where `holds` gives True.
///
/// A fault, a refusal, a target and a trace file name the rule by this name.
///
/// The name is set when the spec is built, so no step can compute it.
pub fn rule(_name: String, _holds: fn(subject) -> Bool) -> Rule(subject) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The spec: its services and the externals they talk to.
pub fn spec(
  services _services: List(AnyService),
  externals _externals: List(External),
) -> Spec {
  panic as "tazuna's built-ins run only in the engine"
}

/// A service: the data it keeps, what it declares, and how it reacts.
///
/// `apply` folds an event into the data.
/// Events are the only writes, so a time that the data keeps, such as a due time, is written there from `ctx.now`.
///
/// The service owns the commands, queries and topics in `declarations`.
/// Every run starts from `initial` at time 0.
///
/// `cascade_limit` is the most own commands and queries that one step may run, each started by a `request_command` or `request_query` request.
/// It is the same limit for every input.
/// A step that runs more faults with the fault `cascadeLimit`.
///
/// Own commands and queries run first in, first out, so one that an event starts waits behind every one already started.
/// The requests of one event start in this order:
///
/// 1. the machines, in the order in which `machines` lists them, and each machine's instances in the order of their keys
/// 2. the reactions, in the order in which `reactions` lists them
///
/// So reordering either list can change an outcome.
///
/// Once the step's cascade ends, `invariants` are checked, and those of every machine instance.
/// A broken rule faults the step with the fault `invariant`.
/// A step that faults leaves the state as it was.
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
  panic as "tazuna's built-ins run only in the engine"
}

/// The service with its data type erased, for a spec's list of services, whose data types differ.
pub fn any_service(_service: Service(data)) -> AnyService {
  panic as "tazuna's built-ins run only in the engine"
}

/// A command that a caller outside the service makes, and that may write the data through events.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the command's name.
/// For example, `fn add()` defines the command `add`.
/// The service that lists it owns it.
///
/// `decide` accepts with events or rejects.
///
/// A caller that `callers` does not list, or a payload that breaks `validates`, makes the command Invalid.
/// The response then says why, and nothing changes.
///
/// `ensures` is checked only when `decide` accepts.
/// It sees the data right after the command's events are applied, before the own commands and queries that they start run.
/// A broken rule faults the step with the fault `ensures`.
///
/// A machine or a reaction cannot request this command.
/// A command that the service requests itself is an `own_command`.
pub fn command(
  callers _callers: Callers(caller),
  validates _validates: List(Rule(payload)),
  decide _decide: fn(CommandContext(data, caller, payload)) ->
    Result(List(event), rejection),
  ensures _ensures: List(Rule(After(data, caller, payload))),
) -> Command(data, event, caller, payload, rejection) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A query that a caller outside the service makes, and that writes nothing.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the query's name.
/// The service that lists it owns it.
///
/// `resolve` returns a result from the data.
/// `callers` and `validates` work as they do for a command.
///
/// A query makes no ids, so `resolve` gets nothing to make fresh ids from.
pub fn query(
  callers _callers: Callers(caller),
  validates _validates: List(Rule(payload)),
  resolve _resolve: fn(QueryContext(data, caller, payload)) -> result,
) -> Query(data, caller, payload, result) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A command that only the service itself makes, through `request_command`.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the command's name.
/// The service that lists it owns it.
///
/// A machine or a reaction makes the request, and no request line from outside names the command.
/// `decide` and `ensures` work as they do for a command.
///
/// A payload that breaks `validates` faults the step with the fault `invalidOwnRequest`.
pub fn own_command(
  validates _validates: List(Rule(payload)),
  decide _decide: fn(OwnCommandContext(data, payload)) ->
    Result(List(event), rejection),
  ensures _ensures: List(Rule(OwnAfter(data, payload))),
) -> OwnCommand(data, event, payload, rejection) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A query that only the service itself makes, through `request_query`.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the query's name.
/// The service that lists it owns it.
///
/// A machine or a reaction makes the request.
///
/// A payload that breaks `validates` faults the step with the fault `invalidOwnRequest`.
pub fn own_query(
  validates _validates: List(Rule(payload)),
  resolve _resolve: fn(OwnQueryContext(data, payload)) -> result,
) -> OwnQuery(data, payload, result) {
  panic as "tazuna's built-ins run only in the engine"
}

/// Callers: `first` and each of `others`.
pub fn outside(_first: caller, _others: List(caller)) -> Callers(caller) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A machine, which keeps a state for each of its instances.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the machine's name.
///
/// `instances` returns the keys that should have an instance now.
/// After each event that a step applies, those keys, each once, are the live instances.
/// A key that appears starts an instance at `initial`.
/// So does a key that comes back after it left.
/// Every other live instance reacts to the event with `on`, which gives `Stay` or `Enter`.
/// A timer that fires applies no event, so it runs no `on`: the instance enters the state that `enter` of its `Timer` names, and `entry` runs.
///
/// `timers` says whether instances wait for timers: `no_timers()` or `timers(due:, lateness:)`.
///
/// Each entry into a state runs `entry` once, and that includes the start and the firing of a timer.
/// The requests that `entry` returns start in list order.
/// `Stay` runs nothing, and `Enter` of the current state runs `entry` again.
///
/// `invariants` hold for every live instance, and are checked with those of the service.
///
/// The key type is Int, String, Date, Id, Bool, an enumeration, or a tuple or one-variant record of these.
/// `check` reports any other type as `Illegal.machineKey`.
///
/// The engine runs a machine's instances in the order of their keys, which decides the order in which their requests start.
/// The solver must encode that order, and this is why the key types are limited.
pub fn machine(
  instances _instances: fn(data) -> bag.Bag(key),
  initial _initial: state,
  on _on: fn(MachineContext(data, key, state), event) -> Next(state),
  timers _timers: Timers(data, key, state),
  entry _entry: fn(MachineContext(data, key, state)) -> List(Request(event)),
  invariants _invariants: List(Rule(MachineContext(data, key, state))),
) -> Machine(data, event) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A machine's instances wait for timers.
///
/// `due` gives the `Timer` that an instance waits for, read off its state and the data.
/// `lateness` states how late after its due time the timer fires: `late_by_at_most` or `unbounded`.
/// No real scheduler fires on time, so the spec says what its implementation meets.
///
/// `due` sees no time.
/// So a due time is a time that the data keeps, which `apply` writes.
pub fn timers(
  due _due: fn(TimerContext(data, key, state)) -> option.Option(Timer(state)),
  lateness _lateness: Lateness,
) -> Timers(data, key, state) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A machine's instances wait for no timer, so no timer line names them and the machine states no lateness.
pub fn no_timers() -> Timers(data, key, state) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A machine's timers each fire at most `duration` after their due time.
///
/// No clock line moves time past the due time of a waiting timer plus `duration`, so its timer line comes by then.
///
/// Every verdict of `prove` and `explore` speaks only of runs that keep this bound, and so do the runs that `generate` writes.
/// `verify` reads a trace that breaks it as differing from the spec.
pub fn late_by_at_most(_duration: duration.Duration) -> Lateness {
  panic as "tazuna's built-ins run only in the engine"
}

/// A machine's timers may fire at any time after their due time.
///
/// A clock line may move time any length past the due time of a waiting timer.
/// So a deadline or invariant that needs the timer to fire by some time does not hold, because a run can break it.
pub fn unbounded() -> Lateness {
  panic as "tazuna's built-ins run only in the engine"
}

/// A reaction, which makes requests for each event and has no state of its own.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the reaction's name.
///
/// `react` runs once for each event that a step applies.
/// The requests that it returns start in list order.
pub fn reaction(
  react _react: fn(ReactionContext(data), event) -> List(Request(event)),
) -> Reaction(data, event) {
  panic as "tazuna's built-ins run only in the engine"
}

/// An external service: the commands, queries and topics it declares.
pub fn external(
  name _name: String,
  declarations _declarations: List(Declared(External, External, External)),
) -> External {
  panic as "tazuna's built-ins run only in the engine"
}

/// A command of an external.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the command's name.
///
/// The external that lists it owns it.
/// `check` requires one external to list it, and refuses two that do.
pub fn external_command() -> ExternalCommand(payload, result, rejection) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A query of an external.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the query's name.
///
/// `ensures` says what the results satisfy, as a function of the payload and the result.
///
/// The external that lists it owns it.
/// `check` requires one external to list it, and refuses two that do.
pub fn external_query(
  ensures _ensures: fn(payload, result) -> Bool,
) -> ExternalQuery(payload, result) {
  panic as "tazuna's built-ins run only in the engine"
}

/// Events of one name, sent by the service or external that declares the topic.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the topic's name.
///
/// `check` refuses two that declare it.
///
/// The declaration gives subscribers only a name and an event type.
/// tazuna does not check the declarer's own events against it.
pub fn topic() -> Topic(event) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The command, for the declarations of the service that owns it.
pub fn declare_command(
  _command: Command(data, event, caller, payload, rejection),
) -> Declared(data, event, caller) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The query, for the declarations of the service that owns it.
pub fn declare_query(
  _query: Query(data, caller, payload, result),
) -> Declared(data, event, caller) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The own command, for the declarations of the service that owns it.
pub fn declare_own_command(
  _command: OwnCommand(data, event, payload, rejection),
) -> Declared(data, event, caller) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The own query, for the declarations of the service that owns it.
pub fn declare_own_query(
  _query: OwnQuery(data, payload, result),
) -> Declared(data, event, caller) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The topic, for the declarations of the service or external that owns it.
pub fn declare_topic(_topic: Topic(topic)) -> Declared(data, event, caller) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The command, for the declarations of the external that owns it.
pub fn declare_external_command(
  _command: ExternalCommand(payload, result, rejection),
) -> Declared(External, External, External) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The query, for the declarations of the external that owns it.
pub fn declare_external_query(
  _query: ExternalQuery(payload, result),
) -> Declared(External, External, External) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A request to an external's command, with the events that its response becomes.
///
/// The request waits as pending until a response names it.
/// That can be at any later step, in any order among the pending requests, or never.
///
/// The step of the response applies the events that `on_response` gives, and their cascade follows.
pub fn request_external_command(
  command _command: ExternalCommand(payload, result, rejection),
  payload _payload: payload,
  on_response _on_response: fn(Result(result, rejection)) -> List(event),
) -> Request(event) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A request to an external's query, with the events that its response becomes.
///
/// It waits for its response as a request of `request_external_command` does.
///
/// A response that breaks the query's `ensures` is notEnabled (responseBreaks), and the request stays pending.
pub fn request_external_query(
  query _query: ExternalQuery(payload, result),
  payload _payload: payload,
  on_response _on_response: fn(result) -> List(event),
) -> Request(event) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A request to the service's own command, which runs within the same step.
///
/// It is one of the step's cascade.
///
/// `on_response` gets `Ok(Nil)` once the command's events are applied, or the command's rejection.
/// The step applies the events that `on_response` gives.
pub fn request_command(
  command _command: OwnCommand(data, event, payload, rejection),
  payload _payload: payload,
  on_response _on_response: fn(Result(Nil, rejection)) -> List(event),
) -> Request(event) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A request to the service's own query, which runs within the same step.
///
/// It is one of the step's cascade.
///
/// The step applies the events that `on_response` makes of the result.
pub fn request_query(
  query _query: OwnQuery(data, payload, result),
  payload _payload: payload,
  on_response _on_response: fn(result) -> List(event),
) -> Request(event) {
  panic as "tazuna's built-ins run only in the engine"
}

/// Receives the events of a topic as events of this service.
///
/// The topic belongs to another service or to an external, and `wrap` turns each of its events into one of yours.
///
/// tazuna checks each service alone, so an event may hold any value of the topic's type.
/// Nothing ties it to what the owner of the topic does.
pub fn subscribe(
  to _to: Topic(topic),
  wrap _wrap: fn(topic) -> event,
) -> Subscription(event) {
  panic as "tazuna's built-ins run only in the engine"
}

/// A model: the scopes in which `prove` and `explore` check the services, one per service.
///
/// A model function is a function of the root module that takes nothing and returns a `Model`.
/// Every run of `prove`, `explore` and `generate` names one with `--model <name>`.
///
/// The services are those of the root module's `spec()`.
///
/// Each line whose verdict rests on a scope names the model and the `bounds`.
/// `Explore.tried` lists the values that the inputs of `explore` took.
pub fn model(_scopes: List(Scope)) -> Model {
  panic as "tazuna's built-ins run only in the engine"
}

/// What `prove` and `explore` look at in one service.
///
/// `bounds` is the most items that each collection holds, as the function `bounds` describes.
///
/// `values` is usually `[]`.
/// It lists values that `explore` and `generate` try besides those they always try.
///
/// Half of the time, a field of an input takes a value of its type that the data or a machine of the service holds.
/// For an Id, that is a fresh id that an `out` line showed and the state still holds.
/// The other half of the time, it takes one of these:
///
/// - Int: 0, 1, 2, and each number that the service writes, the one below it and the one above it, such as 9, 10 and 11 for `line.quantity <= 10`.
/// - String: each text that the service writes, and texts of 0 and 1 characters. Where the service calls `string.length`, also texts as long as each number that the service writes, and one character shorter and longer, up to 10,000 characters.
/// - Date: 1970-01-01, and each date that the service writes or its state holds, with the day before and after. Where the service adds or counts days, those dates also moved by the numbers it writes.
/// - Id: an outside id that the service writes, one that its state holds, or one of two others.
/// - Duration: 0, 1 and 2 milliseconds, and each length of time that the service writes, with the millisecond before and after.
/// - A time, and where a clock line goes: the present and each instant that the state holds, also moved forward and back by those lengths of time, with the millisecond before and after, and one day later.
///
/// The service writes a value where an expression uses no variable, such as `days(90)` or `limits.max`.
/// The expression stands in the service's code, or in a function of your project that the code calls.
///
/// A value that only a computation from an input or the state gives, such as one more than the last number, is not found that way.
/// List it where a target needs it, such as `tazuna.ints([21])` where a rule says `n * 2 != 42`.
///
/// A listed value is tried at every field of its type in every input of this service, answers from outside included, and in no other service.
/// Entries add up, so `ints` written twice lists the numbers of both.
/// `Explore.tried` prints the values from the code, the model and the fixed ones.
///
/// A run goes on from no state with a number past 2^53 or a text of more than 10,000 characters, unless the service or the model writes one as large.
///
/// `generate` takes its values from the same places, and keeps every state of its runs within the same `bounds`.
pub fn scope(
  service _service: Service(data),
  bounds _bounds: Bounds(data),
  values _values: List(Values),
) -> Scope {
  panic as "tazuna's built-ins run only in the engine"
}

/// The most items of each collection that `prove` considers in a service.
///
/// `max_items` holds for these:
///
/// - every bag, list and table of the data, values and inputs
/// - each machine's table of instances
/// - the pending requests
///
/// A collection that one of `except` names (`bound`, `instances_bound`) has its own number.
///
/// The inputs that `explore` and `generate` try also hold at most `max_items` items in each list, bag and table.
///
/// `check` refuses the initial data, a machine's `initial` and a listed caller that hold more (`Illegal.pastBounds`).
///
/// A step that would go past a bound is neither cut nor a broken property.
/// The verdicts of `prove` speak only of steps that stay within the bounds.
/// A line that rests on the bounds prints them in `scope`, and lists `stepsWithinBounds` where a step can go past one.
/// It does not say which one.
///
/// `explore` checks a step into a state past the bounds, but goes on from no such state.
/// Every state of a run of `generate` is within them.
///
/// Only `prove` counts the pending requests, so a run of `explore` or `generate` may have more of them waiting.
pub fn bounds(
  max_items _max_items: Int,
  except _except: List(Bound(data)),
) -> Bounds(data) {
  panic as "tazuna's built-ins run only in the engine"
}

/// Ints that every Int field of an input takes too, in a scope's `values`.
pub fn ints(_ints: List(Int)) -> Values {
  panic as "tazuna's built-ins run only in the engine"
}

/// Strings that every String field of an input takes too, in a scope's `values`.
pub fn strings(_strings: List(String)) -> Values {
  panic as "tazuna's built-ins run only in the engine"
}

/// Dates that every Date field of an input takes too, in a scope's `values`.
pub fn dates(_dates: List(date.Date)) -> Values {
  panic as "tazuna's built-ins run only in the engine"
}

/// How many more ids from outside every Id field of an input takes, in a scope's `values`.
///
/// Each field always takes two, so `outside_ids(1)` gives it three.
///
/// A number below 0 is refused (`Illegal.minimum`).
pub fn outside_ids(_more: Int) -> Values {
  panic as "tazuna's built-ins run only in the engine"
}

/// The most items at any time in one field of the data, in place of `max_items`.
///
/// `of` reads the table, bag or list field, and is written `fn(d: Data) { d.field }`.
/// `max_items` takes the place of the `max_items` of the scope's `bounds`.
///
/// It bounds what `prove` considers, as `bounds` says, and states no rule of the service.
/// A cap that the service keeps is a rule in `validates`, `decide` or `invariants`.
///
/// `check` refuses a function of another form, and a field that is no table, bag or list (`Illegal.boundField`).
pub fn bound(
  of _of: fn(data) -> collection,
  max_items _max_items: Int,
) -> Bound(data) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The most instances at any time in the table of the machine `of`.
///
/// The table has one instance per key that the machine's `instances` gives.
/// `max_items` takes the place of the `max_items` of the scope's `bounds`, as `bound` does for a field of the data.
///
/// `check` requires the scope's service to have the machine.
pub fn instances_bound(
  of _of: Machine(data, event),
  max_items _max_items: Int,
) -> Bound(data) {
  panic as "tazuna's built-ins run only in the engine"
}

/// After each event that `after` picks, an event that `then` accepts must come within `within`.
///
/// Write it as the whole body of a function without parameters.
/// The function's name is the deadline's name.
///
/// The event that `after` picks is the trigger.
/// `then(trigger, event)` says whether an event meets the deadline for that trigger.
/// A deadline that does not tie the two ignores `trigger`.
///
/// `within` includes the due time: an event exactly `within` after the trigger is in time, and one a millisecond later is not.
///
/// `at` reads the due time that the data keeps for a trigger while it waits for its event, and none once it waits no more.
///
/// An event that `then` accepts in the trigger's own step meets the deadline.
/// If the trigger's own step already meets the deadline, `at` may return `None` for it.
/// So a deadline that is always met so can return `None` for every trigger.
///
/// `prove` checks each step for this:
///
/// - A trigger that the step does not meet has a due time within `within` after it.
/// - A waiting due time ends or moves later only when its event comes.
/// - A clock line passes no waiting due time.
///
/// Together these hold the deadline on runs of any length.
pub fn deadline(
  after _after: fn(event) -> Bool,
  then _then: fn(event, event) -> Bool,
  within _within: duration.Duration,
  at _at: fn(data, event) -> option.Option(instant.Instant),
) -> Deadline(data, event) {
  panic as "tazuna's built-ins run only in the engine"
}

/// The new id that `label` names in this run of the command, such as `fresh(ctx.fresh, "order")`.
///
/// Ids from different runs of commands, own ones included, or from different labels differ.
/// One label is one id, however often the run writes it.
///
/// `check` requires each label to be a string literal written in one `fresh` call.
/// A spec that needs the id in several places, such as `decide` and `ensures`, calls one function that holds that call.
pub fn fresh(_fresh: Fresh, _label: String) -> Id {
  panic as "tazuna's built-ins run only in the engine"
}

/// The id from outside the service named `name`, as a trace writes it.
///
/// One name is one id, and no id that a step makes fresh is one.
pub fn outside_id(_name: String) -> Id {
  panic as "tazuna's built-ins run only in the engine"
}
