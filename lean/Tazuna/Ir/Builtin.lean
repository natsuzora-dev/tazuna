import Tazuna.Ir.TyHead
import Tazuna.Ir.TyFold

namespace Tazuna.Ir

def applied (n : String) (args : List String) : String :=
  if args.isEmpty then n else n ++ "(" ++ ", ".intercalate args ++ ")"

def PreludeTy.doc : PreludeTy → Option String
  | .applyContext => some "What `apply` sees: the data before the event, and the time of the step that applies it."
  | .after => some "What a command's `ensures` rules see: the command's context, and the data right after its events are applied."
  | .commandContext => some "What a command's `decide` and `ensures` see: the data before the command's events, the outside caller that made it and its payload, the time of the step, and where the ids it makes fresh come from."
  | .ownCommandContext => some "What an own command's `decide` and `ensures` see: the data before the command's events, its payload, the time of the step that runs it, and where the ids it makes fresh come from.\n\nThe service made the command, so there is no caller."
  | .queryContext => some "What a query's `resolve` sees: the data, the outside caller that made it and its payload, and the time of the step."
  | .ownQueryContext => some "What an own query's `resolve` sees: the data, its payload, and the time of the step that runs it."
  | .ownAfter => some "What an own command's `ensures` rules see: the command's context, and the data right after its events are applied."
  | .machineContext => some "What a machine's functions see of one instance.\n\nThey see the data, the instance's key and state, and the time of the step.\n\n`on` and `entry` see the data after the event is applied.\n`invariants` see it once the step's cascade ends."
  | .reactionContext => some "What `react` sees: the data after the event is applied, and the time of the step."
  | .timer => some "A timer that a machine's instance waits for.\n\nA timer line at or after `at` that names the instance fires it, one timer per line.\nThe instance then enters the state `enter`.\n\nA timer whose `at` has passed stays due until a timer line names its instance."
  | .timerContext => some "What `due` sees of one instance: its key and state and the data, but no time, so a timer it gives cannot move on with the clock."
  | .never => some "A type with no values.\n\nAs a command's rejection type, it says that the command never rejects.\n`decide` can then return no `Error`, and there is no rejected outcome to reach."
  | .next => some "What a machine's instance does after an event: `Stay` in its state, or `Enter` a state."
  | .pickError => some "Why `min_by` or `max_by` picks no item: the bag is `Empty`, or items `Tie` for the key."
  | .nil | .result | .option => none

inductive Prim where
  | length
  | bagFromList | bagInsert | bagSize | bagFilter | bagMap | bagCount | bagSum | bagAny | bagAll | bagContains
  | bagMinBy | bagMaxBy
  | tableNew | tableFromList | tableInsert | tableRemove | tableGet | tableSize | tableKeys | tableValues
  | tableFilter | tableMap | tableCount | tableAny | tableAll
  | dateFromEpochDay | dateAddDays | dateDaysBetween
  | durationMilliseconds | durationSeconds | durationMinutes | durationHours | durationAdd
  | instantAdd | instantDiff | instantIsBefore | instantIsAfter
  | require | tableLookup | rule
  | spec | service | anyService | command | query | ownCommand | ownQuery | outside | machine | timers | noTimers | lateByAtMost | unbounded
  | reaction
  | external | externalCommand | externalQuery | topic
  | declareCommand | declareQuery | declareOwnCommand | declareOwnQuery | declareTopic | declareExternalCommand | declareExternalQuery
  | requestExternalCommand | requestExternalQuery | requestCommand | requestQuery | subscribe
  | model | scope | bounds | ints | strings | dates | outsideIds
  | bound | instancesBound | deadline
  | fresh | outsideId
deriving Repr, DecidableEq

enum_list Prim

structure PrimParam where
  label : Option String
  name : String
  ty : Ty

structure PrimSig where
  name : String
  doc : String
  tvars : List String
  params : List PrimParam
  ret : Ty
  needsEq : List (Fin tvars.length) := []
  structureFreeArgs : Bool := false

namespace Prim

open Ty in
def sig : Prim → PrimSig :=
  let a := param 0
  let b := param 1
  let k := param 0
  let v := param 1
  let p (n : String) (t : Ty) : PrimParam := ⟨none, n, t⟩
  let l (lab : String) (t : Ty) : PrimParam := ⟨some lab, lab, t⟩
  let kept (t : Ty) : Ty := .dsl .closure [t]
  let keptRequests (t : Ty) : Ty := .dsl .requestClosure [t]
  let outside : Ty := .dsl .external []
  fun
  | .length => ⟨"length", "The number of code points, where `gleam/string.length` counts graphemes.", [], [p "string" .str], .int, [], false⟩
  | .bagFromList => ⟨"from_list", "A bag of the list's items.", ["a"], [p "items" (.list a)], .bag a, [], false⟩
  | .bagInsert => ⟨"insert", "The bag with one more occurrence of the item.", ["a"],
      [p "bag" (.bag a), p "item" a], .bag a, [], false⟩
  | .bagSize => ⟨"size", "The number of items, counting each occurrence.", ["a"], [p "bag" (.bag a)], .int, [], false⟩
  | .bagFilter => ⟨"filter", "The items that satisfy the predicate.", ["a"],
      [p "bag" (.bag a), l "keeping" (.fn [a] .bool)], .bag a, [], false⟩
  | .bagMap => ⟨"map", "Each item transformed, occurrences kept.", ["a", "b"],
      [p "bag" (.bag a), l "with" (.fn [a] b)], .bag b, [], false⟩
  | .bagCount => ⟨"count", "The number of items that satisfy the predicate.", ["a"],
      [p "bag" (.bag a), l "where" (.fn [a] .bool)], .int, [], false⟩
  | .bagSum => ⟨"sum", "The sum of the function over the items.", ["a"],
      [p "bag" (.bag a), l "of" (.fn [a] .int)], .int, [], false⟩
  | .bagAny => ⟨"any", "Whether some item satisfies the predicate.", ["a"],
      [p "bag" (.bag a), l "satisfying" (.fn [a] .bool)], .bool, [], false⟩
  | .bagAll => ⟨"all", "Whether every item satisfies the predicate.", ["a"],
      [p "bag" (.bag a), l "satisfying" (.fn [a] .bool)], .bool, [], false⟩
  | .bagContains => ⟨"contains", "Whether the item occurs in the bag.", ["a"],
      [p "bag" (.bag a), p "item" a], .bool, [0], false⟩
  | .bagMinBy => ⟨"min_by", "The one item with the least key: `Empty` or `Tie` when there is not exactly one.",
      ["a"], [p "bag" (.bag a), l "by" (.fn [a] .int)], .result a .pickError, [], false⟩
  | .bagMaxBy => ⟨"max_by", "The one item with the greatest key: `Empty` or `Tie` when there is not exactly one.",
      ["a"], [p "bag" (.bag a), l "by" (.fn [a] .int)], .result a .pickError, [], false⟩
  | .tableNew => ⟨"new", "The table without keys.", ["k", "v"], [], .table k v, [0], false⟩
  | .tableFromList => ⟨"from_list", "A table of the pairs: a later pair replaces the value of an earlier one.",
      ["k", "v"], [p "pairs" (.list (.tuple [k, v]))], .table k v, [0], false⟩
  | .tableInsert => ⟨"insert", "The table with the key mapped to the value, replacing any value it had.",
      ["k", "v"], [p "table" (.table k v), p "key" k, p "value" v], .table k v, [0], false⟩
  | .tableRemove => ⟨"delete", "The table without the key.", ["k", "v"],
      [p "table" (.table k v), p "key" k], .table k v, [0], false⟩
  | .tableGet => ⟨"get", "The key's value, if the table has the key: `Error(Nil)` if not, as `gleam/dict.get` gives.", ["k", "v"],
      [p "table" (.table k v), p "key" k], .result v Ty.nil, [0], false⟩
  | .tableSize => ⟨"size", "The number of keys.", ["k", "v"], [p "table" (.table k v)], .int, [], false⟩
  | .tableKeys => ⟨"keys", "The keys.", ["k", "v"], [p "table" (.table k v)], .bag k, [], false⟩
  | .tableValues => ⟨"values", "The values, one occurrence per key.", ["k", "v"],
      [p "table" (.table k v)], .bag v, [], false⟩
  | .tableFilter => ⟨"filter", "The entries that satisfy the predicate.", ["k", "v"],
      [p "table" (.table k v), l "keeping" (.fn [k, v] .bool)], .table k v, [], false⟩
  | .tableMap => ⟨"map_values", "Each value transformed, keys kept.", ["k", "v", "w"],
      [p "table" (.table k v), l "with" (.fn [k, v] (param 2))], .table k (param 2), [], false⟩
  | .tableCount => ⟨"count", "The number of entries that satisfy the predicate.", ["k", "v"],
      [p "table" (.table k v), l "where" (.fn [k, v] .bool)], .int, [], false⟩
  | .tableAny => ⟨"any", "Whether some entry satisfies the predicate.", ["k", "v"],
      [p "table" (.table k v), l "satisfying" (.fn [k, v] .bool)], .bool, [], false⟩
  | .tableAll => ⟨"all", "Whether every entry satisfies the predicate.", ["k", "v"],
      [p "table" (.table k v), l "satisfying" (.fn [k, v] .bool)], .bool, [], false⟩
  | .dateFromEpochDay => ⟨"from_epoch_day", "The date that many days after 1970-01-01 (before it when negative).", [],
      [p "days" .int], .point .day, [], false⟩
  | .dateAddDays => ⟨"add_days", "The date that many days later (earlier when negative).", [],
      [p "date" (.point .day), p "days" .int], .point .day, [], false⟩
  | .dateDaysBetween => ⟨"days_between", "The days from the first date to the second: negative when it is earlier.",
      [], [l "from" (.point .day), l "to" (.point .day)], .int, [], false⟩
  | .durationMilliseconds => ⟨"milliseconds", "That many milliseconds.", [], [p "amount" .int], .span, [], false⟩
  | .durationSeconds => ⟨"seconds", "That many seconds.", [], [p "amount" .int], .span, [], false⟩
  | .durationMinutes => ⟨"minutes", "That many minutes.", [], [p "amount" .int], .span, [], false⟩
  | .durationHours => ⟨"hours", "That many hours.", [], [p "amount" .int], .span, [], false⟩
  | .durationAdd => ⟨"add", "The sum of two durations.", [], [p "left" .span, p "right" .span], .span, [], false⟩
  | .instantAdd => ⟨"add", "The instant the duration later (earlier when it is negative).", [],
      [p "instant" (.point .ms), p "duration" .span], .point .ms, [], false⟩
  | .instantDiff => ⟨"diff", "The duration from the first instant to the second: negative when it is earlier.", [],
      [l "from" (.point .ms), l "to" (.point .ms)], .span, [], false⟩
  | .instantIsBefore => ⟨"is_before", "Whether the first instant is earlier than the second.", [],
      [p "instant" (.point .ms), p "other" (.point .ms)], .bool, [], false⟩
  | .instantIsAfter => ⟨"is_after", "Whether the first instant is later than the second.", [],
      [p "instant" (.point .ms), p "other" (.point .ms)], .bool, [], false⟩
  | .require => ⟨"require",
      "`use <- tazuna.require(holds, or: rejection)` runs the rest of the block when `holds` is True.\n\nOtherwise the result is the rejection.",
      ["a", "e"], [p "holds" .bool, ⟨some "or", "rejection", param 1⟩, l "then" (.fn [] (.result a (param 1)))],
      .result a (param 1), [], false⟩
  | .tableLookup => ⟨"lookup",
      "`use value <- table.lookup(table, key, or: rejection)`: the rest of the block with the key's value, else the rejection.",
      ["k", "v", "a", "e"],
      [p "table" (.table k v), p "key" k, ⟨some "or", "rejection", param 3⟩, l "then" (.fn [v] (.result (param 2) (param 3)))],
      .result (param 2) (param 3), [0], false⟩
  | .rule =>
    { name := "rule",
      doc := "A rule named `name` that holds of a subject where `holds` gives True.\n\nA fault, a refusal, a target and a trace file name the rule by this name.\n\nThe name is set when the spec is built, so no step can compute it.",
      tvars := ["subject"], structureFreeArgs := true, params := [p "name" .str, p "holds" (kept (.fn [a] .bool))], ret := .dsl .rule [a] }
  | .spec =>
    { name := "spec", doc := "The spec: its services and the externals they talk to.",
      tvars := [],
      params := [l "services" (.list (.dsl .anyService [])), l "externals" (.list (.dsl .external []))],
      ret := .dsl .spec [] }
  | .service =>
    { name := "service",
      doc := "A service: the data it keeps, what it declares, and how it reacts.\n\n`apply` folds an event into the data.\nEvents are the only writes, so a time that the data keeps, such as a due time, is written there from `ctx.now`.\n\nThe service owns the commands, queries and topics in `declarations`.\nEvery run starts from `initial` at time 0.\n\n`cascade_limit` is the most own commands and queries that one step may run, each started by a `request_command` or `request_query` request.\nIt is the same limit for every input.\nA step that runs more faults with the fault `cascadeLimit`.\n\nOwn commands and queries run first in, first out, so one that an event starts waits behind every one already started.\nThe requests of one event start in this order:\n\n1. the machines, in the order in which `machines` lists them, and each machine's instances in the order of their keys\n2. the reactions, in the order in which `reactions` lists them\n\nSo reordering either list can change an outcome.\n\nOnce the step's cascade ends, `invariants` are checked, and those of every machine instance.\nA broken rule faults the step with the fault `invariant`.\nA step that faults leaves the state as it was.",
      tvars := ["data", "event", "caller"], structureFreeArgs := true, needsEq := [2],
      params := [l "name" .str, l "initial" a, l "apply" (kept (.fn [.applyContext a, b] a)),
        l "declarations" (.list (.dsl .declared [a, b, param 2])), l "subscriptions" (.list (.dsl .subscription [b])),
        l "machines" (.list (.dsl .machine [a, b])),
        l "reactions" (.list (.dsl .reaction [a, b])), l "invariants" (.list (.dsl .rule [a])),
        l "deadlines" (.list (.dsl .deadline [a, b])), l "cascade_limit" .int],
      ret := .dsl .service [a] }
  | .anyService =>
    { name := "any_service",
      doc := "The service with its data type erased, for a spec's list of services, whose data types differ.",
      tvars := ["data"], structureFreeArgs := true,
      params := [p "service" (.dsl .service [a])], ret := .dsl .anyService [] }
  | .command =>
    { name := "command",
      doc := "A command that a caller outside the service makes, and that may write the data through events.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the command's name.\nFor example, `fn add()` defines the command `add`.\nThe service that lists it owns it.\n\n`decide` accepts with events or rejects.\n\nA caller that `callers` does not list, or a payload that breaks `validates`, makes the command Invalid.\nThe response then says why, and nothing changes.\n\n`ensures` is checked only when `decide` accepts.\nIt sees the data right after the command's events are applied, before the own commands and queries that they start run.\nA broken rule faults the step with the fault `ensures`.\n\nA machine or a reaction cannot request this command.\nA command that the service requests itself is an `own_command`.",
      tvars := ["data", "event", "caller", "payload", "rejection"], structureFreeArgs := true, needsEq := [2],
      params := [l "callers" (.dsl .callers [param 2]), l "validates" (.list (.dsl .rule [param 3])),
        l "decide" (kept (.fn [.commandContext a (param 2) (param 3)] (.result (.list b) (param 4)))),
        l "ensures" (.list (.dsl .rule [.after a (param 2) (param 3)]))],
      ret := .dsl .command [a, b, param 2, param 3, param 4] }
  | .query =>
    { name := "query", doc := "A query that a caller outside the service makes, and that writes nothing.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the query's name.\nThe service that lists it owns it.\n\n`resolve` returns a result from the data.\n`callers` and `validates` work as they do for a command.\n\nA query makes no ids, so `resolve` gets nothing to make fresh ids from.",
      tvars := ["data", "caller", "payload", "result"], structureFreeArgs := true, needsEq := [1],
      params := [l "callers" (.dsl .callers [b]), l "validates" (.list (.dsl .rule [param 2])),
        l "resolve" (kept (.fn [.queryContext a b (param 2)] (param 3)))],
      ret := .dsl .query [a, b, param 2, param 3] }
  | .ownCommand =>
    { name := "own_command",
      doc := "A command that only the service itself makes, through `request_command`.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the command's name.\nThe service that lists it owns it.\n\nA machine or a reaction makes the request, and no request line from outside names the command.\n`decide` and `ensures` work as they do for a command.\n\nA payload that breaks `validates` faults the step with the fault `invalidOwnRequest`.",
      tvars := ["data", "event", "payload", "rejection"], structureFreeArgs := true,
      params := [l "validates" (.list (.dsl .rule [param 2])),
        l "decide" (kept (.fn [.ownCommandContext a (param 2)] (.result (.list b) (param 3)))),
        l "ensures" (.list (.dsl .rule [.ownAfter a (param 2)]))],
      ret := .dsl .ownCommand [a, b, param 2, param 3] }
  | .ownQuery =>
    { name := "own_query", doc := "A query that only the service itself makes, through `request_query`.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the query's name.\nThe service that lists it owns it.\n\nA machine or a reaction makes the request.\n\nA payload that breaks `validates` faults the step with the fault `invalidOwnRequest`.",
      tvars := ["data", "payload", "result"], structureFreeArgs := true,
      params := [l "validates" (.list (.dsl .rule [param 1])),
        l "resolve" (kept (.fn [.ownQueryContext a (param 1)] (param 2)))],
      ret := .dsl .ownQuery [a, param 1, param 2] }
  | .outside =>
    { name := "outside", doc := "Callers: `first` and each of `others`.",
      tvars := ["caller"], structureFreeArgs := true,
      params := [p "first" a, p "others" (.list a)], ret := .dsl .callers [a] }
  | .machine =>
    { name := "machine",
      doc := "A machine, which keeps a state for each of its instances.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the machine's name.\n\n`instances` returns the keys that should have an instance now.\nAfter each event that a step applies, those keys, each once, are the live instances.\nA key that appears starts an instance at `initial`.\nSo does a key that comes back after it left.\nEvery other live instance reacts to the event with `on`, which gives `Stay` or `Enter`.\nA timer that fires applies no event, so it runs no `on`: the instance enters the state that `enter` of its `Timer` names, and `entry` runs.\n\n`timers` says whether instances wait for timers: `no_timers()` or `timers(due:, lateness:)`.\n\nEach entry into a state runs `entry` once, and that includes the start and the firing of a timer.\nThe requests that `entry` returns start in list order.\n`Stay` runs nothing, and `Enter` of the current state runs `entry` again.\n\n`invariants` hold for every live instance, and are checked with those of the service.\n\nThe key type is Int, String, Date, Id, Bool, an enumeration, or a tuple or one-variant record of these.\n`check` reports any other type as `Illegal.machineKey`.\n\nThe engine runs a machine's instances in the order of their keys, which decides the order in which their requests start.\nThe solver must encode that order, and this is why the key types are limited.",
      tvars := ["data", "event", "key", "state"], structureFreeArgs := true, needsEq := [2],
      params := [l "instances" (kept (.fn [a] (.bag (param 2)))), l "initial" (param 3),
        l "on" (kept (.fn [.machineContext a (param 2) (param 3), b] (.next (param 3)))),
        l "timers" (.dsl .timers [a, param 2, param 3]),
        l "entry" (keptRequests (.fn [.machineContext a (param 2) (param 3)] (.list (.dsl .request [b])))),
        l "invariants" (.list (.dsl .rule [.machineContext a (param 2) (param 3)]))],
      ret := .dsl .machine [a, b] }
  | .timers =>
    { name := "timers",
      doc := "A machine's instances wait for timers.\n\n`due` gives the `Timer` that an instance waits for, read off its state and the data.\n`lateness` states how late after its due time the timer fires: `late_by_at_most` or `unbounded`.\nNo real scheduler fires on time, so the spec says what its implementation meets.\n\n`due` sees no time.\nSo a due time is a time that the data keeps, which `apply` writes.",
      tvars := ["key", "state", "data"], structureFreeArgs := true,
      params := [l "due" (kept (.fn [.timerContext (param 2) a b] (.option (.timer b)))), l "lateness" (.dsl .lateness [])],
      ret := .dsl .timers [param 2, a, b] }
  | .noTimers =>
    { name := "no_timers",
      doc := "A machine's instances wait for no timer, so no timer line names them and the machine states no lateness.",
      tvars := ["key", "state", "data"], structureFreeArgs := true,
      params := [], ret := .dsl .timers [param 2, a, b] }
  | .lateByAtMost =>
    { name := "late_by_at_most",
      doc := "A machine's timers each fire at most `duration` after their due time.\n\nNo clock line moves time past the due time of a waiting timer plus `duration`, so its timer line comes by then.\n\nEvery verdict of `prove` and `explore` speaks only of runs that keep this bound, and so do the runs that `generate` writes.\n`verify` reads a trace that breaks it as differing from the spec.",
      tvars := [], params := [p "duration" .span], ret := .dsl .lateness [] }
  | .unbounded =>
    { name := "unbounded",
      doc := "A machine's timers may fire at any time after their due time.\n\nA clock line may move time any length past the due time of a waiting timer.\nSo a deadline or invariant that needs the timer to fire by some time does not hold, because a run can break it.",
      tvars := [], params := [], ret := .dsl .lateness [] }
  | .reaction =>
    { name := "reaction", doc := "A reaction, which makes requests for each event and has no state of its own.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the reaction's name.\n\n`react` runs once for each event that a step applies.\nThe requests that it returns start in list order.",
      tvars := ["data", "event"], structureFreeArgs := true,
      params := [l "react" (keptRequests (.fn [.reactionContext a, b] (.list (.dsl .request [b]))))],
      ret := .dsl .reaction [a, b] }
  | .external =>
    { name := "external", doc := "An external service: the commands, queries and topics it declares.", tvars := [],
      params := [l "name" .str, l "declarations" (.list (.dsl .declared [outside, outside, outside]))],
      ret := .dsl .external [] }
  | .externalCommand =>
    { name := "external_command", doc := "A command of an external.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the command's name.\n\nThe external that lists it owns it.\n`check` requires one external to list it, and refuses two that do.",
      tvars := ["payload", "result", "rejection"], structureFreeArgs := true,
      params := [], ret := .dsl .externalCommand [a, b, param 2] }
  | .externalQuery =>
    { name := "external_query",
      doc := "A query of an external.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the query's name.\n\n`ensures` says what the results satisfy, as a function of the payload and the result.\n\nThe external that lists it owns it.\n`check` requires one external to list it, and refuses two that do.",
      tvars := ["payload", "result"], structureFreeArgs := true,
      params := [l "ensures" (kept (.fn [a, b] .bool))],
      ret := .dsl .externalQuery [a, b] }
  | .topic =>
    { name := "topic", doc := "Events of one name, sent by the service or external that declares the topic.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the topic's name.\n\n`check` refuses two that declare it.\n\nThe declaration gives subscribers only a name and an event type.\ntazuna does not check the declarer's own events against it.",
      tvars := ["event"], structureFreeArgs := true,
      params := [], ret := .dsl .topic [a] }
  | .declareCommand =>
    { name := "declare_command", doc := "The command, for the declarations of the service that owns it.",
      tvars := ["data", "event", "caller", "payload", "rejection"], structureFreeArgs := true,
      params := [p "command" (.dsl .command [a, b, param 2, param 3, param 4])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareQuery =>
    { name := "declare_query", doc := "The query, for the declarations of the service that owns it.",
      tvars := ["data", "event", "caller", "payload", "result"], structureFreeArgs := true,
      params := [p "query" (.dsl .query [a, param 2, param 3, param 4])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareOwnCommand =>
    { name := "declare_own_command", doc := "The own command, for the declarations of the service that owns it.",
      tvars := ["data", "event", "caller", "payload", "rejection"], structureFreeArgs := true,
      params := [p "command" (.dsl .ownCommand [a, b, param 3, param 4])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareOwnQuery =>
    { name := "declare_own_query", doc := "The own query, for the declarations of the service that owns it.",
      tvars := ["data", "event", "caller", "payload", "result"], structureFreeArgs := true,
      params := [p "query" (.dsl .ownQuery [a, param 3, param 4])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareTopic =>
    { name := "declare_topic", doc := "The topic, for the declarations of the service or external that owns it.",
      tvars := ["data", "event", "caller", "topic"],
      params := [p "topic" (.dsl .topic [param 3])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareExternalCommand =>
    { name := "declare_external_command", doc := "The command, for the declarations of the external that owns it.",
      tvars := ["payload", "result", "rejection"], structureFreeArgs := true,
      params := [p "command" (.dsl .externalCommand [a, b, param 2])],
      ret := .dsl .declared [outside, outside, outside] }
  | .declareExternalQuery =>
    { name := "declare_external_query", doc := "The query, for the declarations of the external that owns it.",
      tvars := ["payload", "result"], structureFreeArgs := true,
      params := [p "query" (.dsl .externalQuery [a, b])],
      ret := .dsl .declared [outside, outside, outside] }
  | .requestExternalCommand =>
    { name := "request_external_command",
      doc := "A request to an external's command, with the events that its response becomes.\n\nThe request waits as pending until a response names it.\nThat can be at any later step, in any order among the pending requests, or never.\n\nThe step of the response applies the events that `on_response` gives, and their cascade follows.",
      tvars := ["event", "payload", "result", "rejection"], structureFreeArgs := true,
      params := [l "command" (.dsl .externalCommand [b, param 2, param 3]), l "payload" b,
        l "on_response" (kept (.fn [.result (param 2) (param 3)] (.list a)))],
      ret := .dsl .request [a] }
  | .requestExternalQuery =>
    { name := "request_external_query",
      doc := "A request to an external's query, with the events that its response becomes.\n\nIt waits for its response as a request of `request_external_command` does.\n\nA response that breaks the query's `ensures` is notEnabled (responseBreaks), and the request stays pending.",
      tvars := ["event", "payload", "result"], structureFreeArgs := true,
      params := [l "query" (.dsl .externalQuery [b, param 2]), l "payload" b,
        l "on_response" (kept (.fn [param 2] (.list a)))],
      ret := .dsl .request [a] }
  | .requestCommand =>
    { name := "request_command",
      doc := "A request to the service's own command, which runs within the same step.\n\nIt is one of the step's cascade.\n\n`on_response` gets `Ok(Nil)` once the command's events are applied, or the command's rejection.\nThe step applies the events that `on_response` gives.",
      tvars := ["data", "event", "payload", "rejection"], structureFreeArgs := true, needsEq := [2],
      params := [l "command" (.dsl .ownCommand [a, b, param 2, param 3]),
        l "payload" (param 2), l "on_response" (kept (.fn [.result Ty.nil (param 3)] (.list b)))],
      ret := .dsl .request [b] }
  | .requestQuery =>
    { name := "request_query", doc := "A request to the service's own query, which runs within the same step.\n\nIt is one of the step's cascade.\n\nThe step applies the events that `on_response` makes of the result.",
      tvars := ["data", "event", "payload", "result"], structureFreeArgs := true, needsEq := [2],
      params := [l "query" (.dsl .ownQuery [a, param 2, param 3]),
        l "payload" (param 2), l "on_response" (kept (.fn [param 3] (.list b)))],
      ret := .dsl .request [b] }
  | .subscribe =>
    { name := "subscribe", doc := "Receives the events of a topic as events of this service.\n\nThe topic belongs to another service or to an external, and `wrap` turns each of its events into one of yours.\n\ntazuna checks each service alone, so an event may hold any value of the topic's type.\nNothing ties it to what the owner of the topic does.",
      tvars := ["event", "topic"], structureFreeArgs := true,
      params := [l "to" (.dsl .topic [b]), l "wrap" (kept (.fn [b] a))], ret := .dsl .subscription [a] }
  | .model =>
    { name := "model",
      doc := "A model: the scopes in which `prove` and `explore` check the services, one per service.\n\nA model function is a function of the root module that takes nothing and returns a `Model`.\nEvery run of `prove`, `explore` and `generate` names one with `--model <name>`.\n\nThe services are those of the root module's `spec()`.\n\nEach line whose verdict rests on a scope names the model and the `bounds`.\n`Explore.tried` lists the values that the inputs of `explore` took.",
      tvars := [],
      params := [p "scopes" (.list (.dsl .scope []))],
      ret := .dsl .model [] }
  | .scope =>
    { name := "scope",
      doc := "What `prove` and `explore` look at in one service.\n\n`bounds` is the most items that each collection holds, as the function `bounds` describes.\n\n`values` is usually `[]`.\nIt lists values that `explore` and `generate` try besides those they always try.\n\nHalf of the time, a field of an input takes a value of its type that the data or a machine of the service holds.\nFor an Id, that is a fresh id that an `out` line showed and the state still holds.\nThe other half of the time, it takes one of these:\n\n- Int: 0, 1, 2, and each number that the service writes, the one below it and the one above it, such as 9, 10 and 11 for `line.quantity <= 10`.\n- String: each text that the service writes, and texts of 0 and 1 characters. Where the service calls `string.length`, also texts as long as each number that the service writes, and one character shorter and longer, up to 10,000 characters.\n- Date: 1970-01-01, and each date that the service writes or its state holds, with the day before and after. Where the service adds or counts days, those dates also moved by the numbers it writes.\n- Id: an outside id that the service writes, one that its state holds, or one of two others.\n- Duration: 0, 1 and 2 milliseconds, and each length of time that the service writes, with the millisecond before and after.\n- A time, and where a clock line goes: the present and each instant that the state holds, also moved forward and back by those lengths of time, with the millisecond before and after, and one day later.\n\nThe service writes a value where an expression uses no variable, such as `days(90)` or `limits.max`.\nThe expression stands in the service's code, or in a function of your project that the code calls.\n\nA value that only a computation from an input or the state gives, such as one more than the last number, is not found that way.\nList it where a target needs it, such as `tazuna.ints([21])` where a rule says `n * 2 != 42`.\n\nA listed value is tried at every field of its type in every input of this service, answers from outside included, and in no other service.\nEntries add up, so `ints` written twice lists the numbers of both.\n`Explore.tried` prints the values from the code, the model and the fixed ones.\n\nA run goes on from no state with a number past 2^53 or a text of more than 10,000 characters, unless the service or the model writes one as large.\n\n`generate` takes its values from the same places, and keeps every state of its runs within the same `bounds`.",
      tvars := ["data"], structureFreeArgs := true,
      params := [l "service" (.dsl .service [a]), l "bounds" (.dsl .bounds [a]), l "values" (.list (.dsl .values []))],
      ret := .dsl .scope [] }
  | .bounds =>
    { name := "bounds",
      doc := "The most items of each collection that `prove` considers in a service.\n\n`max_items` holds for these:\n\n- every bag, list and table of the data, values and inputs\n- each machine's table of instances\n- the pending requests\n\nA collection that one of `except` names (`bound`, `instances_bound`) has its own number.\n\nThe inputs that `explore` and `generate` try also hold at most `max_items` items in each list, bag and table.\n\n`check` refuses the initial data, a machine's `initial` and a listed caller that hold more (`Illegal.pastBounds`).\n\nA step that would go past a bound is neither cut nor a broken property.\nThe verdicts of `prove` speak only of steps that stay within the bounds.\nA line that rests on the bounds prints them in `scope`, and lists `stepsWithinBounds` where a step can go past one.\nIt does not say which one.\n\n`explore` checks a step into a state past the bounds, but goes on from no such state.\nEvery state of a run of `generate` is within them.\n\nOnly `prove` counts the pending requests, so a run of `explore` or `generate` may have more of them waiting.",
      tvars := ["data"], structureFreeArgs := true,
      params := [l "max_items" .int, l "except" (.list (.dsl .bound [a]))],
      ret := .dsl .bounds [a] }
  | .ints =>
    { name := "ints", doc := "Ints that every Int field of an input takes too, in a scope's `values`.",
      tvars := [], params := [p "ints" (.list .int)], ret := .dsl .values [] }
  | .strings =>
    { name := "strings", doc := "Strings that every String field of an input takes too, in a scope's `values`.",
      tvars := [], params := [p "strings" (.list .str)], ret := .dsl .values [] }
  | .dates =>
    { name := "dates", doc := "Dates that every Date field of an input takes too, in a scope's `values`.",
      tvars := [], params := [p "dates" (.list (.point .day))], ret := .dsl .values [] }
  | .outsideIds =>
    { name := "outside_ids", doc := "How many more ids from outside every Id field of an input takes, in a scope's `values`.\n\nEach field always takes two, so `outside_ids(1)` gives it three.\n\nA number below 0 is refused (`Illegal.minimum`).",
      tvars := [], params := [p "more" .int], ret := .dsl .values [] }
  | .bound =>
    { name := "bound",
      doc := "The most items at any time in one field of the data, in place of `max_items`.\n\n`of` reads the table, bag or list field, and is written `fn(d: Data) { d.field }`.\n`max_items` takes the place of the `max_items` of the scope's `bounds`.\n\nIt bounds what `prove` considers, as `bounds` says, and states no rule of the service.\nA cap that the service keeps is a rule in `validates`, `decide` or `invariants`.\n\n`check` refuses a function of another form, and a field that is no table, bag or list (`Illegal.boundField`).",
      tvars := ["data", "collection"], structureFreeArgs := true,
      params := [l "of" (kept (.fn [a] b)), l "max_items" .int], ret := .dsl .bound [a] }
  | .instancesBound =>
    { name := "instances_bound",
      doc := "The most instances at any time in the table of the machine `of`.\n\nThe table has one instance per key that the machine's `instances` gives.\n`max_items` takes the place of the `max_items` of the scope's `bounds`, as `bound` does for a field of the data.\n\n`check` requires the scope's service to have the machine.",
      tvars := ["data", "event"], structureFreeArgs := true,
      params := [l "of" (.dsl .machine [a, b]), l "max_items" .int], ret := .dsl .bound [a] }
  | .deadline =>
    { name := "deadline",
      doc := "After each event that `after` picks, an event that `then` accepts must come within `within`.\n\nWrite it as the whole body of a function without parameters.\nThe function's name is the deadline's name.\n\nThe event that `after` picks is the trigger.\n`then(trigger, event)` says whether an event meets the deadline for that trigger.\nA deadline that does not tie the two ignores `trigger`.\n\n`within` includes the due time: an event exactly `within` after the trigger is in time, and one a millisecond later is not.\n\n`at` reads the due time that the data keeps for a trigger while it waits for its event, and none once it waits no more.\n\nAn event that `then` accepts in the trigger's own step meets the deadline.\nIf the trigger's own step already meets the deadline, `at` may return `None` for it.\nSo a deadline that is always met so can return `None` for every trigger.\n\n`prove` checks each step for this:\n\n- A trigger that the step does not meet has a due time within `within` after it.\n- A waiting due time ends or moves later only when its event comes.\n- A clock line passes no waiting due time.\n\nTogether these hold the deadline on runs of any length.",
      tvars := ["data", "event"], structureFreeArgs := true,
      params := [l "after" (kept (.fn [b] .bool)), l "then" (kept (.fn [b, b] .bool)), l "within" .span,
        l "at" (kept (.fn [a, b] (.option (.point .ms))))],
      ret := .dsl .deadline [a, b] }
  | .fresh =>
    { name := "fresh", doc := "The new id that `label` names in this run of the command, such as `fresh(ctx.fresh, \"order\")`.\n\nIds from different runs of commands, own ones included, or from different labels differ.\nOne label is one id, however often the run writes it.\n\n`check` requires each label to be a string literal written in one `fresh` call.\nA spec that needs the id in several places, such as `decide` and `ensures`, calls one function that holds that call.",
      tvars := [], params := [p "fresh" (.dsl .fresh []), p "label" .str], ret := .id }
  | .outsideId =>
    { name := "outside_id",
      doc := "The id from outside the service named `name`, as a trace writes it.\n\nOne name is one id, and no id that a step makes fresh is one.",
      tvars := [], params := [p "name" .str], ret := .id }


end Prim

/-- The function that defines a handle, a machine, a reaction or a deadline: its module, and its name, which is the
name of what it defines. -/
structure HandleName where
  «module» : String
  name : String
deriving DecidableEq, Repr, Inhabited

namespace Prim

/-- Whether a function names what the built-in makes: a handle (a command, a query, a topic, or an external's command
or query), a machine, a reaction or a deadline. The function whose whole body the call is gives the name, and the core
program holds that name on the built-in (`Lit`). -/
def namedByFunction : Prim → Bool
  | .command | .query | .ownCommand | .ownQuery | .externalCommand | .externalQuery | .topic | .machine | .reaction
  | .deadline => true
  | _ => false

/-- What the core program holds on the built-in besides its place: the name, for a built-in a function names. -/
@[reducible] def Lit : Prim → Type
  | .command | .query | .ownCommand | .ownQuery | .externalCommand | .externalQuery | .topic | .machine | .reaction
  | .deadline => HandleName
  | _ => Unit

instance : (p : Prim) → Inhabited p.Lit := by intro p; cases p <;> exact ⟨default⟩

def litText? : (p : Prim) → p.Lit → Option String
  | .command, n | .query, n | .ownCommand, n | .ownQuery, n | .externalCommand, n | .externalQuery, n | .topic, n
  | .machine, n | .reaction, n | .deadline, n => some (n.module ++ "." ++ n.name)
  | _, _ => none

def litOf : (p : Prim) → p.namedByFunction = true → HandleName → p.Lit := by
  intro p h n; cases p <;> first | exact n | simp [namedByFunction] at h

def noLit : (p : Prim) → p.namedByFunction = false → p.Lit := by
  intro p h; cases p <;> first | exact () | simp [namedByFunction] at h

def ty (p : Prim) : Ty := .fn (p.sig.params.map (·.ty)) p.sig.ret

def labels (p : Prim) : List (Option String) := p.sig.params.map (·.label)

def ok (p : Prim) (T : TypeTable) (args : List Ty) : Bool :=
  if h : args.length = p.sig.tvars.length then
    p.sig.needsEq.all (fun k => (args[k.val]'(by have := k.isLt; omega)).comparable T) &&
      (!p.sig.structureFreeArgs || args.all (Ty.isStructureFree T))
  else false

theorem ok_iff {p : Prim} {T : TypeTable} {args : List Ty} : p.ok T args = true ↔
    ∃ hl : args.length = p.sig.tvars.length,
      (∀ k ∈ p.sig.needsEq, (args[k.val]'(by have := k.isLt; omega)).comparable T = true) ∧
      (p.sig.structureFreeArgs = true → ∀ t ∈ args, t.isStructureFree T = true) := by
  unfold ok
  split
  · rename_i hl
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hl, h1, fun hd => h2.resolve_left (by simp [hd])⟩
    · rintro ⟨_, h1, h2⟩
      refine ⟨h1, ?_⟩
      cases hd : p.sig.structureFreeArgs
      · exact Or.inl rfl
      · exact Or.inr (h2 hd)
  · rename_i hl
    simp only [Bool.false_eq_true, false_iff, not_exists]
    exact fun h => absurd h hl

def module : Prim → DslModule
  | .bagFromList | .bagInsert | .bagSize | .bagFilter | .bagMap | .bagCount | .bagSum | .bagAny | .bagAll
  | .bagContains | .bagMinBy | .bagMaxBy => .bag
  | .tableNew | .tableFromList | .tableInsert | .tableRemove | .tableGet | .tableSize | .tableKeys | .tableValues
  | .tableFilter | .tableMap | .tableCount | .tableAny | .tableAll | .tableLookup => .table
  | .dateFromEpochDay | .dateAddDays | .dateDaysBetween => .date
  | .durationMilliseconds | .durationSeconds | .durationMinutes | .durationHours
  | .durationAdd => .duration
  | .instantAdd | .instantDiff | .instantIsBefore | .instantIsAfter => .instant
  | .length => .string
  | .require | .rule | .spec | .service | .anyService | .command | .query | .ownCommand | .ownQuery | .outside | .machine | .timers | .noTimers
  | .lateByAtMost | .unbounded | .reaction
  | .external | .externalCommand | .externalQuery | .topic | .declareCommand | .declareQuery | .declareOwnCommand | .declareOwnQuery | .declareTopic
  | .declareExternalCommand | .declareExternalQuery | .requestExternalCommand | .requestExternalQuery | .requestCommand | .requestQuery
  | .subscribe | .model | .scope | .bounds | .ints | .strings | .dates | .outsideIds | .bound | .instancesBound | .deadline
  | .fresh | .outsideId => .tazuna


def global (p : Prim) : String := p.module.name ++ "." ++ p.sig.name

def byName? (name : String) : Option Prim := all.find? (·.global == name)

end Prim

end Tazuna.Ir
