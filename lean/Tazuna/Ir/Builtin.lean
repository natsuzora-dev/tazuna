import Tazuna.Ir.Surface
import Tazuna.Ir.TyFold

namespace Tazuna.Ir

inductive DslModule where
  | tazuna | bag | table | date | duration | instant | string
deriving Repr, DecidableEq

enum_list DslModule

namespace DslModule

def name : DslModule → String
  | .tazuna => "tazuna"
  | .bag => "tazuna/bag"
  | .table => "tazuna/table"
  | .date => "tazuna/date"
  | .duration => "tazuna/duration"
  | .instant => "tazuna/instant"
  | .string => "tazuna/string"

end DslModule

structure OpaqueType where
  module : DslModule
  name : String
  params : List String
  doc : String
  make : List Ty → Option Ty

inductive Opaque where
  | bag | table | date | duration | instant | id

def Opaque.type : Opaque → OpaqueType
  | .bag => ⟨.bag, "Bag", ["a"], "A multiset: two bags are equal when each value occurs as often in both. Where tazuna puts values in an order the spec does not write, it uses Erlang term order, the order Gleam's Erlang target compares values in; a bag compares as the list of its items in ascending order.",
      fun | [t] => some (.bag t) | _ => none⟩
  | .table => ⟨.table, "Table", ["k", "v"], "A finite map from keys to values; at most one value per key. A table in the data, a machine state, a type that crosses the wire or what a kept function whose result holds no structure value, such as an on_response, captures is keyed by an Int, String, Date or Id, or by a custom type or tuple of these.",
      fun | [k, v] => some (.table k v) | _ => none⟩
  | .date => ⟨.date, "Date", [], "A day of the proleptic Gregorian calendar, held as its day number since 1970-01-01. A spec makes one from its day number, adds days and counts the days between two dates; `tazuna/calendar` reads its year, month, day and weekday.",
      fun | [] => some (.point .day) | _ => none⟩
  | .duration => ⟨.duration, "Duration", [], "A length of time, to the millisecond. Only `milliseconds`, `seconds`, `minutes` and `hours` make one from a number, so every length a spec writes names its unit; `add` sums two.",
      fun | [] => some .span | _ => none⟩
  | .instant => ⟨.instant, "Instant", [], "A point in time, to the millisecond. No spec can write one: it comes from a context's `now`, from an input, or from moving another by a duration.",
      fun | [] => some (.point .ms) | _ => none⟩
  | .id => ⟨.tazuna, "Id", [], "An identifier a step makes fresh, or one from outside the service; ids compare with `==` only. Where tazuna needs an order (machine keys), fresh ids come in the order they were made, by step and then label, before outside ids, which come by name.",
      fun | [] => some .id | _ => none⟩

def opaqueTypes : List OpaqueType :=
  [Opaque.bag, .table, .date, .duration, .instant, .id].map Opaque.type ++
  (Dsl.all.filter (!·.kept)).map fun k => ⟨.tazuna, k.name, k.decl.2.1, k.decl.2.2,
    fun args => if args.length == k.decl.2.1.length then some (.dsl k args) else none⟩

def OpaqueType.qualified (o : OpaqueType) : String := o.module.name ++ "." ++ o.name

def opaqueTy? (name : String) (args : List Ty) : Option Ty :=
  (opaqueTypes.find? (·.qualified == name)).bind (·.make args)

/-- What a type is written as: a name with arguments, a declared type by its index in the type table, or a tuple,
function or type parameter, which have none. -/
inductive TyHead where
  | named (name : String) (args : List Ty)
  | decl (i : Nat) (args : List Ty)
  | tuple (ts : List Ty)
  | fn (ps : List Ty) (r : Ty)
  | param (k : Nat)

def Ty.head : Ty → TyHead
  | .int => .named "Int" []
  | .str => .named "String" []
  | .bool => .named "Bool" []
  | .list t => .named "List" [t]
  | .adt i args => .decl i args
  | .dsl k args => .named (DslModule.tazuna.name ++ "." ++ k.name) args
  | .bag a => .named Opaque.bag.type.qualified [a]
  | .table k v => .named Opaque.table.type.qualified [k, v]
  | .point .day => .named Opaque.date.type.qualified []
  | .point .ms => .named Opaque.instant.type.qualified []
  | .span => .named Opaque.duration.type.qualified []
  | .id => .named Opaque.id.type.qualified []
  | .tuple ts => .tuple ts
  | .fn ps r => .fn ps r
  | .param k => .param k

def TyHead.parts : TyHead → List Ty
  | .named _ args | .decl _ args | .tuple args => args
  | .fn ps r => r :: ps
  | .param _ => []

theorem Ty.sizeOf_head (t : Ty) : ∀ u ∈ t.head.parts, sizeOf u < sizeOf t := by
  intro u hu
  match t with
  | .point .day | .point .ms | .int | .str | .bool | .span | .id | .param _ =>
    simp [Ty.head, TyHead.parts] at hu
  | .list a | .bag a => simp [Ty.head, TyHead.parts] at hu; subst hu; simp
  | .table k v => simp [Ty.head, TyHead.parts] at hu; rcases hu with rfl | rfl <;> simp <;> omega
  | .tuple ts | .adt _ ts | .dsl _ ts =>
    simp only [Ty.head, TyHead.parts] at hu; have := List.sizeOf_lt_of_mem hu; simp; omega
  | .fn ps r =>
    simp only [Ty.head, TyHead.parts, List.mem_cons] at hu
    rcases hu with rfl | hu
    · simp; omega
    · have := List.sizeOf_lt_of_mem hu; simp; omega

#guard [Ty.bag .int, .table .int .str, .point .day, .point .ms, .span, .id].all fun t => match t.head with
  | .named n args => (opaqueTy? n args).any fun u => (Ty.same u t).isSome
  | _ => false

def shortName (n : String) : String := String.ofList (n.toList.reverse.takeWhile (· != '.')).reverse

def applied (n : String) (args : List String) : String :=
  if args.isEmpty then n else n ++ "(" ++ ", ".intercalate args ++ ")"

def Ty.textBy (name : Nat → Option String) (t : Ty) : Option String :=
  match _h : t.head with
  | .decl i args => return applied (← name i) (← args.attach.mapM fun ⟨u, _⟩ => Ty.textBy name u)
  | .named n args => return applied (shortName n) (← args.attach.mapM fun ⟨u, _⟩ => Ty.textBy name u)
  | .tuple ts => return s!"#({", ".intercalate (← ts.attach.mapM fun ⟨u, _⟩ => Ty.textBy name u)})"
  | .fn ps r => return s!"fn({", ".intercalate (← ps.attach.mapM fun ⟨u, _⟩ => Ty.textBy name u)}) -> {← Ty.textBy name r}"
  | .param k => pure s!"t{k}"
termination_by sizeOf t
decreasing_by all_goals exact Ty.sizeOf_head t _ (by simp_all [TyHead.parts])

def PreludeTy.doc : PreludeTy → Option String
  | .applyContext => some "What `apply` sees: the data before the event, and the time of the step that applies it."
  | .after => some "What a command's `ensures` rules see: the command's context, and the data right after its events are applied."
  | .commandContext => some "What a command's `decide` and `ensures` see: the data before the command's events, the outside caller that made it and its payload, the time of the step, and where the ids it makes fresh come from."
  | .ownCommandContext => some "What an own command's `decide` and `ensures` see: the data before the command's events, its payload, the time of the step that runs it, and where the ids it makes fresh come from. The service made it, so no caller is among them."
  | .queryContext => some "What a query's `resolve` sees: the data, the outside caller that made it and its payload, and the time of the step."
  | .ownQueryContext => some "What an own query's `resolve` sees: the data, its payload, and the time of the step that runs it."
  | .ownAfter => some "What an own command's `ensures` rules see: the command's context, and the data right after its events are applied."
  | .machineContext => some "What a machine's functions see of one instance: the data, its key and state, and the time of the step. `on` and `entry` see the data after the event is applied; `invariants` see it once the step's cascade ends."
  | .reactionContext => some "What `react` sees: the data after the event is applied, and the time of the step."
  | .timer => some "A timer an instance waits for: a timer line at or after `at` that names the instance fires it, one timer per line, and the instance enters the state `enter`. A timer whose `at` has passed stays due until a timer line names its instance."
  | .timerContext => some "What `due` sees of one instance: its key and state and the data, but no time, so a timer it gives cannot move on with the clock."
  | .never => some "A type with no values. As a command's rejection type it says the command never rejects: `decide` can return no `Error`, and no rejected outcome exists to reach."
  | .nil | .result | .option | .next | .pickError => none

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
  | model | scope | bounds | explore | search | values | valuesFor | commandInput | queryInput | topicInput | externalCommandInput | externalQueryInput
  | budgets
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
  | .bagMinBy => ⟨"min_by", "The one item with the least key; Empty or Tie when there is not exactly one.",
      ["a"], [p "bag" (.bag a), l "by" (.fn [a] .int)], .result a .pickError, [], false⟩
  | .bagMaxBy => ⟨"max_by", "The one item with the greatest key; Empty or Tie when there is not exactly one.",
      ["a"], [p "bag" (.bag a), l "by" (.fn [a] .int)], .result a .pickError, [], false⟩
  | .tableNew => ⟨"new", "The table without keys.", ["k", "v"], [], .table k v, [0], false⟩
  | .tableFromList => ⟨"from_list", "A table of the pairs; a later pair replaces an earlier one's value.",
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
      "`use <- tazuna.require(holds, or: rejection)`: the rest of the block when it holds, else the rejection.",
      ["a", "e"], [p "holds" .bool, ⟨some "or", "rejection", param 1⟩, l "then" (.fn [] (.result a (param 1)))],
      .result a (param 1), [], false⟩
  | .tableLookup => ⟨"lookup",
      "`use value <- table.lookup(table, key, or: rejection)`: the rest of the block with the key's value, else the rejection.",
      ["k", "v", "a", "e"],
      [p "table" (.table k v), p "key" k, ⟨some "or", "rejection", param 3⟩, l "then" (.fn [v] (.result (param 2) (param 3)))],
      .result (param 2) (param 3), [0], false⟩
  | .rule =>
    { name := "rule",
      doc := "A rule named `name` that holds of a subject where `holds` gives True. A fault, a refusal, a target and a trace file name the rule by its name, which the structure gives when the spec is built, so no step can compute one.",
      tvars := ["subject"], structureFreeArgs := true, params := [p "name" .str, p "holds" (kept (.fn [a] .bool))], ret := .dsl .rule [a] }
  | .spec =>
    { name := "spec", doc := "The spec: its services and the externals they talk to.",
      tvars := [],
      params := [l "services" (.list (.dsl .anyService [])), l "externals" (.list (.dsl .external []))],
      ret := .dsl .spec [] }
  | .service =>
    { name := "service",
      doc := "A service. `apply` folds an event into the data: events are the only writes, so a time the data keeps, such as a due time, is written there from `ctx.now`. The service owns the commands, queries and topics it declares, and every run starts from `initial` at time 0. `cascade_limit` is the most own commands and queries one step may run, each started by a `request_command` or `request_query` request, the same limit for every input; a step that runs more faults with the fault `cascadeLimit`. Own commands and queries run first in, first out: one that an event starts waits behind every one already started. The requests of one event start in the order `machines` lists the machines, each machine's instances in the order of their keys, and then in the order `reactions` lists the reactions, so reordering either list can change an outcome. Once the step's cascade ends, `invariants` and every machine instance's are checked, and a broken rule faults the step with the fault `invariant`. A step that faults leaves the state as it was.",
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
      doc := "A command from outside the service. The call is the whole body of a function without parameters, and that function is the command: its name is the command's name, as `fn add()` defines the command `add`. A caller `callers` does not list or a payload breaking `validates` makes it Invalid, and the response says why and changes nothing; `decide` accepts with events or rejects. `ensures` is checked only when `decide` accepts, on the data right after the command's events are applied and before the own commands and queries they start run; a broken rule faults the step with the fault `ensures`. A machine or a reaction cannot request it: a command the service requests itself is an `own_command`. The service that lists it owns it.",
      tvars := ["data", "event", "caller", "payload", "rejection"], structureFreeArgs := true, needsEq := [2],
      params := [l "callers" (.dsl .callers [param 2]), l "validates" (.list (.dsl .rule [param 3])),
        l "decide" (kept (.fn [.commandContext a (param 2) (param 3)] (.result (.list b) (param 4)))),
        l "ensures" (.list (.dsl .rule [.after a (param 2) (param 3)]))],
      ret := .dsl .command [a, b, param 2, param 3, param 4] }
  | .query =>
    { name := "query", doc := "A query from outside the service, named by the function whose whole body the call is, as a command is: it returns a result from the data, writes nothing and makes no ids, so `resolve` gets nothing to make fresh ids from. `callers` and `validates` work as a command's do. The service that lists it owns it.",
      tvars := ["data", "caller", "payload", "result"], structureFreeArgs := true, needsEq := [1],
      params := [l "callers" (.dsl .callers [b]), l "validates" (.list (.dsl .rule [param 2])),
        l "resolve" (kept (.fn [.queryContext a b (param 2)] (param 3)))],
      ret := .dsl .query [a, b, param 2, param 3] }
  | .ownCommand =>
    { name := "own_command",
      doc := "A command only the service itself makes, through a machine's or a reaction's `request_command`, named by the function whose whole body the call is, as a command is. No request line from outside names it. A payload breaking `validates` faults the step with the fault `invalidOwnRequest`; `decide` and `ensures` work as a command's do. The service that lists it owns it.",
      tvars := ["data", "event", "payload", "rejection"], structureFreeArgs := true,
      params := [l "validates" (.list (.dsl .rule [param 2])),
        l "decide" (kept (.fn [.ownCommandContext a (param 2)] (.result (.list b) (param 3)))),
        l "ensures" (.list (.dsl .rule [.ownAfter a (param 2)]))],
      ret := .dsl .ownCommand [a, b, param 2, param 3] }
  | .ownQuery =>
    { name := "own_query", doc := "A query only the service itself makes, through a machine's or a reaction's `request_query`, named by the function whose whole body the call is, as a command is. A payload breaking `validates` faults the step with the fault `invalidOwnRequest`. The service that lists it owns it.",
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
      doc := "A machine, named by the function whose whole body the call is, as a command is: after each event a step applies, the keys `instances` gives, each once, are its live instances. A key that appears starts an instance at `initial`, and so does a key that comes back after it left; every other live instance reacts to the event with `on`, `Stay` or `Enter`. A timer's firing applies no event, so it runs no `on`. `timers` says whether instances wait for timers: `no_timers()` or `timers(due:, lateness:)`. Each entry into a state, the start and a timer's firing included, runs `entry` once, and the requests it returns start in list order; `Stay` runs nothing, and `Enter` of the current state runs it again. `invariants` hold for every live instance, checked with the service's. The engine runs a machine's instances in the order of their keys, which decides the order their requests start in; the solver must encode that order, so the key type is Int, String, Date, Id, Bool, an enumeration, or a tuple or one-variant record of these, and check reports any other as `Illegal.machineKey`.",
      tvars := ["data", "event", "key", "state"], structureFreeArgs := true, needsEq := [2],
      params := [l "instances" (kept (.fn [a] (.bag (param 2)))), l "initial" (param 3),
        l "on" (kept (.fn [.machineContext a (param 2) (param 3), b] (.next (param 3)))),
        l "timers" (.dsl .timers [a, param 2, param 3]),
        l "entry" (keptRequests (.fn [.machineContext a (param 2) (param 3)] (.list (.dsl .request [b])))),
        l "invariants" (.list (.dsl .rule [.machineContext a (param 2) (param 3)]))],
      ret := .dsl .machine [a, b] }
  | .timers =>
    { name := "timers",
      doc := "A machine's instances wait for timers: `due` gives the `Timer` an instance waits for, read off its state and the data, and `lateness` states how late after its due time the timer fires (`late_by_at_most` or `unbounded`): no real scheduler fires on time, so the spec says what its implementation meets. `due` sees no time, so a due time is a time the data keeps, which `apply` writes.",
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
      doc := "A machine's timers each fire at most `duration` after their due time: no clock line moves time past a waiting timer's due time plus `duration`, so its timer line comes by then. Every verdict of prove, explore and search speaks only of runs that keep this limit, and verify reads a log that breaks it as differing from the spec.",
      tvars := [], params := [p "duration" .span], ret := .dsl .lateness [] }
  | .unbounded =>
    { name := "unbounded",
      doc := "A machine's timers may fire any time after their due time: a clock line may move time any length past a waiting timer's due time, so a deadline or invariant that needs the timer to fire by some time is violated.",
      tvars := [], params := [], ret := .dsl .lateness [] }
  | .reaction =>
    { name := "reaction", doc := "A reaction, named by the function whose whole body the call is, as a command is: requests for each event, without state of its own. `react` runs once for each event a step applies, and the requests it returns start in list order.",
      tvars := ["data", "event"], structureFreeArgs := true,
      params := [l "react" (keptRequests (.fn [.reactionContext a, b] (.list (.dsl .request [b]))))],
      ret := .dsl .reaction [a, b] }
  | .external =>
    { name := "external", doc := "An external service: the commands, queries and topics it declares.", tvars := [],
      params := [l "name" .str, l "declarations" (.list (.dsl .declared [outside, outside, outside]))],
      ret := .dsl .external [] }
  | .externalCommand =>
    { name := "external_command", doc := "A command of an external, named by the function whose whole body the call is, as a command is. The external that lists it owns it; check requires one to, and refuses two that list it.",
      tvars := ["payload", "result", "rejection"], structureFreeArgs := true,
      params := [], ret := .dsl .externalCommand [a, b, param 2] }
  | .externalQuery =>
    { name := "external_query",
      doc := "A query of an external, named by the function whose whole body the call is, as a command is; `ensures` says what its results satisfy, as a function of the payload and the result. The external that lists it owns it; check requires one to, and refuses two that list it.",
      tvars := ["payload", "result"], structureFreeArgs := true,
      params := [l "ensures" (kept (.fn [a, b] .bool))],
      ret := .dsl .externalQuery [a, b] }
  | .topic =>
    { name := "topic", doc := "Events of the service or external that declares the topic, named by the function whose whole body the call is, as a command is; check refuses two that declare it. The declaration gives subscribers only a name and an event type; tazuna does not check the declarer's own events against it.",
      tvars := ["event"], structureFreeArgs := true,
      params := [], ret := .dsl .topic [a] }
  | .declareCommand =>
    { name := "declare_command", doc := "The command, for the declarations of the service that owns it. A `values_for` names it with `command_input`.",
      tvars := ["data", "event", "caller", "payload", "rejection"], structureFreeArgs := true,
      params := [p "command" (.dsl .command [a, b, param 2, param 3, param 4])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareQuery =>
    { name := "declare_query", doc := "The query, for the declarations of the service that owns it. A `values_for` names it with `query_input`.",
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
    { name := "declare_topic", doc := "The topic, for the declarations of the service or external that owns it. A `values_for` of a subscriber names it with `topic_input`.",
      tvars := ["data", "event", "caller", "topic"],
      params := [p "topic" (.dsl .topic [param 3])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareExternalCommand =>
    { name := "declare_external_command", doc := "The command, for the declarations of the external that owns it. A `values_for` of a service that requests it names it with `external_command_input`.",
      tvars := ["payload", "result", "rejection"], structureFreeArgs := true,
      params := [p "command" (.dsl .externalCommand [a, b, param 2])],
      ret := .dsl .declared [outside, outside, outside] }
  | .declareExternalQuery =>
    { name := "declare_external_query", doc := "The query, for the declarations of the external that owns it. A `values_for` of a service that requests it names it with `external_query_input`.",
      tvars := ["payload", "result"], structureFreeArgs := true,
      params := [p "query" (.dsl .externalQuery [a, b])],
      ret := .dsl .declared [outside, outside, outside] }
  | .requestExternalCommand =>
    { name := "request_external_command",
      doc := "A request to an external's command, and the events its response becomes. The request waits as pending until a response names it, at any later step, in any order among the pending requests, or never; the response's step applies the events `on_response` gives, and their cascade follows.",
      tvars := ["event", "payload", "result", "rejection"], structureFreeArgs := true,
      params := [l "command" (.dsl .externalCommand [b, param 2, param 3]), l "payload" b,
        l "on_response" (kept (.fn [.result (param 2) (param 3)] (.list a)))],
      ret := .dsl .request [a] }
  | .requestExternalQuery =>
    { name := "request_external_query",
      doc := "A request to an external's query, and the events its response becomes. It waits for its response as `request_external_command`'s does. A response that breaks the query's `ensures` is notEnabled (responseBreaks), and the request stays pending.",
      tvars := ["event", "payload", "result"], structureFreeArgs := true,
      params := [l "query" (.dsl .externalQuery [b, param 2]), l "payload" b,
        l "on_response" (kept (.fn [param 2] (.list a)))],
      ret := .dsl .request [a] }
  | .requestCommand =>
    { name := "request_command",
      doc := "A request to the service's own command: the service runs it within the same step, as one of the step's cascade; `on_response` gets Ok(Nil) once the command's events are applied, or its rejection, and the step applies the events it gives.",
      tvars := ["data", "event", "payload", "rejection"], structureFreeArgs := true, needsEq := [2],
      params := [l "command" (.dsl .ownCommand [a, b, param 2, param 3]),
        l "payload" (param 2), l "on_response" (kept (.fn [.result Ty.nil (param 3)] (.list b)))],
      ret := .dsl .request [b] }
  | .requestQuery =>
    { name := "request_query", doc := "A request to the service's own query: the service runs it within the same step, as one of the step's cascade, and applies the events `on_response` makes of the result.",
      tvars := ["data", "event", "payload", "result"], structureFreeArgs := true, needsEq := [2],
      params := [l "query" (.dsl .ownQuery [a, param 2, param 3]),
        l "payload" (param 2), l "on_response" (kept (.fn [param 3] (.list b)))],
      ret := .dsl .request [b] }
  | .subscribe =>
    { name := "subscribe", doc := "Receives the events of another service's or an external's topic as this service's events. tazuna checks each service alone, so an event may hold any value of the topic's type: nothing ties it to what the topic's owner does.",
      tvars := ["event", "topic"], structureFreeArgs := true,
      params := [l "to" (.dsl .topic [b]), l "wrap" (kept (.fn [b] a))], ret := .dsl .subscription [a] }
  | .model =>
    { name := "model",
      doc := "A model: the scope prove, explore and search check each service of the root module's `spec()` in, and the solver's resource limit per question, z3's deterministic `rlimit`, with which one z3 version decides the same answers on every machine; a question z3 cannot decide within it leaves its target `Target.undecided`, the question named in `open`. A model function is a function of the root module that takes nothing and returns a `Model`; every run of prove, explore, search and verify names one with `--model <name>`. Each line whose verdict rests on the scope names the model and the values it rests on. `budgets` bounds each measure of what a run spends: prove, explore and search print one Budget line for each measure they take (`questions`; explore and search also `states` and `steps_run`) whose budget is `Some`, none for a `None` one, and a measure over its budget fails the run. `try_limit` is verify's limit, as `resource_limit` is the solver's: at most this many tries `verify` makes on one trace to bind its names to the spec's ids, a try deciding one id where a line needs it, and a trace it cannot read within them gets `Verify.undecided`. It is no budget: running out fails no run and prints no Budget line. verify reads the model for it alone.",
      tvars := [],
      params := [l "resource_limit" .int, l "try_limit" .int, l "budgets" (.dsl .budgets []), l "scopes" (.list (.dsl .scope []))],
      ret := .dsl .model [] }
  | .scope =>
    { name := "scope",
      doc := "How far prove, explore and search look in `service`: the most items of each collection they consider (`bounds`), what `explore` covers (`explore`), and how far `search` runs (`search`).",
      tvars := ["data"], structureFreeArgs := true,
      params := [l "service" (.dsl .service [a]), l "bounds" (.dsl .bounds [a]), l "explore" (.dsl .explore [a]),
        l "search" (.dsl .search [])],
      ret := .dsl .scope [] }
  | .bounds =>
    { name := "bounds",
      doc := "The most items of each collection in a scope's service that prove and search consider: `max_items` items in every bag, list and table of the data, values and inputs, each machine's table of instances and the pending requests, except a collection one of `except` names (`bound`, `instances_bound`). The inputs `explore` tries hold at most `max_items` items in each list, bag and table too. A step that would go past one is neither cut nor a violation: the verdicts of prove and search speak only of steps that stay within the bounds, and each line that rests on them names every bound a step can go past, a machine's table by the machine. explore checks a step into a state past them but keeps no such state.",
      tvars := ["data"], structureFreeArgs := true,
      params := [l "max_items" .int, l "except" (.list (.dsl .bound [a]))],
      ret := .dsl .bounds [a] }
  | .explore =>
    { name := "explore",
      doc := "What `explore` covers in a scope's service. It stops after `max_depth` inputs or once it keeps `max_states` states; neither fails the run, and each explore line's coverage says which stopped it. A time an input carries takes the state's time and each instant the state holds, its timers' due times included, each moved forward and back by each duration the spec writes and each of `advances`, with the millisecond before and after. A clock line goes to each instant the state holds, moved so, and to the state's time plus each of `advances`, with the millisecond before and after, naming no timer or each timer due then; so `advances` moves the clock from the state's time to where no instant the state holds lies. A list, bag or table an input carries holds at most the `max_items` of the scope's `bounds`, and an input's Int, String, Date and Id fields take the values `values` says, except an input of a kind one of `except` names (`values_for`).",
      tvars := ["data"], structureFreeArgs := true,
      params := [l "max_depth" .int, l "max_states" .int, l "advances" (.list .span),
        l "values" (.dsl .values []), l "except" (.list (.dsl .valuesFor [a]))],
      ret := .dsl .explore [a] }
  | .search =>
    { name := "search", doc := "What `search` covers in a scope's service: it unrolls runs of up to `max_steps` inputs, at least 1.",
      tvars := [], params := [l "max_steps" .int], ret := .dsl .search [] }
  | .values =>
    { name := "values",
      doc := "The values `explore` tries for an input besides its fields' boundaries: every Int field of the input takes `ints`, every String field `strings`, and every Date field `dates`. A field's boundaries are the values on both sides of each literal the kind's `validates`, a command's `decide`, or a function they call compares the field with, such as 10 and 11 for `line.quantity <= 10`, so the lists hold no value at a limit the spec writes. A comparison is `<`, `<=`, `>`, `>=`, `==`, `!=`, or a literal in a `case` pattern. Its literal side is a literal, an expression of literals, a constant, or a call of a function of no arguments that returns one. Its field side is the payload in `validates`, `ctx.payload` in `decide`, a field or tuple item of either, a variable that a `let` or a pattern binds to one of those, or a field of a value of a type the spec declares, such as `line.quantity` in `bag.all(input.lines, satisfying: fn(line) { line.quantity >= 1 })`; such a field takes the boundaries of every comparison of it, wherever its type sits in the input. A function they call compares the field its call passes, so moving a comparison into a helper changes nothing. These give no boundaries: a computed value, such as `bag.size(input.lines) >= 1` or `string.length(input.email) >= 3`; a parameter of a function passed as a value, such as the item `bag.all` hands its predicate, unless the comparison reads a field of it; a comparison in a reaction, a machine or a subscription's `wrap`; and a Date or Duration comparison. List the values they need here. A Duration field takes the Ints as milliseconds. An Id field takes the ids the service's out lines showed, the outside ids the state holds and those the spec names, and `outside_ids` others, the same ones from every state: explore names them `0`, `1`, and so on, skipping the names the spec gives `outside_id`. `Explore.coverage` lists every field's values, by where each comes from, under `values`. check refuses a model that leaves a field of an input kind with no value, or an Id field without `outside_ids` (`Illegal.valuesMissing`): explore would try no input of the kind.",
      tvars := [],
      params := [l "ints" (.list .int), l "strings" (.list .str), l "dates" (.list (.point .day)), l "outside_ids" .int],
      ret := .dsl .values [] }
  | .valuesFor =>
    { name := "values_for",
      doc := "The values `explore` tries for an input of the kind `of`, in place of the `values` of the scope's `explore`: the kind takes `values` whole and nothing of the scope's.",
      tvars := ["data"], structureFreeArgs := true,
      params := [l "of" (.dsl .inputKind [a]), l "values" (.dsl .values [])],
      ret := .dsl .valuesFor [a] }
  | .commandInput =>
    { name := "command_input", doc := "The input kind of the command, which the scope's service declares.",
      tvars := ["data", "event", "caller", "payload", "rejection"], structureFreeArgs := true,
      params := [p "command" (.dsl .command [a, b, param 2, param 3, param 4])], ret := .dsl .inputKind [a] }
  | .queryInput =>
    { name := "query_input", doc := "The input kind of the query, which the scope's service declares.",
      tvars := ["data", "caller", "payload", "result"], structureFreeArgs := true,
      params := [p "query" (.dsl .query [a, b, param 2, param 3])], ret := .dsl .inputKind [a] }
  | .topicInput =>
    { name := "topic_input", doc := "The input kind of the events of the topic, which the scope's service subscribes to; check requires it to.",
      tvars := ["data", "event"], structureFreeArgs := true,
      params := [p "topic" (.dsl .topic [b])], ret := .dsl .inputKind [a] }
  | .externalCommandInput =>
    { name := "external_command_input", doc := "The input kind of the responses to the external's command, which the scope's service requests; check requires it to.",
      tvars := ["data", "payload", "result", "rejection"], structureFreeArgs := true,
      params := [p "command" (.dsl .externalCommand [b, param 2, param 3])], ret := .dsl .inputKind [a] }
  | .externalQueryInput =>
    { name := "external_query_input", doc := "The input kind of the responses to the external's query, which the scope's service requests; check requires it to.",
      tvars := ["data", "payload", "result"], structureFreeArgs := true,
      params := [p "query" (.dsl .externalQuery [b, param 2])], ret := .dsl .inputKind [a] }
  | .budgets =>
    { name := "budgets",
      doc := "A model's budgets, one for each measure a run spends, each `Some(n)`, which fails a run spending more than `n` of the measure, or `None`, which sets no limit: `questions`, the scripts the run's questions send the solver, prove's included where explore and search run it first, each answer the answer cache keeps counted as sent, so the count is the same from an empty cache and a full one; `states`, the states `explore` keeps over every service and depth together, where a scope's explore `max_states` only stops explore in that service; and `steps_run`, the steps `explore` runs and checks over every service together, one for each run of a step from a state on an input.",
      tvars := [], params := [l "questions" (Ty.option .int), l "states" (Ty.option .int), l "steps_run" (Ty.option .int)],
      ret := .dsl .budgets [] }
  | .bound =>
    { name := "bound",
      doc := "At most `max_items` items at any time in the table, bag or list field of the data that `of` reads, written `fn(d: Data) { d.field }`, in place of the `max_items` of the scope's `bounds`. It bounds what prove and search consider, as `bounds` says, and states no rule of the service: a cap the service keeps is a rule in `validates`, `decide` or `invariants`. check refuses a function of another form and a field that is no table, bag or list (`Illegal.boundField`).",
      tvars := ["data", "collection"], structureFreeArgs := true,
      params := [l "of" (kept (.fn [a] b)), l "max_items" .int], ret := .dsl .bound [a] }
  | .instancesBound =>
    { name := "instances_bound",
      doc := "At most `max_items` instances at any time in the table of instances of the machine `of`, one per key its `instances` gives, in place of the `max_items` of the scope's `bounds`, as `bound` is for a field of the data; check requires the scope's service to have the machine.",
      tvars := ["data", "event"], structureFreeArgs := true,
      params := [l "of" (.dsl .machine [a, b]), l "max_items" .int], ret := .dsl .bound [a] }
  | .deadline =>
    { name := "deadline",
      doc := "A deadline, named by the function whose whole body the call is, as a command is: after each event `trigger` satisfying `after`, an event satisfying `then(trigger, event)` within the duration `within`, the due time included: an event exactly `within` after the trigger is in time, one a millisecond later is not. A deadline that does not tie the two ignores `trigger`. `at` reads the due time the data keeps for a trigger while it waits for its event, and none once it waits no more. An event satisfying `then` in the trigger's own step meets it, so a trigger its step meets needs no due time, and a deadline always met so can give none. prove checks each step against it: a trigger the step does not meet has a due time within `within` after it, a waiting due time ends or moves later only when its event comes, and a clock line passes no waiting due time. Together these hold the deadline on runs of any length.",
      tvars := ["data", "event"], structureFreeArgs := true,
      params := [l "after" (kept (.fn [b] .bool)), l "then" (kept (.fn [b, b] .bool)), l "within" .span,
        l "at" (kept (.fn [a, b] (.option (.point .ms))))],
      ret := .dsl .deadline [a, b] }
  | .fresh =>
    { name := "fresh", doc := "The new id that `label` names in this run of the command, such as `fresh(ctx.fresh, \"order\")`: ids from different runs of commands, own ones included, or from different labels differ, and one label is one id however often the run writes it. check requires each label to be a string literal written in one `fresh` call: a spec that needs the id in several places, such as `decide` and `ensures`, calls one function that holds that call.",
      tvars := [], params := [p "fresh" (.dsl .fresh []), p "label" .str], ret := .id }
  | .outsideId =>
    { name := "outside_id",
      doc := "The id from outside the service named `name`, as a trace writes it: one name is one id, and no id a step makes fresh is one.",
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

def ok (p : Prim) (T : List TypeDecl) (args : List Ty) : Bool :=
  if h : args.length = p.sig.tvars.length then
    p.sig.needsEq.all (fun k => (args[k.val]'(by have := k.isLt; omega)).comparable T) &&
      (!p.sig.structureFreeArgs || args.all (Ty.isStructureFree T))
  else false

/-- `ok`, each type read from the table's facts `F`. -/
def okBy (p : Prim) {T : List TypeDecl} (F : DeclFacts T) (args : List Ty) : Bool :=
  if h : args.length = p.sig.tvars.length then
    p.sig.needsEq.all (fun k => (args[k.val]'(by have := k.isLt; omega)).comparableBy F) &&
      (!p.sig.structureFreeArgs || args.all (Ty.isStructureFreeBy F))
  else false

theorem okBy_eq (p : Prim) {T : List TypeDecl} (F : DeclFacts T) (args : List Ty) : p.okBy F args = p.ok T args := by
  simp only [okBy, ok, Ty.comparableBy_eq, Ty.isStructureFreeBy_funext]

theorem ok_iff {p : Prim} {T : List TypeDecl} {args : List Ty} : p.ok T args = true ↔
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
  | .subscribe | .model | .scope | .bounds | .explore | .search | .values | .valuesFor | .commandInput | .queryInput | .topicInput | .externalCommandInput
  | .externalQueryInput | .budgets | .bound | .instancesBound | .deadline
  | .fresh | .outsideId => .tazuna


def global (p : Prim) : String := p.module.name ++ "." ++ p.sig.name

def byName? (name : String) : Option Prim := all.find? (·.global == name)

end Prim

end Tazuna.Ir
