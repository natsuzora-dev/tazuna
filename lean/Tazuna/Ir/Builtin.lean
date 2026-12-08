import Tazuna.Ir.Surface
import Tazuna.Ir.Ty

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
  | .table => ⟨.table, "Table", ["k", "v"], "A finite map from keys to values; at most one value per key. A table in the records, a machine state, a type that crosses the wire or what a kept function that returns data, such as an on_answer, captures has a plain key: Int, String, Date, Id, or a custom type or tuple of these.",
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
  | .adt i args _ => .decl i args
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

/-- The types a head is written with. -/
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
  | .tuple ts | .adt _ ts _ | .dsl _ ts =>
    simp only [Ty.head, TyHead.parts] at hu; have := List.sizeOf_lt_of_mem hu; simp; omega
  | .fn ps r =>
    simp only [Ty.head, TyHead.parts, List.mem_cons] at hu
    rcases hu with rfl | hu
    · simp; omega
    · have := List.sizeOf_lt_of_mem hu; simp; omega

#guard [Ty.bag .int, .table .int .str, .point .day, .point .ms, .span, .id].all fun t => match t.head with
  | .named n args => (opaqueTy? n args).any fun u => (Ty.same u t).isSome
  | _ => false

/-- The part of a qualified name after its last dot, or the whole name. -/
def shortName (n : String) : String := String.ofList (n.toList.reverse.takeWhile (· != '.')).reverse

def applied (n : String) (args : List String) : String :=
  if args.isEmpty then n else n ++ "(" ++ ", ".intercalate args ++ ")"

/-- The text of a type, or none where `name` finds no declared type. -/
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
  | .origin => some "Who runs a command or query: `Outside(caller)` for a request line from outside, whose `caller` is the value the line names, or `Own` for the service itself, through a machine's or reaction's `send_command` or `send_query`. `ctx.caller` is the one that ran."
  | .applyContext => some "What `apply` sees: the records before the event, and the time of the step that applies it."
  | .after => some "What a command's `ensures` rules see: the command's context, and the records right after its events are applied."
  | .commandContext => some "What `decide` and `ensures` see: the records before the command's events, its caller and input, the time of the step that runs it, own commands included, and the source of the ids it makes fresh."
  | .queryContext => some "What `resolve` sees: the records, its caller and input, and the time of the step that runs it."
  | .machineContext => some "What a machine's functions see of one instance: the records, its key and state, and the time of the step. `on` and `effect` see the records after the event is applied; `invariants` see them once the step's cascade ends."
  | .reactionContext => some "What `react` sees: the records after the event is applied, and the time of the step."
  | .timer => some "A timer an instance waits for: a clock line at or after `at` that names the instance fires it, one timer per clock line, and the instance enters the state `enter`. A timer whose `at` has passed stays due until a clock line names its instance."
  | .timerContext => some "What `due` sees of one instance: its key and state and the records, but no time, so a timer it gives cannot move on with the clock."
  | .never => some "A type with no values. As a command's rejection type it says the command never rejects: `decide` can return no `Error`, and no rejected outcome exists to reach."
  | .sendable => some "The `reach` of a command or query whose callers include `Own`: only such a one goes to `send_command` or `send_query`."
  | .outsideOnly => some "The `reach` of a command or query only outside callers may send: `send_command` and `send_query` take no such one."
  | .nil | .result | .option | .next | .pickError | .pendingEntry => none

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
  | spec | service | anyService | command | query | outside | own | outsideAndOwn | machine | anyMachine | timers | noTimers | lateByAtMost | noBound
  | reaction
  | external | externalCommand | externalQuery | source
  | declareCommand | declareQuery | declareSource | declareExternalCommand | declareExternalQuery
  | requestCommand | requestQuery | sendCommand | sendQuery | subscribe
  | model | scope | bounds | explore | search | values | commandInput | queryInput | sourceInput | externalCommandInput | externalQueryInput
  | ints | strings | dates | outsideIds
  | budgetQuestions | budgetScriptBytes | budgetLargestScriptBytes | budgetStates | budgetTransitions | budgetUndecided
  | bound | tableField | bagField | listField | machineInstances | response
  | scenario | stepCommand | stepCommandThen | stepQuery | stepWait | stepTimer | stepAnswerCommand | stepAnswerQuery | stepEvent | fromMachine | fromReaction | fresh | outsideId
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
  dataArgs : Bool := false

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
  let keptEffects (t : Ty) : Ty := .dsl .effectClosure [t]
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
      tvars := ["subject"], dataArgs := true, params := [p "name" .str, p "holds" (kept (.fn [a] .bool))], ret := .dsl .rule [a] }
  | .spec =>
    { name := "spec", doc := "The spec: its services and the externals they talk to.",
      tvars := [],
      params := [l "services" (.list (.dsl .anyService [])), l "externals" (.list (.dsl .external []))],
      ret := .dsl .spec [] }
  | .service =>
    { name := "service",
      doc := "A service. `apply` folds an event into the records: events are the only writes, so a time the records keep, such as a deadline, is written there from `ctx.now`. The service owns the commands, queries and sources it declares, and its scenarios run from `initial` at time 0. `cascade` is the most own commands and queries one step may run, each started by a `send_command` or `send_query` effect, the same bound for every input; a step that runs more faults with `Fault.cascadeLimit`. Own commands and queries run first in, first out: one that an event starts waits behind every one already started. The effects of one event start in the order `machines` lists the machines, each machine's instances in the order of their keys, and then in the order `reactions` lists the reactions, so reordering either list can change an outcome. Once the step's cascade ends, `invariants` and every machine instance's are checked, and a broken rule faults the step with `Fault.invariant`. A step that faults leaves the state as it was.",
      tvars := ["records", "event", "caller"], dataArgs := true, needsEq := [2],
      params := [l "name" .str, l "initial" a, l "apply" (kept (.fn [.applyContext a, b] a)),
        l "declarations" (.list (.dsl .declared [a, b, param 2])), l "subscriptions" (.list (.dsl .subscription [b])),
        l "machines" (.list (.dsl .anyMachine [a, b])),
        l "reactions" (.list (.dsl .reaction [a, b])), l "invariants" (.list (.dsl .rule [a])),
        l "responses" (.list (.dsl .response [a, b])), l "cascade" .int,
        l "scenarios" (.list (.dsl .scenario [a, b, param 2]))],
      ret := .dsl .service [a] }
  | .anyService =>
    { name := "any_service",
      doc := "The service with its records type erased, for a spec's list of services, whose records differ.",
      tvars := ["records"], dataArgs := true,
      params := [p "service" (.dsl .service [a])], ret := .dsl .anyService [] }
  | .command =>
    { name := "command",
      doc := "A command, named by a string literal: an origin `callers` does not list or input breaking `accepts` makes it Invalid; `decide` accepts with events or rejects. An Invalid request from outside gets an answer that says why and changes nothing; an Invalid own command faults the step with `Fault.invalidEffect`. `ensures` is checked only when `decide` accepts, on the records right after the command's events are applied and before the own commands and queries they start run; a broken rule faults the step with `Fault.ensures`. `callers` names the outside callers that may send it and whether the service sends it itself (`outside`, `own` or `outside_and_own`); only a command whose callers include `Own` goes to `send_command`. The service that lists it owns it.",
      tvars := ["records", "event", "caller", "input", "rejection", "reach"], dataArgs := true, needsEq := [2],
      params := [l "name" .str, l "callers" (.dsl .callers [param 2, param 5]), l "accepts" (.list (.dsl .rule [param 3])),
        l "decide" (kept (.fn [.commandContext a (param 2) (param 3)] (.result (.list b) (param 4)))),
        l "ensures" (.list (.dsl .rule [.after a (param 2) (param 3)]))],
      ret := .dsl .command [a, b, param 2, param 3, param 4, param 5] }
  | .query =>
    { name := "query", doc := "A query, named by a string literal: it answers from the records, writes nothing and makes no ids, so `resolve` sees no source of fresh ids. `callers` works as a command's does, with `send_query`. The service that lists it owns it.",
      tvars := ["records", "caller", "input", "output", "reach"], dataArgs := true, needsEq := [1],
      params := [l "name" .str, l "callers" (.dsl .callers [b, param 4]), l "accepts" (.list (.dsl .rule [param 2])),
        l "resolve" (kept (.fn [.queryContext a b (param 2)] (param 3)))],
      ret := .dsl .query [a, b, param 2, param 3, param 4] }
  | .outside =>
    { name := "outside", doc := "Callers: `first` and each of `others`, and not `Own`.",
      tvars := ["caller"], dataArgs := true,
      params := [p "first" a, p "others" (.list a)], ret := .dsl .callers [a, Ty.outsideOnly] }
  | .own =>
    { name := "own", doc := "Callers: `Own` alone, so only the service's own `send_command` or `send_query` runs it.",
      tvars := ["caller"], params := [], ret := .dsl .callers [a, Ty.sendable] }
  | .outsideAndOwn =>
    { name := "outside_and_own", doc := "Callers: `first` and each of `others`, and `Own`.",
      tvars := ["caller"], dataArgs := true,
      params := [p "first" a, p "others" (.list a)], ret := .dsl .callers [a, Ty.sendable] }
  | .machine =>
    { name := "machine",
      doc := "A machine: after each event a step applies, the keys `instances` gives, each once, are its live instances. A key that appears starts an instance at `initial`, and so does a key that comes back after it left; every other live instance reacts to the event with `on`, `Stay` or `Enter`. A timer's firing applies no event, so it runs no `on`. `timers` says whether instances wait for timers: `no_timers()` or `timers(due:, firing:)`. Each entry into a state, the start and a timer's firing included, runs `effect` once, and the effects it returns start in list order; `Stay` runs nothing, and `Enter` of the current state runs it again. `invariants` hold for every live instance, checked with the service's. The engine runs a machine's instances in the order of their keys, which decides the order their effects start in; the solver must encode that order, so the key type is Int, String, Date, Id, Bool, an enumeration, or a tuple or one-variant record of these, and check reports any other as `Illegal.machineKey`.",
      tvars := ["records", "event", "key", "state"], dataArgs := true, needsEq := [2],
      params := [l "name" .str, l "instances" (kept (.fn [a] (.bag (param 2)))), l "initial" (param 3),
        l "on" (kept (.fn [.machineContext a (param 2) (param 3), b] (.next (param 3)))),
        l "timers" (.dsl .timers [a, param 2, param 3]),
        l "effect" (keptEffects (.fn [.machineContext a (param 2) (param 3)] (.list (.dsl .effect [b])))),
        l "invariants" (.list (.dsl .rule [.machineContext a (param 2) (param 3)]))],
      ret := .dsl .machine [a, b, param 2, param 3] }
  | .anyMachine =>
    { name := "any_machine",
      doc := "The machine with its key and state types erased, for a service's list of machines, whose keys and states differ.",
      tvars := ["records", "event", "key", "state"], dataArgs := true,
      params := [p "machine" (.dsl .machine [a, b, param 2, param 3])], ret := .dsl .anyMachine [a, b] }
  | .timers =>
    { name := "timers",
      doc := "A machine's instances wait for timers: `due` gives the `Timer` an instance waits for, read off its state and the records, and `firing` states how late after its deadline the timer fires (`late_by_at_most` or `no_bound`): no real scheduler fires on time, so the spec says what its implementation meets. `due` sees no time, so a deadline is a time the records keep, which `apply` writes.",
      tvars := ["key", "state", "records"], dataArgs := true,
      params := [l "due" (kept (.fn [.timerContext (param 2) a b] (.option (.timer b)))), l "firing" (.dsl .firing [])],
      ret := .dsl .timers [param 2, a, b] }
  | .noTimers =>
    { name := "no_timers",
      doc := "A machine's instances wait for no timer, so no clock line names them and the machine states no firing bound.",
      tvars := ["key", "state", "records"], dataArgs := true,
      params := [], ret := .dsl .timers [param 2, a, b] }
  | .lateByAtMost =>
    { name := "late_by_at_most",
      doc := "A machine's timers each fire at most `bound` after their deadline: no clock line moves time past a waiting timer's deadline plus `bound` without firing it, and a clock line that keeps the time may still fire it. Every verdict of prove, explore and search speaks only of runs that keep the bound, and verify reads a log that breaks it as differing from the spec.",
      tvars := [], params := [l "bound" .span], ret := .dsl .firing [] }
  | .noBound =>
    { name := "no_bound",
      doc := "A machine's timers may fire any time after their deadline: a clock line may move time past a waiting timer's deadline without firing it, so a response or invariant that needs the timer to fire by some time is violated.",
      tvars := [], params := [], ret := .dsl .firing [] }
  | .reaction =>
    { name := "reaction", doc := "A reaction: effects for each event, without state of its own. `react` runs once for each event a step applies, and the effects it returns start in list order.",
      tvars := ["records", "event"], dataArgs := true,
      params := [l "name" .str, l "react" (keptEffects (.fn [.reactionContext a, b] (.list (.dsl .effect [b]))))],
      ret := .dsl .reaction [a, b] }
  | .external =>
    { name := "external",
      doc := "An external service: the commands, queries and sources it declares. `owner` is a value of the external's owner type, a custom type of the spec's own that is no other external's owner type and no service's records type, such as `pub type Gateway { Gateway }`. Each of its handles carries that type, so its list takes no other owner's.",
      tvars := ["owner"], dataArgs := true,
      params := [l "owner" a, l "name" .str, l "declarations" (.list (.dsl .declared [a, outside, outside]))],
      ret := .dsl .external [] }
  | .externalCommand =>
    { name := "external_command", doc := "A command of an external, named by a string literal. The external whose owner type it carries lists it; check requires one to, and refuses the handle where an external of another owner type lists a command of its name and types.",
      tvars := ["input", "output", "rejection", "owner"], dataArgs := true,
      params := [l "name" .str], ret := .dsl .externalCommand [param 3, a, b, param 2] }
  | .externalQuery =>
    { name := "external_query",
      doc := "A query of an external, named by a string literal; `ensures` says what its answers satisfy, as a function of the input and the answer. The external whose owner type it carries lists it; check requires one to, and refuses the handle where an external of another owner type lists a query of its name and types.",
      tvars := ["input", "output", "owner"], dataArgs := true,
      params := [l "name" .str, l "ensures" (kept (.fn [a, b] .bool))],
      ret := .dsl .externalQuery [param 2, a, b] }
  | .source =>
    { name := "source", doc := "Events named by the string literal `name`, of the service or external that declares the source, whose owner type it carries: a service's records type or an external's owner type. check refuses the handle where a service or external of another owner type declares a source of its name and event type. Define a service's source in the module that defines its records, beside the event types the source carries, and the service's own event type, which wraps the events it subscribes to, and `apply` in another module: a subscriber then imports only that module, and services that subscribe to each other import no cycle. The declaration gives subscribers only a name and an event type; tazuna does not check the declarer's own events against it.",
      tvars := ["event", "owner"], dataArgs := true,
      params := [l "name" .str], ret := .dsl .source [b, a] }
  | .declareCommand =>
    { name := "declare_command", doc := "The command, for the declarations of the service that owns it. A value set names it with `command_input`.",
      tvars := ["records", "event", "caller", "input", "rejection", "reach"], dataArgs := true,
      params := [p "command" (.dsl .command [a, b, param 2, param 3, param 4, param 5])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareQuery =>
    { name := "declare_query", doc := "The query, for the declarations of the service that owns it. A value set names it with `query_input`.",
      tvars := ["records", "event", "caller", "input", "output", "reach"], dataArgs := true,
      params := [p "query" (.dsl .query [a, param 2, param 3, param 4, param 5])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareSource =>
    { name := "declare_source", doc := "The source, for the declarations of the service or external that owns it. A value set of a subscriber names it with `source_input`.",
      tvars := ["owner", "event", "caller", "source"],
      params := [p "source" (.dsl .source [a, param 3])],
      ret := .dsl .declared [a, b, param 2] }
  | .declareExternalCommand =>
    { name := "declare_external_command", doc := "The command, for the declarations of the external that owns it. A value set of a service that asks it names it with `external_command_input`.",
      tvars := ["input", "output", "rejection", "owner"], dataArgs := true,
      params := [p "command" (.dsl .externalCommand [param 3, a, b, param 2])],
      ret := .dsl .declared [param 3, outside, outside] }
  | .declareExternalQuery =>
    { name := "declare_external_query", doc := "The query, for the declarations of the external that owns it. A value set of a service that asks it names it with `external_query_input`.",
      tvars := ["input", "output", "owner"], dataArgs := true,
      params := [p "query" (.dsl .externalQuery [param 2, a, b])],
      ret := .dsl .declared [param 2, outside, outside] }
  | .requestCommand =>
    { name := "request_command",
      doc := "An effect: the request to an external's command, and the events its answer becomes. The request waits as pending until an answer names it, at any later step, in any order among the pending requests, or never; the answer's step applies the events `on_answer` gives, and their cascade follows.",
      tvars := ["event", "input", "output", "rejection", "owner"], dataArgs := true,
      params := [l "command" (.dsl .externalCommand [param 4, b, param 2, param 3]), l "input" b,
        l "on_answer" (kept (.fn [.result (param 2) (param 3)] (.list a)))],
      ret := .dsl .effect [a] }
  | .requestQuery =>
    { name := "request_query",
      doc := "An effect: the request to an external's query, and the events its answer becomes. It waits for its answer as `request_command`'s does. An answer that breaks the query's `ensures` is refused, and the request stays pending.",
      tvars := ["event", "input", "output", "owner"], dataArgs := true,
      params := [l "query" (.dsl .externalQuery [param 3, b, param 2]), l "input" b,
        l "on_answer" (kept (.fn [param 2] (.list a)))],
      ret := .dsl .effect [a] }
  | .sendCommand =>
    { name := "send_command",
      doc := "An effect: the service runs its own command within the same step, as `Own`, as one of the step's cascade; `on_answer` gets Ok(Nil) once the command's events are applied, or its rejection, and the step applies the events it gives.",
      tvars := ["records", "event", "caller", "input", "rejection"], dataArgs := true, needsEq := [3],
      params := [l "command" (.dsl .command [a, b, param 2, param 3, param 4, Ty.sendable]),
        l "input" (param 3), l "on_answer" (kept (.fn [.result Ty.nil (param 4)] (.list b)))],
      ret := .dsl .effect [b] }
  | .sendQuery =>
    { name := "send_query", doc := "An effect: the service runs its own query within the same step, as `Own`, as one of the step's cascade, and applies the events `on_answer` makes of the answer.",
      tvars := ["records", "event", "caller", "input", "output"], dataArgs := true, needsEq := [3],
      params := [l "query" (.dsl .query [a, param 2, param 3, param 4, Ty.sendable]),
        l "input" (param 3), l "on_answer" (kept (.fn [param 4] (.list b)))],
      ret := .dsl .effect [b] }
  | .subscribe =>
    { name := "subscribe", doc := "Receives the events of another service's or an external's source as this service's events. tazuna checks each service alone, so an event may hold any value of the source's type: nothing ties it to what the source's owner does.",
      tvars := ["event", "source", "owner"], dataArgs := true,
      params := [l "to" (.dsl .source [param 2, b]), l "wrap" (kept (.fn [b] a))], ret := .dsl .subscription [a] }
  | .model =>
    { name := "model",
      doc := "A model: the scope prove, explore and search check each service of the root module's `spec()` in, and the solver's resource limit per question, z3's deterministic `rlimit`, with which one z3 version decides the same answers on every machine; a question z3 cannot decide within it gets `Undecided.unknown`. A model function is a function of the root module that takes nothing and returns a `Model`; `--model <name>` picks one, and with a single one it is the one. Each line whose verdict rests on the scope names the model and the values it rests on. `budgets` bounds measures of what a run spends, each at most once: prove, explore and search print one Budget line for each measure they take (`questions`, `script_bytes`, `largest_script_bytes` and `undecided`; explore and search also `states` and `transitions`), and a measure over its budget fails the run. An empty list sets none. `tries` is verify's limit, as `resource_limit` is the solver's: at most this many tries `verify` makes on one trace to bind its names to the spec's ids, a try deciding one id where a line needs it, and a trace it cannot read within them gets `Undecided.tryLimit`. It is no budget: running out fails no run and prints no Budget line. verify reads the model for it alone.",
      tvars := [],
      params := [l "resource_limit" .int, l "tries" .int, l "budgets" (.list (.dsl .budget [])), l "scopes" (.list (.dsl .scope []))],
      ret := .dsl .model [] }
  | .scope =>
    { name := "scope",
      doc := "How far prove, explore and search look in `service`: the most items of each collection they consider (`bounds`), what `explore` covers (`explore`), and how far `search` runs (`search`).",
      tvars := ["records"], dataArgs := true,
      params := [l "service" (.dsl .service [a]), l "bounds" (.dsl .bounds [a]), l "explore" (.dsl .explore [a]),
        l "search" (.dsl .search [])],
      ret := .dsl .scope [] }
  | .bounds =>
    { name := "bounds",
      doc := "The most items of each collection in a scope's service that prove and search consider: `at_most` items in every bag, list and table of the records, values and inputs, each machine's table of instances and the pending requests, except a collection one of `except` names (`bound`). A step that would go past one is neither cut nor a violation: the verdicts of prove and search speak only of steps that stay within the bounds, and each line that rests on them names every bound a step can go past, a machine's table by the machine. explore checks a step into a state past them but keeps no such state.",
      tvars := ["records"], dataArgs := true,
      params := [l "at_most" .int, l "except" (.list (.dsl .bound [a]))],
      ret := .dsl .bounds [a] }
  | .explore =>
    { name := "explore",
      doc := "What `explore` covers in a scope's service. It stops after `depth` inputs or once it keeps `states` states; neither fails the run, and each explore line's coverage says which stopped it. A time an input carries takes the state's time and each instant the state holds, its timers' deadlines included, each moved forward and back by each duration the spec writes and each of `waits`, with the millisecond before and after. A clock line goes to each instant the state holds, moved so, and to the state's time plus each of `waits`, with the millisecond before and after, naming no timer or each timer due then; so `waits` moves the clock from the state's time to where no instant the state holds lies. A list, bag or table an input carries holds at most `items_at_most` items, and an input kind's Int, String, Date and Id fields take the values `values` says.",
      tvars := ["records"], dataArgs := true,
      params := [l "depth" .int, l "states" .int, l "items_at_most" .int, l "waits" (.list .span),
        l "values" (.list (.dsl .values [a]))],
      ret := .dsl .explore [a] }
  | .search =>
    { name := "search", doc := "What `search` covers in a scope's service: it unrolls runs of up to `steps` inputs, at least 1.",
      tvars := [], params := [l "steps" .int], ret := .dsl .search [] }
  | .values =>
    { name := "values",
      doc := "The values `explore` tries for an input of the kind `of` besides its fields' boundaries, one entry per leaf type in `try`: every Int field of the input takes the Ints, every String field the Strings, and every Date field the Dates. A field's boundaries are the values on both sides of each literal the kind's `accepts`, a command's `decide`, or a function they call compares the field with, such as 10 and 11 for `line.quantity <= 10`, so `try` lists no value at a limit the spec writes. A Duration field takes the Ints as milliseconds. An Id field takes the ids the service's out lines showed, the outside ids the state holds and those the spec names, and as many others as `outside_ids` says. Each explore line lists every field's values by source under `values`; a kind tries no input that holds a field with no value, nor an outside id the spec does not name without `outside_ids`, and each explore line lists such fields under `untried`.",
      tvars := ["records"], dataArgs := true,
      params := [l "of" (.dsl .inputKind [a]), l "try" (.list (.dsl .domain []))],
      ret := .dsl .values [a] }
  | .commandInput =>
    { name := "command_input", doc := "The input kind of the command, which the scope's service declares.",
      tvars := ["records", "event", "caller", "input", "rejection", "reach"], dataArgs := true,
      params := [p "command" (.dsl .command [a, b, param 2, param 3, param 4, param 5])], ret := .dsl .inputKind [a] }
  | .queryInput =>
    { name := "query_input", doc := "The input kind of the query, which the scope's service declares.",
      tvars := ["records", "caller", "input", "output", "reach"], dataArgs := true,
      params := [p "query" (.dsl .query [a, b, param 2, param 3, param 4])], ret := .dsl .inputKind [a] }
  | .sourceInput =>
    { name := "source_input", doc := "The input kind of the events of the source, which the scope's service subscribes to; check requires it to.",
      tvars := ["records", "event", "owner"], dataArgs := true,
      params := [p "source" (.dsl .source [param 2, b])], ret := .dsl .inputKind [a] }
  | .externalCommandInput =>
    { name := "external_command_input", doc := "The input kind of the answers to the external's command, which the scope's service asks; check requires it to.",
      tvars := ["records", "input", "output", "rejection", "owner"], dataArgs := true,
      params := [p "command" (.dsl .externalCommand [param 4, b, param 2, param 3])], ret := .dsl .inputKind [a] }
  | .externalQueryInput =>
    { name := "external_query_input", doc := "The input kind of the answers to the external's query, which the scope's service asks; check requires it to.",
      tvars := ["records", "input", "output", "owner"], dataArgs := true,
      params := [p "query" (.dsl .externalQuery [param 3, b, param 2])], ret := .dsl .inputKind [a] }
  | .ints => ⟨"ints", "The Ints `values` tries.", [], [p "values" (.list .int)], .dsl .domain [], [], false⟩
  | .strings => ⟨"strings", "The Strings `values` tries.", [], [p "values" (.list .str)], .dsl .domain [], [], false⟩
  | .dates => ⟨"dates", "The Dates `values` tries.", [], [p "values" (.list (.point .day))], .dsl .domain [], [], false⟩
  | .outsideIds =>
    ⟨"outside_ids", "How many outside ids the spec does not name `values` tries in each Id field, the same ones from every state: explore names them `0`, `1`, and so on, skipping the names the spec gives `outside_id`.", [], [p "count" .int], .dsl .domain [], [], false⟩
  | .budgetQuestions =>
    ⟨"questions", "A budget: at most this many scripts the run's questions send the solver, prove's included where explore and search run it first, each answer the answer cache keeps counted as sent, so the count is the same from an empty cache and a full one.", [], [l "at_most" .int], .dsl .budget [], [], false⟩
  | .budgetScriptBytes =>
    ⟨"script_bytes", "A budget: at most this many bytes in the scripts `questions` counts, together.", [], [l "at_most" .int], .dsl .budget [], [], false⟩
  | .budgetStates =>
    ⟨"states", "A budget: at most this many states `explore` keeps, over every service and depth together. A run over it fails, where a scope's explore `states` only stops explore in that service.", [], [l "at_most" .int], .dsl .budget [], [], false⟩
  | .budgetLargestScriptBytes =>
    ⟨"largest_script_bytes", "A budget: at most this many bytes in the largest one of the scripts `questions` counts.", [], [l "at_most" .int], .dsl .budget [], [], false⟩
  | .budgetTransitions =>
    ⟨"transitions", "A budget: at most this many transitions `explore` runs and checks, over every service together. A transition is one run of a step from a state on an input.", [], [l "at_most" .int], .dsl .budget [], [], false⟩
  | .budgetUndecided =>
    ⟨"undecided", "A budget: at most this many Undecided and Explore.inconclusive lines in the run: lines that leave a question the run asked with no verdict.", [], [l "at_most" .int], .dsl .budget [], [], false⟩
  | .bound =>
    { name := "bound",
      doc := "At most `at_most` items in the collection `of` at any time, in place of the `at_most` of the scope's `bounds`. It bounds what prove and search consider, as `bounds` says, and states no rule of the service: a cap the service keeps is a rule in `accepts`, `decide` or `invariants`.",
      tvars := ["records"], dataArgs := true,
      params := [l "of" (.dsl .collection [a]), l "at_most" .int], ret := .dsl .bound [a] }
  | .tableField =>
    { name := "table_field", doc := "The table field of the records that the function reads, written `fn(r) { r.field }`.",
      tvars := ["records", "k", "v"], dataArgs := true,
      params := [p "field" (kept (.fn [a] (.table b (param 2))))], ret := .dsl .collection [a] }
  | .bagField =>
    { name := "bag_field", doc := "The bag field of the records that the function reads, written `fn(r) { r.field }`.",
      tvars := ["records", "item"], dataArgs := true,
      params := [p "field" (kept (.fn [a] (.bag b)))], ret := .dsl .collection [a] }
  | .listField =>
    { name := "list_field", doc := "The list field of the records that the function reads, written `fn(r) { r.field }`.",
      tvars := ["records", "item"], dataArgs := true,
      params := [p "field" (kept (.fn [a] (.list b)))], ret := .dsl .collection [a] }
  | .machineInstances =>
    { name := "machine_instances", doc := "The machine's table of instances, one per key its `instances` gives; check requires the scope's service to have the machine.",
      tvars := ["records", "event", "key", "state"], dataArgs := true,
      params := [p "machine" (.dsl .machine [a, b, param 2, param 3])], ret := .dsl .collection [a] }
  | .response =>
    { name := "response",
      doc := "After each event `trigger` satisfying `after`, an event satisfying `then(trigger, event)` within the duration `within`, the deadline included: an answer exactly `within` after the trigger is in time, one a millisecond later is not. A response that does not tie the two ignores `trigger`. `deadline` reads the deadline the records keep for a trigger while it waits for its answer, and none once it waits no more. An event satisfying `then` in the trigger's own step answers it, so a trigger its step answers needs no deadline, and a response always answered so can give none. prove checks each step against it: a trigger the step does not answer has a deadline within `within` after it, a waiting deadline ends or moves later only with its answer, and a clock line passes no waiting deadline. Together these hold the response on runs of any length.",
      tvars := ["records", "event"], dataArgs := true,
      params := [l "name" .str, l "after" (kept (.fn [b] .bool)), l "then" (kept (.fn [b, b] .bool)), l "within" .span,
        l "deadline" (kept (.fn [a, b] (.option (.point .ms))))],
      ret := .dsl .response [a, b] }
  | .scenario =>
    { name := "scenario",
      doc := "A scenario of the service that lists it: its steps, at least one, run from the initial records at time 0, and `test` compares the trace, each step's in line and then its out lines (its answer, the events it applied and the requests it sent), with snapshots/<service>/<name>.jsonl. A step that faults ends the scenario, and `test` prints the fault.",
      tvars := ["records", "event", "caller"], dataArgs := true,
      params := [l "name" .str, l "steps" (.list (.dsl .step [a, b, param 2]))],
      ret := .dsl .scenario [a, b, param 2] }
  | .stepCommand =>
    { name := "step_command", doc := "A step: the caller sends the command.",
      tvars := ["records", "event", "caller", "input", "rejection", "reach"], dataArgs := true,
      params := [l "command" (.dsl .command [a, b, param 2, param 3, param 4, param 5]), l "caller" (param 2),
        l "input" (param 3)],
      ret := .dsl .step [a, b, param 2] }
  | .stepCommandThen =>
    { name := "step_command_then",
      doc := "A step: the caller sends the command, and `then` gives the steps after it. `then` receives the source of the command's new ids, so `fresh(source, label)` is the id the command made with `fresh(ctx.fresh, label)`; written with `use`, the source is a variable gleam checks.",
      tvars := ["records", "event", "caller", "input", "rejection", "reach"], dataArgs := true,
      params := [l "command" (.dsl .command [a, b, param 2, param 3, param 4, param 5]), l "caller" (param 2),
        l "input" (param 3), l "then" (.fn [.dsl .fresh []] (.list (.dsl .step [a, b, param 2])))],
      ret := .dsl .step [a, b, param 2] }
  | .stepQuery =>
    { name := "step_query", doc := "A step: the caller sends the query. The scenario states no expected answer: `test` checks the answer as a line of the trace it compares with the snapshot.",
      tvars := ["records", "event", "caller", "input", "output", "reach"], dataArgs := true,
      params := [l "query" (.dsl .query [a, param 2, param 3, param 4, param 5]), l "caller" (param 2), l "input" (param 3)],
      ret := .dsl .step [a, b, param 2] }
  | .stepWait =>
    { name := "step_wait", doc := "A step: time moves on by the duration. No timer fires: `step_timer` fires one. A wait past a waiting timer's deadline plus its machine's `late_by_at_most` bound: `test` reports the step as `Test.badStep`.",
      tvars := ["records", "event", "caller"], dataArgs := true,
      params := [⟨some "for", "duration", .span⟩], ret := .dsl .step [a, b, param 2] }
  | .stepTimer =>
    { name := "step_timer",
      doc := "A step: a clock line at the scenario's time fires the timer of the machine's instance whose key is `key`. A timer not due then: `test` reports the step as `Test.badStep`.",
      tvars := ["records", "event", "caller", "key", "state"], dataArgs := true,
      params := [l "machine" (.dsl .machine [a, b, param 3, param 4]), l "key" (param 3)], ret := .dsl .step [a, b, param 2] }
  | .stepAnswerCommand =>
    { name := "step_answer_command",
      doc := "A step: the external answers the one pending request to `command` that `requester` sent. Where no pending request or more than one matches, `test` reports the step as `Test.badStep`.",
      tvars := ["records", "event", "caller", "input", "output", "rejection", "owner"], dataArgs := true,
      params := [l "command" (.dsl .externalCommand [param 6, param 3, param 4, param 5]), l "requester" (.dsl .requester []),
        l "with" (.result (param 4) (param 5))],
      ret := .dsl .step [a, b, param 2] }
  | .stepAnswerQuery =>
    { name := "step_answer_query",
      doc := "A step: the external answers the one pending request to `query` that `requester` sent, matched as `step_answer_command` matches.",
      tvars := ["records", "event", "caller", "input", "output", "owner"], dataArgs := true,
      params := [l "query" (.dsl .externalQuery [param 5, param 3, param 4]), l "requester" (.dsl .requester []),
        l "with" (param 4)],
      ret := .dsl .step [a, b, param 2] }
  | .stepEvent =>
    { name := "step_event", doc := "A step: the service receives an event of a source it subscribes to.",
      tvars := ["records", "event", "caller", "source", "owner"], dataArgs := true,
      params := [l "source" (.dsl .source [param 4, param 3]), l "value" (param 3)],
      ret := .dsl .step [a, b, param 2] }
  | .fromMachine =>
    { name := "from_machine", doc := "The instance of the machine whose key is `key`, as the requester of a request its `effect` sent to an external.",
      tvars := ["records", "event", "key", "state"], dataArgs := true,
      params := [l "machine" (.dsl .machine [a, b, param 2, param 3]), l "key" (param 2)], ret := .dsl .requester [] }
  | .fromReaction =>
    { name := "from_reaction", doc := "The reaction, as the requester of a request its `react` sent to an external.",
      tvars := ["records", "event"], dataArgs := true,
      params := [l "reaction" (.dsl .reaction [a, b])], ret := .dsl .requester [] }
  | .fresh =>
    { name := "fresh", doc := "The new id that `label` names in this run of the command, such as `fresh(ctx.fresh, \"order\")`: ids from different runs of commands, own ones included, or from different labels differ, and one label is one id however often the run writes it. check requires each label to be a string literal written in one `fresh` call: a spec that needs the id in several places, such as `decide`, `ensures` and a scenario, calls one function that holds that call.",
      tvars := [], params := [p "source" (.dsl .fresh []), p "label" .str], ret := .id }
  | .outsideId =>
    { name := "outside_id",
      doc := "The id from outside the service named `name`, as a trace writes it: one name is one id, and no id a step makes fresh is one. A scenario step names with it an id a caller or another service brings.",
      tvars := [], params := [p "name" .str], ret := .id }


def ty (p : Prim) : Ty := .fn (p.sig.params.map (·.ty)) p.sig.ret

def labels (p : Prim) : List (Option String) := p.sig.params.map (·.label)

def ok (p : Prim) (args : List Ty) : Bool :=
  if h : args.length = p.sig.tvars.length then
    p.sig.needsEq.all (fun k => (args[k.val]'(by have := k.isLt; omega)).comparable) &&
      (!p.sig.dataArgs || args.all Ty.isData)
  else false

theorem ok_iff {p : Prim} {args : List Ty} : p.ok args = true ↔
    ∃ hl : args.length = p.sig.tvars.length,
      (∀ k ∈ p.sig.needsEq, (args[k.val]'(by have := k.isLt; omega)).comparable = true) ∧
      (p.sig.dataArgs = true → ∀ t ∈ args, t.isData = true) := by
  unfold ok
  split
  · rename_i hl
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hl, h1, fun hd => h2.resolve_left (by simp [hd])⟩
    · rintro ⟨_, h1, h2⟩
      refine ⟨h1, ?_⟩
      cases hd : p.sig.dataArgs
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
  | .require | .rule | .spec | .service | .anyService | .command | .query | .outside | .own | .outsideAndOwn | .machine | .anyMachine | .timers | .noTimers
  | .lateByAtMost | .noBound | .reaction
  | .external | .externalCommand | .externalQuery | .source | .declareCommand | .declareQuery | .declareSource
  | .declareExternalCommand | .declareExternalQuery | .requestCommand | .requestQuery | .sendCommand | .sendQuery
  | .subscribe | .model | .scope | .bounds | .explore | .search | .values | .commandInput | .queryInput | .sourceInput | .externalCommandInput
  | .externalQueryInput | .ints | .strings | .dates | .outsideIds | .budgetQuestions
  | .budgetScriptBytes | .budgetLargestScriptBytes | .budgetStates | .budgetTransitions | .budgetUndecided | .bound | .tableField | .bagField | .listField | .machineInstances | .response | .scenario
  | .stepCommand | .stepQuery | .stepWait | .stepTimer | .stepAnswerCommand | .stepAnswerQuery | .stepEvent
  | .fromMachine | .fromReaction | .fresh | .outsideId | .stepCommandThen => .tazuna

def scenarioPart (p : Prim) : Bool := p.sig.ret.ofScenario


def global (p : Prim) : String := p.module.name ++ "." ++ p.sig.name

def byName? (name : String) : Option Prim := all.find? (·.global == name)

end Prim

def Ty.writable (n : Nat) (t : Ty) : Bool :=
  match _h : t.head with
  | .decl i args => i < prelude.length && args.attach.all fun ⟨u, _⟩ => Ty.writable n u
  | .tuple ts => ts.attach.all fun ⟨u, _⟩ => Ty.writable n u
  | .fn ps r => (ps.attach.all fun ⟨u, _⟩ => Ty.writable n u) && Ty.writable n r
  | .param k => k < n
  | .named _ args => args.attach.all fun ⟨u, _⟩ => Ty.writable n u
termination_by sizeOf t
decreasing_by all_goals exact Ty.sizeOf_head t _ (by simp_all [TyHead.parts])

#guard Prim.all.all fun p =>
  (p.sig.ret :: p.sig.params.map (·.ty)).all (Ty.writable p.sig.tvars.length)
#guard prelude.all fun d => d.variants.all fun v => v.fields.all fun f => f.ty.writable d.params.length

end Tazuna.Ir
