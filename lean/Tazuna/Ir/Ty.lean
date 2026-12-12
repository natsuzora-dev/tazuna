import Tazuna.Ir.Str
import Tazuna.Enum

namespace Tazuna.Ir

inductive Dsl where
  | spec | service | command | query | ownCommand | ownQuery | callers | machine | lateness | reaction | external
  | externalCommand | externalQuery | topic | declared | request | subscription
  | model | scope | values | valuesFor | budgets | bounds | bound | deadline | fresh | closure | requestClosure
  | anyService | timers | inputKind | explore | search | rule
deriving Repr, DecidableEq, Inhabited

enum_list Dsl

namespace Dsl

def decl : Dsl → String × List String × String
  | .spec => ("Spec", [], "The services a spec defines and the externals they talk to.")
  | .service => ("Service", ["data"],
      "A service: its data, the events that write it, and what it reacts to.")
  | .command => ("Command", ["data", "event", "caller", "payload", "rejection"],
      "A request from outside the service that may write the data through events.")
  | .query => ("Query", ["data", "caller", "payload", "result"],
      "A request from outside the service that returns a result from the data and writes nothing.")
  | .ownCommand => ("OwnCommand", ["data", "event", "payload", "rejection"],
      "A request that only the service itself makes, from a machine or a reaction, and that may write the data through events.")
  | .ownQuery => ("OwnQuery", ["data", "payload", "result"],
      "A request that only the service itself makes, from a machine or a reaction, and that returns a result from the data.")
  | .callers => ("Callers", ["caller"], "The outside callers that may make a command or query: `outside` makes one.")
  | .machine => ("Machine", ["data", "event"],
      "State kept per instance; an instance lives while its key is among the machine's instances.")
  | .lateness => ("Lateness", [],
      "How late a machine's timer may fire after its due time: a bound the spec states, or none.")
  | .reaction => ("Reaction", ["data", "event"], "Requests for each event, without state of its own.")
  | .external => ("External", [], "A service outside the spec, known by what it accepts and sends.")
  | .externalCommand => ("ExternalCommand", ["payload", "result", "rejection"], "A command an external accepts.")
  | .externalQuery => ("ExternalQuery", ["payload", "result"], "A query an external resolves.")
  | .topic => ("Topic", ["event"], "Events of one name that a service or an external sends.")
  | .declared => ("Declared", ["data", "event", "caller"],
      "A command, query or topic as its owner lists it: the service or external whose list holds it owns it. A service's carry its data, event and caller; an external's carry `External` three times, so neither list takes the other's.")
  | .request => ("Request", ["event"],
      "A request to an external or to a command or query of the same service; its response becomes events. A request to an external goes out at once; an own command or query waits its turn in the step's cascade.")
  | .subscription => ("Subscription", ["event"], "Another service's event, received as one of this service's.")
  | .model => ("Model", [],
      "The scope prove, explore and search check the root module's `spec()` in. The scope changes which answers they can give, never what the spec means.")
  | .scope => ("Scope", [], "How far prove, explore and search look in one service: the bounds of its collections, what explore covers, and how far search runs.")
  | .values => ("Values", [], "The values `explore` tries for an input's fields besides their boundaries, by leaf type.")
  | .valuesFor => ("ValuesFor", ["data"], "The values `explore` tries for one input kind of a service, in place of the scope's.")
  | .budgets => ("Budgets", [], "A model's limit on each measure a run spends.")
  | .bounds => ("Bounds", ["data"], "The most items each collection of a service's state and inputs holds in what prove and search consider.")
  | .bound => ("Bound", ["data"], "At most how many items one collection of a service's state holds at any time: a table, bag or list field of the data (`bound`) or a machine's table of instances (`instances_bound`).")
  | .deadline => ("Deadline", ["data", "event"], "After one event, another within a time, by a due time the data keeps.")
  | .fresh => ("Fresh", [], "Where a command's new ids come from.")
  | .closure => ("Closure", ["function"],
      "A function a structure value keeps: Gleam writes it as the function type; Lean keeps its source.")
  | .requestClosure => ("RequestClosure", ["function"],
      "A function a structure value keeps that takes values that hold no structure value and returns requests: Gleam writes it as the function type; Lean keeps its source.")
  | .anyService => ("AnyService", [],
      "A service with its data type erased, so that a spec lists services of different data types: `any_service` makes one.")
  | .timers => ("Timers", ["data", "key", "state"],
      "Whether a machine's instances wait for timers, and if they do, the timer each waits for and how late it fires: `timers` or `no_timers` makes one.")
  | .explore => ("Explore", ["data"], "What `explore` covers in one service: its caps, the advances of the clock it tries and the values of its inputs' fields.")
  | .search => ("Search", [], "What `search` covers in one service: the most inputs of a run it unrolls.")
  | .rule => ("Rule", ["subject"],
      "A named rule: `rule(name, holds)` makes one, and it holds of a subject where `holds` gives True.")
  | .inputKind => ("InputKind", ["data"],
      "A kind of input a service takes, as `values_for` names it: a command or query of its own, a topic it subscribes to, or an external command or query whose responses it receives.")

def name (k : Dsl) : String := (decl k).1

def kept : Dsl → Bool
  | .closure | .requestClosure => true
  | _ => false

theorem kept_cases {k : Dsl} (h : k.kept = true) : k = .closure ∨ k = .requestClosure := by
  cases k <;> simp_all [kept]

end Dsl

inductive TimeUnit where
  | day | ms
deriving Repr, DecidableEq, Inhabited

/-- A field of a variant: its label, which Gleam's record syntax gives and a positional field lacks, and its type. -/
structure Field (α : Type) where
  label : Option String
  ty : α
deriving Repr, Inhabited

/-- A variant of a custom type: its name and its fields. -/
structure Alt (α : Type) where
  name : String
  fields : List (Field α)
deriving Repr, Inhabited

/-- The types of the variant's fields, in order. -/
abbrev Alt.tys {α : Type} (a : Alt α) : List α := a.fields.map Field.ty

/-- The labels of the variant's fields, in order. -/
abbrev Alt.labels {α : Type} (a : Alt α) : List (Option String) := a.fields.map Field.label

inductive Ty where
  | int
  | str
  | bool
  | list (t : Ty)
  | tuple (ts : List Ty)
  | fn (ps : List Ty) (r : Ty)
  | adt (i : Nat) (args : List Ty) (variants : List (Alt Ty))
  | param (k : Nat)
  | bag (t : Ty)
  | table (k v : Ty)
  | point (u : TimeUnit)
  | span
  | id
  | dsl (k : Dsl) (args : List Ty)
deriving Inhabited

namespace Ty

mutual
def same : (a b : Ty) → Option (PLift (a = b))
  | .int, .int => some ⟨rfl⟩
  | .str, .str => some ⟨rfl⟩
  | .bool, .bool => some ⟨rfl⟩
  | .list a, .list b => (same a b).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | .tuple a, .tuple b => (sames a b).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | .fn a r, .fn b u => match sames a b, same r u with
    | some ⟨h⟩, some ⟨h'⟩ => some ⟨h ▸ h' ▸ rfl⟩
    | _, _ => none
  | .adt i a v, .adt j b w =>
    if hi : i = j then match sames a b, samess v w with
      | some ⟨h⟩, some ⟨h'⟩ => some ⟨hi ▸ h ▸ h' ▸ rfl⟩
      | _, _ => none
    else none
  | .param i, .param j => if h : i = j then some ⟨h ▸ rfl⟩ else none
  | .bag a, .bag b => (same a b).map fun ⟨h⟩ => ⟨h ▸ rfl⟩
  | .table k v, .table k' v' => match same k k', same v v' with
    | some ⟨h⟩, some ⟨h'⟩ => some ⟨h ▸ h' ▸ rfl⟩
    | _, _ => none
  | .point u, .point u' => if h : u = u' then some ⟨h ▸ rfl⟩ else none
  | .span, .span => some ⟨rfl⟩
  | .id, .id => some ⟨rfl⟩
  | .dsl k a, .dsl k' b =>
    if hk : k = k' then (sames a b).map fun ⟨h⟩ => ⟨hk ▸ h ▸ rfl⟩ else none
  | _, _ => none
def sames : (a b : List Ty) → Option (PLift (a = b))
  | [], [] => some ⟨rfl⟩
  | x :: xs, y :: ys => match same x y, sames xs ys with
    | some ⟨h⟩, some ⟨h'⟩ => some ⟨h ▸ h' ▸ rfl⟩
    | _, _ => none
  | _, _ => none
def samess : (a b : List (Alt Ty)) → Option (PLift (a = b))
  | [], [] => some ⟨rfl⟩
  | ⟨n, x⟩ :: xs, ⟨m, y⟩ :: ys =>
    if hn : n = m then match sameFields x y, samess xs ys with
      | some ⟨h⟩, some ⟨h'⟩ => some ⟨hn ▸ h ▸ h' ▸ rfl⟩
      | _, _ => none
    else none
  | _, _ => none
def sameFields : (a b : List (Field Ty)) → Option (PLift (a = b))
  | [], [] => some ⟨rfl⟩
  | ⟨l, x⟩ :: xs, ⟨k, y⟩ :: ys =>
    if hl : l = k then match same x y, sameFields xs ys with
      | some ⟨h⟩, some ⟨h'⟩ => some ⟨hl ▸ h ▸ h' ▸ rfl⟩
      | _, _ => none
    else none
  | _, _ => none
termination_by structural a => a
end

-- A parameter the arguments do not bind stays a parameter, as substitution leaves an unbound variable.
set_option linter.tazuna.silentDefault false in
mutual
def inst (args : List Ty) : Ty → Ty
  | .int => .int
  | .str => .str
  | .bool => .bool
  | .list t => .list (inst args t)
  | .tuple ts => .tuple (insts args ts)
  | .fn ps r => .fn (insts args ps) (inst args r)
  | .adt i ts vs => .adt i (insts args ts) (instss args vs)
  | .param k => args[k]?.getD (.param k)
  | .bag t => .bag (inst args t)
  | .table k v => .table (inst args k) (inst args v)
  | .point u => .point u
  | .span => .span
  | .id => .id
  | .dsl k ts => .dsl k (insts args ts)
def insts (args : List Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => inst args t :: insts args ts
def instss (args : List Ty) : List (Alt Ty) → List (Alt Ty)
  | [] => []
  | ⟨n, fs⟩ :: vs => ⟨n, instFields args fs⟩ :: instss args vs
def instFields (args : List Ty) : List (Field Ty) → List (Field Ty)
  | [] => []
  | ⟨l, t⟩ :: fs => ⟨l, inst args t⟩ :: instFields args fs
end

mutual
def comparable : Ty → Bool
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
  | .list t | .bag t => comparable t
  | .table k v => comparable k && comparable v
  | .tuple ts => comparables ts
  | .adt _ _ vs => comparabless vs
  | .fn .. => false
  | .dsl k _ => k == .fresh
def comparables : List Ty → Bool
  | [] => true
  | t :: ts => comparable t && comparables ts
def comparabless : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, fs⟩ :: vs => comparableFields fs && comparabless vs
def comparableFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: fs => comparable t && comparableFields fs
end

def isFn : Ty → Bool
  | .fn .. => true
  | _ => false

end Ty

structure TypeDecl where
  name : String
  params : List String
  variants : List (Alt Ty)
deriving Inhabited

/-- The atom Gleam's Erlang target names a variant by: the name in snake case, an underscore before each capital but
the first, as `HTTPError` becomes `h_t_t_p_error`. -/
def atomName (name : String) : String := String.ofList (go true name.toList)
where
  go : Bool → List Char → List Char
    | _, [] => []
    | first, c :: cs =>
      (if c.isUpper then (if first then [c.toLower] else ['_', c.toLower]) else [c]) ++ go false cs

namespace TypeDecl

def alts (d : TypeDecl) (args : List Ty) : List (Alt Ty) := Ty.instss args d.variants

def accessor (d : TypeDecl) (label : String) : Option (Nat × Ty) :=
  match d.variants with
  | [] => none
  | v :: _ => do
    let k ← v.fields.findIdx? (·.label == some label)
    let f ← v.fields[k]?
    if d.variants.all fun w => match w.fields[k]? with
        | some g => g.label == some label && (Ty.same g.ty f.ty).isSome
        | none => false
    then some (k, f.ty) else none

end TypeDecl

def Ty.nil : Ty := .adt 0 [] [⟨"Nil", []⟩]
def Ty.spec : Ty := .dsl .spec []
def Ty.pickError : Ty := .adt 3 [] [⟨"Empty", []⟩, ⟨"Tie", []⟩]
def Ty.result (a e : Ty) : Ty := .adt 1 [a, e] [⟨"Ok", [⟨none, a⟩]⟩, ⟨"Error", [⟨none, e⟩]⟩]
def Ty.option (a : Ty) : Ty := .adt 2 [a] [⟨"Some", [⟨none, a⟩]⟩, ⟨"None", []⟩]
def Ty.boolAlts : List (Alt Ty) := [⟨"True", []⟩, ⟨"False", []⟩]
def Ty.commandContext (d c i : Ty) : Ty := .adt 4 [d, c, i]
  [⟨"CommandContext", [⟨some "data", d⟩, ⟨some "caller", c⟩, ⟨some "payload", i⟩,
    ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩]
def Ty.ownCommandContext (d i : Ty) : Ty := .adt 11 [d, i]
  [⟨"OwnCommandContext", [⟨some "data", d⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩]
def Ty.next (s : Ty) : Ty := .adt 5 [s] [⟨"Stay", []⟩, ⟨"Enter", [⟨none, s⟩]⟩]
def Ty.timer (s : Ty) : Ty := .adt 6 [s] [⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", s⟩]⟩]
def Ty.machineContext (d k s : Ty) : Ty := .adt 7 [d, k, s]
  [⟨"MachineContext", [⟨some "data", d⟩, ⟨some "key", k⟩, ⟨some "state", s⟩, ⟨some "now", .point .ms⟩]⟩]
def Ty.reactionContext (d : Ty) : Ty := .adt 8 [d] [⟨"ReactionContext", [⟨some "data", d⟩, ⟨some "now", .point .ms⟩]⟩]
def Ty.queryContext (d c i : Ty) : Ty := .adt 9 [d, c, i]
  [⟨"QueryContext", [⟨some "data", d⟩, ⟨some "caller", c⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩]⟩]
def Ty.ownQueryContext (d i : Ty) : Ty := .adt 15 [d, i]
  [⟨"OwnQueryContext", [⟨some "data", d⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩]⟩]
def Ty.applyContext (d : Ty) : Ty := .adt 12 [d] [⟨"ApplyContext", [⟨some "data", d⟩, ⟨some "now", .point .ms⟩]⟩]
def Ty.timerContext (d k s : Ty) : Ty := .adt 13 [d, k, s]
  [⟨"TimerContext", [⟨some "data", d⟩, ⟨some "key", k⟩, ⟨some "state", s⟩]⟩]
def Ty.never : Ty := .adt 10 [] []
def Ty.rules : Ty := .list (.tuple [.str, .bool])
def Ty.ownAfter (d i : Ty) : Ty := .adt 16 [d, i]
  [⟨"OwnAfter", [⟨some "ctx", Ty.ownCommandContext d i⟩, ⟨some "data", d⟩]⟩]
def Ty.after (d c i : Ty) : Ty := .adt 17 [d, c, i]
  [⟨"After", [⟨some "ctx", Ty.commandContext d c i⟩, ⟨some "data", d⟩]⟩]

inductive PreludeTy where
  | nil | result | option | pickError | commandContext | next | timer | machineContext | reactionContext | queryContext | never
  | ownCommandContext | applyContext | timerContext | pendingEntry | ownQueryContext | ownAfter | after
deriving Repr, DecidableEq

enum_list PreludeTy

namespace PreludeTy

def decl : PreludeTy → TypeDecl
  | .nil =>
    { name := "Nil", params := [], variants := [⟨"Nil", []⟩] }
  | .result =>
    { name := "Result", params := ["a", "e"],
        variants := [⟨"Ok", [⟨none, .param 0⟩]⟩, ⟨"Error", [⟨none, .param 1⟩]⟩] }
  | .option =>
    { name := "gleam/option.Option", params := ["a"],
        variants := [⟨"Some", [⟨none, .param 0⟩]⟩, ⟨"None", []⟩] }
  | .pickError =>
    { name := "tazuna/bag.PickError", params := [], variants := [⟨"Empty", []⟩, ⟨"Tie", []⟩] }
  | .commandContext =>
    { name := "tazuna.CommandContext", params := ["data", "caller", "payload"],
        variants := [⟨"CommandContext", [⟨some "data", .param 0⟩, ⟨some "caller", .param 1⟩,
          ⟨some "payload", .param 2⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩] }
  | .next =>
    { name := "tazuna.Next", params := ["state"], variants := [⟨"Stay", []⟩, ⟨"Enter", [⟨none, .param 0⟩]⟩] }
  | .timer =>
    { name := "tazuna.Timer", params := ["state"],
        variants := [⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", .param 0⟩]⟩] }
  | .machineContext =>
    { name := "tazuna.MachineContext", params := ["data", "key", "state"],
        variants := [⟨"MachineContext", [⟨some "data", .param 0⟩, ⟨some "key", .param 1⟩, ⟨some "state", .param 2⟩,
          ⟨some "now", .point .ms⟩]⟩] }
  | .reactionContext =>
    { name := "tazuna.ReactionContext", params := ["data"],
        variants := [⟨"ReactionContext", [⟨some "data", .param 0⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .queryContext =>
    { name := "tazuna.QueryContext", params := ["data", "caller", "payload"],
        variants := [⟨"QueryContext", [⟨some "data", .param 0⟩, ⟨some "caller", .param 1⟩,
          ⟨some "payload", .param 2⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .never =>
    { name := "tazuna.Never", params := [], variants := [] }
  | .ownCommandContext =>
    { name := "tazuna.OwnCommandContext", params := ["data", "payload"],
        variants := [⟨"OwnCommandContext", [⟨some "data", .param 0⟩, ⟨some "payload", .param 1⟩, ⟨some "now", .point .ms⟩,
          ⟨some "fresh", .dsl .fresh []⟩]⟩] }
  | .applyContext =>
    { name := "tazuna.ApplyContext", params := ["data"],
        variants := [⟨"ApplyContext", [⟨some "data", .param 0⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .timerContext =>
    { name := "tazuna.TimerContext", params := ["data", "key", "state"],
        variants := [⟨"TimerContext", [⟨some "data", .param 0⟩, ⟨some "key", .param 1⟩, ⟨some "state", .param 2⟩]⟩] }
  -- A service's pending requests: each `Ty.adt` of it carries its variants, one per request shape. No module exports
  -- it, so no spec names it.
  | .pendingEntry =>
    { name := "tazuna/internal.PendingEntry", params := [], variants := [] }
  | .ownQueryContext =>
    { name := "tazuna.OwnQueryContext", params := ["data", "payload"],
        variants := [⟨"OwnQueryContext", [⟨some "data", .param 0⟩, ⟨some "payload", .param 1⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .ownAfter =>
    { name := "tazuna.OwnAfter", params := ["data", "payload"],
        variants := [⟨"OwnAfter", [⟨some "ctx", Ty.ownCommandContext (.param 0) (.param 1)⟩, ⟨some "data", .param 0⟩]⟩] }
  | .after =>
    { name := "tazuna.After", params := ["data", "caller", "payload"],
        variants := [⟨"After", [⟨some "ctx", Ty.commandContext (.param 0) (.param 1) (.param 2)⟩,
          ⟨some "data", .param 0⟩]⟩] }

def index (p : PreludeTy) : Nat := p.ctorIdx

def nowField (p : PreludeTy) : Option Nat :=
  match p.decl.variants with
  | [v] => v.fields.findIdx? (·.label == some "now")
  | _ => none

end PreludeTy

def prelude : List TypeDecl := PreludeTy.all.map PreludeTy.decl


abbrev UserDecl (i : Nat) : Prop := prelude.length ≤ i

theorem UserDecl.ge {i : Nat} (h : UserDecl i) : 18 ≤ i := h

def Ty.ofModel : Ty → Bool
  | .fn _ r => r.ofModel
  | .dsl k _ => k == .model || k == .scope || k == .values || k == .budgets
  | _ => false

mutual
/-- Whether no value of the type is a structure value: the type holds no `tazuna` type but `Fresh`. A function type
is structure-free when its parameters and its result are. -/
def Ty.isStructureFree : Ty → Bool
  | .list t | .bag t => Ty.isStructureFree t
  | .tuple ts => Ty.isStructureFrees ts
  | .fn ps r => Ty.isStructureFrees ps && Ty.isStructureFree r
  | .adt _ _ vs => Ty.isStructureFreess vs
  | .table k v => Ty.isStructureFree k && Ty.isStructureFree v
  | .dsl k _ => k == .fresh
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def Ty.isStructureFrees : List Ty → Bool
  | [] => true
  | t :: ts => Ty.isStructureFree t && Ty.isStructureFrees ts
def Ty.isStructureFreess : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, fs⟩ :: vs => Ty.isStructureFreeFields fs && Ty.isStructureFreess vs
def Ty.isStructureFreeFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: fs => Ty.isStructureFree t && Ty.isStructureFreeFields fs
end

mutual
def Ty.holdsFn : Ty → Bool
  | .fn .. => true
  | .list t | .bag t => Ty.holdsFn t
  | .tuple ts => Ty.holdsFns ts
  | .adt _ _ vs => Ty.holdsFnss vs
  | .table k v => Ty.holdsFn k || Ty.holdsFn v
  | .dsl .. | .int | .str | .bool | .param _ | .point _ | .span | .id => false
def Ty.holdsFns : List Ty → Bool
  | [] => false
  | t :: ts => Ty.holdsFn t || Ty.holdsFns ts
def Ty.holdsFnss : List (Alt Ty) → Bool
  | [] => false
  | ⟨_, fs⟩ :: vs => Ty.holdsFnFields fs || Ty.holdsFnss vs
def Ty.holdsFnFields : List (Field Ty) → Bool
  | [] => false
  | ⟨_, t⟩ :: fs => Ty.holdsFn t || Ty.holdsFnFields fs
end


def Ty.ofPrelude (p : PreludeTy) (args : List Ty) : Ty := .adt p.index args (p.decl.alts args)

example : Ty.ofPrelude .nil [] = Ty.nil := rfl
example (a e : Ty) : Ty.ofPrelude .result [a, e] = Ty.result a e := rfl
example (a : Ty) : Ty.ofPrelude .option [a] = Ty.option a := rfl
example : Ty.ofPrelude .pickError [] = Ty.pickError := rfl
example (d i c : Ty) : Ty.ofPrelude .commandContext [d, c, i] = Ty.commandContext d c i := rfl
example (s : Ty) : Ty.ofPrelude .next [s] = Ty.next s := rfl
example (s : Ty) : Ty.ofPrelude .timer [s] = Ty.timer s := rfl
example (k s d : Ty) : Ty.ofPrelude .machineContext [d, k, s] = Ty.machineContext d k s := rfl
example (d : Ty) : Ty.ofPrelude .reactionContext [d] = Ty.reactionContext d := rfl
example (d i c : Ty) : Ty.ofPrelude .queryContext [d, c, i] = Ty.queryContext d c i := rfl
example : Ty.ofPrelude .never [] = Ty.never := rfl
example (d i : Ty) : Ty.ofPrelude .ownCommandContext [d, i] = Ty.ownCommandContext d i := rfl
example (d : Ty) : Ty.ofPrelude .applyContext [d] = Ty.applyContext d := rfl
example (k s d : Ty) : Ty.ofPrelude .timerContext [d, k, s] = Ty.timerContext d k s := rfl
example (d i : Ty) : Ty.ofPrelude .ownQueryContext [d, i] = Ty.ownQueryContext d i := rfl
example (d i : Ty) : Ty.ofPrelude .ownAfter [d, i] = Ty.ownAfter d i := rfl
example (d c i : Ty) : Ty.ofPrelude .after [d, c, i] = Ty.after d c i := rfl

mutual
theorem Ty_same_self : (t : Ty) → (Ty.same t t).isSome = true
  | .int | .str | .bool | .id | .span => rfl
  | .point _ => by simp [Ty.same]
  | .param i => by simp [Ty.same]
  | .list a => by obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Ty_same_self a); simp [Ty.same, e]
  | .bag a => by obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Ty_same_self a); simp [Ty.same, e]
  | .tuple a => by obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Ty_sames_self a); simp [Ty.same, e]
  | .fn a r => by
    obtain ⟨⟨_⟩, e⟩ := Option.isSome_iff_exists.1 (Ty_sames_self a)
    obtain ⟨⟨_⟩, e'⟩ := Option.isSome_iff_exists.1 (Ty_same_self r)
    simp [Ty.same, e, e']
  | .adt i a v => by
    obtain ⟨⟨_⟩, e⟩ := Option.isSome_iff_exists.1 (Ty_sames_self a)
    obtain ⟨⟨_⟩, e'⟩ := Option.isSome_iff_exists.1 (Ty_samess_self v)
    simp [Ty.same, e, e']
  | .table k v => by
    obtain ⟨⟨_⟩, e⟩ := Option.isSome_iff_exists.1 (Ty_same_self k)
    obtain ⟨⟨_⟩, e'⟩ := Option.isSome_iff_exists.1 (Ty_same_self v)
    simp [Ty.same, e, e']
  | .dsl k a => by obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Ty_sames_self a); simp [Ty.same, e]
theorem Ty_sames_self : (ts : List Ty) → (Ty.sames ts ts).isSome = true
  | [] => rfl
  | t :: ts => by
    obtain ⟨⟨_⟩, e⟩ := Option.isSome_iff_exists.1 (Ty_same_self t)
    obtain ⟨⟨_⟩, e'⟩ := Option.isSome_iff_exists.1 (Ty_sames_self ts)
    simp [Ty.sames, e, e']
theorem Ty_samess_self : (vs : List (Alt Ty)) → (Ty.samess vs vs).isSome = true
  | [] => rfl
  | ⟨_, fs⟩ :: vs => by
    obtain ⟨⟨_⟩, e⟩ := Option.isSome_iff_exists.1 (Ty_sameFields_self fs)
    obtain ⟨⟨_⟩, e'⟩ := Option.isSome_iff_exists.1 (Ty_samess_self vs)
    simp [Ty.samess, e, e']
theorem Ty_sameFields_self : (fs : List (Field Ty)) → (Ty.sameFields fs fs).isSome = true
  | [] => rfl
  | ⟨_, t⟩ :: fs => by
    obtain ⟨⟨_⟩, e⟩ := Option.isSome_iff_exists.1 (Ty_same_self t)
    obtain ⟨⟨_⟩, e'⟩ := Option.isSome_iff_exists.1 (Ty_sameFields_self fs)
    simp [Ty.sameFields, e, e']
end

instance : DecidableEq Ty := fun a b =>
  if h : (Ty.same a b).isSome then isTrue (by obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e)
  else isFalse fun e => h (e ▸ Ty_same_self a)

theorem Ty_same_rfl (t : Ty) : Ty.same t t = some ⟨rfl⟩ := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Ty_same_self t); rw [e]

end Tazuna.Ir
