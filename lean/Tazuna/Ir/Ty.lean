import Tazuna.Ir.Str
import Tazuna.Enum

/-! Types after elaboration, the declarations of the types a program defines, and the types Lean owns. -/

namespace Tazuna.Ir

/-- The types of a spec's structure, which the `tazuna` module declares opaque: a spec builds their values with
built-ins and never looks inside them. `fresh` is the source of new ids a step hands a command. -/
inductive Dsl where
  | spec | service | command | query | machine | firing | reaction | external
  | externalCommand | externalQuery | source | declared | effect | subscription
  | model | scope | values | domain | budget | bounds | bound | collection | response | scenario | step | requester | fresh | closure | effectClosure
  | anyService | anyMachine | timers | inputKind | explore | search
deriving Repr, DecidableEq, Inhabited

enum_list Dsl

namespace Dsl

/-- The name the `tazuna` module gives the type, its type parameters, and what it is. -/
def decl : Dsl → String × List String × String
  | .spec => ("Spec", [], "The services a spec defines and the externals they talk to.")
  | .service => ("Service", ["records"],
      "A service: its records, the events that write them, what it reacts to, and its scenarios.")
  | .command => ("Command", ["records", "event", "caller", "input", "rejection"],
      "A request that may write records through events.")
  | .query => ("Query", ["records", "caller", "input", "output"],
      "A request that answers from the records and writes nothing.")
  | .machine => ("Machine", ["records", "event", "key", "state"],
      "State kept per instance; an instance lives while its key is among the machine's instances.")
  | .firing => ("Firing", [],
      "How late a machine's timer may fire after its deadline: a bound the spec states, or none.")
  | .reaction => ("Reaction", ["records", "event"], "Effects for each event, without state of its own.")
  | .external => ("External", [], "A service outside the spec, known by what it accepts and sends.")
  | .externalCommand => ("ExternalCommand", ["input", "output", "rejection"], "A command an external accepts.")
  | .externalQuery => ("ExternalQuery", ["input", "output"], "A query an external answers.")
  | .source => ("Source", ["event"], "Events of one name that an external or a service sends.")
  | .declared => ("Declared", ["records", "event", "caller"],
      "A command, query or source as its owner lists it: the service or external whose list holds it owns it.")
  | .effect => ("Effect", ["event"],
      "A request to an external or to a command or query of the same service; its answer becomes events. A request to an external goes out at once; an own command or query waits its turn in the step's cascade.")
  | .subscription => ("Subscription", ["event"], "Another service's event, received as one of this service's.")
  | .model => ("Model", [],
      "The scope prove, explore and search check the root module's `spec()` in. The scope changes which answers they can give, never what the spec means.")
  | .scope => ("Scope", [], "How far prove, explore and search look in one service: the bounds of its collections, what explore covers, and how far search runs.")
  | .values => ("Values", ["records"], "The values `explore` tries for one input kind's fields besides their boundaries, by leaf type.")
  | .domain => ("Domain", [], "The values of one leaf type that `explore` tries: Ints, Strings or Dates.")
  | .budget => ("Budget", [], "At most how much of one measure a run of the model may spend.")
  | .bounds => ("Bounds", ["records"], "The most items each collection of a service's state and inputs holds in what prove and search consider.")
  | .bound => ("Bound", ["records"], "At most how many items one collection of a service's state holds at any time.")
  | .collection => ("Collection", ["records"], "A collection of a service's state that a bound names: a table, bag or list field of the records, or a machine's table of instances.")
  | .response => ("Response", ["records", "event"], "After one event, another within a time, by a deadline the records keep.")
  | .scenario => ("Scenario", ["records", "event", "caller"],
      "Steps a service takes from its initial records, compared with a snapshot.")
  | .step => ("Step", ["records", "event", "caller"], "One step of a scenario.")
  | .requester => ("Requester", [], "What sent a request to an external: a machine instance or a reaction.")
  | .fresh => ("Fresh", [], "Where a command's new ids come from.")
  | .closure => ("Closure", ["function"],
      "A function a structure value keeps: Gleam writes it as the function type; Lean keeps its source.")
  | .effectClosure => ("EffectClosure", ["function"],
      "A function a structure value keeps that takes data and returns effects: Gleam writes it as the function type; Lean keeps its source.")
  | .anyService => ("AnyService", [],
      "A service with its records type erased, so that a spec lists services of different records: `any_service` makes one.")
  | .anyMachine => ("AnyMachine", ["records", "event"],
      "A machine with its key and state types erased, so that a service lists machines of different keys and states: `any_machine` makes one.")
  | .timers => ("Timers", ["records", "key", "state"],
      "Whether a machine's instances wait for timers, and if they do, the timer each waits for and how late it fires: `timers` or `no_timers` makes one.")
  | .explore => ("Explore", ["records"], "What `explore` covers in one service: its caps, the most items of an input's collections, the waits it tries and the values of each input kind.")
  | .search => ("Search", [], "What `search` covers in one service: the most inputs of a run it unrolls.")
  | .inputKind => ("InputKind", ["records"],
      "A kind of input a service takes, as a value set names it: a command or query of its own, a source it subscribes to, or an external command or query whose answers it receives.")

def name (k : Dsl) : String := (decl k).1

/-- Whether the type marks a function a structure value keeps, which Gleam writes as the function type. -/
def kept : Dsl → Bool
  | .closure | .effectClosure => true
  | _ => false

end Dsl

/-- The grain of a point in time: `day` for `tazuna/date.Date`, `ms` for `tazuna/instant.Instant`. -/
inductive TimeUnit where
  | day | ms
deriving Repr, DecidableEq, Inhabited

/-- A type after elaboration. `adt i args variants` is the `i`-th declaration of the program's type table at `args`,
carrying each variant's field types. No declaration refers to itself, directly or through others, so every type is a
finite tree and the meaning of a type follows its structure. `param k` is the `k`-th parameter of the declaration a
field type belongs to, or a rigid type variable of a generic function body. -/
inductive Ty where
  | int
  | str
  /-- `Bool`: the prelude declares it first, as the variants `True` and `False`, so that the source can name it. -/
  | bool
  | list (t : Ty)
  | tuple (ts : List Ty)
  | fn (ps : List Ty) (r : Ty)
  | adt (i : Nat) (args : List Ty) (variants : List (List Ty))
  | param (k : Nat)
  /-- A multiset: equal when each value occurs as often in both. -/
  | bag (t : Ty)
  /-- A finite map: equal when it has the same keys, each with an equal value. -/
  | table (k v : Ty)
  /-- A point in time at the grain `u`. `Date` is a day, numbered from 1970-01-01, which a spec can name. `Instant` is a
  millisecond on a line with no origin a spec can name: only moving it by a length and the length between two
  instants have meaning. -/
  | point (u : TimeUnit)
  /-- A length of time in milliseconds, `tazuna/duration.Duration`: what lies between two instants. -/
  | span
  /-- An identifier a step makes fresh; only `==` has meaning. -/
  | id
  /-- A structure type at its type arguments. -/
  | dsl (k : Dsl) (args : List Ty)
deriving Repr, Inhabited

namespace Ty

mutual
/-- Evidence that two types are equal, when they are; elaboration casts terms with it. -/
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
def samess : (a b : List (List Ty)) → Option (PLift (a = b))
  | [], [] => some ⟨rfl⟩
  | x :: xs, y :: ys => match sames x y, samess xs ys with
    | some ⟨h⟩, some ⟨h'⟩ => some ⟨h ▸ h' ▸ rfl⟩
    | _, _ => none
  | _, _ => none
end

-- A type parameter past the arguments stays itself, unapplied.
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
def instss (args : List Ty) : List (List Ty) → List (List Ty)
  | [] => []
  | ts :: vs => insts args ts :: instss args vs
end

mutual
/-- Whether `==` may compare values of this type: Gleam compares functions by reference, which has no meaning here. -/
def comparable : Ty → Bool
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
  | .list t | .bag t => comparable t
  | .table k v => comparable k && comparable v
  | .tuple ts => comparables ts
  | .adt _ _ vs => comparabless vs
  | .fn .. => false
  -- Structure values hold functions; a fresh-id source is a counter.
  | .dsl k _ => k == .fresh
def comparables : List Ty → Bool
  | [] => true
  | t :: ts => comparable t && comparables ts
def comparabless : List (List Ty) → Bool
  | [] => true
  | ts :: vs => comparables ts && comparabless vs
end

/-- Evidence that every variant has a field of type `ft` at index `k`, when it does. -/
def fieldAt (k : Nat) (ft : Ty) : (vs : List (List Ty)) → Option (PLift (∀ fs ∈ vs, fs[k]? = some ft))
  | [] => some ⟨by simp⟩
  | fs :: vs => match h : fs[k]?, fieldAt k ft vs with
    | some f, some ⟨p⟩ => (same f ft).map fun ⟨e⟩ => ⟨by
        intro gs hg
        cases hg with
        | head => rw [h, e]
        | tail _ hm => exact p gs hm⟩
    | _, _ => none

def isFn : Ty → Bool
  | .fn .. => true
  | _ => false

end Ty

structure Field where
  label : Option String
  ty : Ty
deriving Inhabited

structure Variant where
  name : String
  fields : List Field
deriving Inhabited

structure TypeDecl where
  name : String
  params : List String
  variants : List Variant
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

/-- Each variant's field types at `args`: what `Ty.adt` carries. -/
def variantTys (d : TypeDecl) (args : List Ty) : List (List Ty) :=
  d.variants.map fun v => Ty.insts args (v.fields.map (·.ty))

/-- Gleam's record accessor: the field with this label sits at the same index with the same type in every variant. -/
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

/-! The prelude's types at their indices; `Ty.ofPrelude` below checks each against the table. -/

def Ty.nil : Ty := .adt 1 [] [[]]
def Ty.spec : Ty := .dsl .spec []
def Ty.pickError : Ty := .adt 4 [] [[], []]
def Ty.result (a e : Ty) : Ty := .adt 2 [a, e] [[a], [e]]
def Ty.option (a : Ty) : Ty := .adt 3 [a] [[a], []]
/-- Who runs a command or query: an outside caller, or the service itself through an effect. -/
def Ty.origin (c : Ty) : Ty := .adt 12 [c] [[c], []]
def Ty.commandContext (r c i : Ty) : Ty := .adt 5 [r, c, i] [[r, Ty.origin c, i, .point .ms, .dsl .fresh []]]
def Ty.next (s : Ty) : Ty := .adt 6 [s] [[], [s]]
def Ty.timer (s : Ty) : Ty := .adt 7 [s] [[.point .ms, s]]
/-- What a machine's functions see of one instance: its key and state, the records, and the time. -/
def Ty.machineContext (r k s : Ty) : Ty := .adt 8 [r, k, s] [[r, k, s, .point .ms]]
/-- What a reaction sees: the records and the time. -/
def Ty.reactionContext (r : Ty) : Ty := .adt 9 [r] [[r, .point .ms]]
/-- What a query's `resolve` sees: a command's context without the source of fresh ids, since a query makes none. -/
def Ty.queryContext (r c i : Ty) : Ty := .adt 10 [r, c, i] [[r, Ty.origin c, i, .point .ms]]
/-- What `apply` sees: the records before the event, and the time. -/
def Ty.applyContext (r : Ty) : Ty := .adt 13 [r] [[r, .point .ms]]
/-- What a machine's `due` sees of one instance: its key and state and the records, but not the time, so a deadline
it gives cannot move on with the clock. -/
def Ty.timerContext (r k s : Ty) : Ty := .adt 14 [r, k, s] [[r, k, s]]
/-- The type with no values, `tazuna.Never`. -/
def Ty.never : Ty := .adt 11 [] []
/-- What an external's declarations carry where a service's carry its records, event and caller. -/
def Ty.externalOwner : Ty := .adt 15 [] [[]]
/-- Named rules, as `invariants`, `accepts` and `ensures` return them. -/
def Ty.rules : Ty := .list (.tuple [.str, .bool])

/-- The types every program has, which Lean owns and the IR never declares, in the order of every program's type
table. -/
inductive PreludeTy where
  | bool | nil | result | option | pickError | commandContext | next | timer | machineContext | reactionContext | queryContext | never | origin | applyContext | timerContext | externalOwner
deriving Repr, DecidableEq

enum_list PreludeTy

namespace PreludeTy

def decl : PreludeTy → TypeDecl
  | .bool =>
    { name := "Bool", params := [], variants := [⟨"True", []⟩, ⟨"False", []⟩] }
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
    { name := "tazuna.CommandContext", params := ["records", "caller", "input"],
        variants := [⟨"CommandContext", [⟨some "records", .param 0⟩, ⟨some "caller", Ty.origin (.param 1)⟩,
          ⟨some "input", .param 2⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩] }
  | .next =>
    { name := "tazuna.Next", params := ["state"], variants := [⟨"Stay", []⟩, ⟨"Enter", [⟨none, .param 0⟩]⟩] }
  | .timer =>
    { name := "tazuna.Timer", params := ["state"],
        variants := [⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", .param 0⟩]⟩] }
  | .machineContext =>
    { name := "tazuna.MachineContext", params := ["records", "key", "state"],
        variants := [⟨"MachineContext", [⟨some "records", .param 0⟩, ⟨some "key", .param 1⟩, ⟨some "state", .param 2⟩,
          ⟨some "now", .point .ms⟩]⟩] }
  | .reactionContext =>
    { name := "tazuna.ReactionContext", params := ["records"],
        variants := [⟨"ReactionContext", [⟨some "records", .param 0⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .queryContext =>
    { name := "tazuna.QueryContext", params := ["records", "caller", "input"],
        variants := [⟨"QueryContext", [⟨some "records", .param 0⟩, ⟨some "caller", Ty.origin (.param 1)⟩,
          ⟨some "input", .param 2⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .never =>
    { name := "tazuna.Never", params := [], variants := [] }
  | .origin =>
    { name := "tazuna.Origin", params := ["caller"],
        variants := [⟨"Outside", [⟨none, .param 0⟩]⟩, ⟨"Own", []⟩] }
  | .applyContext =>
    { name := "tazuna.ApplyContext", params := ["records"],
        variants := [⟨"ApplyContext", [⟨some "records", .param 0⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .timerContext =>
    { name := "tazuna.TimerContext", params := ["records", "key", "state"],
        variants := [⟨"TimerContext", [⟨some "records", .param 0⟩, ⟨some "key", .param 1⟩, ⟨some "state", .param 2⟩]⟩] }
  | .externalOwner =>
    { name := "tazuna.ExternalOwner", params := [], variants := [⟨"ExternalOwner", []⟩] }

/-- Its index in every program's type table. -/
def index (p : PreludeTy) : Nat := p.ctorIdx

/-- The field of its one variant labelled `now`, as the contexts hold the step's time. -/
def nowField (p : PreludeTy) : Option Nat :=
  match p.decl.variants with
  | [v] => v.fields.findIdx? (·.label == some "now")
  | _ => none

end PreludeTy

/-- The prelude's declarations, at the start of every program's type table. -/
def prelude : List TypeDecl := PreludeTy.all.map PreludeTy.decl


/-- Whether the `i`-th declaration of a program's type table is one the program declares, after the prelude. -/
abbrev UserDecl (i : Nat) : Prop := prelude.length ≤ i

theorem UserDecl.ge {i : Nat} (h : UserDecl i) : 16 ≤ i := h

/-- Whether a definition of the type builds a model's values (a model, a scope or a value set), or is a function that
returns one: they choose how far prove, explore and search look, and no service reads them. -/
def Ty.ofModel : Ty → Bool
  | .fn _ r => r.ofModel
  | .dsl k _ => k == .model || k == .scope || k == .values || k == .domain || k == .budget
  | _ => false

/-- Whether a definition of the type builds a scenario, its steps or a step's requester, or is a function that returns
one: only `test` reads them, so the layout of a service's scripts leaves them out. -/
def Ty.ofScenario : Ty → Bool
  | .fn _ r | .list r => r.ofScenario
  | .dsl k _ => k == .scenario || k == .step || k == .requester
  | _ => false

/-- Whether a definition of the type builds a model's values or a scenario, which no step of a service runs: the
layout and the encoder leave it out. -/
def Ty.outsideSteps (t : Ty) : Bool := t.ofModel || t.ofScenario

mutual
/-- Whether a type is data: it holds no structure value, so it means the same at every level. -/
def Ty.isData : Ty → Bool
  | .list t | .bag t => Ty.isData t
  | .tuple ts => Ty.isDatas ts
  | .fn ps r => Ty.isDatas ps && Ty.isData r
  | .adt _ _ vs => Ty.isDatass vs
  | .table k v => Ty.isData k && Ty.isData v
  | .dsl k _ => k == .fresh
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def Ty.isDatas : List Ty → Bool
  | [] => true
  | t :: ts => Ty.isData t && Ty.isDatas ts
def Ty.isDatass : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.isDatas ts && Ty.isDatass vs
end

mutual
/-- Whether values of a type hold a function, which a kept function cannot capture: its code writes each captured
value as a constant. -/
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
def Ty.holdsFnss : List (List Ty) → Bool
  | [] => false
  | ts :: vs => Ty.holdsFns ts || Ty.holdsFnss vs
end


def Ty.ofPrelude : PreludeTy → List Ty → Ty
  | .bool, _ => .bool
  | p, args => .adt p.index args (p.decl.variantTys args)

example : Ty.ofPrelude .bool [] = Ty.bool := rfl
example : Ty.ofPrelude .nil [] = Ty.nil := rfl
example (a e : Ty) : Ty.ofPrelude .result [a, e] = Ty.result a e := rfl
example (a : Ty) : Ty.ofPrelude .option [a] = Ty.option a := rfl
example : Ty.ofPrelude .pickError [] = Ty.pickError := rfl
example (r i c : Ty) : Ty.ofPrelude .commandContext [r, c, i] = Ty.commandContext r c i := rfl
example (s : Ty) : Ty.ofPrelude .next [s] = Ty.next s := rfl
example (s : Ty) : Ty.ofPrelude .timer [s] = Ty.timer s := rfl
example (k s r : Ty) : Ty.ofPrelude .machineContext [r, k, s] = Ty.machineContext r k s := rfl
example (r : Ty) : Ty.ofPrelude .reactionContext [r] = Ty.reactionContext r := rfl
example (r i c : Ty) : Ty.ofPrelude .queryContext [r, c, i] = Ty.queryContext r c i := rfl
example : Ty.ofPrelude .never [] = Ty.never := rfl
example (c : Ty) : Ty.ofPrelude .origin [c] = Ty.origin c := rfl
example (r : Ty) : Ty.ofPrelude .applyContext [r] = Ty.applyContext r := rfl
example (k s r : Ty) : Ty.ofPrelude .timerContext [r, k, s] = Ty.timerContext r k s := rfl
example : Ty.ofPrelude .externalOwner [] = Ty.externalOwner := rfl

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
theorem Ty_samess_self : (vs : List (List Ty)) → (Ty.samess vs vs).isSome = true
  | [] => rfl
  | ts :: vs => by
    obtain ⟨⟨_⟩, e⟩ := Option.isSome_iff_exists.1 (Ty_sames_self ts)
    obtain ⟨⟨_⟩, e'⟩ := Option.isSome_iff_exists.1 (Ty_samess_self vs)
    simp [Ty.samess, e, e']
end

/-- Types compare by `Ty.same`, which decides equality. -/
instance : DecidableEq Ty := fun a b =>
  if h : (Ty.same a b).isSome then isTrue (by obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e)
  else isFalse fun e => h (e ▸ Ty_same_self a)

theorem Ty_same_rfl (t : Ty) : Ty.same t t = some ⟨rfl⟩ := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Ty_same_self t); rw [e]

end Tazuna.Ir
