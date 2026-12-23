import Tazuna.Ir.TypeName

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

structure Alt (α : Type) where
  name : String
  fields : List (Field α)
deriving Repr, Inhabited

abbrev Alt.tys {α : Type} (a : Alt α) : List α := a.fields.map Field.ty

@[simp] theorem Alt.tys_mk {α : Type} (n : String) (fs : List (Field α)) : (Alt.mk n fs).tys = fs.map Field.ty := rfl

abbrev Alt.labels {α : Type} (a : Alt α) : List (Option String) := a.fields.map Field.label

inductive Ty where
  | int
  | str
  | bool
  | list (t : Ty)
  | tuple (ts : List Ty)
  | fn (ps : List Ty) (r : Ty)
  | adt (n : TypeName) (args : List Ty)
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
  | .adt i a, .adt j b =>
    if hi : i = j then (sames a b).map fun ⟨h⟩ => ⟨hi ▸ h ▸ rfl⟩ else none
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
  | .adt i ts => .adt i (insts args ts)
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
end

def instFields (args : List Ty) : List (Field Ty) → List (Field Ty)
  | [] => []
  | ⟨l, t⟩ :: fs => ⟨l, inst args t⟩ :: instFields args fs

def instss (args : List Ty) : List (Alt Ty) → List (Alt Ty)
  | [] => []
  | ⟨n, fs⟩ :: vs => ⟨n, instFields args fs⟩ :: instss args vs


def isFn : Ty → Bool
  | .fn .. => true
  | _ => false

end Ty

structure TypeDecl where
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

def Ty.nil : Ty := .adt (.prelude .nil) []
def Ty.spec : Ty := .dsl .spec []
def Ty.pickError : Ty := .adt (.prelude .pickError) []
def Ty.result (a e : Ty) : Ty := .adt (.prelude .result) [a, e]
def Ty.option (a : Ty) : Ty := .adt (.prelude .option) [a]
def Ty.boolAlts : List (Alt Ty) := [⟨"True", []⟩, ⟨"False", []⟩]
def Ty.commandContext (d c i : Ty) : Ty := .adt (.prelude .commandContext) [d, c, i]
def Ty.ownCommandContext (d i : Ty) : Ty := .adt (.prelude .ownCommandContext) [d, i]
def Ty.next (s : Ty) : Ty := .adt (.prelude .next) [s]
def Ty.timer (s : Ty) : Ty := .adt (.prelude .timer) [s]
def Ty.machineContext (d k s : Ty) : Ty := .adt (.prelude .machineContext) [d, k, s]
def Ty.reactionContext (d : Ty) : Ty := .adt (.prelude .reactionContext) [d]
def Ty.queryContext (d c i : Ty) : Ty := .adt (.prelude .queryContext) [d, c, i]
def Ty.ownQueryContext (d i : Ty) : Ty := .adt (.prelude .ownQueryContext) [d, i]
def Ty.applyContext (d : Ty) : Ty := .adt (.prelude .applyContext) [d]
def Ty.timerContext (d k s : Ty) : Ty := .adt (.prelude .timerContext) [d, k, s]
def Ty.never : Ty := .adt (.prelude .never) []
def Ty.rules : Ty := .list (.tuple [.str, .bool])
def Ty.ownAfter (d i : Ty) : Ty := .adt (.prelude .ownAfter) [d, i]
def Ty.after (d c i : Ty) : Ty := .adt (.prelude .after) [d, c, i]

namespace PreludeTy

def decl : PreludeTy → TypeDecl
  | .nil =>
    { params := [], variants := [⟨"Nil", []⟩] }
  | .result =>
    { params := ["a", "e"],
        variants := [⟨"Ok", [⟨none, .param 0⟩]⟩, ⟨"Error", [⟨none, .param 1⟩]⟩] }
  | .option =>
    { params := ["a"],
        variants := [⟨"Some", [⟨none, .param 0⟩]⟩, ⟨"None", []⟩] }
  | .pickError =>
    { params := [], variants := [⟨"Empty", []⟩, ⟨"Tie", []⟩] }
  | .commandContext =>
    { params := ["data", "caller", "payload"],
        variants := [⟨"CommandContext", [⟨some "data", .param 0⟩, ⟨some "caller", .param 1⟩,
          ⟨some "payload", .param 2⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩] }
  | .next =>
    { params := ["state"], variants := [⟨"Stay", []⟩, ⟨"Enter", [⟨none, .param 0⟩]⟩] }
  | .timer =>
    { params := ["state"],
        variants := [⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", .param 0⟩]⟩] }
  | .machineContext =>
    { params := ["data", "key", "state"],
        variants := [⟨"MachineContext", [⟨some "data", .param 0⟩, ⟨some "key", .param 1⟩, ⟨some "state", .param 2⟩,
          ⟨some "now", .point .ms⟩]⟩] }
  | .reactionContext =>
    { params := ["data"],
        variants := [⟨"ReactionContext", [⟨some "data", .param 0⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .queryContext =>
    { params := ["data", "caller", "payload"],
        variants := [⟨"QueryContext", [⟨some "data", .param 0⟩, ⟨some "caller", .param 1⟩,
          ⟨some "payload", .param 2⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .never =>
    { params := [], variants := [] }
  | .ownCommandContext =>
    { params := ["data", "payload"],
        variants := [⟨"OwnCommandContext", [⟨some "data", .param 0⟩, ⟨some "payload", .param 1⟩, ⟨some "now", .point .ms⟩,
          ⟨some "fresh", .dsl .fresh []⟩]⟩] }
  | .applyContext =>
    { params := ["data"],
        variants := [⟨"ApplyContext", [⟨some "data", .param 0⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .timerContext =>
    { params := ["data", "key", "state"],
        variants := [⟨"TimerContext", [⟨some "data", .param 0⟩, ⟨some "key", .param 1⟩, ⟨some "state", .param 2⟩]⟩] }
  | .ownQueryContext =>
    { params := ["data", "payload"],
        variants := [⟨"OwnQueryContext", [⟨some "data", .param 0⟩, ⟨some "payload", .param 1⟩, ⟨some "now", .point .ms⟩]⟩] }
  | .ownAfter =>
    { params := ["data", "payload"],
        variants := [⟨"OwnAfter", [⟨some "ctx", Ty.ownCommandContext (.param 0) (.param 1)⟩, ⟨some "data", .param 0⟩]⟩] }
  | .after =>
    { params := ["data", "caller", "payload"],
        variants := [⟨"After", [⟨some "ctx", Ty.commandContext (.param 0) (.param 1) (.param 2)⟩,
          ⟨some "data", .param 0⟩]⟩] }

def nowField (p : PreludeTy) : Option Nat :=
  match p.decl.variants with
  | [v] => v.fields.findIdx? (·.label == some "now")
  | _ => none

end PreludeTy

def Ty.ofModel : Ty → Bool
  | .fn _ r => r.ofModel
  | .dsl k _ => k == .model || k == .scope || k == .values || k == .budgets
  | _ => false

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
  | .adt i a => by obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Ty_sames_self a); simp [Ty.same, e]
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
end

instance : DecidableEq Ty := fun a b =>
  if h : (Ty.same a b).isSome then isTrue (by obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e)
  else isFalse fun e => h (e ▸ Ty_same_self a)

theorem Ty_same_rfl (t : Ty) : Ty.same t t = some ⟨rfl⟩ := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Ty_same_self t); rw [e]

end Tazuna.Ir
