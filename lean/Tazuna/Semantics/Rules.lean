import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order
import Tazuna.Semantics.TyPredicates
import Tazuna.Enum
import Tazuna.Ir.TextBy

namespace Tazuna.Ir

variable {T : List TypeDecl}

inductive Illegal where
  /-- Two names a line or a file names things by are one within their scope: the spec's services and externals; all
  that one service declares, of any kind (its commands, queries, topics, machines, reactions and deadlines), or one
  external's declarations; one list of rules (a service's or a machine's invariants, a command's or an own command's
  ensures, the validates of a command, a query, an own command or an own query); or the labels of the `fresh` calls
  one command or own command reaches, each written in one call.
  A service's subscriptions name each topic once. A line names what it asks or reports by these names, so each must
  pick one. -/
  | duplicateName
  /-- Two variants of one custom type differ only by ASCII case. A trace's file path holds a variant's name, and a
  file system that folds case, as macOS and Windows do by default, would hold two files as one. -/
  | caseName
  /-- A name the spec gives is not a lower-case ASCII letter followed by lower-case ASCII letters, digits and `_`: a
  service's, an external's or a rule's name, or a `fresh` label; a machine, a reaction and a deadline take their
  function's name, which Gleam holds to these characters. A target's id and its file path hold these names as
  written, parted by `.` and `/`. -/
  | nameCharacters
  /-- An `outside_id` or `fresh` call takes a name that is no string literal: check, prove and explore see which id or
  label a name is without running the spec. -/
  | nameNotLiteral
  /-- A `command`, `query`, `own_command`, `own_query`, `topic`, `external_command`, `external_query`, `machine`,
  `reaction` or `deadline` call is not the whole body of a function without parameters. Such a function is what the call makes: its name is that one's
  name, so the spec names each once, where it defines it. -/
  | notFunctionBody
  /-- Two services or externals list one handle. A handle belongs to the one that lists it, and a request or a
  subscription that names the handle goes to that one. -/
  | duplicateDeclaration
  /-- A subscription names a topic that no service or external lists. -/
  | unknownTopic
  /-- The program makes a request it may not make: an external command or query that no external lists, or a
  service's request of a command or query of its own that the service does not list. -/
  | unknownHandle
  /-- A type that crosses the wire, the data type or a machine's state type holds a function or a `Fresh`:
  each value of it is a plain value, which a line or the durable state writes down. -/
  | notPlain
  /-- A table inside the stored state, a type that crosses the wire, a machine's key, or what a kept function whose
  result holds no structure value captures, has a key that holds a list, bag, table, function or type parameter: an entry is
  found by comparing keys, which the solver does only on keys that hold none of these. -/
  | tableKey
  /-- A machine's instance key type has no order the solver can encode: the order of the keys decides which instance
  reacts, starts and fires first. A key is an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant
  record of these. -/
  | machineKey
  /-- A command's or external command's rejection type is neither a custom type nor Never: a rejection names its
  reason in a type of the spec's own, and Never says the command never rejects. -/
  | rejectionType
  /-- A machine's `instances` gives a key at the initial data: an instance starts only when an event is applied. -/
  | initialInstances
  /-- The initial state breaks an invariant of the service. Every run starts there, so the spec contradicts itself
  before any input, and no verdict on a run would mean anything. -/
  | initialInvariant
  /-- The initial state, or a list, bag or table the spec writes, holds more items than the model's bounds give it, so
  no state prove and search speak of is one a run starts from. -/
  | initialBounds
  /-- A number the spec or a model writes is below its least value: in the spec, the service's `cascade_limit`, a machine's
  `late_by_at_most` and a deadline's `within` below 0; in a model, the `resource_limit` and `try_limit` below 1, a budget below 0, and in a scope `bounds`'
  `max_items`, a `bound`'s `max_items`, explore's `max_depth` and the `outside_ids` of a `values` below 0, and
  `max_steps`, explore's `max_states` and each of its `advances` below 1. A bound of no slots, a due time before its trigger or an
  advance back in time means nothing, and a search of no depth, a cap of no state, an advance of no time or a limit of no work
  would read as a verdict. -/
  | minimum
  /-- A model gives a service of the spec no scope or more than one, or gives a scope to a service the spec does not
  have: none of that name, or one of that name with another data type. -/
  | scopePerService
  /-- A setting of a scope names what its service does not have: a `values_for` names no input kind of the service, or
  an `instances_bound` names no machine of it. -/
  | notInService
  /-- One scope holds two `values_for` of one input kind or two bounds of one collection. -/
  | duplicateSetting
  /-- A `bound`'s function is not `fn(d) { d.field }` for a field of the data, or the field is no table, bag or list. -/
  | boundField
  /-- A model leaves an input kind of a service with a field that explore puts no value in. -/
  | valuesMissing
deriving Repr, DecidableEq

namespace Illegal

enum_table Illegal

/-- Whether the rule is a model's: its line names the model. -/
def ofModel : Illegal → Bool
  | .initialBounds | .scopePerService | .notInService | .duplicateSetting | .boundField | .valuesMissing => true
  | _ => false

end Illegal

/-- The least value a number the spec or a model writes may take. -/
inductive Floor where
  | zero
  | one
deriving BEq

def Floor.int : Floor → Int
  | .zero => 0
  | .one => 1

/-- A number the spec or a model writes, with the place that writes it and the name the DSL gives it. -/
structure Least where
  place : SpecPlace
  name : String
  value : Int
  floor : Floor
deriving BEq

def Least.least (r : Least) : Int := r.floor.int

/-- What a name is one of within, for `Illegal.duplicateName`. -/
inductive NameScope where
  /-- The spec: its services and externals. -/
  | spec
  /-- One service: all it declares, of any kind, and the topics it subscribes to. -/
  | service
  /-- One external: its declarations. -/
  | external
  /-- One list of rules: a service's or a machine's invariants, a command's or an own command's ensures, or the
  validates of a command, a query, an own command or an own query. -/
  | ruleList
  /-- One command or own command: the labels of the `fresh` calls it reaches. -/
  | command
deriving DecidableEq, Repr

ctor_names NameScope

/-- The call whose name `Illegal.nameNotLiteral` is about. -/
inductive NamedBy where
  | outsideId | fresh
deriving DecidableEq, Repr

ctor_names NamedBy

/-- What a type is in the spec, for `Illegal.notPlain` and `Illegal.tableKey`. -/
inductive TypeRole where
  | data | state | key | event | caller | payload | result | rejection
  /-- What a kept function whose result holds no structure value captures. -/
  | captured
  /-- An external's declaration: its payload, result, rejection or event type. -/
  | declared
deriving DecidableEq, Repr

ctor_names TypeRole

/-- A scope's setting, for `Illegal.notInService` and `Illegal.duplicateSetting`. -/
inductive ScopeSetting where
  | bound | valuesFor | instancesBound
deriving DecidableEq, Repr

ctor_names ScopeSetting

/-- Why `Illegal.scopePerService` refuses a model. -/
inductive ScopeCause where
  | none | several | unknown
deriving DecidableEq, Repr

ctor_names ScopeCause


inductive DeclKind where
  | command | query | ownCommand | ownQuery | externalCommand | externalQuery | topic
deriving DecidableEq, Repr

ctor_names DeclKind

/-- A DSL call that is only the whole body of a function without parameters (`Prim.namedByFunction`): the values of
the line field `call`. A `DeclKind`'s name is one of them. -/
inductive BodyCall where
  | command | query | ownCommand | ownQuery | externalCommand | externalQuery | topic | machine | reaction | deadline
deriving DecidableEq, Repr

ctor_names BodyCall

/-- What the built-in makes that a function names. -/
def _root_.Tazuna.Ir.Prim.bodyCall : (p : Prim) → p.namedByFunction = true → BodyCall
  | .command, _ => .command
  | .query, _ => .query
  | .ownCommand, _ => .ownCommand
  | .ownQuery, _ => .ownQuery
  | .externalCommand, _ => .externalCommand
  | .externalQuery, _ => .externalQuery
  | .topic, _ => .topic
  | .machine, _ => .machine
  | .reaction, _ => .reaction
  | .deadline, _ => .deadline

/-- A rule the spec or a model breaks, at the spec place that breaks it, with what the rule's line reports. -/
inductive Finding where
  | duplicateName (at_ : SpecPlace) (within : NameScope) (name : String)
  | caseName (at_ : SpecPlace) (name other : String)
  | nameCharacters (at_ : SpecPlace) (name : String)
  | nameNotLiteral (at_ : SpecPlace) (of : NamedBy)
  | notFunctionBody (at_ : SpecPlace) (call : BodyCall)
  | duplicateDeclaration (at_ : SpecPlace) (of : DeclKind) (name declaredBy : String)
  | unknownTopic (at_ : SpecPlace) (service topic : String)
  | unknownHandle (at_ : SpecPlace) (of : DeclKind) (name : String)
  | notPlain (at_ : SpecPlace) (role : TypeRole) (name : String)
  | tableKey (at_ : SpecPlace) (role : TypeRole) (name : String)
  | machineKey (at_ : SpecPlace) (service machine : String)
  | rejectionType (at_ : SpecPlace) (of : DeclKind) (name : String)
  | initialInstances (at_ : SpecPlace) (service machine : String)
  | initialInvariant (at_ : SpecPlace) (service : String) (rules : List String)
  | minimum (row : Least)
deriving BEq

/-- A rule a model breaks, at the place in the model that breaks it. -/
inductive ModelFinding where
  | minimum (row : Least)
  | scopePerService (at_ : SpecPlace) (service : String) (cause : ScopeCause)
  | notInService (at_ : SpecPlace) (service : String) (setting : ScopeSetting)
  | duplicateSetting (at_ : SpecPlace) (service : String) (setting : ScopeSetting)
  | boundField (at_ : SpecPlace) (service : String)

def Finding.kind : Finding → Illegal
  | .duplicateName .. => .duplicateName
  | .caseName .. => .caseName
  | .nameCharacters .. => .nameCharacters
  | .nameNotLiteral .. => .nameNotLiteral
  | .notFunctionBody .. => .notFunctionBody
  | .duplicateDeclaration .. => .duplicateDeclaration
  | .unknownTopic .. => .unknownTopic
  | .unknownHandle .. => .unknownHandle
  | .notPlain .. => .notPlain
  | .tableKey .. => .tableKey
  | .machineKey .. => .machineKey
  | .rejectionType .. => .rejectionType
  | .initialInstances .. => .initialInstances
  | .initialInvariant .. => .initialInvariant
  | .minimum _ => .minimum

/-- The items whose key an item before them in the list has: each name written a second time, at its own place. -/
def laterDups {α : Type} (key : α → String) : List α → List α
  | [] => []
  | x :: xs => xs.filter (key · == key x) ++ laterDups key xs

theorem nodup_of_laterDups {α : Type} {key : α → String} : {xs : List α} → laterDups key xs = [] → (xs.map key).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [laterDups, List.append_eq_nil_iff] at h
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_of_laterDups h.2⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    exact absurd (List.filter_eq_nil_iff.1 h.1 y hy) (by simp [he])

mutual
theorem Ty.beq_isKeyable : (t : Ty) → t.isKeyable = true → (x y : t.den0) → ((Ty.semWith Dsl.base t).2 x y = true ↔ x = y)
  | .int, _, x, y | .span, _, x, y => beq_iff_eq (α := Int) (a := x) (b := y)
  | .str, _, x, y => beq_iff_eq (α := Str) (a := x) (b := y)
  | .bool, _, x, y => beq_iff_eq (α := Bool) (a := x) (b := y)
  | .point _, _, x, y => beq_iff_eq (α := Int) (a := x) (b := y)
  | .id, _, x, y => ⟨fun h => @of_decide_eq_true _ (instDecidableEqIdV x y) h,
      fun h => @decide_eq_true _ (instDecidableEqIdV x y) h⟩
  | .tuple ts, h, x, y => Ty.beq_isKeyables ts h x y
  | .adt _ _ vs, h, x, y => Ty.beq_isKeyabless vs h x y
theorem Ty.beq_isKeyables : (ts : List Ty) → Ty.isKeyables ts = true → (x y : (Ty.semsWith Dsl.base ts).1) →
    ((Ty.semsWith Dsl.base ts).2 x y = true ↔ x = y)
  | [], _, (), () => by simp [Ty.semsWith]
  | t :: ts, h, (a, as), (b, bs) => by
    simp only [Ty.isKeyables, Bool.and_eq_true] at h
    have e1 := Ty.beq_isKeyable t h.1 a b
    have e2 := Ty.beq_isKeyables ts h.2 as bs
    show ((Ty.semWith Dsl.base t).2 a b && (Ty.semsWith Dsl.base ts).2 as bs) = true ↔ _
    constructor
    · intro hh
      simp only [Bool.and_eq_true] at hh
      obtain rfl := e1.1 hh.1
      obtain rfl := e2.1 hh.2
      rfl
    · intro hh
      cases hh
      simp [e1.2 rfl, e2.2 rfl]
theorem Ty.beq_isKeyabless : (vs : List (Alt Ty)) → Ty.isKeyabless vs = true → (x y : (Ty.semAltsWith Dsl.base vs).1) →
    ((Ty.semAltsWith Dsl.base vs).2 x y = true ↔ x = y)
  | [], _, x, _ => nomatch x
  | ⟨_, ts⟩ :: vs, h, x, y => by
    simp only [Ty.isKeyabless, Bool.and_eq_true] at h
    rcases x with a | a <;> rcases y with b | b
    · refine (Ty.beq_isKeyableFields ts h.1 a b).trans ⟨fun e => e ▸ rfl, fun e => ?_⟩
      cases e; rfl
    · exact ⟨fun e => (nomatch e), fun e => by cases e⟩
    · exact ⟨fun e => (nomatch e), fun e => by cases e⟩
    · refine (Ty.beq_isKeyabless vs h.2 a b).trans ⟨fun e => e ▸ rfl, fun e => ?_⟩
      cases e; rfl
theorem Ty.beq_isKeyableFields : (ts : List (Field Ty)) → Ty.isKeyableFields ts = true → (x y : (Ty.semFieldsWith Dsl.base ts).1) →
    ((Ty.semFieldsWith Dsl.base ts).2 x y = true ↔ x = y)
  | [], _, (), () => by simp [Ty.semFieldsWith]
  | ⟨_, t⟩ :: ts, h, (a, as), (b, bs) => by
    simp only [Ty.isKeyableFields, Bool.and_eq_true] at h
    have e1 := Ty.beq_isKeyable t h.1 a b
    have e2 := Ty.beq_isKeyableFields ts h.2 as bs
    show ((Ty.semWith Dsl.base t).2 a b && (Ty.semFieldsWith Dsl.base ts).2 as bs) = true ↔ _
    constructor
    · intro hh
      simp only [Bool.and_eq_true] at hh
      obtain rfl := e1.1 hh.1
      obtain rfl := e2.1 hh.2
      rfl
    · intro hh
      cases hh
      simp [e1.2 rfl, e2.2 rfl]
end

section
variable {d e c : Ty}


def DeclKind.text : DeclKind → String
  | .command => "command"
  | .query => "query"
  | .ownCommand => "own command"
  | .ownQuery => "own query"
  | .externalCommand => "external command"
  | .externalQuery => "external query"
  | .topic => "topic"

def DeclKind.isExternal : DeclKind → Bool
  | .externalCommand | .externalQuery => true
  | .command | .query | .ownCommand | .ownQuery | .topic => false

def DeclaredV.kind : DeclaredV T d e c → DeclKind
  | .command .. => .command
  | .query .. => .query
  | .ownCommand .. => .ownCommand
  | .ownQuery .. => .ownQuery
  | .externalCommand .. => .externalCommand
  | .externalQuery .. => .externalQuery
  | .topic .. => .topic

def DeclaredV.types : DeclaredV T d e c → List Ty
  | .command x => [d, e, c, x.payload, x.rejection]
  | .query x => [d, c, x.payload, x.result]
  | .ownCommand x => [d, e, x.payload, x.rejection]
  | .ownQuery x => [d, x.payload, x.result]
  | .externalCommand _ i o j _ => [i, o, j]
  | .externalQuery _ i o _ _ => [i, o]
  | .topic _ t _ => [t]

def DeclaredV.wireTypes : DeclaredV T d e c → List Ty
  | .command x | .ownCommand x => [x.payload, x.rejection]
  | .query x | .ownQuery x => [x.payload, x.result]
  | decl => decl.types

structure HandleKey where
  kind : DeclKind
  name : HandleName
  types : List Ty

def HandleKey.same (a b : HandleKey) : Bool :=
  a.kind == b.kind && a.name == b.name && (Ty.sames a.types b.types).isSome

theorem HandleKey.same_iff {a b : HandleKey} :
    a.same b = true ↔ a.kind = b.kind ∧ a.name = b.name ∧ a.types = b.types := by
  simp only [HandleKey.same, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hk, hn⟩, ht⟩
    obtain ⟨⟨h⟩, -⟩ := Option.isSome_iff_exists.1 ht
    exact ⟨hk, hn, h⟩
  · rintro ⟨hk, hn, ht⟩
    exact ⟨⟨hk, hn⟩, ht ▸ Ty_sames_self _⟩

def DeclaredV.key (decl : DeclaredV T d e c) : HandleKey := ⟨decl.kind, decl.handle, decl.types⟩

/-- What a sent handle is found by (`HandleSite.names`): its kind, name and wire types. -/
def DeclaredV.wireKey (decl : DeclaredV T d e c) : HandleKey := ⟨decl.kind, decl.handle, decl.wireTypes⟩

end

def Ty.rejectable : Ty → Bool
  | .adt i _ _ => i == PreludeTy.never.index || decide (UserDecl i)
  | _ => false

def collectionFields : Ty → List String
  | .adt _ _ vs => vs.flatMap fun a => ((labelKeys a.labels).zip a.tys).filterMap fun (key, f) => match f with
    | .table .. | .bag _ | .list _ => some key
    | _ => none
  | .int | .str | .bool | .list _ | .tuple _ | .fn .. | .param _ | .bag _ | .table .. | .point _ | .span | .id
  | .dsl .. => []

def Var.isHere {Γ : List Ty} {t : Ty} : Var Γ t → Bool
  | .here => true
  | .there _ => false

section
variable {G : List Ty}

def ExprAt.fieldOfHere? {Γ : List Ty} {t : Ty} : Expr T G Γ t → Option (String × Nat)
  | .field label k _ (.var x) _ => if x.isHere then some (label, k) else none
  | _ => none

def ExprAt.projection? (tbl : GlobalTable (Option (String × Nat)) G) {Γ : List Ty} {t : Ty} : Expr T G Γ t → Option (String × Nat)
  | .lam body => body.fieldOfHere?
  | .global v => v.entry tbl
  | _ => none

end

def Defs.projections {G : List Ty} (defs : Defs T G) : GlobalTable (Option (String × Nat)) G := defs.table (·.projection? ·)

def CollectionV.projects {d : Ty} : CollectionV T d → Option (String × Nat)
  | .table _ _ f | .bag _ f | .list _ f => f.source.body.projection? f.source.defs.projections
  | .instances .. => none

def CollectionV.reads {d : Ty} (c : CollectionV T d) : Option String := c.projects.map (·.1)

def CollectionV.field? {d : Ty} (c : CollectionV T d) : Option Nat := c.projects.map (·.2)

def CollectionV.text {d : Ty} : CollectionV T d → Option String
  | .instances m _ _ => some s!"the instances of {m}"
  | c => c.reads.map (s!"the field {·}")

inductive HandleSite where
  | command (handle : HandleName) (data event caller payload rejection : Ty)
  | query (handle : HandleName) (data caller payload result : Ty)
  | ownCommand (handle : HandleName) (data event payload rejection : Ty)
  | ownQuery (handle : HandleName) (data payload result : Ty)
  | externalCommand (handle : HandleName) (payload result rejection : Ty)
  | externalQuery (handle : HandleName) (payload result : Ty)

namespace HandleSite

def kind : HandleSite → DeclKind
  | .command .. => .command
  | .query .. => .query
  | .ownCommand .. => .ownCommand
  | .ownQuery .. => .ownQuery
  | .externalCommand .. => .externalCommand
  | .externalQuery .. => .externalQuery

def handle : HandleSite → HandleName
  | .command n .. | .query n .. | .ownCommand n .. | .ownQuery n .. | .externalCommand n .. | .externalQuery n .. => n

abbrev name (h : HandleSite) : String := h.handle.name

def types : HandleSite → List Ty
  | .command _ r e c i j => [r, e, c, i, j]
  | .query _ r c i o => [r, c, i, o]
  | .ownCommand _ r e i j => [r, e, i, j]
  | .ownQuery _ r i o => [r, i, o]
  | .externalCommand _ i o j => [i, o, j]
  | .externalQuery _ i o => [i, o]

def wireTypes : HandleSite → List Ty
  | .command _ _ _ _ i j | .ownCommand _ _ _ i j => [i, j]
  | .query _ _ _ i o | .ownQuery _ _ i o => [i, o]
  | h => h.types

def declaredBy {d e c : Ty} (h : HandleSite) (n : HandleName) (decl : DeclaredV T d e c) : Bool :=
  decl.key.same ⟨h.kind, n, h.types⟩

def names {d e c : Ty} (h : HandleSite) (decl : DeclaredV T d e c) : Bool :=
  decl.wireKey.same ⟨h.kind, h.handle, h.wireTypes⟩

theorem names_ownCommand {n : HandleName} {d e i j d' e' c' : Ty} {x : OwnCommandV T d' e'} :
    (HandleSite.ownCommand n d e i j).names (.ownCommand (c := c') x) = true ↔
      x.handle = n ∧ x.payload = i ∧ x.rejection = j := by
  simp [names, HandleSite.handle, DeclaredV.wireKey, HandleKey.same_iff, DeclaredV.kind, HandleSite.kind,
    DeclaredV.handle, HandleSite.wireTypes, DeclaredV.wireTypes]

theorem names_ownQuery {n : HandleName} {d i o d' e' c' : Ty} {x : OwnQueryV T d'} :
    (HandleSite.ownQuery n d i o).names (.ownQuery (e := e') (c := c') x) = true ↔
      x.handle = n ∧ x.payload = i ∧ x.result = o := by
  simp [names, HandleSite.handle, DeclaredV.wireKey, HandleKey.same_iff, DeclaredV.kind, HandleSite.kind,
    DeclaredV.handle, HandleSite.wireTypes, DeclaredV.wireTypes]

end HandleSite

/-- The handle a built-in makes, named by the function it is the body of. -/
def handleOf : (p : Prim) → List Ty → p.Lit → Option HandleSite
  | .externalCommand, [i, o, j], n => some (.externalCommand n i o j)
  | .externalQuery, [i, o], n => some (.externalQuery n i o)
  | .command, [r, e, c, i, j], n => some (.command n r e c i j)
  | .query, [r, c, i, o], n => some (.query n r c i o)
  | .ownCommand, [r, e, i, j], n => some (.ownCommand n r e i j)
  | .ownQuery, [r, i, o], n => some (.ownQuery n r i o)
  | _, _, _ => none

def handleAt {G Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) (_args : Exprs T G Γ ps) : Option HandleSite :=
  match f with
  | .prim p ts _ pl => handleOf p ts pl.lit
  | _ => none

/-- `handleAt`, with the place of the built-in that makes the handle. -/
def handleAtPlaced {G Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) (_args : Exprs T G Γ ps) :
    Option (SpecPlace × HandleSite) :=
  match f with
  | .prim p ts _ pl => (handleOf p ts pl.lit).map (pl.place, ·)
  | _ => none

theorem handleAtPlaced_snd {G Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) (args : Exprs T G Γ ps) :
    (handleAtPlaced f args).map (·.2) = handleAt f args := by
  unfold handleAtPlaced handleAt
  split <;> simp [Function.comp_def]

section
variable {G : List Ty}

def Prim.spanUnit : Prim → Option Int
  | .durationMilliseconds => some 1
  | .durationSeconds => some 1000
  | .durationMinutes => some 60000
  | .durationHours => some 3600000
  | _ => none

inductive Lit where
  | int (n : Int)
  | str (s : Str)

inductive Arg where
  | lit (l : Lit)
  | now
  | span (ms : Int)
  | other

def constCall? {Γ ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) (args : Exprs T G Γ ps) : Option (AnyVar G) :=
  match f with
  | .global v => match args with
    | .nil => some ⟨_, v⟩
    | .cons .. => none
  | _ => none

def constOf (tbl : GlobalTable Arg G) {Γ ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) (args : Exprs T G Γ ps) : Option Arg :=
  (constCall? f args).map (·.2.entry tbl)

def globalConst? (tbl : GlobalTable Arg G) {t : Ty} (v : Var G t) : Option Arg :=
  match t with
  | .fn _ _ => none
  | _ => some (v.entry tbl)

def ExprAt.intConst (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} : Expr T G Γ t → Option Int
  | .int n => some n
  | .neg e => (e.intConst tbl).map (- ·)
  | .bin .add l r _ => return (← l.intConst tbl) + (← r.intConst tbl)
  | .bin .sub l r _ => return (← l.intConst tbl) - (← r.intConst tbl)
  | .bin .mul l r _ => return (← l.intConst tbl) * (← r.intConst tbl)
  | .call f args => match constOf tbl f args with
    | some (.lit (.int n)) => some n
    | _ => none
  | .global v => match globalConst? tbl v with
    | some (.lit (.int n)) => some n
    | _ => none
  | _ => none

def ExprAt.litArg? (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} : Expr T G Γ t → Option Lit
  | .str s => some (.str s)
  | e@(.call f args) => match constOf tbl f args with
    | some (.lit l) => some l
    | _ => (e.intConst tbl).map .int
  | .global v => match globalConst? tbl v with
    | some (.lit l) => some l
    | _ => none
  | e => (e.intConst tbl).map .int

mutual
def ExprAt.spanConst (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} : Expr T G Γ t → Option Int
  | .call f args => match constOf tbl f args with
    | some (.span ms) => some ms
    | _ => match f, args with
      | .prim p _ _ _, args => ExprsAt.primSpan tbl p args
      | _, _ => none
  | _ => none
def ExprsAt.primSpan (tbl : GlobalTable Arg G) (p : Prim) {Γ ps : List Ty} : Exprs T G Γ ps → Option Int
  | .cons n .nil => return (← p.spanUnit) * (← n.intConst tbl)
  | .cons l (.cons r .nil) => if p == .durationAdd then return (← l.spanConst tbl) + (← r.spanConst tbl) else none
  | _ => none
end

def ExprAt.arg (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : Arg :=
  match e.litArg? tbl, e.spanConst tbl with
  | some l, _ => .lit l
  | none, some ms => .span ms
  | none, none => match e with
    | .field (i := i) _ k _ _ _ => if (PreludeTy.all[i]?.bind (·.nowField)) == some k then .now else .other
    | _ => .other

def ExprsAt.args (tbl : GlobalTable Arg G) {Γ ps : List Ty} : Exprs T G Γ ps → List Arg
  | .cons e es => e.arg tbl :: es.args tbl
  | .nil => []

def ExprAt.constArg (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} : Expr T G Γ t → Arg
  | .lam body => match body.arg tbl with
    | .now => .other
    | a => a
  | e => e.arg tbl

def Defs.consts {G : List Ty} (defs : Defs T G) : GlobalTable Arg G := defs.table (·.constArg ·)

/-- A built-in the program names, at its place: called with these arguments, or as a value. -/
inductive PrimUse where
  | call (p : Prim) (args : List Arg) (place : SpecPlace)
  | value (p : Prim) (place : SpecPlace)

def PrimUse.prim : PrimUse → Prim
  | .call p .. | .value p _ => p

def PrimUse.place : PrimUse → SpecPlace
  | .call _ _ pl | .value _ pl => pl

def primUseAt (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r))
    (args : Exprs T G Γ ps) : Option PrimUse :=
  match f with
  | .prim p _ _ pl => if want p then some (.call p (args.args tbl) pl.place) else none
  | _ => none

mutual
def ExprAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Expr T G Γ t → List PrimUse
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  | .prim p _ _ pl => if want p then [.value p pl.place] else []
  | .ctor _ es _ | .tuple es _ => ExprsAt.primUses tbl want es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.primUses tbl want e
  | .update e p _ => ExprAt.primUses tbl want e ++ PatchAt.primUses tbl want p
  | .call f args => match primUseAt tbl want f args with
    | some u => u :: ExprsAt.primUses tbl want args
    | none => ExprAt.primUses tbl want f ++ ExprsAt.primUses tbl want args
  | .let_ e body | .bin _ e body _ => ExprAt.primUses tbl want e ++ ExprAt.primUses tbl want body
  | .case e cs _ _ => ExprAt.primUses tbl want e ++ ClausesAt.primUses tbl want cs
  | .list items _ => ItemsAt.primUses tbl want items
  | .close _ env _ _ _ body | .closeRequest _ env _ _ _ _ body => ExprsAt.primUses tbl want env ++ ExprAt.primUses tbl want body
def ExprsAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ ts : List Ty} : Exprs T G Γ ts → List PrimUse
  | .nil => []
  | .cons e es => ExprAt.primUses tbl want e ++ ExprsAt.primUses tbl want es
def ItemsAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Items T G Γ t → List PrimUse
  | .nil => []
  | .cons e es => ExprAt.primUses tbl want e ++ ItemsAt.primUses tbl want es
def PatchAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ ts : List Ty} : Patch T G Γ ts → List PrimUse
  | .nil => []
  | .keep rest => PatchAt.primUses tbl want rest
  | .set e rest => ExprAt.primUses tbl want e ++ PatchAt.primUses tbl want rest
def ClausesAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    Clauses T G Γ t r sh ne → List PrimUse
  | .nil => []
  | .cons _ body rest => ExprAt.primUses tbl want body ++ ClausesAt.primUses tbl want rest
  | .guarded _ g body rest => ExprAt.primUses tbl want g ++ ExprAt.primUses tbl want body ++ ClausesAt.primUses tbl want rest
end

end

def Defs.stepPrimUses (want : Prim → Bool) : {G : List Ty} → Defs T G → List PrimUse
  | [], .nil => []
  | _ :: _, .snoc defs t body => defs.stepPrimUses want ++ if t.ofModel then [] else body.primUses defs.consts want

def Defs.outsideNames {G : List Ty} (defs : Defs T G) : List (Option Str) :=
  (defs.stepPrimUses (· == .outsideId)).map fun
    | .call _ (.lit (.str s) :: _) _ => some s
    | _ => none

def Defs.outsideNameRules {G : List Ty} (defs : Defs T G) : List Finding :=
  (defs.stepPrimUses (· == .outsideId)).filterMap fun
    | .call _ (.lit (.str _) :: _) _ => none
    | u => some (.nameNotLiteral u.place .outsideId)

def Defs.primUsesAll (want : Prim → Bool) : {G : List Ty} → Defs T G → List PrimUse
  | [], .nil => []
  | _ :: _, .snoc defs _ body => defs.primUsesAll want ++ body.primUses defs.consts want

def Defs.freshNames {G : List Ty} (defs : Defs T G) : List (Option String) :=
  (defs.primUsesAll (· == .fresh)).map fun
    | .call _ [_, .lit (.str s)] _ => some s.1
    | _ => none

def Defs.freshNameRules {G : List Ty} (defs : Defs T G) : List Finding :=
  (defs.primUsesAll (· == .fresh)).filterMap fun
    | .call _ [_, .lit (.str _)] _ => none
    | u => some (.nameNotLiteral u.place .fresh)

/-- A subscription's topic as `<declaring side>.<name>`, which a trace's event line names by its `declaredBy` and `name`. -/
def ServiceV.eventName (v : ServiceV T) (sub : SubscriptionV T String v.event) : String := sub.declaredBy ++ "." ++ sub.name

def ServiceV.eventNames (v : ServiceV T) : List String := v.subscriptions.map v.eventName

/-- `ServiceV.eventName` before check, where a subscription to an undeclared topic keeps its name. -/
def UnresolvedService.eventName (v : UnresolvedService T) (sub : SubscriptionV T (Option String) v.event) : String :=
  match sub.declaredBy with
  | some o => o ++ "." ++ sub.name
  | none => sub.name

def UnresolvedService.eventNames (v : UnresolvedService T) : List String := v.subscriptions.map v.eventName

def ServiceIn.lists {O N : Type} (v : ServiceIn T O N) (h : HandleSite) : Bool :=
  match h with
  | .ownCommand .. => v.ownCommands.any fun x => h.names (.ownCommand (c := v.caller) x)
  | .ownQuery .. => v.ownQueries.any fun x => h.names (.ownQuery (e := v.event) (c := v.caller) x)
  | .command .. | .query .. | .externalCommand .. | .externalQuery .. => true

def Least.below (rows : List Least) : List Least :=
  rows.filterMap fun r => if r.value < r.least then some r else none

theorem Least.floors_of_below {rows : List Least} (h : Least.below rows = []) : ∀ r ∈ rows, r.least ≤ r.value := by
  intro r hr
  have := List.filterMap_eq_nil_iff.1 h r hr
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at this
  omega

def UnresolvedService.leasts (v : UnresolvedService T) : List Least :=
  ⟨v.place, "cascade_limit", v.cascadeLimit, .zero⟩ ::
    (v.machines.filterMap fun m => match m.timers with
      | some ⟨_, .lateByAtMost b pl⟩ => some ⟨pl, "late_by_at_most", b, .zero⟩
      | _ => none) ++
    v.deadlines.map fun r => ⟨r.place, "within", r.within, .zero⟩

structure ServiceFindings where
  inits : List Finding
  initialInvariants : List Finding
  names : List Finding
  subscriptionNames : List Finding
  wireTypes : List Finding
  stateTypes : List Finding
  unknown : List Finding
  rejections : List Finding
  keys : List Finding
  minimums : List Finding
  tableKeys : List Finding

def ServiceFindings.rules : List (ServiceFindings → List Finding) :=
  [inits, initialInvariants, names, subscriptionNames, wireTypes, stateTypes, unknown, rejections, keys, minimums, tableKeys]

def ServiceFindings.all (f : ServiceFindings) : List Finding := ServiceFindings.rules.flatMap (· f)

def ServiceIn.lineTypes {O N : Type} (v : ServiceIn T O N) : List (String × Ty) :=
  [("caller", v.caller), ("event", v.event)] ++
    v.commands.flatMap (fun c => [(c.name ++ " payload", c.payload), (c.name ++ " rejection", c.rejection)]) ++
    v.queries.flatMap (fun q => [(q.name ++ " payload", q.payload), (q.name ++ " result", q.result)]) ++
    v.ownCommands.flatMap (fun c => [(c.name ++ " payload", c.payload), (c.name ++ " rejection", c.rejection)]) ++
    v.ownQueries.flatMap (fun q => [(q.name ++ " payload", q.payload), (q.name ++ " result", q.result)])

def finIdx {α : Type} (xs : List α) (p : α → Bool) : Option (Fin xs.length) :=
  (List.finRange xs.length).find? fun i => p (xs.get i)

/-- A type of the spec at the place that writes it, with what it is and whose it is. -/
structure TypeAt where
  ty : Ty
  place : SpecPlace
  role : TypeRole
  name : String

/-- The service's line types (`lineTypes`), each at the place that writes it. -/
def ServiceIn.lineTypesAt {O N : Type} (v : ServiceIn T O N) : List TypeAt :=
  [⟨v.caller, v.place, .caller, v.name⟩, ⟨v.event, v.place, .event, v.name⟩] ++
    v.commands.flatMap (fun c => [⟨c.payload, c.place, .payload, c.name⟩, ⟨c.rejection, c.place, .rejection, c.name⟩]) ++
    v.queries.flatMap (fun q => [⟨q.payload, q.place, .payload, q.name⟩, ⟨q.result, q.place, .result, q.name⟩]) ++
    v.ownCommands.flatMap (fun c => [⟨c.payload, c.place, .payload, c.name⟩, ⟨c.rejection, c.place, .rejection, c.name⟩]) ++
    v.ownQueries.flatMap fun q => [⟨q.payload, q.place, .payload, q.name⟩, ⟨q.result, q.place, .result, q.name⟩]

theorem ServiceIn.lineTypesAt_tys {O N : Type} (v : ServiceIn T O N) : v.lineTypesAt.map (·.ty) = v.lineTypes.map (·.2) := by
  simp [ServiceIn.lineTypesAt, ServiceIn.lineTypes, List.map_flatMap]

def DeclaredV.place {d e c : Ty} : DeclaredV T d e c → SpecPlace
  | .command x => x.place
  | .query x => x.place
  | .ownCommand x => x.place
  | .ownQuery x => x.place
  | .externalCommand _ _ _ _ pl | .externalQuery _ _ _ _ pl | .topic _ _ pl => pl

/-- The event type of each topic the service declares, at its declaration. -/
def ServiceIn.topicsAt {O N : Type} (v : ServiceIn T O N) : List TypeAt :=
  v.declarations.filterMap fun d => d.topic?.map fun (n, t) => ⟨t, d.place, .event, n.name⟩

theorem ServiceIn.topicsAt_tys {O N : Type} (v : ServiceIn T O N) : v.topicsAt.map (·.ty) = v.topics.map (·.2) := by
  simp only [ServiceIn.topicsAt, ServiceOf.topics, List.map_filterMap]
  congr 1; funext d; cases d <;> rfl

def ServiceIn.stateTypesAt {O N : Type} (v : ServiceIn T O N) : List TypeAt :=
  ⟨v.data, v.place, .data, v.name⟩ :: v.machines.map fun m => ⟨m.state, m.place, .state, m.name⟩

/-- The names of a service's commands and queries, each at its declaration. -/
def ServiceIn.requestNames {O N : Type} (v : ServiceIn T O N) : List (String × SpecPlace) :=
  v.commands.map (fun c => (c.name, c.place)) ++ v.queries.map (fun q => (q.name, q.place)) ++
    v.ownCommands.map (fun c => (c.name, c.place)) ++ v.ownQueries.map fun q => (q.name, q.place)

/-- Every name a service declares, of any kind, at the place that declares it: its commands and queries, its
machines, its topics, its reactions and its deadlines. -/
def ServiceIn.declaredNames {O N : Type} (v : ServiceIn T O N) : List (String × SpecPlace) :=
  v.requestNames ++ (v.machines.map (fun m => (m.name, m.place)) ++
    ((v.declarations.filterMap fun d => d.topic?.map fun (n, _) => (n.name, d.place)) ++
      v.reactions.map (fun x => (x.name, x.place)) ++ v.deadlines.map fun r => (r.name, r.place)))

def UnresolvedService.findings (v : UnresolvedService T) : ServiceFindings :=
  let inits := v.machines.filterMap fun m => if (m.instances.fn (v.initial, ())).isEmpty then none else
    some (.initialInstances m.place v.name m.name)
  let initialInvariants := match Step.broken (rulesAt v.invariants v.initial) with
    | [] => []
    | rules => [.initialInvariant v.place v.name rules]
  let names := (laterDups (·.1) v.declaredNames).map fun (n, pl) => .duplicateName pl .service n
  let subscriptionNames := (laterDups v.eventName v.subscriptions).map fun sub =>
    .duplicateName sub.place .service (v.eventName sub)
  let wireList := v.lineTypesAt ++ v.topicsAt
  let wireTypes := wireList.filterMap fun x => if x.ty.isPlain then none else some (.notPlain x.place x.role x.name)
  let stateTypes := v.stateTypesAt.filterMap fun x =>
    if x.ty.isPlain then none else some (.notPlain x.place x.role x.name)
  let unknown := v.subscriptions.filterMap fun sub =>
    if sub.declaredBy.isSome then none else some (.unknownTopic sub.place v.name sub.name)
  let rejections := (v.commands.filterMap fun c => if c.rejection.rejectable then none else
    some (.rejectionType c.place .command c.name)) ++ v.ownCommands.filterMap fun c => if c.rejection.rejectable then none else
    some (.rejectionType c.place .ownCommand c.name)
  let keys := v.machines.filterMap fun m => if m.key.orderable && m.key.ordered then none else
    some (.machineKey m.place v.name m.name)
  let minimums := (Least.below v.leasts).map .minimum
  let tableKeys := (wireList ++ v.stateTypesAt ++ v.machines.map fun m => (⟨m.key, m.place, .key, m.name⟩ : TypeAt)).filterMap
    fun x => if x.ty.keysKeyable then none else some (.tableKey x.place x.role x.name)
  { inits, initialInvariants, names, subscriptionNames, wireTypes, stateTypes, unknown, rejections, keys, minimums, tableKeys }

structure ExternalFindings where
  wireNames : List Finding
  wireTypes : List Finding
  rejections : List Finding
  tableKeys : List Finding

def ExternalFindings.rules : List (ExternalFindings → List Finding) :=
  [wireNames, wireTypes, rejections, tableKeys]

def ExternalFindings.all (f : ExternalFindings) : List Finding := ExternalFindings.rules.flatMap (· f)

def ExternalV.findings (x : ExternalV T) : ExternalFindings :=
  let all := x.declarations
  let wireNames := (laterDups (·.name) all).map fun d => .duplicateName d.place .external d.name
  let wireTypes := (all.filter fun d => !d.wireTypes.all Ty.isPlain).map fun d =>
    .notPlain d.place .declared d.name
  let rejections := all.filterMap fun
    | .externalCommand n _ _ j pl => if j.rejectable then none else some (.rejectionType pl .externalCommand n.name)
    | _ => none
  let tableKeys := (all.filter fun d => !d.wireTypes.all Ty.keysKeyable).map fun d =>
    .tableKey d.place .declared d.name
  { wireNames, wireTypes, rejections, tableKeys }

structure SpecFindings where
  topNames : List Finding
  sharedOwners : List Finding
  perService : List Finding
  perExternal : List Finding
  unknownHandles : List Finding
  unlistedSends : List Finding
  capturedKeys : List Finding

def SpecFindings.rules : List (SpecFindings → List Finding) :=
  [topNames, sharedOwners, perService, perExternal, unknownHandles, unlistedSends, capturedKeys]

def SpecFindings.all (f : SpecFindings) : List Finding := SpecFindings.rules.flatMap (· f)

def UnresolvedSpec.findings (s : UnresolvedSpec T) (handles : List (SpecPlace × HandleSite)) (P : List (AnySite T))
    (sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite) : SpecFindings :=
  let tops := s.services.map (fun v => (v.name, v.place)) ++ s.externals.map fun x => (x.name, x.place)
  let topNames := (laterDups (·.1) tops).map fun (n, pl) => .duplicateName pl .spec n
  let entries : List (String × HandleKey × SpecPlace) :=
    s.services.flatMap (fun v => v.declarations.map fun d => (v.name, d.key, d.place)) ++
      s.externals.flatMap fun x => x.declarations.map fun d => (x.name, d.key, d.place)
  let sharedOwners := entries.zipIdx.filterMap fun ((o, key, pl), k) =>
    ((entries.take k).find? fun (o', key', _) => o' != o && key.same key').map fun (o', _) =>
      .duplicateDeclaration pl key.kind key.name.name o'
  let perService := s.services.flatMap fun v => v.findings.all
  let perExternal := s.externals.flatMap (·.findings.all)
  let unknownHandles := handles.attach.filterMap fun ⟨(pl, h), _⟩ =>
    if !h.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => h.declaredBy h.handle d then none
    else some (.unknownHandle pl h.kind h.name)
  let unlistedSends := s.services.attach.flatMap fun ⟨v, hv⟩ => (sent v hv).attach.filterMap fun ⟨h, _⟩ =>
    if v.lists h then none else some (.unknownHandle v.place h.kind h.name)
  let capturedKeys := (structureFreeSites P).filterMap fun ⟨Γ, _, site⟩ => if (Ty.tuple Γ).keysKeyable then none else
    some (.tableKey site.site.place .captured site.site.global)
  { topNames, sharedOwners, perService, perExternal, unknownHandles, unlistedSends, capturedKeys }

def UnresolvedSpec.illegal (s : UnresolvedSpec T) (handles : List (SpecPlace × HandleSite)) (P : List (AnySite T))
    (sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite) : List Finding :=
  (s.findings handles P sent).all.eraseDups

theorem nil_of_rules {F β : Type} {rules : List (F → List β)} {f : F} (h : rules.flatMap (· f) = []) {r : F → List β}
    (hr : r ∈ rules) : r f = [] :=
  List.flatMap_eq_nil_iff.1 h r hr

def UnresolvedService.inputKind {d e c : Ty} (v : UnresolvedService T) : DeclaredV T d e c → Bool
  | .topic n t _ => v.subscriptions.any fun sub => sub.handle == n && (Ty.same sub.event t).isSome
  | decl@(.command _) | decl@(.query _) => v.declarations.any (·.key.same decl.key)
  | decl => v.declared.any fun (_, decl') => decl'.key.same decl.key

def DeclKind.named (k : DeclKind) : Option String → String → String
  | some o, n => s!"{k.text} {o}.{n}"
  | none, n => s!"{k.text} {n}"

/-- The owner of the input kind a `values_for` names, read from the service's subscriptions (each owner by `own`) or
the externals' declarations it may request; none for a command or query of the service's own, or a kind it does not
take. -/
def ValuesForV.ownerBy {O M N : Type} (v : ServiceIn T O M) (own : O → Option String) (vs : ValuesForV T N) : Option String :=
  match vs.input with
  | .topic n t _ => (v.subscriptions.find? fun sub => sub.handle == n && (Ty.same sub.event t).isSome).bind (own ·.declaredBy)
  | d => (v.declared.find? fun (_, d') => d'.key.same d.key).map (·.1)

def ValuesForV.owner {N : Type} (v : ServiceV T) (vs : ValuesForV T N) : Option String := vs.ownerBy v some

def ValuesForV.text {N : Type} (v : UnresolvedService T) (vs : ValuesForV T N) : String :=
  vs.input.kind.named (vs.ownerBy v id) vs.input.name

def ModelV.leasts (m : ModelV T Int) : List Least :=
  ⟨m.place, "resource_limit", m.resourceLimit, .one⟩ :: ⟨m.place, "try_limit", m.tryLimit, .one⟩ ::
    m.budgets.map (fun b => ⟨b.place, b.measure.dslName, b.limit, .zero⟩) ++
    m.scopes.flatMap fun sc =>
    [⟨sc.boundsPlace, "max_items", sc.maxItems, .zero⟩] ++
      sc.except.map (fun c => ⟨c.place, "max_items", c.maxItems, .zero⟩) ++
      [⟨sc.explorePlace, "max_depth", sc.maxDepth, .zero⟩, ⟨sc.explorePlace, "max_states", sc.maxStates, .one⟩] ++
      sc.advances.zipIdx.map (fun (w, k) => ⟨sc.explorePlace, s!"advances[{k + 1}]", w, .one⟩) ++
      (sc.values :: sc.valuesExcept.map (·.values)).map (fun vs => ⟨vs.place, "outside_ids", vs.outsideIds, .zero⟩) ++
      [⟨sc.searchPlace, "max_steps", sc.maxSteps, .one⟩]

/-- The one scope the model gives the service named `service`, of its data type `data`, or why there is none. -/
def ModelV.scopeFor (m : ModelV T Int) (service : String) (data : Ty) : Except ModelFinding { sc : ScopeV T Int // sc.data = data } :=
  match m.scopes.filter (·.service == service) with
  | [] => .error (.scopePerService m.place service .none)
  | [sc] => match Ty.same sc.data data with
    | some ⟨h⟩ => .ok ⟨sc, h⟩
    | none => .error (.scopePerService sc.place service .unknown)
  | _ :: sc :: _ => .error (.scopePerService sc.place service .several)

theorem ModelV.scopeFor_mem {m : ModelV T Int} {service : String} {data : Ty} {sc : { sc : ScopeV T Int // sc.data = data }}
    (h : m.scopeFor service data = .ok sc) : sc.1 ∈ m.scopes := by
  unfold ModelV.scopeFor at h
  split at h
  · cases h
  · rename_i sc' hf
    split at h
    · cases h
      exact (List.mem_filter.1 (hf ▸ List.mem_singleton_self sc')).1
    · cases h
  · cases h

def ModelV.illegal (spec : UnresolvedSpec T) (m : ModelV T Int) : List ModelFinding :=
  let services := spec.services.map (·.name)
  let limit := (Least.below m.leasts).map .minimum
  let unknown := (m.scopes.filter fun sc => !services.contains sc.service).map fun sc =>
    .scopePerService sc.place sc.service .unknown
  let perService := spec.services.flatMap fun (v : UnresolvedService T) =>
    match m.scopeFor v.name v.data with
    | .error f => [f]
    | .ok ⟨sc, hd⟩ =>
      let values := (sc.valuesExcept.filter fun vs => !v.inputKind vs.input).map (fun vs =>
          .notInService vs.place v.name .valuesFor) ++
        (laterDups (·.text v) sc.valuesExcept).map fun vs => .duplicateSetting vs.place v.name .valuesFor
      let b := sc.boundsAt hd
      let fields := collectionFields v.data
      let named := b.except.map fun c => match c.of with
        | .instances m _ _ => if v.machines.any (·.name == m) then c.of.text else none
        | _ => if (c.of.reads.filter fields.contains).isSome then c.of.text else none
      let boundFindings := (laterDups (·.1) ((b.except.zip named).filterMap fun (c, n) => n.map (·, c.place))).map
          (fun (_, pl) => .duplicateSetting pl v.name .bound) ++
        ((b.except.zip named).filterMap fun (c, n) => if n.isSome then none else some (match c.of with
          | .instances .. => .notInService c.place v.name .instancesBound
          | _ => .boundField c.place v.name)) ++
        sc.notCollections.map (.boundField · v.name)
      values ++ boundFindings
  limit ++ unknown ++ perService

theorem ModelV.floors_of_illegal {spec : UnresolvedSpec T} {m : ModelV T Int} (h : m.illegal spec = []) :
    ∀ r ∈ m.leasts, r.least ≤ r.value := by
  simp only [ModelV.illegal] at h
  exact Least.floors_of_below (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1)

theorem ModelV.resourceLimit_pos {m : ModelV T Int} (hf : ∀ r ∈ m.leasts, r.least ≤ r.value) :
    0 < m.toNat.resourceLimit := by
  have := hf _ List.mem_cons_self
  simp only [Least.least, Floor.int] at this
  simp only [ModelV.toNat]
  omega

theorem ModelV.scopeFor_ok {spec : UnresolvedSpec T} {m : ModelV T Int} (h : m.illegal spec = []) {v : UnresolvedService T}
    (hv : v ∈ spec.services) {f : ModelFinding} (hf : m.scopeFor v.name v.data = .error f) : False := by
  simp only [ModelV.illegal] at h
  have hv' := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2 v hv
  rw [hf] at hv'
  cases hv'

def RuleV.names {t : Ty} (rs : List (RuleV T t)) : List String := rs.map (·.name.1)

def UnresolvedService.ruleNameRules (v : UnresolvedService T) : List Finding :=
  let check {t : Ty} (rs : List (RuleV T t)) : List Finding :=
    (laterDups (·.name.1) rs).map fun r => .duplicateName r.place .ruleList r.name.1
  check v.invariants ++ v.machines.flatMap (fun m => check m.invariants) ++
    v.commands.flatMap (fun c => check c.validates ++ check c.ensures) ++ v.queries.flatMap (fun q => check q.validates) ++
    v.ownCommands.flatMap (fun c => check c.validates ++ check c.ensures) ++ v.ownQueries.flatMap fun q => check q.validates

/-- Each item whose name differs only by ASCII case from an earlier item's, with that earlier item; an item whose name
an earlier item has exactly is a duplicate, not a twin. -/
def caseTwins {α : Type} (name : α → String) (xs : List α) : List (α × α) :=
  xs.zipIdx.filterMap fun (x, k) =>
    if (xs.take k).any (name · == name x) then none
    else ((xs.take k).find? fun y => (name y).toLower == (name x).toLower).map (·, x)

def caseNameRules (declared : List (TypeDecl × SpecPlace)) : List Finding :=
  declared.flatMap fun (d, pl) => (caseTwins (·.name) d.variants).map fun (y, x) => .caseName pl x.name y.name

/-- Whether a name is one an id holds as written: a lower-case ASCII letter, then lower-case ASCII letters, digits
and `_`. -/
def nameOk (s : String) : Bool :=
  match s.toList with
  | c :: cs => c.isLower && cs.all fun c => c.isLower || c.isDigit || c == '_'
  | [] => false

/-- Every name the spec gives as a string, at the place that gives it; a handle's name is its function's. -/
def UnresolvedSpec.givenNames (s : UnresolvedSpec T) : List (String × SpecPlace) :=
  let rules {t : Ty} (rs : List (RuleV T t)) : List (String × SpecPlace) := rs.map fun r => (r.name.1, r.place)
  s.services.flatMap (fun v =>
    (v.name, v.place) :: v.machines.map (fun m => (m.name, m.place)) ++ v.reactions.map (fun x => (x.name, x.place)) ++
      v.deadlines.map (fun r => (r.name, r.place)) ++
      rules v.invariants ++ v.machines.flatMap (fun m => rules m.invariants) ++
      v.commands.flatMap (fun c => rules c.validates ++ rules c.ensures) ++ v.queries.flatMap fun q => rules q.validates) ++
    s.externals.map fun x => (x.name, x.place)

def nameCharacterRules (names : List (String × SpecPlace)) : List Finding :=
  names.filterMap fun (n, pl) => if nameOk n then none else some (.nameCharacters pl n)

/-- The labels of the program's `fresh` calls that are string literals, each at its call. -/
def Defs.freshLabels {G : List Ty} (defs : Defs T G) : List (String × SpecPlace) :=
  (defs.primUsesAll (· == .fresh)).filterMap fun
    | .call _ [_, .lit (.str s)] pl => some (s.1, pl)
    | _ => none

end Tazuna.Ir
