import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order
import Tazuna.Semantics.TyPredicates
import Tazuna.Enum
import Tazuna.Ir.TextBy

namespace Tazuna.Ir

inductive Illegal where
  /-- Two names a line or a file names things by are one within their scope: the spec's services and externals; a
  service's commands and queries, its sources, its machines, its reactions, its responses, its scenarios, or the event
  names its subscriptions give on a line; an external's declarations; one owner's rules (the service's invariants, a
  machine's, a command's ensures, a command's or query's accepts); or the labels of `fresh` calls, each written in
  one call. A line names what it asks or reports by these names, so each must pick one. -/
  | duplicateName
  /-- Two names that a trace's or a snapshot's file path holds differ only by ASCII case within one scope: the spec's
  services and externals, an external's declarations, a custom type's variants, a service's commands and queries, its
  machines, its responses or its scenarios, or one owner's rules. A file system that folds case, as macOS and Windows
  do by default, would hold two files as one. -/
  | caseName
  /-- A name of a service, external, external declaration, variant, command, query or machine is `event`, `then` or
  `and` once case is folded but not as written: trace file names part their names by these words, written in lower
  case. -/
  | reservedName
  /-- A field of a custom type is labelled `tag`: on the wire a variant's name sits under the key `tag`, beside its
  fields under their labels, so a field labelled so has no place. -/
  | tagLabel
  /-- A scenario's name is empty, holds `/` or starts with `.`: it names the scenario's snapshot file. -/
  | scenarioName
  /-- A `command`, `query`, `source`, `external_command`, `external_query`, `outside_id` or `fresh` call takes a name
  that is no string literal: check, prove and explore see which request, id or label a name is without running the
  spec. An `outside_id` in a scenario's steps, which only `test` runs, may compute its name. -/
  | nameNotLiteral
  /-- A source, external command or external query handle carries another owner type than the service or external
  that declares a handle of its kind, name and types. -/
  | ownerType
  /-- An external's owner type is no custom type of the spec's own, or is another external's owner type or a
  service's records type, so a handle that carries it does not say who owns it. Two services may share a records type:
  each lists its own commands, queries and sources. -/
  | ownerDistinct
  /-- Two services or externals declare a handle of one kind, name and types: those name a handle across the spec. -/
  | duplicateDeclaration
  /-- A subscription names a source that no service or external lists with that name and event type. -/
  | unknownSource
  /-- The program makes a request it may not make: an external command or query handle that no external declares with
  its name and types, or a service's send of a command or query that the service does not declare with that name and
  those types, or whose declaration does not list own among its callers. -/
  | unknownHandle
  /-- A step written in a scenario's `first` or `others` names a command, query, machine, source or request its
  service's spec does not have. A step a `step_command_then` continuation returns is known only when `test` runs it,
  which reports it as `Test.badStep`. -/
  | unlistedInput
  /-- A step written in a scenario's `first` or `others` carries a value of another type than the spec gives what it
  names. -/
  | inputType
  /-- A type that crosses the wire, the records type or a machine's state type holds a function or a fresh-id source:
  each value of it is data a line or the durable state writes down. -/
  | notData
  /-- A table inside the stored state, a type that crosses the wire, a machine's key, or what a kept function that
  returns data captures, has a key that holds a list, bag, table, function or type parameter: an entry is found by
  comparing keys, which the solver does only on plain values. -/
  | tableKey
  /-- A machine's instance key type has no order the solver can encode: the order of the keys decides which instance
  reacts, starts and fires first. A key is an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant
  record of these. -/
  | machineKey
  /-- A command's or external command's rejection type is neither a custom type, Nil nor Never: a rejection names its
  reason in a type of the spec's own, and Never says the command never rejects. -/
  | rejectionType
  /-- A machine's `instances` gives a key at the initial records: an instance starts only when an event is applied. -/
  | initialInstances
  /-- The initial state breaks an invariant of the service. Every run starts there, so the spec contradicts itself
  before any input, and no verdict on a run would mean anything. -/
  | initialInvariant
  /-- The initial state, or a list, bag or table the spec writes, holds more items than the model's bounds give it, so
  no state prove and search speak of is one a run starts from. -/
  | initialBounds
  /-- A number the spec or a model writes is below its least value: in the spec, the service's `cascade`, a machine's
  `late_by_at_most`, a response's `within` and the time a `step_wait` written in a scenario's `first` or `others`
  waits, below 0; in a model, the `resource_limit` and `tries` below 1, a budget below 0, and in a scope `bounds`'
  `at_most`, a `bound`'s `at_most`, explore's `depth` and `items_at_most` and a value set's `outside_ids` below 0, and
  `steps`, explore's `states` and each of its `waits` below 1. A bound of no slots, a deadline before its trigger or a
  wait back in time means nothing, and a search of no depth, a cap of no state, a wait of no time or a limit of no work
  would read as a verdict. -/
  | minimum
  /-- A model gives a service of the spec no scope or more than one, or gives a scope to a service the spec does not
  have. -/
  | scopePerService
  /-- A setting of a scope names what its service does not have: a `bound` reads another records type, a `values`
  names no input kind of the service, or `machine_instances` names no machine of it. -/
  | notInService
  /-- One scope holds two `values` of one input kind or two `bound`s of one collection. -/
  | duplicateSetting
  /-- A `table_field`, `bag_field` or `list_field` function is not `fn(r) { r.field }` for a field of the records. -/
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

/-- What a name is one of within, for `Illegal.duplicateName` and `Illegal.caseName`. -/
inductive NameScope where
  /-- The spec's services and externals. -/
  | services
  /-- A service's commands and queries. -/
  | requests
  /-- A service's sources. -/
  | sources
  /-- A service's machines. -/
  | machines
  /-- A service's reactions. -/
  | reactions
  /-- A service's responses. -/
  | deadlines
  /-- A service's scenarios. -/
  | scenarios
  /-- An external's declarations. -/
  | declarations
  /-- The names a service's subscriptions give on a line. -/
  | eventNames
  /-- One owner's rules: the service's invariants, a machine's, a command's ensures, or a command's or query's
  accepts. -/
  | rules
  /-- The labels of `fresh` calls. -/
  | freshLabels
  /-- A custom type's variants. -/
  | variants
deriving DecidableEq, Repr

ctor_names NameScope

/-- The call whose name `Illegal.nameNotLiteral` is about. -/
inductive NamedBy where
  | command | query | source | externalCommand | externalQuery | outsideId | fresh
  /-- A handle the encoder meets whose name no literal gives, of no kind check reads. -/
  | handle
deriving DecidableEq, Repr

ctor_names NamedBy

/-- What a type is in the spec, for `Illegal.notData` and `Illegal.tableKey`. -/
inductive TypeRole where
  | records | state | key | event | caller | input | output | rejection
  /-- What a kept function that returns data captures. -/
  | captured
  /-- An external's declaration: its input, output, rejection or event type. -/
  | declared
  /-- A table a kept function builds while it runs. -/
  | computed
deriving DecidableEq, Repr

ctor_names TypeRole

/-- A scope's setting, for `Illegal.notInService` and `Illegal.duplicateSetting`. -/
inductive ScopeSetting where
  | bound | values | machineInstances
deriving DecidableEq, Repr

ctor_names ScopeSetting

/-- Why `Illegal.unknownHandle` refuses a request. -/
inductive HandleCause where
  /-- Nothing declares it with its name and types. -/
  | undeclared
  /-- The service declares the command or query it sends itself, but not open to own callers. -/
  | notOwn
deriving DecidableEq, Repr

ctor_names HandleCause

/-- Why `Illegal.scopePerService` refuses a model. -/
inductive ScopeCause where
  | none | several | unknown
deriving DecidableEq, Repr

ctor_names ScopeCause

/-- Why `Illegal.ownerDistinct` refuses an external. -/
inductive OwnerCause where
  /-- Its owner type is no custom type of the spec's own. -/
  | notCustom
  /-- Another external or a service has its owner type. -/
  | shared
deriving DecidableEq, Repr

ctor_names OwnerCause

inductive DeclKind where
  | command | query | externalCommand | externalQuery | source
deriving DecidableEq, Repr

ctor_names DeclKind

/-- Where a finding is: a place the elaborated program keeps, or the definition of a global or a type, which check reads
off the IR by its name. -/
inductive Where where
  | place (p : SpecPlace)
  | global (name : String)
  | type (name : String)
deriving BEq

/-- A rule the spec or a model breaks, at the spec place that breaks it, with what the rule's line reports. -/
inductive Finding where
  | duplicateName (at_ : Where) (within : NameScope) (name : String)
  | caseName (at_ : Where) (within : NameScope) (name other : String)
  | reservedName (at_ : Where) (name : String)
  | tagLabel (at_ : Where) (type variant : String)
  | scenarioName (at_ : Where) (service scenario : String)
  | nameNotLiteral (at_ : Where) (of : NamedBy)
  | ownerType (at_ : Where) (of : DeclKind) (name declaredBy : String)
  | ownerDistinct (at_ : Where) (external : String) (cause : OwnerCause)
  | duplicateDeclaration (at_ : Where) (of : DeclKind) (name declaredBy : String)
  | unknownSource (at_ : Where) (service source : String)
  | unknownHandle (at_ : Where) (of : DeclKind) (name : String) (cause : HandleCause)
  | unlistedInput (at_ : Where) (service scenario : String) (step : Nat) (what : Trace.StepHandle) (name : String)
  | inputType (at_ : Where) (service scenario : String) (step : Nat) (what : Trace.StepHandle) (name : String)
  | notData (at_ : Where) (role : TypeRole) (name : String)
  | tableKey (at_ : Where) (role : TypeRole) (name : String)
  | machineKey (at_ : Where) (service machine : String)
  | rejectionType (at_ : Where) (of : DeclKind) (name : String)
  | initialInstances (at_ : Where) (service machine : String)
  | initialInvariant (at_ : Where) (service : String) (rules : List String)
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
  | .reservedName .. => .reservedName
  | .tagLabel .. => .tagLabel
  | .scenarioName .. => .scenarioName
  | .nameNotLiteral .. => .nameNotLiteral
  | .ownerType .. => .ownerType
  | .ownerDistinct .. => .ownerDistinct
  | .duplicateDeclaration .. => .duplicateDeclaration
  | .unknownSource .. => .unknownSource
  | .unknownHandle .. => .unknownHandle
  | .unlistedInput .. => .unlistedInput
  | .inputType .. => .inputType
  | .notData .. => .notData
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
theorem Ty.beq_plain : (t : Ty) → t.plain = true → (x y : t.den0) → ((Ty.semWith Dsl.base t).2 x y = true ↔ x = y)
  | .int, _, x, y | .span, _, x, y => beq_iff_eq (α := Int) (a := x) (b := y)
  | .str, _, x, y => beq_iff_eq (α := Str) (a := x) (b := y)
  | .bool, _, x, y => beq_iff_eq (α := Bool) (a := x) (b := y)
  | .point _, _, x, y => beq_iff_eq (α := Int) (a := x) (b := y)
  | .id, _, x, y => ⟨fun h => @of_decide_eq_true _ (instDecidableEqIdV x y) h,
      fun h => @decide_eq_true _ (instDecidableEqIdV x y) h⟩
  | .tuple ts, h, x, y => Ty.beq_plains ts h x y
  | .adt _ _ vs, h, x, y => Ty.beq_plainss vs h x y
theorem Ty.beq_plains : (ts : List Ty) → Ty.plains ts = true → (x y : (Ty.semsWith Dsl.base ts).1) →
    ((Ty.semsWith Dsl.base ts).2 x y = true ↔ x = y)
  | [], _, (), () => by simp [Ty.semsWith]
  | t :: ts, h, (a, as), (b, bs) => by
    simp only [Ty.plains, Bool.and_eq_true] at h
    have e1 := Ty.beq_plain t h.1 a b
    have e2 := Ty.beq_plains ts h.2 as bs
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
theorem Ty.beq_plainss : (vs : List (Alt Ty)) → Ty.plainss vs = true → (x y : (Ty.semAltsWith Dsl.base vs).1) →
    ((Ty.semAltsWith Dsl.base vs).2 x y = true ↔ x = y)
  | [], _, x, _ => nomatch x
  | ⟨_, ts⟩ :: vs, h, x, y => by
    simp only [Ty.plainss, Bool.and_eq_true] at h
    rcases x with a | a <;> rcases y with b | b
    · refine (Ty.beq_plainFields ts h.1 a b).trans ⟨fun e => e ▸ rfl, fun e => ?_⟩
      cases e; rfl
    · exact ⟨fun e => (nomatch e), fun e => by cases e⟩
    · exact ⟨fun e => (nomatch e), fun e => by cases e⟩
    · refine (Ty.beq_plainss vs h.2 a b).trans ⟨fun e => e ▸ rfl, fun e => ?_⟩
      cases e; rfl
theorem Ty.beq_plainFields : (ts : List (Field Ty)) → Ty.plainFields ts = true → (x y : (Ty.semFieldsWith Dsl.base ts).1) →
    ((Ty.semFieldsWith Dsl.base ts).2 x y = true ↔ x = y)
  | [], _, (), () => by simp [Ty.semFieldsWith]
  | ⟨_, t⟩ :: ts, h, (a, as), (b, bs) => by
    simp only [Ty.plainFields, Bool.and_eq_true] at h
    have e1 := Ty.beq_plain t h.1 a b
    have e2 := Ty.beq_plainFields ts h.2 as bs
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
variable {r e c : Ty}


def DeclKind.text : DeclKind → String
  | .command => "command"
  | .query => "query"
  | .externalCommand => "external command"
  | .externalQuery => "external query"
  | .source => "source"

def DeclKind.isExternal : DeclKind → Bool
  | .externalCommand | .externalQuery => true
  | .command | .query | .source => false

def DeclaredV.kind : DeclaredV r e c → DeclKind
  | .command .. => .command
  | .query .. => .query
  | .externalCommand .. => .externalCommand
  | .externalQuery .. => .externalQuery
  | .source .. => .source

def DeclaredV.types : DeclaredV r e c → List Ty
  | .command x => [r, e, c, x.input, x.rejection]
  | .query x => [r, c, x.input, x.output]
  | .externalCommand _ i o j _ => [i, o, j]
  | .externalQuery _ i o _ _ => [i, o]
  | .source _ t _ => [t]

def DeclaredV.wireTypes : DeclaredV r e c → List Ty
  | .command x => [x.input, x.rejection]
  | .query x => [x.input, x.output]
  | d => d.types

structure HandleKey where
  kind : DeclKind
  name : String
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

def DeclaredV.key (d : DeclaredV r e c) : HandleKey := ⟨d.kind, d.name, d.types⟩

def DeclaredV.wireKey (d : DeclaredV r e c) : HandleKey := ⟨d.kind, d.name, d.wireTypes⟩

end

def Ty.rejectable : Ty → Bool
  | .adt i _ _ => i == PreludeTy.nil.index || i == PreludeTy.never.index || decide (UserDecl i)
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

def ExprAt.fieldOfHere? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option (String × Nat)
  | .field label k _ (.var x) => if x.isHere then some (label, k) else none
  | _ => none

def ExprAt.projection? (tbl : GlobalTable (Option (String × Nat)) G) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option (String × Nat)
  | .lam body => body.fieldOfHere?
  | .global v => v.entry tbl
  | _ => none

end

def Defs.projections {G : List Ty} (defs : Defs G) : GlobalTable (Option (String × Nat)) G := defs.table (·.projection? ·)

def CollectionV.projects {r : Ty} : CollectionV r → Option (String × Nat)
  | .table _ _ f | .bag _ f | .list _ f => f.source.body.projection? f.source.defs.projections
  | .instances .. => none

def CollectionV.reads {r : Ty} (c : CollectionV r) : Option String := c.projects.map (·.1)

def CollectionV.field? {r : Ty} (c : CollectionV r) : Option Nat := c.projects.map (·.2)

def CollectionV.text {r : Ty} : CollectionV r → Option String
  | .instances m _ _ => some s!"the instances of {m}"
  | c => c.reads.map (s!"the field {·}")

inductive HandleSite where
  /-- `reach` is `Sendable` or `OutsideOnly`: whether the type says the service may send it itself. -/
  | command (name : Option String) (records event caller input rejection reach : Ty)
  | query (name : Option String) (records caller input output reach : Ty)
  | externalCommand (name : Option String) (input output rejection : Ty)
  | externalQuery (name : Option String) (input output : Ty)

namespace HandleSite

def kind : HandleSite → DeclKind
  | .command .. => .command
  | .query .. => .query
  | .externalCommand .. => .externalCommand
  | .externalQuery .. => .externalQuery

def name : HandleSite → Option String
  | .command n .. | .query n .. | .externalCommand n .. | .externalQuery n .. => n

def types : HandleSite → List Ty
  | .command _ r e c i j _ => [r, e, c, i, j]
  | .query _ r c i o _ => [r, c, i, o]
  | .externalCommand _ i o j => [i, o, j]
  | .externalQuery _ i o => [i, o]

def wireTypes : HandleSite → List Ty
  | .command _ _ _ _ i j _ => [i, j]
  | .query _ _ _ i o _ => [i, o]
  | h => h.types

def declaredBy {r e c : Ty} (h : HandleSite) (n : String) (d : DeclaredV r e c) : Bool :=
  d.key.same ⟨h.kind, n, h.types⟩

def names {r e c : Ty} (h : HandleSite) (d : DeclaredV r e c) : Bool :=
  match h.name with
  | some n => d.wireKey.same ⟨h.kind, n, h.wireTypes⟩
  | none => false

theorem names_command {n : String} {r e c i j k r' e' c' : Ty} {x : CommandV r' e' c'} :
    (HandleSite.command (some n) r e c i j k).names (.command x) = true ↔
      x.name = n ∧ x.input = i ∧ x.rejection = j := by
  simp [names, HandleSite.name, DeclaredV.wireKey, HandleKey.same_iff, DeclaredV.kind, HandleSite.kind,
    DeclaredV.name, DeclaredV.wireTypes, HandleSite.wireTypes]

theorem names_query {n : String} {r c i o k r' e' c' : Ty} {x : QueryV r' c'} :
    (HandleSite.query (some n) r c i o k).names (.query (e := e') x) = true ↔ x.name = n ∧ x.input = i ∧ x.output = o := by
  simp [names, HandleSite.name, DeclaredV.wireKey, HandleKey.same_iff, DeclaredV.kind, HandleSite.kind,
    DeclaredV.name, DeclaredV.wireTypes, HandleSite.wireTypes]

end HandleSite

def _root_.Tazuna.Ir.ExprAt.lit? {G Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .str s => some s
  | _ => none

def handleOf (p : Prim) (ts : List Ty) (name : Option String) : Option HandleSite :=
  match p, ts with
  | .externalCommand, [i, o, j, _] => some (.externalCommand name i o j)
  | .externalQuery, [i, o, _] => some (.externalQuery name i o)
  | .command, [r, e, c, i, j, k] => some (.command name r e c i j k)
  | .query, [r, c, i, o, k] => some (.query name r c i o k)
  | _, _ => none

def handleAt {G Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) : Option HandleSite :=
  let name : Option String := match args with
    | .cons e _ => e.lit?
    | .nil => none
  match f with
  | .prim p ts _ _ => handleOf p ts name
  | _ => none

/-- `handleAt`, with the place of the built-in that makes the handle. -/
def handleAtPlaced {G Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) :
    Option (SpecPlace × HandleSite) :=
  let name : Option String := match args with
    | .cons e _ => e.lit?
    | .nil => none
  match f with
  | .prim p ts _ pl => (handleOf p ts name).map (pl, ·)
  | _ => none

theorem handleAtPlaced_snd {G Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) :
    (handleAtPlaced f args).map (·.2) = handleAt f args := by
  unfold handleAtPlaced handleAt
  simp only
  split <;> simp [Function.comp_def]

/-- A place the program makes a handle that another service may hold, a source or an external's command or query,
with the owner type it carries and the types that, with its kind and name, name it as `DeclaredV.key` does. -/
structure OwnerSite where
  kind : DeclKind
  name : Option String
  owner : Ty
  types : List Ty

def DeclKind.dsl : DeclKind → Dsl
  | .command => .command
  | .query => .query
  | .externalCommand => .externalCommand
  | .externalQuery => .externalQuery
  | .source => .source

/-- The handle's type with another owner type, as a user writes it. -/
def OwnerSite.typed (h : OwnerSite) (o : Ty) : Ty := .dsl h.kind.dsl (o :: h.types)

/-- Every type an owner site names is within `n`. -/
def OwnerSite.Within (n : Nat) (h : OwnerSite) : Prop := h.owner.within n = true ∧ ∀ t ∈ h.types, t.within n = true

def ownerSiteOf (p : Prim) (ts : List Ty) (name : Option String) : Option OwnerSite :=
  match p, ts with
  | .source, [e, o] => some ⟨.source, name, o, [e]⟩
  | .externalCommand, [i, out, j, o] => some ⟨.externalCommand, name, o, [i, out, j]⟩
  | .externalQuery, [i, out, o] => some ⟨.externalQuery, name, o, [i, out]⟩
  | _, _ => none

def ownerSiteAt {G Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) :
    Option OwnerSite :=
  let name : Option String := match args with
    | .cons e _ => e.lit?
    | .nil => none
  match f with
  | .prim p ts _ _ => ownerSiteOf p ts name
  | _ => none

/-- `ownerSiteAt`, with the place of the built-in that makes the handle. -/
def ownerSiteAtPlaced {G Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) :
    Option (SpecPlace × OwnerSite) :=
  let name : Option String := match args with
    | .cons e _ => e.lit?
    | .nil => none
  match f with
  | .prim p ts _ pl => (ownerSiteOf p ts name).map (pl, ·)
  | _ => none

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

def constCall? {Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) : Option (AnyVar G) :=
  match f with
  | .global v => match args with
    | .nil => some ⟨_, v⟩
    | .cons .. => none
  | _ => none

def constOf (tbl : GlobalTable Arg G) {Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) : Option Arg :=
  (constCall? f args).map (·.2.entry tbl)

def globalConst? (tbl : GlobalTable Arg G) {t : Ty} (v : Var G t) : Option Arg :=
  match t with
  | .fn _ _ => none
  | _ => some (v.entry tbl)

def ExprAt.intConst (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option Int
  | .int n => some n
  | .neg e => (e.intConst tbl).map (- ·)
  | .bin .add l r => return (← l.intConst tbl) + (← r.intConst tbl)
  | .bin .sub l r => return (← l.intConst tbl) - (← r.intConst tbl)
  | .bin .mul l r => return (← l.intConst tbl) * (← r.intConst tbl)
  | .call f args => match constOf tbl f args with
    | some (.lit (.int n)) => some n
    | _ => none
  | .global v => match globalConst? tbl v with
    | some (.lit (.int n)) => some n
    | _ => none
  | _ => none

def ExprAt.litArg? (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option Lit
  | .str s => some (.str s)
  | e@(.call f args) => match constOf tbl f args with
    | some (.lit l) => some l
    | _ => (e.intConst tbl).map .int
  | .global v => match globalConst? tbl v with
    | some (.lit l) => some l
    | _ => none
  | e => (e.intConst tbl).map .int

mutual
def ExprAt.spanConst (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option Int
  | .call f args => match constOf tbl f args with
    | some (.span ms) => some ms
    | _ => match f, args with
      | .prim p _ _ _, args => ExprsAt.primSpan tbl p args
      | _, _ => none
  | _ => none
def ExprsAt.primSpan (tbl : GlobalTable Arg G) (p : Prim) {Γ ps : List Ty} : Exprs G Γ ps → Option Int
  | .cons n .nil => return (← p.spanUnit) * (← n.intConst tbl)
  | .cons l (.cons r .nil) => if p == .durationAdd then return (← l.spanConst tbl) + (← r.spanConst tbl) else none
  | _ => none
end

def ExprAt.arg (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} (e : Expr G Γ t) : Arg :=
  match e.litArg? tbl, e.spanConst tbl with
  | some l, _ => .lit l
  | none, some ms => .span ms
  | none, none => match e with
    | .field (i := i) _ k _ _ => if (PreludeTy.all[i]?.bind (·.nowField)) == some k then .now else .other
    | _ => .other

def ExprsAt.args (tbl : GlobalTable Arg G) {Γ ps : List Ty} : Exprs G Γ ps → List Arg
  | .cons e es => e.arg tbl :: es.args tbl
  | .nil => []

def ExprAt.constArg (tbl : GlobalTable Arg G) {Γ : List Ty} {t : Ty} : Expr G Γ t → Arg
  | .lam body => match body.arg tbl with
    | .now => .other
    | a => a
  | e => e.arg tbl

def Defs.consts {G : List Ty} (defs : Defs G) : GlobalTable Arg G := defs.table (·.constArg ·)

/-- A built-in the program names, at its place: called with these arguments, or as a value. -/
inductive PrimUse where
  | call (p : Prim) (args : List Arg) (place : SpecPlace)
  | value (p : Prim) (place : SpecPlace)

def PrimUse.prim : PrimUse → Prim
  | .call p .. | .value p _ => p

def PrimUse.place : PrimUse → SpecPlace
  | .call _ _ pl | .value _ pl => pl

def primUseAt (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r))
    (args : Exprs G Γ ps) : Option PrimUse :=
  match f with
  | .prim p _ _ pl => if want p then some (.call p (args.args tbl) pl) else none
  | _ => none

mutual
def ExprAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Expr G Γ t → List PrimUse
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  | .prim p _ _ pl => if want p then [.value p pl] else []
  | .ctor _ es | .tuple es => ExprsAt.primUses tbl want es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.primUses tbl want e
  | .update e p => ExprAt.primUses tbl want e ++ PatchAt.primUses tbl want p
  | .call f args => match primUseAt tbl want f args with
    | some u => u :: ExprsAt.primUses tbl want args
    | none => ExprAt.primUses tbl want f ++ ExprsAt.primUses tbl want args
  | .let_ e body | .bin _ e body => ExprAt.primUses tbl want e ++ ExprAt.primUses tbl want body
  | .case e cs _ => ExprAt.primUses tbl want e ++ ClausesAt.primUses tbl want cs
  | .list items => ItemsAt.primUses tbl want items
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.primUses tbl want env ++ ExprAt.primUses tbl want body
def ExprsAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ ts : List Ty} : Exprs G Γ ts → List PrimUse
  | .nil => []
  | .cons e es => ExprAt.primUses tbl want e ++ ExprsAt.primUses tbl want es
def ItemsAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Items G Γ t → List PrimUse
  | .nil => []
  | .cons e es => ExprAt.primUses tbl want e ++ ItemsAt.primUses tbl want es
def PatchAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ ts : List Ty} : Patch G Γ ts → List PrimUse
  | .nil => []
  | .keep rest => PatchAt.primUses tbl want rest
  | .set e rest => ExprAt.primUses tbl want e ++ PatchAt.primUses tbl want rest
def ClausesAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    Clauses G Γ t r sh ne → List PrimUse
  | .nil => []
  | .cons _ body rest => ExprAt.primUses tbl want body ++ ClausesAt.primUses tbl want rest
  | .guarded _ g body rest => ExprAt.primUses tbl want g ++ ExprAt.primUses tbl want body ++ ClausesAt.primUses tbl want rest
end

end

def Defs.stepPrimUses (want : Prim → Bool) : {G : List Ty} → Defs G → List PrimUse
  | [], .nil => []
  | _ :: _, .snoc defs t body => defs.stepPrimUses want ++ if t.outsideSteps then [] else body.primUses defs.consts want

def Defs.outsideNames {G : List Ty} (defs : Defs G) : List (Option Str) :=
  (defs.stepPrimUses (· == .outsideId)).map fun
    | .call _ (.lit (.str s) :: _) _ => some s
    | _ => none

def Defs.outsideNameRules {G : List Ty} (defs : Defs G) : List Finding :=
  (defs.stepPrimUses (· == .outsideId)).filterMap fun
    | .call _ (.lit (.str _) :: _) _ => none
    | u => some (.nameNotLiteral (.place u.place) .outsideId)

def Defs.primUsesAll (want : Prim → Bool) : {G : List Ty} → Defs G → List PrimUse
  | [], .nil => []
  | _ :: _, .snoc defs _ body => defs.primUsesAll want ++ body.primUses defs.consts want

def Defs.freshNames {G : List Ty} (defs : Defs G) : List (Option String) :=
  (defs.primUsesAll (· == .fresh)).map fun
    | .call _ [_, .lit (.str s)] _ => some s.1
    | _ => none

def Defs.freshNameRules {G : List Ty} (defs : Defs G) : List Finding :=
  let uses := defs.primUsesAll (· == .fresh)
  let named := uses.filterMap fun
    | .call _ [_, .lit (.str s)] pl => some (s.1, pl)
    | _ => none
  (uses.filterMap fun
    | .call _ [_, .lit (.str _)] _ => none
    | u => some (.nameNotLiteral (.place u.place) .fresh)) ++
  (laterDups (·.1) named).map fun (n, pl) => .duplicateName (.place pl) .freshLabels n

def ServiceV.eventName (v : ServiceV) (sub : SubscriptionV v.event) : String :=
  if (v.subscriptions.filter (·.name == sub.name)).length ≤ 1 then sub.name
  else match sub.source with
    | some o => o ++ "." ++ sub.name
    | none => sub.name

def ServiceV.eventNames (v : ServiceV) : List String := v.subscriptions.map v.eventName

def ServiceV.lists (v : ServiceV) (h : HandleSite) : Bool :=
  match h with
  | .command (some _) _ _ c _ _ _ => (Ty.same c v.caller).isSome && v.commands.any fun x => h.names (.command x)
  | .query (some _) _ c _ _ _ => (Ty.same c v.caller).isSome && v.queries.any fun x => h.names (.query (e := v.event) x)
  | .command none .. | .query none .. | .externalCommand .. | .externalQuery .. => true

/-- Whether the service lets itself send what a `Sendable` handle names: every command or query of that name has
`Own` among its callers. A handle of another reach, or of no name, asks nothing. -/
def ServiceV.takesOwn (v : ServiceV) (h : HandleSite) : Bool :=
  match h with
  | .command (some n) _ _ _ _ _ k => k != Ty.sendable || v.commands.all fun x => x.name != n || ownIn x.callers
  | .query (some n) _ _ _ _ k => k != Ty.sendable || v.queries.all fun x => x.name != n || ownIn x.callers
  | .command none .. | .query none .. | .externalCommand .. | .externalQuery .. => true

/-- The numbers below their least value. -/
def Least.below (rows : List Least) : List Least :=
  rows.filterMap fun r => if r.value < r.least then some r else none

theorem Least.floors_of_below {rows : List Least} (h : Least.below rows = []) : ∀ r ∈ rows, r.least ≤ r.value := by
  intro r hr
  have := List.filterMap_eq_nil_iff.1 h r hr
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at this
  omega

def ServiceV.leasts (v : ServiceV) : List Least :=
  ⟨v.place, "cascade", v.cascade, .zero⟩ ::
    (v.machines.filterMap fun m => match m.timers with
      | some ⟨_, .lateByAtMost b pl⟩ => some ⟨pl, "late_by_at_most", b, .zero⟩
      | _ => none) ++
    v.responses.map (fun r => ⟨r.place, "within", r.within, .zero⟩) ++
    v.scenarios.flatMap fun sc => sc.steps.filterMap fun
      | .wait ms pl => some ⟨pl, "for", ms, .zero⟩
      | _ => none

structure ServiceFindings where
  inits : List Finding
  initialInvariants : List Finding
  wireNames : List Finding
  subscriptionNames : List Finding
  machineNames : List Finding
  reactionNames : List Finding
  wireTypes : List Finding
  stateTypes : List Finding
  unknown : List Finding
  rejections : List Finding
  keys : List Finding
  minimums : List Finding
  scenarioNames : List Finding
  perScenario : List Finding
  tableKeys : List Finding
  responses : List Finding

def ServiceFindings.rules : List (ServiceFindings → List Finding) :=
  [inits, initialInvariants, wireNames, subscriptionNames, machineNames, reactionNames, wireTypes, stateTypes, unknown, rejections,
    keys, minimums, scenarioNames, perScenario, tableKeys, responses]

def ServiceFindings.all (f : ServiceFindings) : List Finding := ServiceFindings.rules.flatMap (· f)

def ServiceV.lineTypes (v : ServiceV) : List (String × Ty) :=
  [("caller", v.caller), ("event", v.event)] ++
    v.commands.flatMap (fun c => [(c.name ++ " input", c.input), (c.name ++ " rejection", c.rejection)]) ++
    v.queries.flatMap (fun q => [(q.name ++ " input", q.input), (q.name ++ " output", q.output)])

def finIdx {α : Type} (xs : List α) (p : α → Bool) : Option (Fin xs.length) :=
  (List.finRange xs.length).find? fun i => p (xs.get i)

/-- How a scenario step fails to name what its service has: nothing of the name (`unlisted`), or the name with another
type (`otherType`). check refuses such a step written in a scenario, and `test` one a `then` function returns. -/
inductive StepFault where
  | unlisted (what : Trace.StepHandle) (name : String)
  | otherType (what : Trace.StepHandle) (name : String)

/-- A scenario step resolved against its service by name and type: the input it is, but for what the state decides,
the time a wait ends at and the pending request an answer answers. -/
inductive StepRef (v : ServiceV) where
  | command (i : Fin v.commands.length) (caller : v.caller.den0) (input : (v.commands.get i).input.den0)
  | query (i : Fin v.queries.length) (caller : v.caller.den0) (input : (v.queries.get i).input.den0)
  | wait (ms : Int)
  | timer (j : Fin v.machines.length) (key : (v.machines.get j).key.den0)
  | answer (name : String) (input output : Ty) (rejection : Option Ty) (requester : Requester) (value : WireVal)
  | event (i : Fin v.subscriptions.length) (value : (v.subscriptions.get i).event.den0)

/-- The step resolved against the service. It reads only the spec, so check refuses a step written in a scenario
before `test` runs it, and `test` resolves each step it runs by this same function. -/
def ServiceV.resolveStep (v : ServiceV) : StepV v.records v.event v.caller → Except StepFault (StepRef v)
  | .command x caller input _ _ => do
    let some i := finIdx v.commands (·.name == x.name) | throw (.unlisted .command x.name)
    let some ⟨h⟩ := Ty.same x.input (v.commands.get i).input | throw (.otherType .command x.name)
    pure (.command i caller (h ▸ input))
  | .query x caller input _ => do
    let some i := finIdx v.queries (·.name == x.name) | throw (.unlisted .query x.name)
    let some ⟨h⟩ := Ty.same x.input (v.queries.get i).input | throw (.otherType .query x.name)
    pure (.query i caller (h ▸ input))
  | .wait ms _ => pure (.wait ms)
  | .timer m key _ => do
    let some j := finIdx v.machines (·.name == m.name) | throw (.unlisted .machine m.name)
    let some ⟨h⟩ := Ty.same m.key (v.machines.get j).key | throw (.otherType .machine m.name)
    pure (.timer j (h ▸ key))
  | .answer name input output rejection requester w _ => do
    let named := v.declared.filter fun (_, d) => d.name == name && match d, rejection with
      | .externalCommand .., some _ | .externalQuery .., none => true
      | _, _ => false
    if named.isEmpty then throw (.unlisted .request name)
    unless named.any fun (_, d) => (Ty.sames d.types (input :: output :: rejection.toList)).isSome do
      throw (.otherType .request name)
    if let .machine m _ := requester then
      unless v.machines.any (·.name == m) do throw (.unlisted .machine m)
    pure (.answer name input output rejection requester w)
  | .event name ⟨ty, x⟩ _ => do
    let named := (List.finRange v.subscriptions.length).filter fun i => (v.subscriptions.get i).name == name
    if named.isEmpty then throw (.unlisted .source name)
    let some r := named.findSome? fun i => (Ty.same ty (v.subscriptions.get i).event).map fun ⟨h⟩ => .event i (h ▸ x)
      | throw (.otherType .source name)
    pure r

def StepV.place {r e c : Ty} : StepV r e c → SpecPlace
  | .command _ _ _ _ pl | .query _ _ _ pl | .wait _ pl | .timer _ _ pl | .answer _ _ _ _ _ _ pl | .event _ _ pl => pl

/-- A type of the spec at the place that writes it, with what it is and whose it is. -/
structure TypeAt where
  ty : Ty
  place : SpecPlace
  role : TypeRole
  name : String

/-- The service's line types (`lineTypes`), each at the place that writes it. -/
def ServiceV.lineTypesAt (v : ServiceV) : List TypeAt :=
  [⟨v.caller, v.place, .caller, v.name⟩, ⟨v.event, v.place, .event, v.name⟩] ++
    v.commands.flatMap (fun c => [⟨c.input, c.place, .input, c.name⟩, ⟨c.rejection, c.place, .rejection, c.name⟩]) ++
    v.queries.flatMap fun q => [⟨q.input, q.place, .input, q.name⟩, ⟨q.output, q.place, .output, q.name⟩]

theorem ServiceV.lineTypesAt_tys (v : ServiceV) : v.lineTypesAt.map (·.ty) = v.lineTypes.map (·.2) := by
  simp [ServiceV.lineTypesAt, ServiceV.lineTypes, List.map_flatMap]

def DeclaredV.place {r e c : Ty} : DeclaredV r e c → SpecPlace
  | .command x => x.place
  | .query x => x.place
  | .externalCommand _ _ _ _ pl | .externalQuery _ _ _ _ pl | .source _ _ pl => pl

/-- The event type of each source the service declares, at its declaration. -/
def ServiceV.sourcesAt (v : ServiceV) : List TypeAt :=
  v.declarations.filterMap fun d => d.source?.map fun (n, t) => ⟨t, d.place, .event, n⟩

theorem ServiceV.sourcesAt_tys (v : ServiceV) : v.sourcesAt.map (·.ty) = v.sources.map (·.2) := by
  simp only [ServiceV.sourcesAt, ServiceOf.sources, List.map_filterMap]
  congr 1; funext d; cases d <;> rfl

def ServiceV.stateTypesAt (v : ServiceV) : List TypeAt :=
  ⟨v.records, v.place, .records, v.name⟩ :: v.machines.map fun m => ⟨m.state, m.place, .state, m.name⟩

def ServiceV.findings (v : ServiceV) : ServiceFindings :=
  let inits := v.machines.filterMap fun m => if (m.instances.fn (v.initial, ())).isEmpty then none else
    some (.initialInstances (.place m.place) v.name m.name)
  let initialInvariants := match Step.broken (rulesAt v.invariants v.initial) with
    | [] => []
    | rules => [.initialInvariant (.place v.place) v.name rules]
  let requests := v.commands.map (fun c => (c.name, c.place)) ++ v.queries.map fun q => (q.name, q.place)
  let sources := v.declarations.filterMap fun d => d.source?.map fun (n, _) => (n, d.place)
  let wireNames := (laterDups (·.1) requests).map (fun (n, pl) => .duplicateName (.place pl) .requests n) ++
    (laterDups (·.1) sources).map fun (n, pl) => .duplicateName (.place pl) .sources n
  let subscriptionNames := (laterDups v.eventName v.subscriptions).map fun sub =>
    .duplicateName (.place sub.place) .eventNames (v.eventName sub)
  let machineNames := (laterDups (·.name) v.machines).map fun m => .duplicateName (.place m.place) .machines m.name
  let reactionNames := (laterDups (·.name) v.reactions).map fun x => .duplicateName (.place x.place) .reactions x.name
  let wireList := v.lineTypesAt ++ v.sourcesAt
  let wireTypes := wireList.filterMap fun x => if x.ty.wire then none else some (.notData (.place x.place) x.role x.name)
  let stateTypes := v.stateTypesAt.filterMap fun x =>
    if x.ty.wire then none else some (.notData (.place x.place) x.role x.name)
  let unknown := v.subscriptions.filterMap fun sub =>
    if sub.source.isSome then none else some (.unknownSource (.place sub.place) v.name sub.name)
  let rejections := v.commands.filterMap fun c => if c.rejection.rejectable then none else
    some (.rejectionType (.place c.place) .command c.name)
  let keys := v.machines.filterMap fun m => if m.key.orderable && m.key.ordered then none else
    some (.machineKey (.place m.place) v.name m.name)
  let minimums := (Least.below v.leasts).map .minimum
  let scenarioNames := (laterDups (·.name) v.scenarios).map fun sc => .duplicateName (.place sc.place) .scenarios sc.name
  let perScenario := v.scenarios.flatMap fun sc =>
    let fileName := if sc.name.isEmpty || sc.name.contains '/' || sc.name.startsWith "." then
        [.scenarioName (.place sc.place) v.name sc.name] else []
    fileName ++ sc.steps.zipIdx.filterMap fun (st, k) => match v.resolveStep st with
      | .error (.unlisted what name) => some (.unlistedInput (.place st.place) v.name sc.name (k + 1) what name)
      | .error (.otherType what name) => some (.inputType (.place st.place) v.name sc.name (k + 1) what name)
      | .ok _ => none
  let tableKeys := (wireList ++ v.stateTypesAt ++ v.machines.map fun m => (⟨m.key, m.place, .key, m.name⟩ : TypeAt)).filterMap
    fun x => if x.ty.plainKeys then none else some (.tableKey (.place x.place) x.role x.name)
  let responses := (laterDups (·.name) v.responses).map fun r => .duplicateName (.place r.place) .deadlines r.name
  { inits, initialInvariants, wireNames, subscriptionNames, machineNames, reactionNames, wireTypes, stateTypes, unknown, rejections, keys, minimums, scenarioNames, perScenario,
    tableKeys, responses }

structure ExternalFindings where
  wireNames : List Finding
  wireTypes : List Finding
  rejections : List Finding
  tableKeys : List Finding

def ExternalFindings.rules : List (ExternalFindings → List Finding) :=
  [wireNames, wireTypes, rejections, tableKeys]

def ExternalFindings.all (f : ExternalFindings) : List Finding := ExternalFindings.rules.flatMap (· f)

def ExternalV.findings (x : ExternalV) : ExternalFindings :=
  let all := x.declarations
  let wireNames := (laterDups (·.name) all).map fun d => .duplicateName (.place d.place) .declarations d.name
  let wireTypes := (all.filter fun d => !d.wireTypes.all Ty.wire).map fun d =>
    .notData (.place d.place) .declared d.name
  let rejections := all.filterMap fun
    | .externalCommand n _ _ j pl => if j.rejectable then none else some (.rejectionType (.place pl) .externalCommand n)
    | _ => none
  let tableKeys := (all.filter fun d => !d.wireTypes.all Ty.plainKeys).map fun d =>
    .tableKey (.place d.place) .declared d.name
  { wireNames, wireTypes, rejections, tableKeys }

structure SpecFindings where
  tagLabels : List Finding
  topNames : List Finding
  sharedOwners : List Finding
  perService : List Finding
  perExternal : List Finding
  unknownHandles : List Finding
  unlistedSends : List Finding
  capturedKeys : List Finding

def SpecFindings.rules : List (SpecFindings → List Finding) :=
  [tagLabels, topNames, sharedOwners, perService, perExternal, unknownHandles, unlistedSends, capturedKeys]

def SpecFindings.all (f : SpecFindings) : List Finding := SpecFindings.rules.flatMap (· f)

def DeclKind.namedBy : DeclKind → NamedBy
  | .command => .command
  | .query => .query
  | .externalCommand => .externalCommand
  | .externalQuery => .externalQuery
  | .source => .source

def SpecV.findings (T : List TypeDecl) (s : SpecV) (handles : List (SpecPlace × HandleSite)) (P : List AnySite)
    (sent : ServiceV → List HandleSite) : SpecFindings :=
  let tagLabels := T.flatMap fun d => d.variants.filterMap fun var =>
    if var.fields.any (·.label == some "tag") then some (.tagLabel (.type d.name) d.name var.name) else none
  let tops := s.services.map (fun v => (v.name, v.place)) ++ s.externals.map fun x => (x.name, x.place)
  let topNames := (laterDups (·.1) tops).map fun (n, pl) => .duplicateName (.place pl) .services n
  let entries : List (String × HandleKey × SpecPlace) :=
    s.services.flatMap (fun v => v.declarations.map fun d => (v.name, d.key, d.place)) ++
      s.externals.flatMap fun x => x.declarations.map fun d => (x.name, d.key, d.place)
  let sharedOwners := entries.zipIdx.filterMap fun ((o, key, pl), k) =>
    ((entries.take k).find? fun (o', key', _) => o' != o && key.same key').map fun (o', _) =>
      .duplicateDeclaration (.place pl) key.kind key.name o'
  let perService := s.services.flatMap fun v => v.findings.all
  let perExternal := s.externals.flatMap (·.findings.all)
  let unknownHandles := handles.attach.filterMap fun ⟨(pl, h), _⟩ => match h.name with
    | none => some (.nameNotLiteral (.place pl) h.kind.namedBy)
    | some n =>
      if !h.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => h.declaredBy n d then none
      else some (.unknownHandle (.place pl) h.kind n .undeclared)
  let unlistedSends := s.services.attach.flatMap fun ⟨v, _⟩ => (sent v).attach.filterMap fun ⟨h, _⟩ => match h.name with
    | some n =>
      if !v.lists h then some (.unknownHandle (.place v.place) h.kind n .undeclared)
      else if !v.takesOwn h then some (.unknownHandle (.place v.place) h.kind n .notOwn)
      else none
    | none => none
  let capturedKeys := (dataSites P).filterMap fun ⟨Γ, _, site⟩ => if (Ty.tuple Γ).plainKeys then none else
    some (.tableKey (.global site.site.global) .captured site.site.global)
  { tagLabels, topNames, sharedOwners, perService, perExternal, unknownHandles, unlistedSends, capturedKeys }

def SpecV.illegal (T : List TypeDecl) (s : SpecV) (handles : List (SpecPlace × HandleSite)) (P : List AnySite)
    (sent : ServiceV → List HandleSite) : List Finding :=
  (s.findings T handles P sent).all.eraseDups

theorem nil_of_rules {F β : Type} {rules : List (F → List β)} {f : F} (h : rules.flatMap (· f) = []) {r : F → List β}
    (hr : r ∈ rules) : r f = [] :=
  List.flatMap_eq_nil_iff.1 h r hr

def ServiceV.inputKind {r e c : Ty} (v : ServiceV) : DeclaredV r e c → Bool
  | .source n t _ => v.subscriptions.any fun sub => sub.name == n && (Ty.same sub.event t).isSome
  | d@(.command _) | d@(.query _) => v.declarations.any (·.key.same d.key)
  | d => v.declared.any fun (_, d') => d'.key.same d.key

def DeclKind.named (k : DeclKind) : Option String → String → String
  | some o, n => s!"{k.text} {o}.{n}"
  | none, n => s!"{k.text} {n}"

def ValuesV.owner (v : ServiceV) (vs : ValuesV) : Option String :=
  match vs.input with
  | .source n t _ => (v.subscriptions.find? fun sub => sub.name == n && (Ty.same sub.event t).isSome).bind (·.source)
  | d => (v.declared.find? fun (_, d') => d'.key.same d.key).map (·.1)

def ValuesV.text (v : ServiceV) (vs : ValuesV) : String := vs.input.kind.named (vs.owner v) vs.input.name

def ModelV.leasts (m : ModelV) : List Least :=
  ⟨m.place, "resource_limit", m.resourceLimit, .one⟩ :: ⟨m.place, "tries", m.tries, .one⟩ ::
    m.budgets.map (fun b => ⟨b.place, b.measure.dslName, b.atMost, .zero⟩) ++
    m.scopes.flatMap fun sc =>
    [⟨sc.boundsPlace, "at_most", sc.atMost, .zero⟩] ++
      sc.except.map (fun c => ⟨c.place, "at_most", c.atMost, .zero⟩) ++
      [⟨sc.explorePlace, "depth", sc.exploreDepth, .zero⟩, ⟨sc.explorePlace, "states", sc.exploreStates, .one⟩,
        ⟨sc.explorePlace, "items_at_most", sc.itemsAtMost, .zero⟩] ++
      sc.waits.zipIdx.map (fun (w, k) => ⟨sc.explorePlace, s!"waits[{k + 1}]", w, .one⟩) ++
      sc.values.map (fun vs => ⟨vs.place, "outside_ids", vs.outsideIds, .zero⟩) ++
      [⟨sc.searchPlace, "steps", sc.steps, .one⟩]

def ModelV.illegal (spec : SpecV) (m : ModelV) : List ModelFinding :=
  let services := spec.services.map (·.name)
  let limit := (Least.below m.leasts).map .minimum
  let unknown := (m.scopes.filter fun sc => !services.contains sc.service).map fun sc =>
    .scopePerService sc.place sc.service .unknown
  let perService := spec.services.flatMap fun v =>
    match m.scopes.filter (·.service == v.name) with
    | [] => [.scopePerService m.place v.name .none]
    | [sc] =>
      let records := if sc.except.isEmpty || (Ty.same sc.records v.records).isSome then [] else
        [.notInService sc.boundsPlace v.name .bound]
      let values := (sc.values.filter fun vs => !v.inputKind vs.input).map (fun vs =>
          .notInService vs.place v.name .values) ++
        (laterDups (·.text v) sc.values).map fun vs => .duplicateSetting vs.place v.name .values
      let b := sc.boundsOf v
      let fields := collectionFields v.records
      let named := b.except.map fun c => match c.of with
        | .instances m _ _ => if v.machines.any (·.name == m) then c.of.text else none
        | _ => if (c.of.reads.filter fields.contains).isSome then c.of.text else none
      let boundFindings := (laterDups (·.1) ((b.except.zip named).filterMap fun (c, n) => n.map (·, c.place))).map
          (fun (_, pl) => .duplicateSetting pl v.name .bound) ++
        ((b.except.zip named).filterMap fun (c, n) => if n.isSome then none else some (match c.of with
          | .instances .. => .notInService c.place v.name .machineInstances
          | _ => .boundField c.place v.name))
      records ++ values ++ boundFindings
    | _ :: sc :: _ => [.scopePerService sc.place v.name .several]
  limit ++ unknown ++ perService

theorem ModelV.floors_of_illegal {spec : SpecV} {m : ModelV} (h : m.illegal spec = []) :
    ∀ r ∈ m.leasts, r.least ≤ r.value := by
  simp only [ModelV.illegal] at h
  exact Least.floors_of_below (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1)

theorem ModelV.resourceLimit_pos {m : ModelV} (hf : ∀ r ∈ m.leasts, r.least ≤ r.value) : 0 < m.resourceLimitNat := by
  have := hf _ List.mem_cons_self
  simp only [Least.least, Floor.int] at this
  simp only [ModelV.resourceLimitNat]
  omega

theorem ModelV.scopeOf_isSome {spec : SpecV} {m : ModelV} (h : m.illegal spec = []) :
    ∀ v ∈ spec.services, (m.scopeOf v).isSome := by
  intro v hv
  simp only [ModelV.illegal] at h
  have hv' := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2 v hv
  unfold ModelV.scopeOf
  cases hf : m.scopes.filter (·.service == v.name) with
  | nil => simp [hf] at hv'
  | cons sc rest =>
    have hsc : sc ∈ m.scopes.filter (·.service == v.name) := by simp [hf]
    rw [List.mem_filter] at hsc
    exact List.find?_isSome.2 ⟨sc, hsc.1, hsc.2⟩

/-- The rules' names, in the order the spec lists them. -/
def RuleV.names {t : Ty} (rs : List (RuleV t)) : List String := rs.map (·.name.1)

def ServiceV.ruleNameRules (v : ServiceV) : List Finding :=
  let check {t : Ty} (rs : List (RuleV t)) : List Finding :=
    (laterDups (·.name.1) rs).map fun r => .duplicateName (.place r.place) .rules r.name.1
  check v.invariants ++ v.machines.flatMap (fun m => check m.invariants) ++
    v.commands.flatMap (fun c => check c.accepts ++ check c.ensures) ++ v.queries.flatMap fun q => check q.accepts

/-- Each item whose name differs only by ASCII case from an earlier item's, with that earlier item; an item whose name
an earlier item has exactly is a duplicate, not a twin. -/
def caseTwins {α : Type} (name : α → String) (xs : List α) : List (α × α) :=
  xs.zipIdx.filterMap fun (x, k) =>
    if (xs.take k).any (name · == name x) then none
    else ((xs.take k).find? fun y => (name y).toLower == (name x).toLower).map (·, x)

def SpecV.caseNameRules (T : List TypeDecl) (s : SpecV) : List Finding :=
  let twins {α : Type} (within : NameScope) (name : α → String) (at_ : α → Where) (xs : List α) : List Finding :=
    (caseTwins name xs).map fun (y, x) => .caseName (at_ x) within (name x) (name y)
  let placed (n : String) (pl : SpecPlace) : String × Where := (n, .place pl)
  let named : List (String × Where) := s.services.map (fun v => placed v.name v.place) ++
    s.externals.map (fun x => placed x.name x.place) ++
    s.externals.flatMap (fun x => x.declarations.map fun d => placed d.name d.place) ++
    T.flatMap (fun d => d.variants.map fun var => (var.name, .type d.name)) ++
    s.services.flatMap fun v => v.commands.map (fun c => placed c.name c.place) ++
      v.queries.map (fun q => placed q.name q.place) ++ v.machines.map fun m => placed m.name m.place
  let reserved := named.filterMap fun (n, w) =>
    if ["event", "then", "and"].any fun word => n != word && n.toLower == word then some (.reservedName w n) else none
  let rules {t : Ty} (rs : List (RuleV t)) := twins .rules (·.name.1) (fun r => .place r.place) rs
  reserved.eraseDups ++
    twins .services (·.1) (·.2) (s.services.map (fun v => placed v.name v.place) ++ s.externals.map fun x => placed x.name x.place) ++
    s.externals.flatMap (fun x => twins .declarations (·.name) (fun d => .place d.place) x.declarations) ++
    T.flatMap (fun d => twins .variants (·.name) (fun _ => .type d.name) d.variants) ++
    s.services.flatMap fun v =>
      twins .requests (·.1) (·.2) (v.commands.map (fun c => placed c.name c.place) ++ v.queries.map fun q => placed q.name q.place) ++
      twins .machines (·.name) (fun m => .place m.place) v.machines ++
      twins .deadlines (·.name) (fun r => .place r.place) v.responses ++
      twins .scenarios (·.name) (fun sc => .place sc.place) v.scenarios ++
      rules v.invariants ++ v.machines.flatMap (fun m => rules m.invariants) ++
      v.commands.flatMap (fun c => rules c.accepts ++ rules c.ensures) ++ v.queries.flatMap fun q => rules q.accepts

/-- The owner type of each external is a custom type of the spec's own that names no other owner, and every source,
external command and external query handle carries the owner type of the service or external that declares a handle
of its kind, name and types. -/
def SpecV.ownerRules (s : SpecV) (sites : List (SpecPlace × OwnerSite)) : List Finding :=
  let custom := s.externals.filterMap fun x => match x.owner with
    | .adt i _ _ => if prelude.length ≤ i then none else some (.ownerDistinct (.place x.place) x.name .notCustom)
    | _ => some (.ownerDistinct (.place x.place) x.name .notCustom)
  let owners := s.services.map (fun v => (v.name, v.records)) ++ s.externals.map fun x => (x.name, x.owner)
  let shared := s.externals.zipIdx.filterMap fun (x, k) =>
    ((owners.take (s.services.length + k)).find? fun (_, t) => (Ty.same t x.owner).isSome).map fun _ =>
      .ownerDistinct (.place x.place) x.name .shared
  let entries : List (String × Ty × HandleKey) :=
    s.services.flatMap (fun v => v.declarations.map fun d => (v.name, v.records, d.key)) ++
      s.externals.flatMap fun x => x.declarations.map fun d => (x.name, x.owner, d.key)
  let carried := sites.filterMap fun (pl, h) => match h.name with
    | none => if h.kind == .source then some (.nameNotLiteral (.place pl) .source) else none
    | some n => match entries.find? fun (_, _, key) => key.same ⟨h.kind, n, h.types⟩ with
      | some (o, t, _) => if (Ty.same t h.owner).isSome then none else some (.ownerType (.place pl) h.kind n o)
      | none => none
  (custom ++ shared ++ carried).eraseDups

end Tazuna.Ir
