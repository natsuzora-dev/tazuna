import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order
import Tazuna.Semantics.TyPredicates
import Tazuna.Enum
import Tazuna.Ir.TextBy

namespace Tazuna.Ir

inductive Illegal where
  /-- Two services or externals share a name, or two commands or queries of one service, or two machines or two
  reactions of one service, or two entries of one external, or two of a service's subscriptions have one event line
  name (`ServiceV.eventName`): a line names what it asks or reports by these names, so each must pick one. -/
  | wireName
  /-- A handle does not say truly who owns it: an external's owner type is no custom type of the spec's own, or is
  another external's owner type or a service's records type; a source, external command or external query handle
  carries another owner type than the service or external that declares a handle of its kind, name and types; or two
  owners declare one handle. A handle's kind, name and types name it across the whole spec, so two owners' handles
  differ in one of them. Two services may share a records type: each lists its own commands, queries and sources. -/
  | owner
  /-- A subscription names a source that no service or external lists with that name and event type. -/
  | unknownSource
  /-- In a model's scope, two `bound`s name one collection, a `table_field`'s, `bag_field`'s or `list_field`'s function
  is not written `fn(r) { r.field }` for a field of the service's records, or `machine_instances` names a machine the
  service does not have; or a value the spec writes, such as the initial records or a machine's initial state, holds
  more items than the scope's bounds give its type, so search has no slots for it; or the initial state is past the
  written bounds, so no state prove and explore speak of is one a run starts from. -/
  | bounds
  /-- A type that crosses the wire holds a function or a fresh-id source. -/
  | wireType
  /-- The records type or a machine's state type holds a function or a fresh-id source: the state is durable data, so
  every value of it can be written down, as a wire value can. -/
  | stateType
  /-- A number the spec or a model writes is below its least value: the service's `cascade`, a machine's
  `late_by_at_most` and a response's `within` below 0; in a model, the `resource_limit` and `tries` below 1 and a budget below 0, and in a scope
  `bounds`' `at_most`, a `bound`'s `at_most` and explore's `depth` and `items_at_most` below 0, `steps`, explore's `states`, each
  of its `waits` and a value set's `outside_ids` below 1. A bound of no slots or a deadline before its trigger means nothing, and a search of
  no depth, a cap of no state, a wait of no time or a limit of no work would read as a verdict. -/
  | minimum
  /-- A scenario step sends a request its service does not declare, two scenarios of a service share a name, a
  scenario's name is no file name, or a scenario has no step, which would pass while comparing nothing. -/
  | scenario
  /-- A command's rejection type is neither a custom type, Nil nor Never: a rejection names its reason in a type of
  the spec's own, and Never says the command never rejects. -/
  | rejection
  /-- A machine's instance key type has no order the solver can encode: the order of the keys decides which instance
  reacts, starts and fires first. A key is an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant
  record of these. -/
  | machineKey
  /-- The program makes a request it may not make: an external command or query handle that no external declares with
  its name and types, or a service's send of a command or query that the service does not declare with that name and
  those types, or whose declaration does not list own among its callers. An effect may request only what an external
  declares, and a service may send itself only what it declares open to own callers. -/
  | unknownHandle
  /-- The program makes a command, query, source, external command or external query handle whose name is no string literal:
  a wire name is written once where it is defined, so check and prove see which request a handle names. -/
  | handleName
  /-- A table inside the stored state, a type that crosses the wire, or what a kept function that returns data
  (such as an `on_answer`) captures, has a key that holds a list, bag, table, function or type parameter: an entry is
  found by comparing keys, which the solver does only on plain values. -/
  | tableKey
  /-- Two responses of a service share a name: a response line names its target by the response's name. -/
  | response
  /-- Two rules of one owner share a name: two of the service's invariants, of a machine's, of a command's ensures,
  or of a command's or query's accepts. A fault, a refusal and a target name a rule by its owner and its name, so
  each name must pick one rule. -/
  | ruleName
  /-- A field of a custom type is labelled `tag`: on the wire a variant's name sits under the key `tag`, beside its
  fields under their labels, so a field labelled so has no place. -/
  | tagLabel
  /-- Two names that a trace's or a snapshot's file path holds differ only by ASCII case: services and externals, a
  service's requests, machines, responses or scenarios, one owner's rules, an external's entries, or the variants of
  a custom type; or a name is `event`, `then` or `and` once case is folded but not as written, so it is not escaped
  as those words are. A file system that folds case, as macOS and Windows do by default, would hold two files as one. -/
  | caseName
  /-- A machine's `instances` gives a key at the initial records: the initial state holds no instance, and an instance
  starts only when an event is applied, so the key would have no instance until the first event. Starting instances
  at time 0 would need effects at time 0, before any input. -/
  | initialInstances
  /-- The initial state breaks an invariant of the service. Every run starts there, so the spec contradicts itself
  before any input, and no verdict on a run would mean anything. -/
  | initialInvariant
  /-- A model leaves an input kind of a service with a field that explore puts no value in: no boundary the spec
  writes, no value the model lists for its type, and for an Id field no outside id the model asks for. explore would
  try no input of the kind, so a run through one, which may reach or break any target, would go untried. -/
  | valuesMissing
  /-- A spec's `outside_id` takes a name that is no string literal. `explore` tries every outside id the spec names in
  every Id field, so check must see each name without running the spec; a scenario's steps, which only `test` runs,
  may compute theirs. -/
  | outsideIdName
  /-- A `fresh` call's name is no string literal, or two `fresh` calls write the same name. One name is one id in a
  run of a command, so a name written in two places, such as in `decide` and again in `ensures` or a scenario, could
  drift by a typo into a second id that no line reports. Written once, in a function the others call, a typo in the
  function's name is a Gleam error instead. -/
  | freshName
  /-- A model gives a service no scope or more than one, or a scope to a service its spec does not have; a scope's
  bounds read records of another type than its service's; a value set names no input kind of its service, or
  one input kind twice, or one leaf type twice; the model's budgets list one measure twice. The scope is what prove,
  explore and search check a service in, so each service has exactly one, and every value set names what it tries; a
  measure has one budget, so no line's verdict hangs on which of two applies. -/
  | model
deriving Repr, DecidableEq

namespace Illegal

enum_table Illegal

/-- Whether a line of the kind says what is wrong in its message alone: every kind but those whose lines carry what
they are about as fields. -/
def messageOnly : Illegal → Bool
  | .minimum | .initialInvariant | .valuesMissing => false
  | _ => true

end Illegal

/-- The least value a number the spec or a model writes may take. -/
inductive Floor where
  | zero
  | one
deriving BEq

def Floor.int : Floor → Int
  | .zero => 0
  | .one => 1

structure Least where
  place : String
  name : String
  value : Int
  floor : Floor
deriving BEq

def Least.least (r : Least) : Int := r.floor.int

inductive Finding where
  | rule (kind : Illegal) (message : String) (messageOnly : kind.messageOnly = true)
  | minimum (row : Least)
  /-- The service's initial state breaks the invariants `rules` names. -/
  | initialInvariant (service : String) (rules : List String)

instance : BEq Finding where
  beq
    | .rule k m _, .rule k' m' _ => k == k' && m == m'
    | .minimum r, .minimum r' => r == r'
    | .initialInvariant s rs, .initialInvariant s' rs' => s == s' && rs == rs'
    | _, _ => false

def Finding.of (kind : Illegal) (message : String) (messageOnly : kind.messageOnly = true := by decide) : Finding :=
  .rule kind message messageOnly

def Finding.kind : Finding → Illegal
  | .rule k _ _ => k
  | .minimum _ => .minimum
  | .initialInvariant .. => .initialInvariant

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

def duplicates (names : List String) : List String :=
  (names.filter fun n => names.count n > 1).eraseDups

section
variable {r e c : Ty}

inductive DeclKind where
  | command | query | externalCommand | externalQuery | source
deriving DecidableEq, Repr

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
  | .externalCommand _ i o j => [i, o, j]
  | .externalQuery _ i o _ => [i, o]
  | .source _ t => [t]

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
  | .prim p ts _ => handleOf p ts name
  | _ => none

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

theorem OwnerSite.typed_within {n : Nat} {h : OwnerSite} (hw : h.Within n) {o : Ty} (ho : o.within n = true) :
    (h.typed o).within n = true := by
  simp only [OwnerSite.typed, Ty.within_dsl, List.mem_cons]
  rintro u (rfl | hu)
  · exact ho
  · exact hw.2 u hu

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
  | .prim p ts _ => ownerSiteOf p ts name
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
      | .prim p _ _, args => ExprsAt.primSpan tbl p args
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

inductive PrimUse where
  | call (p : Prim) (args : List Arg)
  | value (p : Prim)

def PrimUse.prim : PrimUse → Prim
  | .call p _ | .value p => p

def primUseAt (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r))
    (args : Exprs G Γ ps) : Option PrimUse :=
  match f with
  | .prim p _ _ => if want p then some (.call p (args.args tbl)) else none
  | _ => none

mutual
def ExprAt.primUses (tbl : GlobalTable Arg G) (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Expr G Γ t → List PrimUse
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  | .prim p _ _ => if want p then [.value p] else []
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
    | .call _ (.lit (.str s) :: _) => some s
    | _ => none

def Defs.outsideNameRules {G : List Ty} (defs : Defs G) : List Finding :=
  if defs.outsideNames.any (·.isNone) then
    [(Finding.of .outsideIdName "an outside_id's name is not a string literal; write the id as tazuna.outside_id(\"name\")")]
  else []

def Defs.primUsesAll (want : Prim → Bool) : {G : List Ty} → Defs G → List PrimUse
  | [], .nil => []
  | _ :: _, .snoc defs _ body => defs.primUsesAll want ++ body.primUses defs.consts want

def Defs.freshNames {G : List Ty} (defs : Defs G) : List (Option String) :=
  (defs.primUsesAll (· == .fresh)).map fun
    | .call _ [_, .lit (.str s)] => some s.1
    | _ => none

def Defs.freshNameRules {G : List Ty} (defs : Defs G) : List Finding :=
  let names := defs.freshNames
  (if names.any (·.isNone) then
    [(Finding.of .freshName "a fresh call's name is not a string literal; write it as tazuna.fresh(source, \"name\")")]
  else []) ++
  (duplicates (names.filterMap id)).map fun n =>
    (Finding.of .freshName s!"the fresh name {n} is written in more than one fresh call; write it once, in a function that decide, ensures and the scenarios call with their source of ids")

def tableKeyAdvice : String :=
  "the solver finds an entry by comparing keys, so make the key Int, String, Date, Id, or a custom type or tuple of these"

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

def Least.findings (rows : List Least) : List Finding :=
  rows.filterMap fun r => if r.value < r.least then some (.minimum r) else none

theorem Least.floors_of_findings {rows : List Least} (h : Least.findings rows = []) : ∀ r ∈ rows, r.least ≤ r.value := by
  intro r hr
  have := List.filterMap_eq_nil_iff.1 h r hr
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at this
  omega

def ServiceV.leasts (v : ServiceV) : List Least :=
  ⟨v.name, "cascade", v.cascade, .zero⟩ ::
    (v.machines.filterMap fun m => m.bound.map (⟨s!"{v.name}.{m.name}", "late_by_at_most", ·, .zero⟩)) ++
    v.responses.map fun r => ⟨s!"{v.name}, response {r.name}", "within", r.within, .zero⟩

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

def ServiceV.findings (v : ServiceV) : ServiceFindings :=
  let requests := v.commands.map (·.name) ++ v.queries.map (·.name)
  let inits := v.machines.filterMap fun m => if (m.instances.fn (v.initial, ())).isEmpty then none else
    some (Finding.of .initialInstances s!"{v.name}.{m.name}: instances gives keys at the initial records, but no instance runs before the first event; make the initial records give none")
  let initialInvariants := match Step.broken (rulesAt v.invariants v.initial) with
    | [] => []
    | rules => [Finding.initialInvariant v.name rules]
  let wireNames := (duplicates requests ++ duplicates (v.sources.map (·.1))).map (fun n =>
    (Finding.of .wireName s!"{v.name}.{n} names more than one request or source"))
  let subscriptionNames := (duplicates v.eventNames).map (fun n =>
    (Finding.of .wireName s!"{v.name}.{n} names more than one subscription, so an event line could not name its source"))
  let machineNames := (duplicates (v.machines.map (·.name))).map (fun n =>
    (Finding.of .wireName s!"{v.name}.{n} names more than one machine, so a clock line could not name its timer"))
  let reactionNames := (duplicates (v.reactions.map (·.name))).map (fun n =>
    (Finding.of .wireName s!"{v.name}.{n} names more than one reaction, so a line could not name the one a request waits for"))
  let wireList := v.lineTypes ++ v.sources.map (fun (n, t) => (n ++ " event", t))
  let wireTypes := wireList.filterMap
    fun (what, t) => if t.wire then none else some (Finding.of .wireType s!"{v.name}: the {what} type crosses the wire, so it holds no functions")
  let stateList := ("records", v.records) :: v.machines.map fun m => (m.name ++ " state", m.state)
  let stateTypes := stateList.filterMap
    fun (what, t) => if t.wire then none else some (Finding.of .stateType s!"{v.name}: the {what} type is stored state, so it holds no functions")
  let unknown := v.subscriptions.filterMap fun sub =>
    if sub.source.isSome then none
    else some (Finding.of .unknownSource s!"{v.name} subscribes to the source {sub.name}, which no service or external declares with its event type")
  let rejections := v.commands.filterMap fun c => if c.rejection.rejectable then none else
    some (Finding.of .rejection s!"{v.name}.{c.name}: the rejection type is no custom type, Nil or Never")
  let keys := v.machines.filterMap fun m => if m.key.orderable && m.key.ordered then none else
    some (Finding.of .machineKey s!"{v.name}.{m.name}: the instance key type has no canonical order the solver can compare; use Int, String, Date, Id, Bool, an enumeration, or a tuple or one-variant record of these")
  let minimums := Least.findings v.leasts
  let scenarioNames := (duplicates (v.scenarios.map (·.name))).map fun n =>
    (Finding.of .scenario s!"{v.name}/{n} names more than one scenario")
  let perScenario := v.scenarios.flatMap fun sc =>
    let here := s!"the scenario {v.name}/{sc.name}"
    let fileName := if sc.name.isEmpty || sc.name.contains '/' || sc.name.startsWith "." then
        [(Finding.of .scenario s!"{here} has a name that is no file name")] else []
    let empty := if sc.steps.isEmpty then [(Finding.of .scenario s!"{here} has no step, so test compares nothing")]
      else []
    let steps := sc.steps.zipIdx.filterMap fun (st, k) =>
      let unlisted (kind n : String) := some (Finding.of .scenario s!"{here}: step {k + 1} sends the {kind} {n}, which {v.name} does not declare")
      match st with
      | .command x _ _ _ =>
        if v.commands.any fun c => (DeclaredV.command c).wireKey.same (DeclaredV.command x).wireKey then none
        else unlisted "command" x.name
      | .query x _ _ =>
        if v.queries.any fun q => (DeclaredV.query (e := v.event) q).wireKey.same (DeclaredV.query (e := v.event) x).wireKey then
          none
        else unlisted "query" x.name
      | _ => none
    fileName ++ empty ++ steps
  let tableKeys := (wireList ++ stateList ++ v.machines.map fun m => (m.name ++ " key", m.key)).filterMap
    fun (what, t) => if t.plainKeys then none else
      some (Finding.of .tableKey s!"{v.name}: the {what} type holds a table whose key is no plain value; {tableKeyAdvice}")
  let responses := (duplicates (v.responses.map (·.name))).map fun n =>
    (Finding.of .response s!"{v.name}, response {n}: more than one response has this name")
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
  let wireNames := (duplicates (all.map (·.name))).map fun n =>
    (Finding.of .wireName s!"{x.name}.{n} is declared more than once")
  let wireTypes := (all.filter fun d => !d.wireTypes.all Ty.wire).map fun d =>
    (Finding.of .wireType s!"{x.name}.{d.name}: its types cross the wire, so they hold no functions")
  let rejections := all.filterMap fun
    | .externalCommand n _ _ j => if j.rejectable then none else
      some (Finding.of .rejection s!"{x.name}.{n}: the rejection type is no custom type, Nil or Never")
    | _ => none
  let tableKeys := (all.filter fun d => !d.wireTypes.all Ty.plainKeys).map fun d =>
    (Finding.of .tableKey s!"{x.name}.{d.name}: its types hold a table whose key is no plain value; {tableKeyAdvice}")
  { wireNames, wireTypes, rejections, tableKeys }

/-- A type as a message names it: a custom type by its name with its module, and its arguments. -/
def tyIn (T : List TypeDecl) (t : Ty) (h : t.within T.length = true) : String :=
  (t.textBy fun i => T[i]?.map (·.name)).get
    (Ty.textBy_isSome (fun i hi => by simp [hi]) (sizeOf t + 1) t (Nat.lt_succ_self _) h)

/-- A handle's types as a message names them, in the order its DSL type takes them, leaving out the owner and reach. -/
def typesIn (T : List TypeDecl) (ts : List Ty) (h : ∀ t ∈ ts, t.within T.length = true) : String :=
  ", ".intercalate (ts.attach.map fun ⟨t, ht⟩ => tyIn T t (h t ht))

/-- Every type a finding of `SpecV.findings` names is within the type table: the services' records and declared types,
the externals' owners and declared types, and the types of each handle the program makes or a service sends. -/
structure SpecV.Named (T : List TypeDecl) (s : SpecV) (handles : List (String × HandleSite))
    (sent : ServiceV → List HandleSite) : Prop where
  services : ∀ v ∈ s.services, v.records.within T.length = true ∧
    ∀ d ∈ v.declarations, ∀ t ∈ d.key.types, t.within T.length = true
  externals : ∀ x ∈ s.externals, x.owner.within T.length = true ∧
    ∀ d ∈ x.declarations, ∀ t ∈ d.key.types, t.within T.length = true
  handles : ∀ g ∈ handles, ∀ t ∈ g.2.types, t.within T.length = true
  sent : ∀ v ∈ s.services, ∀ h ∈ sent v, ∀ t ∈ h.types, t.within T.length = true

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

theorem SpecV.Named.entries {T : List TypeDecl} {s : SpecV} {handles : List (String × HandleSite)}
    {sent : ServiceV → List HandleSite} (hn : s.Named T handles sent) :
    ∀ e ∈ s.services.flatMap (fun v => v.declarations.map fun d => (v.name, d.key)) ++
      s.externals.flatMap (fun x => x.declarations.map fun d => (x.name, d.key)),
    ∀ t ∈ e.2.types, t.within T.length = true := by
  intro e he
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at he
  rcases he with ⟨v, hv, d, hd, rfl⟩ | ⟨x, hx, d, hd, rfl⟩
  · exact (hn.services v hv).2 d hd
  · exact (hn.externals x hx).2 d hd

def SpecV.findings (T : List TypeDecl) (s : SpecV) (handles : List (String × HandleSite)) (P : List AnySite)
    (sent : ServiceV → List HandleSite) (hn : s.Named T handles sent) : SpecFindings :=
  let tagLabels := T.flatMap fun d => d.variants.filterMap fun var =>
    if var.fields.any (·.label == some "tag") then
      some (Finding.of .tagLabel s!"{d.name}.{var.name} has a field labelled tag, the key its variant's name sits under on the wire; rename the field")
    else none
  let names := s.services.map (·.name) ++ s.externals.map (·.name)
  let topNames := (duplicates names).map fun n => (Finding.of .wireName s!"{n} names more than one service or external")
  let entries : List (String × HandleKey) :=
    s.services.flatMap (fun v => v.declarations.map fun d => (v.name, d.key)) ++
      s.externals.flatMap fun x => x.declarations.map fun d => (x.name, d.key)
  let sharedOwners := (entries.attach.zipIdx.filterMap fun (⟨(o, key), he⟩, k) =>
    match (entries.take k).find? fun (o', key') => o' != o && key.same key' with
    | some (o', _) => some (Finding.of .owner s!"{o'} and {o} both declare the {key.kind.text} {key.name} with the types {typesIn T key.types (hn.entries _ he)}; a handle's kind, name and types name it across the whole spec, so rename one")
    | none => none)
  let perService := s.services.flatMap fun v => v.findings.all
  let perExternal := s.externals.flatMap (·.findings.all)
  let unknownHandles := handles.attach.filterMap fun ⟨(g, h), hm⟩ => match h.name with
    | none => some (Finding.of .handleName s!"{g}: a {h.kind.text} handle's name is no string literal; write it as one, so check can see which request it names")
    | some n =>
      if !h.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => h.declaredBy n d then none
      else some (Finding.of .unknownHandle s!"{g}: no external declares the {h.kind.text} {n} with the types {typesIn T h.types (hn.handles _ hm)}; add it to an external's declares")
  let unlistedSends := s.services.attach.flatMap fun ⟨v, hv⟩ => (sent v).attach.filterMap fun ⟨h, hh⟩ => match h.name with
    | some n =>
      if !v.lists h then
        some (Finding.of .unknownHandle s!"{v.name} sends the {h.kind.text} {n}, which it does not declare with the types {typesIn T h.types (hn.sent v hv h hh)}; add it to {v.name}'s declares")
      else if !v.takesOwn h then
        some (Finding.of .unknownHandle s!"{v.name} sends the {h.kind.text} {n}, whose callers in {v.name}'s declares do not include own; give the declared one own() or outside_and_own()")
      else none
    | none => none
  let capturedKeys := (dataSites P).filterMap fun ⟨Γ, _, site⟩ => if (Ty.tuple Γ).plainKeys then none else
    some (Finding.of .tableKey s!"{site.site.global}: a function a structure value keeps captures a table whose key is no plain value; {tableKeyAdvice}")
  { tagLabels, topNames, sharedOwners, perService, perExternal, unknownHandles, unlistedSends, capturedKeys }

def SpecV.illegal (T : List TypeDecl) (s : SpecV) (handles : List (String × HandleSite)) (P : List AnySite)
    (sent : ServiceV → List HandleSite) (hn : s.Named T handles sent) : List Finding :=
  (s.findings T handles P sent hn).all.eraseDups

theorem nil_of_rules {F β : Type} {rules : List (F → List β)} {f : F} (h : rules.flatMap (· f) = []) {r : F → List β}
    (hr : r ∈ rules) : r f = [] :=
  List.flatMap_eq_nil_iff.1 h r hr

def ServiceV.inputKind {r e c : Ty} (v : ServiceV) : DeclaredV r e c → Bool
  | .source n t => v.subscriptions.any fun sub => sub.name == n && (Ty.same sub.event t).isSome
  | d@(.command _) | d@(.query _) => v.declarations.any (·.key.same d.key)
  | d => v.declared.any fun (_, d') => d'.key.same d.key

def DeclKind.named (k : DeclKind) : Option String → String → String
  | some o, n => s!"{k.text} {o}.{n}"
  | none, n => s!"{k.text} {n}"

def ValuesV.owner (v : ServiceV) (vs : ValuesV) : Option String :=
  match vs.input with
  | .source n t => (v.subscriptions.find? fun sub => sub.name == n && (Ty.same sub.event t).isSome).bind (·.source)
  | d => (v.declared.find? fun (_, d') => d'.key.same d.key).map (·.1)

def ValuesV.text (v : ServiceV) (vs : ValuesV) : String := vs.input.kind.named (vs.owner v) vs.input.name

def ModelV.leasts (m : ModelV) : List Least :=
  ⟨"", "resource_limit", m.resourceLimit, .one⟩ :: ⟨"", "tries", m.tries, .one⟩ ::
    m.budgets.map (fun b => ⟨"", b.measure.dslName, b.atMost, .zero⟩) ++
    m.scopes.flatMap fun sc =>
    let bound (name : String) (value : Int) : Least := ⟨s!"{sc.service}, bounds", name, value, .zero⟩
    [bound "at_most" sc.atMost] ++
      sc.except.map (fun c => bound (match c.of.text with
        | some t => s!"bound of {t} at_most"
        | none => "bound at_most") c.atMost) ++
      let ex (name : String) (value : Int) (floor : Floor) : Least := ⟨s!"{sc.service}, explore", name, value, floor⟩
      [ex "depth" sc.exploreDepth .zero, ex "states" sc.exploreStates .one, ex "items_at_most" sc.itemsAtMost .zero] ++
      sc.waits.zipIdx.map (fun (w, k) => ex s!"waits[{k + 1}]" w .one) ++
      (sc.values.flatMap fun vs => vs.domains.filterMap fun
        | .outsideIds n => some (ex s!"outside_ids of the {vs.input.kind.text} {vs.input.name}" n .one)
        | _ => none) ++
      [⟨s!"{sc.service}, search", "steps", sc.steps, .one⟩]

def ModelV.illegal (spec : SpecV) (m : ModelV) : List Finding :=
  let services := spec.services.map (·.name)
  let limit := Least.findings m.leasts ++ (duplicates (m.budgets.map (·.measure.dslName))).map fun n =>
    (Finding.of .model s!"the model's budgets list {n} more than once")
  let unknown := (m.scopes.filter fun sc => !services.contains sc.service).map fun sc =>
    (Finding.of .model s!"a scope names {sc.service}, which the spec does not define")
  let perService := spec.services.flatMap fun v =>
    match m.scopes.filter (·.service == v.name) with
    | [] => [(Finding.of .model s!"{v.name} has no scope; give it one in the model's scopes")]
    | [sc] =>
      let records := if sc.except.isEmpty || (Ty.same sc.records v.records).isSome then [] else
        [(Finding.of .model s!"{v.name}: the scope's bounds read records of another type than the service's")]
      let values := (sc.values.filter fun vs => !v.inputKind vs.input).map (fun vs =>
          (Finding.of .model s!"{v.name}: the values of the {vs.text v} are of no input kind of the service")) ++
        (duplicates (sc.values.map (·.text v))).map (fun n =>
          (Finding.of .model s!"{v.name}: more than one value set is of the {n}")) ++
        (sc.values.flatMap fun vs => (duplicates (vs.domains.map (·.leaf.name))).map fun t =>
          (Finding.of .model s!"{v.name}: the values of the {vs.text v} try {t}s more than once"))
      let b := sc.boundsOf v
      let fields := collectionFields v.records
      let named := b.except.map fun c => match c.of with
        | .instances m _ _ => if v.machines.any (·.name == m) then c.of.text else none
        | _ => if (c.of.reads.filter fields.contains).isSome then c.of.text else none
      let boundFindings := (duplicates (named.filterMap id)).map (fun t =>
          Finding.of .bounds s!"{v.name}: more than one bound names {t}") ++
        ((b.except.zip named).filterMap fun (c, n) => if n.isSome then none else some (match c.of with
          | .instances m _ _ => Finding.of .bounds s!"{v.name}: machine_instances names {m}, which is no machine of the service"
          | _ => Finding.of .bounds s!"{v.name}: a bound's field function reads no field of the records"))
      records ++ values ++ boundFindings
    | _ => [(Finding.of .model s!"{v.name} has more than one scope")]
  limit ++ unknown ++ perService

theorem ModelV.floors_of_illegal {spec : SpecV} {m : ModelV} (h : m.illegal spec = []) :
    ∀ r ∈ m.leasts, r.least ≤ r.value := by
  simp only [ModelV.illegal] at h
  exact Least.floors_of_findings (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1).1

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
  let check {t : Ty} (owner what : String) (rs : List (RuleV t)) : List Finding :=
    (duplicates (RuleV.names rs)).map fun n => (Finding.of .ruleName s!"{owner}: more than one {what} is named {n}")
  check v.name "invariant" v.invariants ++
    v.machines.flatMap (fun m => check s!"{v.name}.{m.name}" "invariant" m.invariants) ++
    v.commands.flatMap (fun c => check s!"{v.name}.{c.name}" "accepts rule" c.accepts ++
      check s!"{v.name}.{c.name}" "ensures rule" c.ensures) ++
    v.queries.flatMap fun q => check s!"{v.name}.{q.name}" "accepts rule" q.accepts

def caseTwins (names : List String) : List (String × String) :=
  let ns := names.eraseDups
  ns.zipIdx.filterMap fun (n, k) => ((ns.take k).find? (·.toLower == n.toLower)).map (·, n)

def SpecV.caseNameRules (T : List TypeDecl) (s : SpecV) : List Finding :=
  let twins (owner what : String) (names : List String) : List Finding :=
    (caseTwins names).map fun (a, b) => (Finding.of .caseName
      s!"{owner}: the {what} names {a} and {b} differ only by case, so a file system that folds case holds their files as one")
  let names := s.services.map (·.name) ++ s.externals.map (·.name) ++
    s.externals.flatMap (fun x => x.declarations.map (·.name)) ++ T.flatMap (fun d => d.variants.map (·.name)) ++
    s.services.flatMap fun v => v.commands.map (·.name) ++ v.queries.map (·.name) ++ v.machines.map (·.name)
  let words := (names.eraseDups.filter fun n => ["event", "then", "and"].any fun w => n != w && n.toLower == w).map
    fun n => (Finding.of .caseName
      s!"{n} is a word trace files part their names by once case is folded, so a file system that folds case could read it as that word")
  words ++ twins "the spec" "service and external" (s.services.map (·.name) ++ s.externals.map (·.name)) ++
    s.externals.flatMap (fun x => twins x.name "entry" (x.declarations.map (·.name))) ++
    T.flatMap (fun d => twins d.name "variant" (d.variants.map (·.name))) ++
    s.services.flatMap fun v =>
      twins v.name "request" (v.commands.map (·.name) ++ v.queries.map (·.name)) ++
      twins v.name "machine" (v.machines.map (·.name)) ++
      twins v.name "response" (v.responses.map (·.name)) ++
      twins v.name "scenario" (v.scenarios.map (·.name)) ++
      twins v.name "invariant" (RuleV.names v.invariants) ++
      v.machines.flatMap (fun m => twins s!"{v.name}.{m.name}" "invariant" (RuleV.names m.invariants)) ++
      v.commands.flatMap (fun c => twins s!"{v.name}.{c.name}" "accepts rule" (RuleV.names c.accepts) ++
        twins s!"{v.name}.{c.name}" "ensures rule" (RuleV.names c.ensures)) ++
      v.queries.flatMap fun q => twins s!"{v.name}.{q.name}" "accepts rule" (RuleV.names q.accepts)

/-- The owner type of each external is a custom type of the spec's own that names no other owner, and every source,
external command and external query handle carries the owner type of the service or external that declares a handle
of its kind, name and types. -/
def SpecV.ownerRules (T : List TypeDecl) (s : SpecV) (sites : List (String × OwnerSite))
    (hn : ∀ v ∈ s.services, v.records.within T.length = true) (hx : ∀ x ∈ s.externals, x.owner.within T.length = true)
    (hs : ∀ g ∈ sites, g.2.Within T.length) : List Finding :=
  let advice := "such as `pub type Gateway { Gateway }`"
  let notCustom (x : ExternalV) (h : x.owner.within T.length = true) : Finding :=
    Finding.of .owner s!"{x.name}: the owner type {tyIn T x.owner h} is no custom type of the spec's own; give the external one, {advice}"
  let custom := s.externals.attach.filterMap fun ⟨x, hm⟩ => match x.owner with
    | .adt i _ _ => if prelude.length ≤ i then none else some (notCustom x (hx x hm))
    | _ => some (notCustom x (hx x hm))
  let owners := s.services.map (fun v => (v.name, v.records)) ++ s.externals.map fun x => (x.name, x.owner)
  let shared := s.externals.attach.zipIdx.filterMap fun (⟨x, hm⟩, k) =>
    ((owners.take (s.services.length + k)).find? fun (_, t) => (Ty.same t x.owner).isSome).map fun (o, _) =>
      Finding.of .owner s!"{o} and {x.name} have one owner type {tyIn T x.owner (hx x hm)}, so a handle that carries it does not say which of them owns it; give {x.name} an owner type of its own, {advice}"
  let entries : List (String × Ty × HandleKey) :=
    s.services.flatMap (fun v => v.declarations.map fun d => (v.name, v.records, d.key)) ++
      s.externals.flatMap fun x => x.declarations.map fun d => (x.name, x.owner, d.key)
  have hentries : ∀ e ∈ entries, e.2.1.within T.length = true := by
    intro e he
    simp only [entries, List.mem_append, List.mem_flatMap, List.mem_map] at he
    rcases he with ⟨v, hv, d, -, rfl⟩ | ⟨x, hx', d, -, rfl⟩
    · exact hn v hv
    · exact hx x hx'
  let carried := sites.attach.filterMap fun ⟨(g, h), hm⟩ => match h.name with
    | none => if h.kind == .source then
        some (Finding.of .handleName s!"{g}: a source handle's name is no string literal; write it as one, so check can see which source it names")
      else none
    | some n => match hf : entries.find? fun (_, _, key) => key.same ⟨h.kind, n, h.types⟩ with
      | some (o, t, _) => if (Ty.same t h.owner).isSome then none else
        have ht : t.within T.length = true := hentries _ (List.mem_of_find?_eq_some hf)
        let made := sites.find? fun (_, h') => h'.kind == h.kind && h'.name == some n && (Ty.same t h'.owner).isSome
        let take := match made with
          | some (g', _) => s!"take it from {String.ofList (g'.toList.takeWhile (· != '.'))}, where {o} declares it"
          | none => s!"take it from where {o} declares it"
        -- An owner type nothing fixes, as on a handle written inline without an annotation, is inferred as Nil, and
        -- Nil is no external's owner type (`notCustom`).
        let has := if (Ty.same h.owner Ty.nil).isSome then "has no owner type"
          else s!"carries the owner type {tyIn T h.owner (hs _ hm).1}"
        some (Finding.of .owner s!"{g}: the {h.kind.text} handle {n} {has}, but {o} declares the {h.kind.text} {n} with the owner type {tyIn T t ht}; give the handle the type {tyIn T (h.typed t) (OwnerSite.typed_within (hs _ hm) ht)}, or {take}")
      | none => none
  (custom ++ shared ++ carried).eraseDups

end Tazuna.Ir
