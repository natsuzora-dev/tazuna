import Tazuna.Semantics.Carrier
import Tazuna.Enum

namespace Tazuna.Ir

variable {T : List TypeDecl}

structure Site (T : List TypeDecl) (Γ : List Ty) (t : Ty) where
  site : SiteId
  G : List Ty
  defs : Defs T G
  hΓ : (Ty.tuple Γ).isStructureFree = true
  hF : (Ty.tuple Γ).holdsFn = false
  body : Expr T G Γ t

structure StructureFreeSite (T : List TypeDecl) (Γ : List Ty) (t : Ty) extends Site T Γ t where
  ht : t.isStructureFree = true

structure Closure (T : List TypeDecl) (t : Ty) where
  Γ : List Ty
  source : Site T Γ t
  env : (Ty.tuple Γ).den0

structure Fun (T : List TypeDecl) (t : Ty) extends Closure T t where
  ht : t.isStructureFree = true

structure RequestFun (T : List TypeDecl) (ps : List Ty) (r : Ty) extends Closure T (.fn ps r) where
  hps : (Ty.tuple ps).isStructureFree = true
  hr : r.isStructureFree = false

abbrev Fun.toStructureFreeSite {t : Ty} (f : Fun T t) : StructureFreeSite T f.Γ t := ⟨f.source, f.ht⟩

def StructureFreeSite.fn {Γ : List Ty} {t : Ty} (s : StructureFreeSite T Γ t) (env : (Ty.tuple Γ).den0) : Fun T t := ⟨⟨Γ, s.toSite, env⟩, s.ht⟩

structure AnySite (T : List TypeDecl) where
  Γ : List Ty
  t : Ty
  source : Site T Γ t

def Closure.asSite {t : Ty} (f : Closure T t) : AnySite T := ⟨f.Γ, t, f.source⟩

abbrev StructureFreeSite.any {Γ : List Ty} {t : Ty} (s : StructureFreeSite T Γ t) : AnySite T := ⟨Γ, t, s.toSite⟩

def structureFreeSites (sites : List (AnySite T)) : List ((Γ : List Ty) × (t : Ty) × StructureFreeSite T Γ t) :=
  sites.filterMap fun ⟨Γ, t, s⟩ => if ht : t.isStructureFree then some ⟨Γ, t, ⟨s, ht⟩⟩ else none

theorem mem_structureFreeSites {sites : List (AnySite T)} {x : (Γ : List Ty) × (t : Ty) × StructureFreeSite T Γ t} :
    x ∈ structureFreeSites sites ↔ x.2.2.any ∈ sites := by
  obtain ⟨Γ, t, ⟨s, ht⟩⟩ := x
  simp only [structureFreeSites, List.mem_filterMap]
  constructor
  · rintro ⟨⟨Γ', u, s'⟩, hm, hs⟩
    split at hs
    · simp only [Option.some.injEq, Sigma.mk.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      simp only [heq_eq_eq, Sigma.mk.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      cases hs
      exact hm
    · cases hs
  · intro h
    exact ⟨_, h, by simp [ht]⟩

abbrev WireVal := (t : Ty) × t.den0

inductive Requester where
  | machine (name : String) (key : WireVal)
  | reaction (name : String)

/-- A named rule of a subject of type `t`: `holds` gives whether it holds. The name is a value of the structure, so it
is known once the spec is built. -/
structure RuleV (T : List TypeDecl) (t : Ty) where
  name : Str
  holds : Fun T (Ty.fn [t] .bool)
  place : SpecPlace

@[reducible] def responseTy (result : Ty) : Option Ty → Ty
  | some rejection => Ty.result result rejection
  | none => result

inductive Ensures (F : Ty → Type) (payload result : Ty) : Option Ty → Type where
  | command {rejection : Ty} : Ensures F payload result (some rejection)
  | query (f : F (Ty.fn [payload, result] .bool)) : Ensures F payload result none

def Ensures.get? {F : Ty → Type} {i o : Ty} : {j : Option Ty} → Ensures F i o j →
    Option (F (Ty.fn [i, responseTy o j] .bool))
  | _, .command => none
  | _, .query f => some f

structure ExternalRequestV (T : List TypeDecl) (e : Ty) where
  handle : HandleName
  payload : Ty
  result : Ty
  rejection : Option Ty
  value : payload.den0
  ensures : Ensures (Fun T) payload result rejection
  onResponse : Fun T (Ty.fn [responseTy result rejection] (.list e))

/-- Who makes a command or query: callers outside the service, of type `caller`, or the service itself, through a
machine's or reaction's request. -/
inductive Side where
  | outside (caller : Ty)
  | own

/-- Whom a command or query of the side admits: its outside callers, at least one as `outside(first, others)` gives,
or none to list for the service itself. -/
@[reducible] def Side.Callers : Side → Type
  | .outside c => { xs : List c.den0 // xs ≠ [] }
  | .own => Unit

/-- What a command's `decide` sees, by its side. -/
@[reducible] def Side.commandContext (d i : Ty) : Side → Ty
  | .outside c => Ty.commandContext d c i
  | .own => Ty.ownCommandContext d i

/-- What a command's `ensures` rules see, by its side. -/
@[reducible] def Side.after (d i : Ty) : Side → Ty
  | .outside c => Ty.after d c i
  | .own => Ty.ownAfter d i

/-- What a query's `resolve` sees, by its side. -/
@[reducible] def Side.queryContext (d i : Ty) : Side → Ty
  | .outside c => Ty.queryContext d c i
  | .own => Ty.ownQueryContext d i

structure CommandEntry (T : List TypeDecl) (d e : Ty) (side : Side) where
  handle : HandleName
  payload : Ty
  rejection : Ty
  callers : side.Callers
  validates : List (RuleV T payload)
  decide : Fun T (Ty.fn [side.commandContext d payload] (Ty.result (.list e) rejection))
  ensures : List (RuleV T (side.after d payload))
  place : SpecPlace

structure QueryEntry (T : List TypeDecl) (d : Ty) (side : Side) where
  handle : HandleName
  payload : Ty
  result : Ty
  callers : side.Callers
  validates : List (RuleV T payload)
  resolve : Fun T (Ty.fn [side.queryContext d payload] result)
  place : SpecPlace

abbrev CommandV (T : List TypeDecl) (d e c : Ty) := CommandEntry T d e (.outside c)

abbrev QueryV (T : List TypeDecl) (d c : Ty) := QueryEntry T d (.outside c)

abbrev OwnCommandV (T : List TypeDecl) (d e : Ty) := CommandEntry T d e .own

abbrev OwnQueryV (T : List TypeDecl) (d : Ty) := QueryEntry T d .own

/-- The handle's name, as a trace writes it: its function's, without the module. -/
abbrev ExternalRequestV.name {e : Ty} (x : ExternalRequestV T e) : String := x.handle.name

abbrev CommandEntry.name {d e : Ty} {s : Side} (x : CommandEntry T d e s) : String := x.handle.name

abbrev QueryEntry.name {d : Ty} {s : Side} (x : QueryEntry T d s) : String := x.handle.name

abbrev CommandOf (T : List TypeDecl) (d e c i j : Ty) := { x : CommandV T d e c // x.payload = i ∧ x.rejection = j }

abbrev QueryOf (T : List TypeDecl) (d c i o : Ty) := { x : QueryV T d c // x.payload = i ∧ x.result = o }

abbrev OwnCommandOf (T : List TypeDecl) (d e i j : Ty) := { x : OwnCommandV T d e // x.payload = i ∧ x.rejection = j }

abbrev OwnQueryOf (T : List TypeDecl) (d i o : Ty) := { x : OwnQueryV T d // x.payload = i ∧ x.result = o }

inductive OwnRequestV (T : List TypeDecl) (e : Ty) where
  | command (handle : HandleName) (payload rejection : Ty) (value : payload.den0)
      (onResponse : Fun T (Ty.fn [Ty.result Ty.nil rejection] (.list e)))
  | query (handle : HandleName) (payload result : Ty) (value : payload.den0)
      (onResponse : Fun T (Ty.fn [result] (.list e)))

inductive RequestV (T : List TypeDecl) (e : Ty) where
  | external (x : ExternalRequestV T e)
  | own (x : OwnRequestV T e)

def RequestV.own? {e : Ty} : RequestV T e → Option (OwnRequestV T e)
  | .external _ => none
  | .own o => some o

theorem RequestV.own?_eq_some {e : Ty} {x : RequestV T e} {o : OwnRequestV T e} (h : x.own? = some o) : .own o = x := by
  cases x with
  | external => cases h
  | own => cases h; rfl

inductive LatenessV where
  | lateByAtMost (bound : Int) (place : SpecPlace)
  | unbounded
deriving DecidableEq

structure TimersV (T : List TypeDecl) (key state d : Ty) where
  due : Fun T (Ty.fn [Ty.timerContext d key state] (Ty.option (Ty.timer state)))
  lateness : LatenessV

structure MachineV (T : List TypeDecl) (d e : Ty) where
  name : String
  key : Ty
  state : Ty
  instances : Fun T (Ty.fn [d] (.bag key))
  initial : state.den0
  on : Fun T (Ty.fn [Ty.machineContext d key state, e] (Ty.next state))
  timers : Option (TimersV T key state d)
  entry : RequestFun T [Ty.machineContext d key state] (.list (.dsl .request [e]))
  invariants : List (RuleV T (Ty.machineContext d key state))
  place : SpecPlace

def MachineV.bound {d e : Ty} (m : MachineV T d e) : Option Int :=
  match m.timers with
  | some ⟨_, .lateByAtMost b _⟩ => some b
  | _ => none

structure ReactionV (T : List TypeDecl) (d e : Ty) where
  name : String
  react : RequestFun T [Ty.reactionContext d, e] (.list (.dsl .request [e]))
  place : SpecPlace

inductive DeclaredV (T : List TypeDecl) (d e c : Ty) where
  | command (x : CommandV T d e c)
  | query (x : QueryV T d c)
  | ownCommand (x : OwnCommandV T d e)
  | ownQuery (x : OwnQueryV T d)
  | externalCommand (handle : HandleName) (payload result rejection : Ty) (place : SpecPlace)
  | externalQuery (handle : HandleName) (payload result : Ty) (holds : Fun T (Ty.fn [payload, result] .bool)) (place : SpecPlace)
  | topic (handle : HandleName) (event : Ty) (place : SpecPlace)

def DeclaredV.handle {d e c : Ty} : DeclaredV T d e c → HandleName
  | .command x => x.handle
  | .query x => x.handle
  | .ownCommand x => x.handle
  | .ownQuery x => x.handle
  | .externalCommand n .. | .externalQuery n .. | .topic n .. => n

abbrev DeclaredV.name {d e c : Ty} (decl : DeclaredV T d e c) : String := decl.handle.name

def byName {α : Type} (name : α → String) (xs : List α) : List α := xs.mergeSort fun a b => decide (name a ≤ name b)

def byNameThen {α β : Type} [Ord β] (name : α → String) (tie : α → β) (xs : List α) : List α :=
  xs.mergeSort fun a b => decide (name a < name b) || (name a == name b && compare (tie a) (tie b) != .gt)

/-- What an external's declarations carry where a service's carry its data, event and caller: `External`, which a
service's event and caller never are, as they are structure-free. -/
abbrev ExternalDeclaredV (T : List TypeDecl) := DeclaredV T (.dsl .external []) (.dsl .external []) (.dsl .external [])

/-- The declaration as an external's. An external's list takes no command or query: either would need `External` as
its event, which is not structure-free. -/
def DeclaredV.external? {d e c : Ty} : DeclaredV T d e c → Option (ExternalDeclaredV T)
  | .externalCommand n i o j pl => some (.externalCommand n i o j pl)
  | .externalQuery n i o holds pl => some (.externalQuery n i o holds pl)
  | .topic n t pl => some (.topic n t pl)
  | .command _ | .query _ | .ownCommand _ | .ownQuery _ => none

structure ExternalV (T : List TypeDecl) where
  name : String
  declarations : List (ExternalDeclaredV T)
  place : SpecPlace

structure SubscriptionDecl (T : List TypeDecl) (e : Ty) where
  handle : HandleName
  event : Ty
  wrap : Fun T (Ty.fn [event] e)
  place : SpecPlace

abbrev SubscriptionDecl.name {e : Ty} (s : SubscriptionDecl T e) : String := s.handle.name

/-- A subscription with its topic's owner as `O`: `Option String` as `spec()` evaluates it, `none` where no service or
external declares the topic, and `String` once check has found every owner (`UnresolvedService.resolve`). -/
structure SubscriptionV (T : List TypeDecl) (O : Type) (e : Ty) extends SubscriptionDecl T e where
  declaredBy : O

inductive CollectionV (T : List TypeDecl) (d : Ty) where
  | table (key value : Ty) (field : Fun T (Ty.fn [d] (.table key value)))
  | bag (item : Ty) (field : Fun T (Ty.fn [d] (.bag item)))
  | list (item : Ty) (field : Fun T (Ty.fn [d] (.list item)))
  | instances (machine : String) (key state : Ty)

def CollectionV.ty {d : Ty} : CollectionV T d → Ty
  | .table k w _ => .table k w
  | .bag a _ => .bag a
  | .list a _ => .list a
  | .instances _ k s => .table k s

/-- A model's settings hold their counts as `N`: `Int` as the model function evaluates them, `Nat` once check has
found each at least its floor (`ModelV.toNat`). -/
structure BoundV (T : List TypeDecl) (N : Type) (d : Ty) where
  of : CollectionV T d
  maxItems : N
  place : SpecPlace

def BoundV.toNat {d : Ty} (c : BoundV T Int d) : BoundV T Nat d := { c with maxItems := c.maxItems.toNat }

structure BoundsV (T : List TypeDecl) (N : Type) (d : Ty) where
  maxItems : N
  except : List (BoundV T N d)
  maxSteps : N

/-- The bound `bound(of:, max_items:)` writes: of the field `of` reads where its type is a table, bag or list, and
otherwise only the place, for `Illegal.boundField`. -/
def BoundV.ofField {d : Ty} (most : Int) (place : SpecPlace) : (c : Ty) → Fun T (Ty.fn [d] c) → SpecPlace ⊕ BoundV T Int d
  | .table k v, f => .inr { of := .table k v f, maxItems := most, place }
  | .bag a, f => .inr { of := .bag a f, maxItems := most, place }
  | .list a, f => .inr { of := .list a f, maxItems := most, place }
  | .int, _ | .str, _ | .bool, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .point _, _ | .span, _ | .id, _
  | .dsl .., _ => .inl place


/-- A deadline with its `within` as `N`: `Int` as evaluated, `Nat` once check has found it at least its floor, 0. -/
structure DeadlineV (T : List TypeDecl) (N : Type) (d e : Ty) where
  name : String
  after : Fun T (Ty.fn [e] Ty.bool)
  then_ : Fun T (Ty.fn [e, e] Ty.bool)
  within : N
  at_ : Fun T (Ty.fn [d, e] (Ty.option (.point .ms)))
  place : SpecPlace

inductive Leaf where
  | int | string | date | id
deriving DecidableEq

def Leaf.name : Leaf → String
  | .int => "Int"
  | .string => "String"
  | .date => "Date"
  | .id => "Id"

structure ValuesV (N : Type) where
  ints : List Int
  strings : List Str
  dates : List Int
  outsideIds : N
  place : SpecPlace

def ValuesV.toNat (vs : ValuesV Int) : ValuesV Nat := { vs with outsideIds := vs.outsideIds.toNat }

/-- The values one input kind takes in place of its scope's. -/
structure ValuesForV (T : List TypeDecl) (N : Type) where
  data : Ty
  event : Ty
  caller : Ty
  input : DeclaredV T data event caller
  values : ValuesV N
  place : SpecPlace

def ValuesForV.toNat (vs : ValuesForV T Int) : ValuesForV T Nat := { vs with values := vs.values.toNat }

/-- `advances` are lengths of time, added to instants, so they stay `Int`. -/
structure ExploreV (T : List TypeDecl) (N : Type) where
  maxDepth : N
  maxStates : N
  advances : List Int
  values : ValuesV N
  valuesExcept : List (ValuesForV T N)
  place : SpecPlace

structure ScopeV (T : List TypeDecl) (N : Type) where
  service : String
  data : Ty
  maxItems : N
  except : List (BoundV T N data)
  /-- Where a `bound` reads what is no table, bag or list. -/
  notCollections : List SpecPlace
  maxDepth : N
  maxStates : N
  advances : List Int
  values : ValuesV N
  valuesExcept : List (ValuesForV T N)
  maxSteps : N
  /-- Where the model writes the scope, its `bounds`, its `explore` and its `search`. -/
  place : SpecPlace
  boundsPlace : SpecPlace
  explorePlace : SpecPlace
  searchPlace : SpecPlace

/-- A service's parts with its subscriptions as `Sub` and its counts (`cascade_limit`, each deadline's `within`) as
`N`. -/
structure ServiceOf (T : List TypeDecl) (Sub : Ty → Type) (N : Type) where
  name : String
  data : Ty
  event : Ty
  caller : Ty
  initial : data.den0
  apply : Fun T (Ty.fn [Ty.applyContext data, event] data)
  declarations : List (DeclaredV T data event caller)
  subscriptions : List (Sub event)
  machines : List (MachineV T data event)
  reactions : List (ReactionV T data event)
  invariants : List (RuleV T data)
  deadlines : List (DeadlineV T N data event)
  cascadeLimit : N
  place : SpecPlace

abbrev ServiceDecl (T : List TypeDecl) := ServiceOf T (SubscriptionDecl T) Int

def DeclaredV.command? {d e c : Ty} : DeclaredV T d e c → Option (CommandV T d e c)
  | .command x => some x
  | _ => none

def DeclaredV.query? {d e c : Ty} : DeclaredV T d e c → Option (QueryV T d c)
  | .query x => some x
  | _ => none

def DeclaredV.ownCommand? {d e c : Ty} : DeclaredV T d e c → Option (OwnCommandV T d e)
  | .ownCommand x => some x
  | _ => none

def DeclaredV.ownQuery? {d e c : Ty} : DeclaredV T d e c → Option (OwnQueryV T d)
  | .ownQuery x => some x
  | _ => none

def DeclaredV.topic? {d e c : Ty} : DeclaredV T d e c → Option (HandleName × Ty)
  | .topic n t _ => some (n, t)
  | _ => none

def ServiceOf.commands {Sub : Ty → Type} {N : Type} (v : ServiceOf T Sub N) : List (CommandV T v.data v.event v.caller) :=
  v.declarations.filterMap DeclaredV.command?

def ServiceOf.queries {Sub : Ty → Type} {N : Type} (v : ServiceOf T Sub N) : List (QueryV T v.data v.caller) :=
  v.declarations.filterMap DeclaredV.query?

def ServiceOf.ownCommands {Sub : Ty → Type} {N : Type} (v : ServiceOf T Sub N) : List (OwnCommandV T v.data v.event) :=
  v.declarations.filterMap DeclaredV.ownCommand?

def ServiceOf.ownQueries {Sub : Ty → Type} {N : Type} (v : ServiceOf T Sub N) : List (OwnQueryV T v.data) :=
  v.declarations.filterMap DeclaredV.ownQuery?

def ServiceOf.topics {Sub : Ty → Type} {N : Type} (v : ServiceOf T Sub N) : List (HandleName × Ty) :=
  v.declarations.filterMap DeclaredV.topic?

/-- A service with its subscriptions' owners as `O` and its counts as `N`, and the externals' declarations it may
request. -/
structure ServiceIn (T : List TypeDecl) (O N : Type) extends ServiceOf T (SubscriptionV T O) N where
  declared : List (String × (ExternalDeclaredV T))

/-- A service as `spec()` evaluates it: a subscription to a topic no service or external declares has no owner, and the
counts are as the spec writes them. check refuses such a spec, and `UnresolvedService.resolve` gives the service it
passes. -/
abbrev UnresolvedService (T : List TypeDecl) := ServiceIn T (Option String) Int

/-- A service check passed: each subscription's owner found, and each count at least its floor. Every stage after check
reads this form. -/
abbrev ServiceV (T : List TypeDecl) := ServiceIn T String Nat

def ServiceDecl.resolve (d : ServiceDecl T) (declared : List (String × (ExternalDeclaredV T)))
    (ownerOf : HandleName → Ty → Option String) : UnresolvedService T :=
  { d with subscriptions := d.subscriptions.map fun s => { s with declaredBy := ownerOf s.handle s.event }, declared }

def UnresolvedService.decl (v : UnresolvedService T) : ServiceDecl T :=
  { v.toServiceOf with subscriptions := v.subscriptions.map (·.toSubscriptionDecl) }

theorem ServiceDecl.decls_resolve (ds : List (ServiceDecl T)) (declared : List (String × (ExternalDeclaredV T)))
    (ownerOf : HandleName → Ty → Option String) : (ds.map (·.resolve declared ownerOf)).map UnresolvedService.decl = ds := by
  simp [UnresolvedService.decl, ServiceDecl.resolve, Function.comp_def]

/-- The service check passes, with each subscription's owner it found and its counts, which check found at least their
floors, as `Nat`. -/
def UnresolvedService.resolve (v : UnresolvedService T) (h : ∀ sub ∈ v.subscriptions, sub.declaredBy.isSome = true) :
    (ServiceV T) :=
  { v with subscriptions := v.subscriptions.pmap (fun sub hs => { sub with declaredBy := sub.declaredBy.get hs }) h,
           deadlines := v.deadlines.map fun r => { r with within := r.within.toNat },
           cascadeLimit := v.cascadeLimit.toNat }

def ServiceV.timed (v : ServiceV T) : List (Fin v.machines.length) :=
  (List.finRange v.machines.length).filter fun j => (v.machines.get j).timers.isSome

def ServiceOf.topicEntries {Sub : Ty → Type} {N : Type} (v : ServiceOf T Sub N) : List (String × HandleName × Ty) :=
  v.topics.map fun (n, t) => (v.name, n, t)

def ExternalV.topicEntries (x : ExternalV T) : List (String × HandleName × Ty) :=
  x.declarations.filterMap fun d => d.topic?.map fun (n, t) => (x.name, n, t)

/-- A spec as `spec()` evaluates it, with each subscription's owner where a service or external declares its topic. -/
structure UnresolvedSpec (T : List TypeDecl) where
  services : List (UnresolvedService T)
  externals : List (ExternalV T)
  topicsDeclared : ∀ v ∈ services, ∀ sub ∈ v.subscriptions, ∀ o ∈ sub.declaredBy,
    (o, sub.handle, sub.event) ∈ services.flatMap (·.topicEntries) ++ externals.flatMap (·.topicEntries)
  declared : ∀ v ∈ services, v.declared.Perm (externals.flatMap fun x => x.declarations.map (x.name, ·))

@[simp] theorem mem_byName {α : Type} {name : α → String} {xs : List α} {x : α} : x ∈ byName name xs ↔ x ∈ xs :=
  List.mem_mergeSort

@[simp] theorem mem_byNameThen {α β : Type} [Ord β] {name : α → String} {tie : α → β} {xs : List α} {x : α} :
    x ∈ byNameThen name tie xs ↔ x ∈ xs :=
  List.mem_mergeSort

def DeclaredV.rank {d e c : Ty} : DeclaredV T d e c → Nat
  | .command _ => 0
  | .query _ => 1
  | .ownCommand _ => 2
  | .ownQuery _ => 3
  | .externalCommand .. => 4
  | .externalQuery .. => 5
  | .topic .. => 6

def ServiceOf.canon {Sub : Ty → Type} {N : Type} (subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)) (v : ServiceOf T Sub N) :
    ServiceOf T Sub N :=
  { v with subscriptions := subs v.subscriptions, declarations := byNameThen (·.name) (·.rank) v.declarations,
           deadlines := byName (·.name) v.deadlines }

def UnresolvedService.canon (v : UnresolvedService T) : UnresolvedService T :=
  { v with toServiceOf := v.toServiceOf.canon (byNameThen (·.name) (·.declaredBy)),
           declared := byNameThen (·.2.name) (·.1) v.declared }

def ExternalV.canon (x : ExternalV T) : ExternalV T := { x with declarations := byNameThen (·.name) (·.rank) x.declarations }

theorem ServiceOf.mem_topicEntries_canon {Sub : Ty → Type} {N : Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf T Sub N} {y : String × HandleName × Ty} : y ∈ (v.canon subs).topicEntries ↔ y ∈ v.topicEntries := by
  simp [ServiceOf.topicEntries, ServiceOf.topics, ServiceOf.canon]

theorem ServiceOf.mem_commands_canon {Sub : Ty → Type} {N : Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf T Sub N} {x : CommandV T v.data v.event v.caller} : x ∈ (v.canon subs).commands ↔ x ∈ v.commands := by
  show x ∈ (byNameThen _ _ v.declarations).filterMap DeclaredV.command? ↔ x ∈ v.declarations.filterMap DeclaredV.command?
  simp only [List.mem_filterMap, mem_byNameThen]

theorem ServiceOf.mem_queries_canon {Sub : Ty → Type} {N : Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf T Sub N} {x : QueryV T v.data v.caller} : x ∈ (v.canon subs).queries ↔ x ∈ v.queries := by
  show x ∈ (byNameThen _ _ v.declarations).filterMap DeclaredV.query? ↔ x ∈ v.declarations.filterMap DeclaredV.query?
  simp only [List.mem_filterMap, mem_byNameThen]

theorem ServiceOf.mem_ownCommands_canon {Sub : Ty → Type} {N : Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf T Sub N} {x : OwnCommandV T v.data v.event} : x ∈ (v.canon subs).ownCommands ↔ x ∈ v.ownCommands := by
  show x ∈ (byNameThen _ _ v.declarations).filterMap DeclaredV.ownCommand? ↔
    x ∈ v.declarations.filterMap DeclaredV.ownCommand?
  simp only [List.mem_filterMap, mem_byNameThen]

theorem ServiceOf.mem_ownQueries_canon {Sub : Ty → Type} {N : Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf T Sub N} {x : OwnQueryV T v.data} : x ∈ (v.canon subs).ownQueries ↔ x ∈ v.ownQueries := by
  show x ∈ (byNameThen _ _ v.declarations).filterMap DeclaredV.ownQuery? ↔ x ∈ v.declarations.filterMap DeclaredV.ownQuery?
  simp only [List.mem_filterMap, mem_byNameThen]

theorem ExternalV.mem_topicEntries_canon {x : ExternalV T} {y : String × HandleName × Ty} :
    y ∈ x.canon.topicEntries ↔ y ∈ x.topicEntries := by
  simp [ExternalV.topicEntries, ExternalV.canon]

theorem perm_flatMap {α β : Type} {f g : α → List β} : (l : List α) → (∀ x ∈ l, (f x).Perm (g x)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (perm_flatMap l fun x hx => h x (List.mem_cons_of_mem _ hx))

def UnresolvedSpec.canon (s : UnresolvedSpec T) : UnresolvedSpec T where
  services := byName (·.name) (s.services.map UnresolvedService.canon)
  externals := byName (·.name) (s.externals.map ExternalV.canon)
  topicsDeclared := by
    intro v hv sub hsub o ho
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (mem_byName.1 hv)
    have hsub' : sub ∈ w.subscriptions := mem_byNameThen.1 hsub
    have h := s.topicsDeclared w hw sub hsub' o ho
    simp only [List.mem_append, List.mem_flatMap, mem_byName, List.mem_map] at h ⊢
    rcases h with ⟨u, hu, hy⟩ | ⟨x, hx, hy⟩
    · exact .inl ⟨u.canon, ⟨u, hu, rfl⟩, ServiceOf.mem_topicEntries_canon.2 hy⟩
    · exact .inr ⟨x.canon, ⟨x, hx, rfl⟩, ExternalV.mem_topicEntries_canon.2 hy⟩
  declared := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (mem_byName.1 hv)
    refine ((List.mergeSort_perm _ _).trans (s.declared w hw)).trans ?_
    refine List.Perm.trans ?_ ((List.mergeSort_perm _ _).flatMap_right _).symm
    rw [List.flatMap_map]
    exact perm_flatMap _ fun x _ => ((List.mergeSort_perm _ _).map _).symm

/-- A spec check passed: its services resolved (`UnresolvedService.resolve`) and its externals. -/
structure SpecV (T : List TypeDecl) where
  services : List (ServiceV T)
  externals : List (ExternalV T)

def UnresolvedSpec.resolve (s : UnresolvedSpec T)
    (h : ∀ v ∈ s.services, ∀ sub ∈ v.subscriptions, sub.declaredBy.isSome = true) : SpecV T where
  services := s.services.pmap UnresolvedService.resolve h
  externals := s.externals

theorem UnresolvedSpec.mem_resolve {s : UnresolvedSpec T} {h : ∀ v ∈ s.services, ∀ sub ∈ v.subscriptions, sub.declaredBy.isSome = true}
    {v : ServiceV T} (hv : v ∈ (s.resolve h).services) : ∃ u, ∃ hu : u ∈ s.services, v = u.resolve (h u hu) := by
  obtain ⟨u, hu, rfl⟩ := List.mem_pmap.1 hv
  exact ⟨u, hu, rfl⟩

inductive Measure where
  | questions | states | stepsRun
deriving DecidableEq

enum_table Measure

def Measure.dslName : Measure → String
  | .questions => "questions"
  | .states => "states"
  | .stepsRun => "steps_run"

structure BudgetV (N : Type) where
  measure : Measure
  limit : N
  place : SpecPlace

structure ModelV (T : List TypeDecl) (N : Type) where
  scopes : List (ScopeV T N)
  resourceLimit : N
  tryLimit : N
  budgets : List (BudgetV N)
  place : SpecPlace

def ScopeV.toNat (sc : ScopeV T Int) : ScopeV T Nat :=
  { sc with maxItems := sc.maxItems.toNat, except := sc.except.map BoundV.toNat, maxDepth := sc.maxDepth.toNat,
            maxStates := sc.maxStates.toNat, values := sc.values.toNat, valuesExcept := sc.valuesExcept.map ValuesForV.toNat,
            maxSteps := sc.maxSteps.toNat }

def ModelV.toNat (m : ModelV T Int) : ModelV T Nat :=
  { m with scopes := m.scopes.map ScopeV.toNat, resourceLimit := m.resourceLimit.toNat, tryLimit := m.tryLimit.toNat,
           budgets := m.budgets.map fun b => { b with limit := b.limit.toNat } }

/-- The scope's bounds, of a data type its own is. -/
def ScopeV.boundsAt {N : Type} (sc : ScopeV T N) {d : Ty} (h : sc.data = d) : BoundsV T N d :=
  { maxItems := sc.maxItems, except := h ▸ sc.except, maxSteps := sc.maxSteps }


def Dsl.val (T : List TypeDecl) : Dsl → List Ty → Carrier
  | .fresh, _ => Dsl.base .fresh []
  | k, args =>
    let carrier : Type := match k, args with
      | .spec, _ => UnresolvedSpec T
      | .service, [r] => { v : ServiceDecl T // v.data = r }
      | .anyService, _ => ServiceDecl T
      | .command, [r, e, c, i, j] => CommandOf T r e c i j
      | .query, [r, c, i, o] => QueryOf T r c i o
      | .ownCommand, [r, e, i, j] => OwnCommandOf T r e i j
      | .ownQuery, [r, i, o] => OwnQueryOf T r i o
      | .callers, [c] => { xs : List c.den0 // xs ≠ [] }
      | .machine, [r, e] => MachineV T r e
      | .lateness, _ => LatenessV
      | .timers, [r, k, s] => Option (TimersV T k s r)
      | .reaction, [r, e] => ReactionV T r e
      | .external, _ => ExternalV T
      | .externalCommand, [_, _, _] => HandleName
      | .externalQuery, [i, o] => HandleName × Fun T (Ty.fn [i, o] .bool)
      | .rule, [t] => RuleV T t
      | .topic, [_] => HandleName
      | .declared, [r, e, c] => DeclaredV T r e c
      | .inputKind, [r] => (e : Ty) × (c : Ty) × DeclaredV T r e c
      | .request, [e] => RequestV T e
      | .subscription, [e] => SubscriptionDecl T e
      | .model, _ => ModelV T Int
      | .scope, _ => ScopeV T Int
      | .explore, _ => ExploreV T Int
      | .search, _ => Int × SpecPlace
      | .values, _ => ValuesV Int
      | .valuesFor, _ => ValuesForV T Int
      | .budgets, _ => List (BudgetV Int)
      | .bounds, [r] => Int × List (SpecPlace ⊕ BoundV T Int r) × SpecPlace
      | .bound, [r] => SpecPlace ⊕ BoundV T Int r
      | .deadline, [r, e] => DeadlineV T Int r e
      | .closure, [t] => Fun T t
      | .requestClosure, [.fn ps r] => RequestFun T ps r
      | _, _ => Unit
    ⟨carrier, fun _ _ => false⟩

theorem Dsl.val_fresh (a : List Ty) : Dsl.val T .fresh a = Dsl.base .fresh a := rfl

def Ty.up (t : Ty) (h : t.isStructureFree = true) (x : t.den0) : (Ty.semWith (Dsl.val T) t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_isStructureFree Dsl.val_fresh t h)).symm x

def Ty.down (t : Ty) (h : t.isStructureFree = true) (x : (Ty.semWith (Dsl.val T) t).1) : t.den0 :=
  cast (congrArg Sigma.fst (Ty.semWith_isStructureFree Dsl.val_fresh t h)) x

theorem Ty.up_down (t : Ty) (h : t.isStructureFree = true) (x : (Ty.semWith (Dsl.val T) t).1) : Ty.up t h (Ty.down t h x) = x := by
  simp [Ty.up, Ty.down]

theorem Ty.down_up (t : Ty) (h : t.isStructureFree = true) (x : t.den0) : Ty.down (T := T) t h (Ty.up t h x) = x := by
  simp [Ty.up, Ty.down]

theorem cast_fn {A A' B B' : Type} (eA : A = A') (eB : B = B') (e : (A → B) = (A' → B')) (f : A → B) (x : A) :
    cast e f (cast eA x) = cast eB (f x) := by subst eA; subst eB; rfl

theorem cast_prod {A A' B B' : Type} (eA : A = A') (eB : B = B') (e : (A × B) = (A' × B')) (a : A) (b : B) :
    cast e (a, b) = (cast eA a, cast eB b) := by subst eA; subst eB; rfl

theorem cast_sumL {A A' B B' : Type} (eA : A = A') (eB : B = B') (e : (A ⊕ B) = (A' ⊕ B')) (a : A) :
    cast e (Sum.inl a : A ⊕ B) = Sum.inl (cast eA a) := by subst eA; subst eB; rfl

theorem cast_sumR {A A' B B' : Type} (eA : A = A') (eB : B = B') (e : (A ⊕ B) = (A' ⊕ B')) (b : B) :
    cast e (Sum.inr b : A ⊕ B) = Sum.inr (cast eB b) := by subst eA; subst eB; rfl

theorem cast_list {A A' : Type} (eA : A = A') (e : List A = List A') (xs : List A) :
    cast e xs = xs.map (cast eA) := by
  subst eA
  have : (cast (rfl : A = A) : A → A) = id := funext fun _ => rfl
  simp [this]

theorem cast_sem (S S' : Carrier) (e : S = S') (a b : S.1) :
    S'.2 (cast (congrArg Sigma.fst e) a) (cast (congrArg Sigma.fst e) b) = S.2 a b := by subst e; rfl

theorem Ty.up_fn (ps : List Ty) (r : Ty) (h : (Ty.fn ps r).isStructureFree = true) (hps : (Ty.tuple ps).isStructureFree = true)
    (hr : r.isStructureFree = true) (f : (Ty.fn ps r).den0) (xs : (Ty.tuple ps).den0) :
    Ty.up (T := T) (.fn ps r) h f (Ty.up (.tuple ps) hps xs) = Ty.up r hr (f xs) := by
  unfold Ty.up; exact cast_fn _ _ _ f xs

theorem Ty.up_tuple (t : Ty) (ts : List Ty) (h : (Ty.tuple (t :: ts)).isStructureFree = true) (ht : t.isStructureFree = true)
    (hts : (Ty.tuple ts).isStructureFree = true) (x : (Ty.tuple (t :: ts)).den0) :
    Ty.up (T := T) (.tuple (t :: ts)) h x = (Ty.up t ht x.1, Ty.up (.tuple ts) hts x.2) := by
  obtain ⟨a, b⟩ := x
  unfold Ty.up; exact cast_prod _ _ _ a b

theorem Ty.up_inl (k : Nat) (a : List Ty) {n : String} (fs : List (Field Ty)) (vs : List (Alt Ty))
    (h : (Ty.adt k a (⟨n, fs⟩ :: vs)).isStructureFree = true)
    (hfs : (Ty.tuple (fs.map Field.ty)).isStructureFree = true) (x : (Ty.semFieldsWith Dsl.base fs).1) :
    Ty.up (T := T) (.adt k a (⟨n, fs⟩ :: vs)) h (.inl x) =
      .inl (Fields.ofDens (Ty.up (T := T) (.tuple (fs.map Field.ty)) hfs (Fields.toDens x))) := by
  have hvs : Ty.isStructureFreess vs = true := by simp_all [Ty.isStructureFree, Ty.isStructureFreess]
  have hf : Ty.isStructureFreeFields fs = true := by simp_all [Ty.isStructureFree, Ty.isStructureFreess]
  unfold Ty.up
  refine (cast_sumL (congrArg Sigma.fst (Ty.semFieldsWith_isStructureFree Dsl.val_fresh fs hf)).symm
    (congrArg Sigma.fst (Ty.semAltsWith_isStructureFree Dsl.val_fresh vs hvs)).symm _ x).trans ?_
  exact congrArg Sum.inl (Fields.cast_isStructureFree Dsl.val_fresh fs hf (by simpa [Ty.isStructureFree] using hfs) x)

theorem Ty.up_inr (k : Nat) (a : List Ty) {n : String} (fs : List (Field Ty)) (vs : List (Alt Ty))
    (h : (Ty.adt k a (⟨n, fs⟩ :: vs)).isStructureFree = true)
    (hvs : (Ty.adt k a vs).isStructureFree = true) (y : (Ty.semAltsWith Dsl.base vs).1) :
    Ty.up (T := T) (.adt k a (⟨n, fs⟩ :: vs)) h (.inr y) = .inr (Ty.up (.adt k a vs) hvs y) := by
  have hfs : Ty.isStructureFreeFields fs = true := by simp_all [Ty.isStructureFree, Ty.isStructureFreess]
  unfold Ty.up
  exact cast_sumR (congrArg Sigma.fst (Ty.semFieldsWith_isStructureFree Dsl.val_fresh fs hfs)).symm _ _ y

theorem Ty.up_nil (h : (Ty.tuple []).isStructureFree = true) (x : (Ty.tuple []).den0) : Ty.up (T := T) (.tuple []) h x = () := rfl

theorem Ty.up_list (t : Ty) (h : (Ty.list t).isStructureFree = true) (ht : t.isStructureFree = true) (xs : (Ty.list t).den0) :
    Ty.up (T := T) (.list t) h xs = xs.map (Ty.up t ht) := by
  unfold Ty.up; exact cast_list _ _ xs

theorem Ty.up_bag (t : Ty) (h : (Ty.bag t).isStructureFree = true) (ht : t.isStructureFree = true) (xs : (Ty.bag t).den0) :
    Ty.up (T := T) (.bag t) h xs = xs.map (Ty.up t ht) := by
  unfold Ty.up; exact cast_list _ _ xs

theorem cast_table_val (K K' V V' : Carrier) (hk : K = K') (hv : V = V') (e : (Carrier.table K V).1 = (Carrier.table K' V').1)
    (x : (Carrier.table K V).1) :
    (cast e x).1 = x.1.map fun p => (cast (congrArg Sigma.fst hk) p.1, cast (congrArg Sigma.fst hv) p.2) := by
  subst hk; subst hv
  simp

theorem Ty.up_table (k w : Ty) (h : (Ty.table k w).isStructureFree = true) (hk : k.isStructureFree = true) (hw : w.isStructureFree = true)
    (x : (Ty.table k w).den0) : (Ty.up (T := T) (.table k w) h x).1 = x.1.map fun p => (Ty.up k hk p.1, Ty.up w hw p.2) := by
  unfold Ty.up
  exact cast_table_val _ _ _ _ (Ty.semWith_isStructureFree Dsl.val_fresh k hk).symm (Ty.semWith_isStructureFree Dsl.val_fresh w hw).symm _ x

theorem Ty.deq_up (t : Ty) (h : t.isStructureFree = true) (a b : t.den0) :
    (Ty.semWith (Dsl.val T) t).2 (Ty.up t h a) (Ty.up t h b) = (Ty.semWith Dsl.base t).2 a b := by
  unfold Ty.up; exact cast_sem _ _ (Ty.semWith_isStructureFree Dsl.val_fresh t h).symm a b

def MachineV.table {d e : Ty} (m : MachineV T d e) : Ty := .table m.key m.state

theorem Fun.args_isStructureFree {ps : List Ty} {r : Ty} (f : Fun T (.fn ps r)) : (Ty.tuple ps).isStructureFree = true := by
  have := f.ht
  simp only [Ty.isStructureFree, Bool.and_eq_true] at this ⊢
  exact this.1

section
variable {d e : Ty}

theorem MachineV.key_isStructureFree (m : MachineV T d e) : m.key.isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.machineContext, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h
  exact h.1.1.1.2.1
theorem MachineV.state_isStructureFree (m : MachineV T d e) : m.state.isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.machineContext, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h
  exact h.1.1.1.2.2.1
theorem MachineV.data_isStructureFree (m : MachineV T d e) : d.isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.machineContext, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h
  exact h.1.1.1.1
theorem MachineV.table_isStructureFree (m : MachineV T d e) : m.table.isStructureFree = true := by
  simp [MachineV.table, Ty.isStructureFree, m.key_isStructureFree, m.state_isStructureFree]

theorem MachineV.ctx_isStructureFree (m : MachineV T d e) : (Ty.machineContext d m.key m.state).isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.1.1

theorem MachineV.timer_isStructureFree (m : MachineV T d e) : (Ty.option (Ty.timer m.state)).isStructureFree = true := by
  simp [Ty.option, Ty.timer, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, m.state_isStructureFree]

theorem MachineV.next_isStructureFree (m : MachineV T d e) : (Ty.next m.state).isStructureFree = true := by
  simp [Ty.next, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, m.state_isStructureFree]

theorem MachineV.event_isStructureFree (m : MachineV T d e) : e.isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.1.2.1

theorem MachineV.tctx_isStructureFree (m : MachineV T d e) : (Ty.timerContext d m.key m.state).isStructureFree = true := by
  simp [Ty.timerContext, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, m.key_isStructureFree, m.state_isStructureFree, m.data_isStructureFree]

theorem ServiceIn.data_isStructureFree {O N : Type} (v : ServiceIn T O N) : v.data.isStructureFree = true := by
  have h := v.apply.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.2
theorem ServiceIn.event_isStructureFree {O N : Type} (v : ServiceIn T O N) : v.event.isStructureFree = true := by
  have h := v.apply.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.1.2.1
theorem CommandEntry.payload_isStructureFree {d e : Ty} {s : Side} (x : CommandEntry T d e s) :
    x.payload.isStructureFree = true := by
  have h := x.decide.ht
  cases s <;>
    simp_all [Side.commandContext, Ty.commandContext, Ty.ownCommandContext, Ty.result, Ty.isStructureFree,
      Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields]
theorem QueryEntry.payload_isStructureFree {d : Ty} {s : Side} (q : QueryEntry T d s) : q.payload.isStructureFree = true := by
  have h := q.resolve.ht
  cases s <;>
    simp_all [Side.queryContext, Ty.queryContext, Ty.ownQueryContext, Ty.isStructureFree, Ty.isStructureFrees,
      Ty.isStructureFreess, Ty.isStructureFreeFields]
theorem SubscriptionV.event_isStructureFree {O : Type} {e : Ty} (x : SubscriptionV T O e) : x.event.isStructureFree = true := by
  have h := x.wrap.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.1.1

end

end Tazuna.Ir

