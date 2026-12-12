import Tazuna.Semantics.Carrier
import Tazuna.Enum

namespace Tazuna.Ir

structure Source (Γ : List Ty) (t : Ty) where
  site : SiteId
  G : List Ty
  defs : Defs G
  hΓ : (Ty.tuple Γ).isStructureFree = true
  hF : (Ty.tuple Γ).holdsFn = false
  body : Expr G Γ t

structure StructureFreeSite (Γ : List Ty) (t : Ty) extends Source Γ t where
  ht : t.isStructureFree = true

structure Closure (t : Ty) where
  Γ : List Ty
  source : Source Γ t
  env : (Ty.tuple Γ).den0

structure Fun (t : Ty) extends Closure t where
  ht : t.isStructureFree = true

structure RequestFun (ps : List Ty) (r : Ty) extends Closure (.fn ps r) where
  hps : (Ty.tuple ps).isStructureFree = true
  hr : r.isStructureFree = false

abbrev Fun.toStructureFreeSite {t : Ty} (f : Fun t) : StructureFreeSite f.Γ t := ⟨f.source, f.ht⟩

def StructureFreeSite.fn {Γ : List Ty} {t : Ty} (s : StructureFreeSite Γ t) (env : (Ty.tuple Γ).den0) : Fun t := ⟨⟨Γ, s.toSource, env⟩, s.ht⟩

structure AnySite where
  Γ : List Ty
  t : Ty
  source : Source Γ t

def Closure.asSite {t : Ty} (f : Closure t) : AnySite := ⟨f.Γ, t, f.source⟩

abbrev StructureFreeSite.any {Γ : List Ty} {t : Ty} (s : StructureFreeSite Γ t) : AnySite := ⟨Γ, t, s.toSource⟩

def structureFreeSites (sites : List AnySite) : List ((Γ : List Ty) × (t : Ty) × StructureFreeSite Γ t) :=
  sites.filterMap fun ⟨Γ, t, s⟩ => if ht : t.isStructureFree then some ⟨Γ, t, ⟨s, ht⟩⟩ else none

theorem mem_structureFreeSites {sites : List AnySite} {x : (Γ : List Ty) × (t : Ty) × StructureFreeSite Γ t} :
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
structure RuleV (t : Ty) where
  name : Str
  holds : Fun (Ty.fn [t] .bool)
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

structure ExternalRequestV (e : Ty) where
  handle : HandleName
  payload : Ty
  result : Ty
  rejection : Option Ty
  value : payload.den0
  ensures : Ensures Fun payload result rejection
  onResponse : Fun (Ty.fn [responseTy result rejection] (.list e))

/-- Whether the callers include `Own`. -/
def ownIn {c : Ty} (callers : List (Ty.origin c).den0) : Bool :=
  callers.any fun
    | .inr _ => true
    | .inl _ => false

/-- What a `Callers(caller, reach)` holds: the callers, and that `Own` is among them when `reach` is `OwnAllowed`, the
only reach that `request_command` and `request_query` take. So what a machine or reaction sends admits the service. -/
abbrev CallersV (c reach : Ty) := { callers : List (Ty.origin c).den0 // reach = Ty.ownAllowed → ownIn callers = true }

structure CommandV (r e c : Ty) where
  handle : HandleName
  payload : Ty
  rejection : Ty
  reach : Ty
  callers : List (Ty.origin c).den0
  /-- A `OwnAllowed` one admits the service (`CallersV`). -/
  own : reach = Ty.ownAllowed → ownIn callers = true
  validates : List (RuleV payload)
  decide : Fun (Ty.fn [Ty.commandContext r c payload] (Ty.result (.list e) rejection))
  ensures : List (RuleV (Ty.after r c payload))
  place : SpecPlace

structure QueryV (r c : Ty) where
  handle : HandleName
  payload : Ty
  result : Ty
  reach : Ty
  callers : List (Ty.origin c).den0
  /-- A `OwnAllowed` one admits the service (`CallersV`). -/
  own : reach = Ty.ownAllowed → ownIn callers = true
  validates : List (RuleV payload)
  resolve : Fun (Ty.fn [Ty.queryContext r c payload] result)
  place : SpecPlace

/-- The handle's name, as a trace writes it: its function's, without the module. -/
abbrev ExternalRequestV.name {e : Ty} (x : ExternalRequestV e) : String := x.handle.name

abbrev CommandV.name {r e c : Ty} (x : CommandV r e c) : String := x.handle.name

abbrev QueryV.name {r c : Ty} (x : QueryV r c) : String := x.handle.name

abbrev CommandOf (r e c i j : Ty) := { x : CommandV r e c // x.payload = i ∧ x.rejection = j }

abbrev QueryOf (r c i o : Ty) := { x : QueryV r c // x.payload = i ∧ x.result = o }

inductive OwnRequestV (e : Ty) where
  | command (handle : HandleName) (c payload rejection : Ty) (value : payload.den0)
      (onResponse : Fun (Ty.fn [Ty.result Ty.nil rejection] (.list e)))
  | query (handle : HandleName) (c payload result : Ty) (value : payload.den0)
      (onResponse : Fun (Ty.fn [result] (.list e)))

inductive RequestV (e : Ty) where
  | external (x : ExternalRequestV e)
  | own (x : OwnRequestV e)

def RequestV.own? {e : Ty} : RequestV e → Option (OwnRequestV e)
  | .external _ => none
  | .own o => some o

theorem RequestV.own?_eq_some {e : Ty} {x : RequestV e} {o : OwnRequestV e} (h : x.own? = some o) : .own o = x := by
  cases x with
  | external => cases h
  | own => cases h; rfl

inductive LatenessV where
  | lateByAtMost (bound : Int) (place : SpecPlace)
  | unbounded
deriving DecidableEq

structure TimersV (key state r : Ty) where
  due : Fun (Ty.fn [Ty.timerContext r key state] (Ty.option (Ty.timer state)))
  lateness : LatenessV

structure MachineV (r e : Ty) where
  name : String
  key : Ty
  state : Ty
  instances : Fun (Ty.fn [r] (.bag key))
  initial : state.den0
  on : Fun (Ty.fn [Ty.machineContext r key state, e] (Ty.next state))
  timers : Option (TimersV key state r)
  entry : RequestFun [Ty.machineContext r key state] (.list (.dsl .request [e]))
  invariants : List (RuleV (Ty.machineContext r key state))
  place : SpecPlace

def MachineV.bound {r e : Ty} (m : MachineV r e) : Option Int :=
  match m.timers with
  | some ⟨_, .lateByAtMost b _⟩ => some b
  | _ => none

structure ReactionV (r e : Ty) where
  name : String
  react : RequestFun [Ty.reactionContext r, e] (.list (.dsl .request [e]))
  place : SpecPlace

inductive DeclaredV (r e c : Ty) where
  | command (x : CommandV r e c)
  | query (x : QueryV r c)
  | externalCommand (handle : HandleName) (payload result rejection : Ty) (place : SpecPlace)
  | externalQuery (handle : HandleName) (payload result : Ty) (holds : Fun (Ty.fn [payload, result] .bool)) (place : SpecPlace)
  | topic (handle : HandleName) (event : Ty) (place : SpecPlace)

def DeclaredV.handle {r e c : Ty} : DeclaredV r e c → HandleName
  | .command x => x.handle
  | .query x => x.handle
  | .externalCommand n .. | .externalQuery n .. | .topic n .. => n

abbrev DeclaredV.name {r e c : Ty} (d : DeclaredV r e c) : String := d.handle.name

def byName {α : Type} (name : α → String) (xs : List α) : List α := xs.mergeSort fun a b => decide (name a ≤ name b)

def byNameThen {α β : Type} [Ord β] (name : α → String) (tie : α → β) (xs : List α) : List α :=
  xs.mergeSort fun a b => decide (name a < name b) || (name a == name b && compare (tie a) (tie b) != .gt)

/-- What an external's declarations carry where a service's carry its records, event and caller: `External`, which a
service's event and caller never are, as they are structure-free. -/
abbrev ExternalDeclaredV := DeclaredV (.dsl .external []) (.dsl .external []) (.dsl .external [])

/-- The declaration as an external's. An external's list takes no command or query: either would need `External` as
its event, which is not structure-free. -/
def DeclaredV.external? {r e c : Ty} : DeclaredV r e c → Option ExternalDeclaredV
  | .externalCommand n i o j pl => some (.externalCommand n i o j pl)
  | .externalQuery n i o holds pl => some (.externalQuery n i o holds pl)
  | .topic n t pl => some (.topic n t pl)
  | .command _ | .query _ => none

structure ExternalV where
  name : String
  declarations : List ExternalDeclaredV
  place : SpecPlace

structure SubscriptionDecl (e : Ty) where
  handle : HandleName
  event : Ty
  wrap : Fun (Ty.fn [event] e)
  place : SpecPlace

abbrev SubscriptionDecl.name {e : Ty} (s : SubscriptionDecl e) : String := s.handle.name

structure SubscriptionV (e : Ty) extends SubscriptionDecl e where
  declaredBy : Option String

inductive CollectionV (r : Ty) where
  | table (key value : Ty) (field : Fun (Ty.fn [r] (.table key value)))
  | bag (item : Ty) (field : Fun (Ty.fn [r] (.bag item)))
  | list (item : Ty) (field : Fun (Ty.fn [r] (.list item)))
  | instances (machine : String) (key state : Ty)

def CollectionV.ty {r : Ty} : CollectionV r → Ty
  | .table k w _ => .table k w
  | .bag a _ => .bag a
  | .list a _ => .list a
  | .instances _ k s => .table k s

structure BoundV (r : Ty) where
  of : CollectionV r
  maxItems : Int
  place : SpecPlace

structure BoundsV (r : Ty) where
  maxItems : Int
  except : List (BoundV r)
  maxSteps : Int

/-- The bound `bound(of:, max_items:)` writes: of the field `of` reads where its type is a table, bag or list, and
otherwise only the place, for `Illegal.boundField`. -/
def BoundV.ofField {r : Ty} (most : Int) (place : SpecPlace) : (c : Ty) → Fun (Ty.fn [r] c) → SpecPlace ⊕ BoundV r
  | .table k v, f => .inr { of := .table k v f, maxItems := most, place }
  | .bag a, f => .inr { of := .bag a f, maxItems := most, place }
  | .list a, f => .inr { of := .list a f, maxItems := most, place }
  | .int, _ | .str, _ | .bool, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .point _, _ | .span, _ | .id, _
  | .dsl .., _ => .inl place

def BoundV.maxItemsNat {r : Ty} (c : BoundV r) : Nat := c.maxItems.toNat
def BoundsV.maxItemsNat {r : Ty} (b : BoundsV r) : Nat := b.maxItems.toNat
def BoundsV.maxStepsNat {r : Ty} (b : BoundsV r) : Nat := b.maxSteps.toNat

structure DeadlineV (r e : Ty) where
  name : String
  after : Fun (Ty.fn [e] Ty.bool)
  then_ : Fun (Ty.fn [e, e] Ty.bool)
  within : Int
  at_ : Fun (Ty.fn [r, e] (Ty.option (.point .ms)))
  place : SpecPlace

def DeadlineV.withinNat {r e : Ty} (deadline : DeadlineV r e) : Nat := deadline.within.toNat

inductive Leaf where
  | int | string | date | id
deriving DecidableEq

def Leaf.name : Leaf → String
  | .int => "Int"
  | .string => "String"
  | .date => "Date"
  | .id => "Id"

structure ValuesV where
  ints : List Int
  strings : List Str
  dates : List Int
  outsideIds : Int
  place : SpecPlace

def ValuesV.outsideIdsNat (vs : ValuesV) : Nat := vs.outsideIds.toNat

/-- The values one input kind takes in place of its scope's. -/
structure ValuesForV where
  records : Ty
  event : Ty
  caller : Ty
  input : DeclaredV records event caller
  values : ValuesV
  place : SpecPlace

structure ExploreV where
  maxDepth : Int
  maxStates : Int
  advances : List Int
  values : ValuesV
  valuesExcept : List ValuesForV
  place : SpecPlace

structure ScopeV where
  service : String
  records : Ty
  maxItems : Int
  except : List (BoundV records)
  /-- Where a `bound` reads what is no table, bag or list. -/
  notCollections : List SpecPlace
  maxDepth : Int
  maxStates : Int
  advances : List Int
  values : ValuesV
  valuesExcept : List ValuesForV
  maxSteps : Int
  /-- Where the model writes the scope, its `bounds`, its `explore` and its `search`. -/
  place : SpecPlace
  boundsPlace : SpecPlace
  explorePlace : SpecPlace
  searchPlace : SpecPlace

structure ServiceOf (Sub : Ty → Type) where
  name : String
  records : Ty
  event : Ty
  caller : Ty
  initial : records.den0
  apply : Fun (Ty.fn [Ty.applyContext records, event] records)
  declarations : List (DeclaredV records event caller)
  subscriptions : List (Sub event)
  machines : List (MachineV records event)
  reactions : List (ReactionV records event)
  invariants : List (RuleV records)
  deadlines : List (DeadlineV records event)
  cascadeLimit : Int
  place : SpecPlace

abbrev ServiceDecl := ServiceOf SubscriptionDecl

def DeclaredV.command? {r e c : Ty} : DeclaredV r e c → Option (CommandV r e c)
  | .command x => some x
  | _ => none

def DeclaredV.query? {r e c : Ty} : DeclaredV r e c → Option (QueryV r c)
  | .query x => some x
  | _ => none

def DeclaredV.topic? {r e c : Ty} : DeclaredV r e c → Option (HandleName × Ty)
  | .topic n t _ => some (n, t)
  | _ => none

def ServiceOf.commands {Sub : Ty → Type} (v : ServiceOf Sub) : List (CommandV v.records v.event v.caller) :=
  v.declarations.filterMap DeclaredV.command?

def ServiceOf.queries {Sub : Ty → Type} (v : ServiceOf Sub) : List (QueryV v.records v.caller) :=
  v.declarations.filterMap DeclaredV.query?

def ServiceOf.topics {Sub : Ty → Type} (v : ServiceOf Sub) : List (HandleName × Ty) :=
  v.declarations.filterMap DeclaredV.topic?

structure ServiceV extends ServiceOf SubscriptionV where
  declared : List (String × ExternalDeclaredV)

def ServiceDecl.resolve (d : ServiceDecl) (declared : List (String × ExternalDeclaredV))
    (ownerOf : HandleName → Ty → Option String) : ServiceV :=
  { d with subscriptions := d.subscriptions.map fun s => { s with declaredBy := ownerOf s.handle s.event }, declared }

def ServiceV.decl (v : ServiceV) : ServiceDecl :=
  { v.toServiceOf with subscriptions := v.subscriptions.map (·.toSubscriptionDecl) }

theorem ServiceDecl.decls_resolve (ds : List ServiceDecl) (declared : List (String × ExternalDeclaredV))
    (ownerOf : HandleName → Ty → Option String) : (ds.map (·.resolve declared ownerOf)).map ServiceV.decl = ds := by
  simp [ServiceV.decl, ServiceDecl.resolve, Function.comp_def]

def ServiceV.cascadeLimitNat (v : ServiceV) : Nat := v.cascadeLimit.toNat

def ServiceV.timed (v : ServiceV) : List (Fin v.machines.length) :=
  (List.finRange v.machines.length).filter fun j => (v.machines.get j).timers.isSome

def ServiceOf.topicEntries {Sub : Ty → Type} (v : ServiceOf Sub) : List (String × HandleName × Ty) :=
  v.topics.map fun (n, t) => (v.name, n, t)

def ExternalV.topicEntries (x : ExternalV) : List (String × HandleName × Ty) :=
  x.declarations.filterMap fun d => d.topic?.map fun (n, t) => (x.name, n, t)

structure SpecV where
  services : List ServiceV
  externals : List ExternalV
  topicsDeclared : ∀ v ∈ services, ∀ sub ∈ v.subscriptions, ∀ o ∈ sub.declaredBy,
    (o, sub.handle, sub.event) ∈ services.flatMap (·.topicEntries) ++ externals.flatMap (·.topicEntries)
  declared : ∀ v ∈ services, v.declared.Perm (externals.flatMap fun x => x.declarations.map (x.name, ·))

@[simp] theorem mem_byName {α : Type} {name : α → String} {xs : List α} {x : α} : x ∈ byName name xs ↔ x ∈ xs :=
  List.mem_mergeSort

@[simp] theorem mem_byNameThen {α β : Type} [Ord β] {name : α → String} {tie : α → β} {xs : List α} {x : α} :
    x ∈ byNameThen name tie xs ↔ x ∈ xs :=
  List.mem_mergeSort

def DeclaredV.rank {r e c : Ty} : DeclaredV r e c → Nat
  | .command _ => 0
  | .query _ => 1
  | .externalCommand .. => 2
  | .externalQuery .. => 3
  | .topic .. => 4

def ServiceOf.canon {Sub : Ty → Type} (subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)) (v : ServiceOf Sub) :
    ServiceOf Sub :=
  { v with subscriptions := subs v.subscriptions, declarations := byNameThen (·.name) (·.rank) v.declarations,
           deadlines := byName (·.name) v.deadlines }

def ServiceV.canon (v : ServiceV) : ServiceV :=
  { v with toServiceOf := v.toServiceOf.canon (byNameThen (·.name) (·.declaredBy)),
           declared := byNameThen (·.2.name) (·.1) v.declared }

def ExternalV.canon (x : ExternalV) : ExternalV := { x with declarations := byNameThen (·.name) (·.rank) x.declarations }

theorem ServiceOf.mem_topicEntries_canon {Sub : Ty → Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf Sub} {y : String × HandleName × Ty} : y ∈ (v.canon subs).topicEntries ↔ y ∈ v.topicEntries := by
  simp [ServiceOf.topicEntries, ServiceOf.topics, ServiceOf.canon]

theorem ServiceOf.mem_commands_canon {Sub : Ty → Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf Sub} {x : CommandV v.records v.event v.caller} : x ∈ (v.canon subs).commands ↔ x ∈ v.commands := by
  show x ∈ (byNameThen _ _ v.declarations).filterMap DeclaredV.command? ↔ x ∈ v.declarations.filterMap DeclaredV.command?
  simp only [List.mem_filterMap, mem_byNameThen]

theorem ServiceOf.mem_queries_canon {Sub : Ty → Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf Sub} {x : QueryV v.records v.caller} : x ∈ (v.canon subs).queries ↔ x ∈ v.queries := by
  show x ∈ (byNameThen _ _ v.declarations).filterMap DeclaredV.query? ↔ x ∈ v.declarations.filterMap DeclaredV.query?
  simp only [List.mem_filterMap, mem_byNameThen]

theorem ExternalV.mem_topicEntries_canon {x : ExternalV} {y : String × HandleName × Ty} :
    y ∈ x.canon.topicEntries ↔ y ∈ x.topicEntries := by
  simp [ExternalV.topicEntries, ExternalV.canon]

theorem perm_flatMap {α β : Type} {f g : α → List β} : (l : List α) → (∀ x ∈ l, (f x).Perm (g x)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (perm_flatMap l fun x hx => h x (List.mem_cons_of_mem _ hx))

def SpecV.canon (s : SpecV) : SpecV where
  services := byName (·.name) (s.services.map ServiceV.canon)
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

inductive Measure where
  | questions | states | stepsRun
deriving DecidableEq

enum_table Measure

def Measure.dslName : Measure → String
  | .questions => "questions"
  | .states => "states"
  | .stepsRun => "steps_run"

structure BudgetV where
  measure : Measure
  limit : Int
  place : SpecPlace

structure ModelV where
  scopes : List ScopeV
  resourceLimit : Int
  tryLimit : Int
  budgets : List BudgetV
  place : SpecPlace

def ScopeV.boundsFor (sc : ScopeV) (v : ServiceV) : List (BoundV v.records) :=
  match Ty.same sc.records v.records with
  | some ⟨h⟩ => h ▸ sc.except
  | none => []

def ScopeV.boundsOf (sc : ScopeV) (v : ServiceV) : BoundsV v.records :=
  { maxItems := sc.maxItems, except := sc.boundsFor v, maxSteps := sc.maxSteps }

def ScopeV.maxDepthNat (sc : ScopeV) : Nat := sc.maxDepth.toNat
def ScopeV.maxStatesNat (sc : ScopeV) : Nat := sc.maxStates.toNat
def ModelV.resourceLimitNat (m : ModelV) : Nat := m.resourceLimit.toNat

def ModelV.scopeOf (m : ModelV) (v : ServiceV) : Option ScopeV := m.scopes.find? (·.service == v.name)

def Dsl.val : Dsl → List Ty → Carrier
  | .fresh, _ => Dsl.base .fresh []
  | k, args =>
    let carrier : Type := match k, args with
      | .spec, _ => SpecV
      | .service, [r] => { v : ServiceDecl // v.records = r }
      | .anyService, _ => ServiceDecl
      | .command, [r, e, c, i, j, _] => CommandOf r e c i j
      | .query, [r, c, i, o, _] => QueryOf r c i o
      | .callers, [c, k] => CallersV c k
      | .machine, [r, e, k, s] => { m : MachineV r e // m.key = k ∧ m.state = s }
      | .anyMachine, [r, e] => MachineV r e
      | .lateness, _ => LatenessV
      | .timers, [r, k, s] => Option (TimersV k s r)
      | .reaction, [r, e] => ReactionV r e
      | .external, _ => ExternalV
      | .externalCommand, [_, _, _] => HandleName
      | .externalQuery, [i, o] => HandleName × Fun (Ty.fn [i, o] .bool)
      | .rule, [t] => RuleV t
      | .topic, [_] => HandleName
      | .declared, [r, e, c] => DeclaredV r e c
      | .inputKind, [r] => (e : Ty) × (c : Ty) × DeclaredV r e c
      | .request, [e] => RequestV e
      | .subscription, [e] => SubscriptionDecl e
      | .model, _ => ModelV
      | .scope, _ => ScopeV
      | .explore, _ => ExploreV
      | .search, _ => Int × SpecPlace
      | .values, _ => ValuesV
      | .valuesFor, _ => ValuesForV
      | .budgets, _ => List BudgetV
      | .bounds, [r] => Int × List (SpecPlace ⊕ BoundV r) × SpecPlace
      | .bound, [r] => SpecPlace ⊕ BoundV r
      | .deadline, [r, e] => DeadlineV r e
      | .closure, [t] => Fun t
      | .requestClosure, [.fn ps r] => RequestFun ps r
      | _, _ => Unit
    ⟨carrier, fun _ _ => false⟩

theorem Dsl.val_fresh (a : List Ty) : Dsl.val .fresh a = Dsl.base .fresh a := rfl

def Ty.up (t : Ty) (h : t.isStructureFree = true) (x : t.den0) : (Ty.semWith Dsl.val t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_isStructureFree Dsl.val_fresh t h)).symm x

def Ty.down (t : Ty) (h : t.isStructureFree = true) (x : (Ty.semWith Dsl.val t).1) : t.den0 :=
  cast (congrArg Sigma.fst (Ty.semWith_isStructureFree Dsl.val_fresh t h)) x

theorem Ty.up_down (t : Ty) (h : t.isStructureFree = true) (x : (Ty.semWith Dsl.val t).1) : Ty.up t h (Ty.down t h x) = x := by
  simp [Ty.up, Ty.down]

theorem Ty.down_up (t : Ty) (h : t.isStructureFree = true) (x : t.den0) : Ty.down t h (Ty.up t h x) = x := by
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
    Ty.up (.fn ps r) h f (Ty.up (.tuple ps) hps xs) = Ty.up r hr (f xs) := by
  unfold Ty.up; exact cast_fn _ _ _ f xs

theorem Ty.up_tuple (t : Ty) (ts : List Ty) (h : (Ty.tuple (t :: ts)).isStructureFree = true) (ht : t.isStructureFree = true)
    (hts : (Ty.tuple ts).isStructureFree = true) (x : (Ty.tuple (t :: ts)).den0) :
    Ty.up (.tuple (t :: ts)) h x = (Ty.up t ht x.1, Ty.up (.tuple ts) hts x.2) := by
  obtain ⟨a, b⟩ := x
  unfold Ty.up; exact cast_prod _ _ _ a b

theorem Ty.up_inl (k : Nat) (a : List Ty) {n : String} (fs : List (Field Ty)) (vs : List (Alt Ty))
    (h : (Ty.adt k a (⟨n, fs⟩ :: vs)).isStructureFree = true)
    (hfs : (Ty.tuple (fs.map Field.ty)).isStructureFree = true) (x : (Ty.semFieldsWith Dsl.base fs).1) :
    Ty.up (.adt k a (⟨n, fs⟩ :: vs)) h (.inl x) =
      .inl (Fields.ofDens (Ty.up (.tuple (fs.map Field.ty)) hfs (Fields.toDens x))) := by
  have hvs : Ty.isStructureFreess vs = true := by simp_all [Ty.isStructureFree, Ty.isStructureFreess]
  have hf : Ty.isStructureFreeFields fs = true := by simp_all [Ty.isStructureFree, Ty.isStructureFreess]
  unfold Ty.up
  refine (cast_sumL (congrArg Sigma.fst (Ty.semFieldsWith_isStructureFree Dsl.val_fresh fs hf)).symm
    (congrArg Sigma.fst (Ty.semAltsWith_isStructureFree Dsl.val_fresh vs hvs)).symm _ x).trans ?_
  exact congrArg Sum.inl (Fields.cast_isStructureFree Dsl.val_fresh fs hf (by simpa [Ty.isStructureFree] using hfs) x)

theorem Ty.up_inr (k : Nat) (a : List Ty) {n : String} (fs : List (Field Ty)) (vs : List (Alt Ty))
    (h : (Ty.adt k a (⟨n, fs⟩ :: vs)).isStructureFree = true)
    (hvs : (Ty.adt k a vs).isStructureFree = true) (y : (Ty.semAltsWith Dsl.base vs).1) :
    Ty.up (.adt k a (⟨n, fs⟩ :: vs)) h (.inr y) = .inr (Ty.up (.adt k a vs) hvs y) := by
  have hfs : Ty.isStructureFreeFields fs = true := by simp_all [Ty.isStructureFree, Ty.isStructureFreess]
  unfold Ty.up
  exact cast_sumR (congrArg Sigma.fst (Ty.semFieldsWith_isStructureFree Dsl.val_fresh fs hfs)).symm _ _ y

theorem Ty.up_nil (h : (Ty.tuple []).isStructureFree = true) (x : (Ty.tuple []).den0) : Ty.up (.tuple []) h x = () := rfl

theorem Ty.up_list (t : Ty) (h : (Ty.list t).isStructureFree = true) (ht : t.isStructureFree = true) (xs : (Ty.list t).den0) :
    Ty.up (.list t) h xs = xs.map (Ty.up t ht) := by
  unfold Ty.up; exact cast_list _ _ xs

theorem Ty.up_bag (t : Ty) (h : (Ty.bag t).isStructureFree = true) (ht : t.isStructureFree = true) (xs : (Ty.bag t).den0) :
    Ty.up (.bag t) h xs = xs.map (Ty.up t ht) := by
  unfold Ty.up; exact cast_list _ _ xs

theorem cast_table_val (K K' V V' : Carrier) (hk : K = K') (hv : V = V') (e : (Carrier.table K V).1 = (Carrier.table K' V').1)
    (x : (Carrier.table K V).1) :
    (cast e x).1 = x.1.map fun p => (cast (congrArg Sigma.fst hk) p.1, cast (congrArg Sigma.fst hv) p.2) := by
  subst hk; subst hv
  simp

theorem Ty.up_table (k w : Ty) (h : (Ty.table k w).isStructureFree = true) (hk : k.isStructureFree = true) (hw : w.isStructureFree = true)
    (x : (Ty.table k w).den0) : (Ty.up (.table k w) h x).1 = x.1.map fun p => (Ty.up k hk p.1, Ty.up w hw p.2) := by
  unfold Ty.up
  exact cast_table_val _ _ _ _ (Ty.semWith_isStructureFree Dsl.val_fresh k hk).symm (Ty.semWith_isStructureFree Dsl.val_fresh w hw).symm _ x

theorem Ty.deq_up (t : Ty) (h : t.isStructureFree = true) (a b : t.den0) :
    (Ty.semWith Dsl.val t).2 (Ty.up t h a) (Ty.up t h b) = (Ty.semWith Dsl.base t).2 a b := by
  unfold Ty.up; exact cast_sem _ _ (Ty.semWith_isStructureFree Dsl.val_fresh t h).symm a b

def MachineV.table {r e : Ty} (m : MachineV r e) : Ty := .table m.key m.state

theorem Fun.args_isStructureFree {ps : List Ty} {r : Ty} (f : Fun (.fn ps r)) : (Ty.tuple ps).isStructureFree = true := by
  have := f.ht
  simp only [Ty.isStructureFree, Bool.and_eq_true] at this ⊢
  exact this.1

section
variable {r e : Ty}

theorem MachineV.key_isStructureFree (m : MachineV r e) : m.key.isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.machineContext, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h
  exact h.1.1.1.2.1
theorem MachineV.state_isStructureFree (m : MachineV r e) : m.state.isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.machineContext, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h
  exact h.1.1.1.2.2.1
theorem MachineV.records_isStructureFree (m : MachineV r e) : r.isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.machineContext, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h
  exact h.1.1.1.1
theorem MachineV.table_isStructureFree (m : MachineV r e) : m.table.isStructureFree = true := by
  simp [MachineV.table, Ty.isStructureFree, m.key_isStructureFree, m.state_isStructureFree]

theorem MachineV.ctx_isStructureFree (m : MachineV r e) : (Ty.machineContext r m.key m.state).isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.1.1

theorem MachineV.timer_isStructureFree (m : MachineV r e) : (Ty.option (Ty.timer m.state)).isStructureFree = true := by
  simp [Ty.option, Ty.timer, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, m.state_isStructureFree]

theorem MachineV.next_isStructureFree (m : MachineV r e) : (Ty.next m.state).isStructureFree = true := by
  simp [Ty.next, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, m.state_isStructureFree]

theorem MachineV.event_isStructureFree (m : MachineV r e) : e.isStructureFree = true := by
  have h := m.on.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.1.2.1

theorem MachineV.tctx_isStructureFree (m : MachineV r e) : (Ty.timerContext r m.key m.state).isStructureFree = true := by
  simp [Ty.timerContext, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, m.key_isStructureFree, m.state_isStructureFree, m.records_isStructureFree]

theorem ServiceV.records_isStructureFree (v : ServiceV) : v.records.isStructureFree = true := by
  have h := v.apply.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.2
theorem ServiceV.event_isStructureFree (v : ServiceV) : v.event.isStructureFree = true := by
  have h := v.apply.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.1.2.1
theorem CommandV.payload_isStructureFree {r e c : Ty} (x : CommandV r e c) : x.payload.isStructureFree = true := by
  have h := x.decide.ht
  simp_all [Ty.commandContext, Ty.origin, Ty.result, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields]
theorem QueryV.payload_isStructureFree {r c : Ty} (q : QueryV r c) : q.payload.isStructureFree = true := by
  have h := q.resolve.ht
  simp_all [Ty.queryContext, Ty.origin, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields]
theorem SubscriptionV.event_isStructureFree {e : Ty} (x : SubscriptionV e) : x.event.isStructureFree = true := by
  have h := x.wrap.ht
  simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h
  exact h.1.1

end

end Tazuna.Ir

