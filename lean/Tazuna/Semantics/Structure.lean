import Tazuna.Semantics.Carrier
import Tazuna.Enum

namespace Tazuna.Ir

variable {T : Signatures}

structure StructureFreeSite (T : Signatures) (Γ : List Ty) (t : Ty) where
  site : T.Site Γ t
  ht : t.isStructureFree T = true

structure Closure (T : Signatures) (t : Ty) where
  Γ : List Ty
  site : T.Site Γ t
  env : (Ty.tuple Γ).den0 T

structure Fun (T : Signatures) (t : Ty) extends Closure T t where
  ht : t.isStructureFree T = true

structure RequestFun (T : Signatures) (ps : List Ty) (r : Ty) extends Closure T (.fn ps r) where
  hps : (Ty.tuple ps).isStructureFree T = true
  hr : r.isStructureFree T = false

abbrev Fun.toStructureFreeSite {t : Ty} (f : Fun T t) : StructureFreeSite T f.Γ t := ⟨f.site, f.ht⟩

def StructureFreeSite.fn {Γ : List Ty} {t : Ty} (s : StructureFreeSite T Γ t) (env : (Ty.tuple Γ).den0 T) : Fun T t :=
  ⟨⟨Γ, s.site, env⟩, s.ht⟩

/-- A site of type `t`, with the types of what it captures. -/
abbrev SiteOf (T : Signatures) (t : Ty) := (Γ : List Ty) × StructureFreeSite T Γ t

instance {n : Nat} {Γ : List Ty} {t : Ty} : DecidableEq (T.SiteBelow n Γ t) := fun a b =>
  decidable_of_iff (a.name = b.name) ⟨fun h => by cases a; cases b; cases h; rfl, fun h => h ▸ rfl⟩

deriving instance DecidableEq for StructureFreeSite

abbrev AnySite (T : Signatures) := SomeSite T.Site

def Closure.asSite {t : Ty} (f : Closure T t) : AnySite T := ⟨f.Γ, t, f.site⟩

abbrev StructureFreeSite.any {Γ : List Ty} {t : Ty} (s : StructureFreeSite T Γ t) : AnySite T := ⟨Γ, t, s.site⟩

theorem AnySite.eq_of_name {a b : AnySite T} (h : a.site.name = b.site.name) : a = b := by
  obtain ⟨Γ, t, n, ha⟩ := a
  obtain ⟨Γ', t', n', hb⟩ := b
  obtain rfl : n = n' := h
  obtain ⟨i, -, hi⟩ := ha
  obtain ⟨j, -, hj⟩ := hb
  have hi' : T.places[DefName.site n]? = some i := Signatures.places_of_getElem? hi
  have hj' : T.places[DefName.site n]? = some j := Signatures.places_of_getElem? hj
  obtain rfl : i = j := Option.some.inj (hi'.symm.trans hj')
  cases hi.symm.trans hj
  rfl

instance : DecidableEq (AnySite T) := fun a b =>
  decidable_of_iff (a.site.name = b.site.name) ⟨AnySite.eq_of_name, fun h => h ▸ rfl⟩

def _root_.Tazuna.Ir.Signatures.sites (T : Signatures) : List (AnySite T) :=
  T.signatures.toList.attach.filterMap fun
    | ⟨.global .., _⟩ => none
    | ⟨.site n Γ t, h⟩ => some ⟨Γ, t, n, by
      obtain ⟨k, hk, he⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 h)
      exact ⟨k, hk, by rw [Array.getElem?_eq_getElem hk, he]⟩⟩

theorem AnySite.mem_sites (s : AnySite T) : s ∈ T.sites := by
  obtain ⟨Γ, t, n, h⟩ := s
  exact List.mem_filterMap.2 ⟨⟨.site n Γ t, Array.mem_toList_iff.2 h.mem⟩, List.mem_attach _ _, rfl⟩

def structureFreeSites (sites : List (AnySite T)) : List ((Γ : List Ty) × (t : Ty) × StructureFreeSite T Γ t) :=
  sites.filterMap fun ⟨Γ, t, s⟩ => if ht : t.isStructureFree T then some ⟨Γ, t, ⟨s, ht⟩⟩ else none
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

abbrev WireVal (T : Signatures) := (t : Ty) × t.den0 T

inductive Requester (T : Signatures) where
  | machine (name : String) (key : WireVal T)
  | reaction (name : String)

/-- A named rule of a subject of type `t`: `holds` gives whether it holds. The name is a value of the structure, so it
is known once the spec is built. -/
structure RuleV (T : Signatures) (t : Ty) where
  name : Str
  holds : Fun T (Ty.fn [t] .bool)
  ref : NodeRef

@[reducible] def responseTy (result : Ty) : Option Ty → Ty
  | some rejection => Ty.result result rejection
  | none => result

inductive Ensures (F : Ty → Type) (payload result : Ty) : Option Ty → Type where
  | command {rejection : Ty} : Ensures F payload result (some rejection)
  | query (f : F (Ty.fn [payload, result] .bool)) : Ensures F payload result none

instance {F : Ty → Type} [∀ t, DecidableEq (F t)] {i o : Ty} {j : Option Ty} : DecidableEq (Ensures F i o j)
  | .command, .command => isTrue rfl
  | .query a, .query b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl

def Ensures.get? {F : Ty → Type} {i o : Ty} : {j : Option Ty} → Ensures F i o j →
    Option (F (Ty.fn [i, responseTy o j] .bool))
  | _, .command => none
  | _, .query f => some f

structure ExternalRequestV (T : Signatures) (e : Ty) where
  handle : HandleName
  payload : Ty
  result : Ty
  rejection : Option Ty
  value : payload.den0 T
  ensures : Ensures (Fun T) payload result rejection
  onResponse : Fun T (Ty.fn [responseTy result rejection] (.list e))
  structureFree : payload.isStructureFree T = true

/-- Who makes a command or query: callers outside the service, of type `caller`, or the service itself, through a
machine's or reaction's request. -/
inductive Side where
  | outside (caller : Ty)
  | own

/-- Whom a command or query of the side admits: its outside callers, at least one as `outside(first, others)` gives,
or none to list for the service itself. -/
@[reducible] def Side.Callers (T : Signatures) : Side → Type
  | .outside c => { xs : List (c.den0 T) // xs ≠ [] }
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

structure CommandEntry (T : Signatures) (d e : Ty) (side : Side) where
  handle : HandleName
  payload : Ty
  rejection : Ty
  callers : side.Callers T
  validates : List (RuleV T payload)
  decide : Fun T (Ty.fn [side.commandContext d payload] (Ty.result (.list e) rejection))
  ensures : List (RuleV T (side.after d payload))
  ref : NodeRef

structure QueryEntry (T : Signatures) (d : Ty) (side : Side) where
  handle : HandleName
  payload : Ty
  result : Ty
  callers : side.Callers T
  validates : List (RuleV T payload)
  resolve : Fun T (Ty.fn [side.queryContext d payload] result)
  ref : NodeRef

abbrev CommandV (T : Signatures) (d e c : Ty) := CommandEntry T d e (.outside c)

abbrev QueryV (T : Signatures) (d c : Ty) := QueryEntry T d (.outside c)

abbrev OwnCommandV (T : Signatures) (d e : Ty) := CommandEntry T d e .own

abbrev OwnQueryV (T : Signatures) (d : Ty) := QueryEntry T d .own

/-- The handle's name, as a trace writes it: its function's, without the module. -/
abbrev ExternalRequestV.name {e : Ty} (x : ExternalRequestV T e) : String := x.handle.name

abbrev CommandEntry.name {d e : Ty} {s : Side} (x : CommandEntry T d e s) : String := x.handle.name

abbrev QueryEntry.name {d : Ty} {s : Side} (x : QueryEntry T d s) : String := x.handle.name

abbrev CommandOf (T : Signatures) (d e c i j : Ty) := { x : CommandV T d e c // x.payload = i ∧ x.rejection = j }

abbrev QueryOf (T : Signatures) (d c i o : Ty) := { x : QueryV T d c // x.payload = i ∧ x.result = o }

abbrev OwnCommandOf (T : Signatures) (d e i j : Ty) := { x : OwnCommandV T d e // x.payload = i ∧ x.rejection = j }

abbrev OwnQueryOf (T : Signatures) (d i o : Ty) := { x : OwnQueryV T d // x.payload = i ∧ x.result = o }

/-- The payload is comparable, so the order terms that tell two queues apart read it whole. -/
inductive OwnRequestV (T : Signatures) (e : Ty) where
  | command (handle : HandleName) (payload rejection : Ty) (value : payload.den0 T)
      (onResponse : Fun T (Ty.fn [Ty.result Ty.nil rejection] (.list e))) (comparable : payload.comparable T = true)
  | query (handle : HandleName) (payload result : Ty) (value : payload.den0 T)
      (onResponse : Fun T (Ty.fn [result] (.list e))) (comparable : payload.comparable T = true)

inductive RequestV (T : Signatures) (e : Ty) where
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
  | lateByAtMost (bound : Int) (ref : NodeRef)
  | unbounded
deriving DecidableEq

structure TimersV (T : Signatures) (key state d : Ty) where
  due : Fun T (Ty.fn [Ty.timerContext d key state] (Ty.option (Ty.timer state)))
  lateness : LatenessV

structure MachineTys where
  key : Ty
  state : Ty

/-- What a machine of the types `μ` holds. -/
structure MachineBody (T : Signatures) (d e : Ty) (μ : MachineTys) where
  name : String
  instances : Fun T (Ty.fn [d] (.bag μ.key))
  initial : μ.state.den0 T
  on : Fun T (Ty.fn [Ty.machineContext d μ.key μ.state, e] (Ty.next μ.state))
  timers : Option (TimersV T μ.key μ.state d)
  entry : RequestFun T [Ty.machineContext d μ.key μ.state] (.list (.dsl .request [e]))
  invariants : List (RuleV T (Ty.machineContext d μ.key μ.state))
  ref : NodeRef

structure MachineV (T : Signatures) (d e : Ty) extends MachineTys, MachineBody T d e toMachineTys

def MachineV.bound {d e : Ty} (m : MachineV T d e) : Option Int :=
  match m.timers with
  | some ⟨_, .lateByAtMost b _⟩ => some b
  | _ => none

structure ReactionV (T : Signatures) (d e : Ty) where
  name : String
  react : RequestFun T [Ty.reactionContext d, e] (.list (.dsl .request [e]))
  ref : NodeRef

inductive DeclaredV (T : Signatures) (d e c : Ty) where
  | command (x : CommandV T d e c)
  | query (x : QueryV T d c)
  | ownCommand (x : OwnCommandV T d e)
  | ownQuery (x : OwnQueryV T d)
  | externalCommand (handle : HandleName) (payload result rejection : Ty) (ref : NodeRef)
  | externalQuery (handle : HandleName) (payload result : Ty) (holds : Fun T (Ty.fn [payload, result] .bool)) (ref : NodeRef)
  | topic (handle : HandleName) (event : Ty) (ref : NodeRef)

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
abbrev ExternalDeclaredV (T : Signatures) := DeclaredV T (.dsl .external []) (.dsl .external []) (.dsl .external [])

/-- The declaration as an external's. An external's list takes no command or query: either would need `External` as
its event, which is not structure-free. -/
def DeclaredV.external? {d e c : Ty} : DeclaredV T d e c → Option (ExternalDeclaredV T)
  | .externalCommand n i o j pl => some (.externalCommand n i o j pl)
  | .externalQuery n i o holds pl => some (.externalQuery n i o holds pl)
  | .topic n t pl => some (.topic n t pl)
  | .command _ | .query _ | .ownCommand _ | .ownQuery _ => none

structure ExternalV (T : Signatures) where
  name : String
  declarations : List (ExternalDeclaredV T)
  ref : NodeRef

/-- What a request says of the external command or query it is for: the declaration, less the function and the place
the spec gives it. A query has no rejection. -/
structure ExternalHandle where
  handle : HandleName
  payload : Ty
  result : Ty
  rejection : Option Ty
deriving DecidableEq

def ExternalHandle.types (x : ExternalHandle) : List Ty := x.payload :: x.result :: x.rejection.toList

def DeclaredV.externalHandle? {d e c : Ty} : DeclaredV T d e c → Option ExternalHandle
  | .externalCommand n i o j _ => some ⟨n, i, o, some j⟩
  | .externalQuery n i o _ _ => some ⟨n, i, o, none⟩
  | .command _ | .query _ | .ownCommand _ | .ownQuery _ | .topic .. => none

/-- The external's commands and queries, each with the external's name. -/
def ExternalV.handles (x : ExternalV T) : List (String × ExternalHandle) :=
  x.declarations.filterMap fun d => d.externalHandle?.map (x.name, ·)

theorem ExternalV.mem_handles {x : ExternalV T} {y : String × ExternalHandle} :
    y ∈ x.handles ↔ y.1 = x.name ∧ ∃ d ∈ x.declarations, d.externalHandle? = some y.2 := by
  simp only [ExternalV.handles, List.mem_filterMap, Option.map_eq_some_iff, Prod.ext_iff]
  exact ⟨fun ⟨d, hd, h, he, hn, hy⟩ => ⟨hn.symm, d, hd, hy ▸ he⟩, fun ⟨hn, d, hd, he⟩ => ⟨d, hd, _, he, hn.symm, rfl⟩⟩

theorem ExternalV.handles_names (x : ExternalV T) : (x.handles.map (·.2.handle.name)).Sublist (x.declarations.map (·.name)) := by
  unfold ExternalV.handles
  generalize x.declarations = ds
  induction ds with
  | nil => exact .slnil
  | cons d ds ih =>
    cases d <;> first | exact ih.cons _ | exact ih.cons_cons _

structure SubscriptionDecl (T : Signatures) (e : Ty) where
  handle : HandleName
  event : Ty
  wrap : Fun T (Ty.fn [event] e)
  ref : NodeRef

abbrev SubscriptionDecl.name {e : Ty} (s : SubscriptionDecl T e) : String := s.handle.name

/-- A subscription with its topic's owner as `O`: `Option String` as `spec()` evaluates it, `none` where no service or
external declares the topic, and `String` once check has found every owner (`UnresolvedService.resolve`). -/
structure SubscriptionV (T : Signatures) (O : Type) (e : Ty) extends SubscriptionDecl T e where
  declaredBy : O

inductive CollectionV (T : Signatures) (d : Ty) where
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
structure BoundV (T : Signatures) (N : Type) (d : Ty) where
  of : CollectionV T d
  maxItems : N
  ref : NodeRef

def BoundV.toNat {d : Ty} (c : BoundV T Int d) : BoundV T Nat d := { c with maxItems := c.maxItems.toNat }

structure BoundsV (T : Signatures) (N : Type) (d : Ty) where
  maxItems : N
  except : List (BoundV T N d)
  maxSteps : N

/-- The bound `bound(of:, max_items:)` writes: of the field `of` reads where its type is a table, bag or list, and
otherwise only the call, for `Illegal.boundField`. -/
def BoundV.ofField {d : Ty} (most : Int) (ref : NodeRef) : (c : Ty) → Fun T (Ty.fn [d] c) → NodeRef ⊕ BoundV T Int d
  | .table k v, f => .inr { of := .table k v f, maxItems := most, ref }
  | .bag a, f => .inr { of := .bag a f, maxItems := most, ref }
  | .list a, f => .inr { of := .list a f, maxItems := most, ref }
  | .int, _ | .str, _ | .bool, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .point _, _ | .span, _ | .id, _
  | .dsl .., _ => .inl ref


/-- A deadline with its `within` as `N`: `Int` as evaluated, `Nat` once check has found it at least its floor, 0. -/
structure DeadlineV (T : Signatures) (N : Type) (d e : Ty) where
  name : String
  after : Fun T (Ty.fn [e] Ty.bool)
  then_ : Fun T (Ty.fn [e, e] Ty.bool)
  within : N
  at_ : Fun T (Ty.fn [d, e] (Ty.option (.point .ms)))
  ref : NodeRef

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
  ref : NodeRef

def ValuesV.toNat (vs : ValuesV Int) : ValuesV Nat := { vs with outsideIds := vs.outsideIds.toNat }

/-- The values one input kind takes in place of its scope's. -/
structure ValuesForV (T : Signatures) (N : Type) where
  data : Ty
  event : Ty
  caller : Ty
  input : DeclaredV T data event caller
  values : ValuesV N
  ref : NodeRef

def ValuesForV.toNat (vs : ValuesForV T Int) : ValuesForV T Nat := { vs with values := vs.values.toNat }

/-- `advances` are lengths of time, added to instants, so they stay `Int`. -/
structure ExploreV (T : Signatures) (N : Type) where
  maxDepth : N
  maxStates : N
  advances : List Int
  values : ValuesV N
  valuesExcept : List (ValuesForV T N)
  ref : NodeRef

structure ScopeV (T : Signatures) (N : Type) where
  service : String
  data : Ty
  maxItems : N
  except : List (BoundV T N data)
  /-- Where a `bound` reads what is no table, bag or list. -/
  notCollections : List NodeRef
  maxDepth : N
  maxStates : N
  advances : List Int
  values : ValuesV N
  valuesExcept : List (ValuesForV T N)
  maxSteps : N
  /-- Where the model writes the scope, its `bounds`, its `explore` and its `search`. -/
  ref : NodeRef
  boundsRef : NodeRef
  exploreRef : NodeRef
  searchRef : NodeRef

structure ServiceTys where
  data : Ty
  event : Ty
  caller : Ty

/-- What a service of the types `τ` holds, with its subscriptions as `Sub` and its counts (`cascade_limit`, each deadline's
`within`) as `N`. -/
structure ServiceBody (T : Signatures) (Sub : Ty → Type) (N : Type) (τ : ServiceTys) where
  name : String
  initial : τ.data.den0 T
  apply : Fun T (Ty.fn [Ty.applyContext τ.data, τ.event] τ.data)
  declarations : List (DeclaredV T τ.data τ.event τ.caller)
  subscriptions : List (Sub τ.event)
  machines : List (MachineV T τ.data τ.event)
  reactions : List (ReactionV T τ.data τ.event)
  invariants : List (RuleV T τ.data)
  deadlines : List (DeadlineV T N τ.data τ.event)
  cascadeLimit : N
  ref : NodeRef

structure ServiceOf (T : Signatures) (Sub : Ty → Type) (N : Type) extends ServiceTys, ServiceBody T Sub N toServiceTys

abbrev ServiceDecl (T : Signatures) := ServiceOf T (SubscriptionDecl T) Int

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

/-- A service with its subscriptions' owners as `O` and its counts as `N`, and what it may request of the externals. -/
structure ServiceIn (T : Signatures) (O N : Type) extends ServiceOf T (SubscriptionV T O) N where
  declared : List (String × ExternalHandle)

/-- A service as `spec()` evaluates it: a subscription to a topic no service or external declares has no owner, and the
counts are as the spec writes them. check refuses such a spec, and `UnresolvedService.resolve` gives the service it
passes. -/
abbrev UnresolvedService (T : Signatures) := ServiceIn T (Option String) Int

/-- A service check passed: each subscription's owner found, and each count at least its floor. Every stage after check
reads this form. -/
abbrev ServiceV (T : Signatures) := ServiceIn T String Nat

def ServiceDecl.resolve (d : ServiceDecl T) (declared : List (String × ExternalHandle))
    (ownerOf : HandleName → Ty → Option String) : UnresolvedService T :=
  { d with subscriptions := d.subscriptions.map fun s => { s with declaredBy := ownerOf s.handle s.event }, declared }

def UnresolvedService.decl (v : UnresolvedService T) : ServiceDecl T :=
  { v.toServiceOf with subscriptions := v.subscriptions.map (·.toSubscriptionDecl) }

theorem ServiceDecl.decls_resolve (ds : List (ServiceDecl T)) (declared : List (String × ExternalHandle))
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
structure UnresolvedSpec (T : Signatures) where
  services : List (UnresolvedService T)
  externals : List (ExternalV T)
  topicsDeclared : ∀ v ∈ services, ∀ sub ∈ v.subscriptions, ∀ o ∈ sub.declaredBy,
    (o, sub.handle, sub.event) ∈ services.flatMap (·.topicEntries) ++ externals.flatMap (·.topicEntries)
  declared : ∀ v ∈ services, v.declared.Perm (externals.flatMap (·.handles))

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
           declared := byNameThen (·.2.handle.name) (·.1) v.declared }

def ExternalV.canon (x : ExternalV T) : ExternalV T := { x with declarations := byNameThen (·.name) (·.rank) x.declarations }

theorem ServiceOf.mem_topicEntries_canon {Sub : Ty → Type} {N : Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf T Sub N} {y : String × HandleName × Ty} : y ∈ (v.canon subs).topicEntries ↔ y ∈ v.topicEntries := by
  simp [ServiceOf.topicEntries, ServiceOf.topics, ServiceOf.canon]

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
    exact perm_flatMap _ fun x _ => ((List.mergeSort_perm _ _).filterMap _).symm

/-- A spec check passed: its services resolved (`UnresolvedService.resolve`) and its externals. -/
structure SpecV (T : Signatures) where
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
  ref : NodeRef

structure ModelV (T : Signatures) (N : Type) where
  scopes : List (ScopeV T N)
  resourceLimit : N
  tryLimit : N
  budgets : List (BudgetV N)
  ref : NodeRef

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


def Dsl.val (T : Signatures) : Dsl → List Ty → Carrier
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
      | .callers, [c] => { xs : List (c.den0 T) // xs ≠ [] }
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
      | .search, _ => Int × NodeRef
      | .values, _ => ValuesV Int
      | .valuesFor, _ => ValuesForV T Int
      | .budgets, _ => List (BudgetV Int)
      | .bounds, [r] => Int × List (NodeRef ⊕ BoundV T Int r) × NodeRef
      | .bound, [r] => NodeRef ⊕ BoundV T Int r
      | .deadline, [r, e] => DeadlineV T Int r e
      | .closure, [t] => Fun T t
      | .requestClosure, [.fn ps r] => RequestFun T ps r
      | _, _ => Unit
    ⟨carrier, fun _ _ => false⟩

theorem Dsl.val_fresh (a : List Ty) : Dsl.val T .fresh a = Dsl.base .fresh a := rfl

def Ty.up (t : Ty) (h : t.isStructureFree T = true) (x : t.den0 T) : (Ty.semWith (Dsl.val T) T t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_isStructureFree Dsl.val_fresh t h)).symm x

def Ty.down (t : Ty) (h : t.isStructureFree T = true) (x : (Ty.semWith (Dsl.val T) T t).1) : t.den0 T :=
  cast (congrArg Sigma.fst (Ty.semWith_isStructureFree Dsl.val_fresh t h)) x

theorem Ty.up_down (t : Ty) (h : t.isStructureFree T = true) (x : (Ty.semWith (Dsl.val T) T t).1) : Ty.up t h (Ty.down t h x) = x := by
  simp [Ty.up, Ty.down]

theorem Ty.down_up (t : Ty) (h : t.isStructureFree T = true) (x : t.den0 T) : Ty.down (T := T) t h (Ty.up t h x) = x := by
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

theorem Ty.up_fn (ps : List Ty) (r : Ty) (h : (Ty.fn ps r).isStructureFree T = true) (hps : (Ty.tuple ps).isStructureFree T = true)
    (hr : r.isStructureFree T = true) (f : (Ty.fn ps r).den0 T) (xs : (Ty.tuple ps).den0 T) :
    Ty.up (T := T) (.fn ps r) h f (Ty.up (.tuple ps) hps xs) = Ty.up r hr (f xs) := by
  unfold Ty.up; exact cast_fn _ _ _ f xs

theorem Ty.up_tuple (t : Ty) (ts : List Ty) (h : (Ty.tuple (t :: ts)).isStructureFree T = true) (ht : t.isStructureFree T = true)
    (hts : (Ty.tuple ts).isStructureFree T = true) (x : (Ty.tuple (t :: ts)).den0 T) :
    Ty.up (T := T) (.tuple (t :: ts)) h x = (Ty.up t ht x.1, Ty.up (.tuple ts) hts x.2) := by
  obtain ⟨a, b⟩ := x
  unfold Ty.up; exact cast_prod _ _ _ a b

/-- A value of variants as a value of the same variants with the structure types read by `Dsl.val`. -/
def Ty.upAlts (vs : List (Alt Ty)) (h : Ty.isStructureFreess T vs = true) (x : (Ty.semAltsWith Dsl.base T vs).1) :
    (Ty.semAltsWith (Dsl.val T) T vs).1 :=
  cast (congrArg Sigma.fst (Ty.semAltsWith_isStructureFree Dsl.val_fresh vs h)).symm x

theorem Ty.upAlts_inl (a : Alt Ty) (vs : List (Alt Ty)) (h : Ty.isStructureFreess T (a :: vs) = true)
    (ha : (Ty.tuple a.tys).isStructureFree T = true) (x : (Ty.semsWith Dsl.base T a.tys).1) :
    Ty.upAlts (a :: vs) h (.inl x) = .inl (Ty.up (.tuple a.tys) ha x) := by
  have hvs : Ty.isStructureFreess T vs = true := by simp_all
  unfold Ty.upAlts
  exact cast_sumL (congrArg Sigma.fst (Ty.semsWith_isStructureFree Dsl.val_fresh a.tys (by simpa using ha))).symm
    (congrArg Sigma.fst (Ty.semAltsWith_isStructureFree Dsl.val_fresh vs hvs)).symm _ x

theorem Ty.upAlts_inr (a : Alt Ty) (vs : List (Alt Ty)) (h : Ty.isStructureFreess T (a :: vs) = true)
    (hvs : Ty.isStructureFreess T vs = true) (y : (Ty.semAltsWith Dsl.base T vs).1) :
    Ty.upAlts (a :: vs) h (.inr y) = .inr (Ty.upAlts vs hvs y) := by
  have ha : Ty.isStructureFrees T a.tys = true := by simp_all
  unfold Ty.upAlts
  exact cast_sumR (congrArg Sigma.fst (Ty.semsWith_isStructureFree Dsl.val_fresh a.tys ha)).symm _ _ y

/-- A declared type's value, read with `Dsl.val`, is its variants' value read so. -/
theorem Ty.up_adt (n : TypeName) (args : List Ty) (h : (Ty.adt n args).isStructureFree T = true)
    (x : (Ty.adt n args).den0 T) :
    Ty.up (.adt n args) h x = Adt.ofAlts (Ty.upAlts (TypeDecl.altsAt T n args) (by simpa using h) (Adt.toAlts x)) := by
  simp only [Ty.up, Ty.upAlts, Adt.ofAlts, Adt.toAlts, cast_cast]

theorem Ty.up_nil (h : (Ty.tuple []).isStructureFree T = true) (x : (Ty.tuple []).den0 T) : Ty.up (T := T) (.tuple []) h x = () := rfl

theorem Ty.up_list (t : Ty) (h : (Ty.list t).isStructureFree T = true) (ht : t.isStructureFree T = true) (xs : (Ty.list t).den0 T) :
    Ty.up (T := T) (.list t) h xs = xs.map (Ty.up t ht) := by
  unfold Ty.up; exact cast_list _ _ xs

theorem Ty.up_bag (t : Ty) (h : (Ty.bag t).isStructureFree T = true) (ht : t.isStructureFree T = true) (xs : (Ty.bag t).den0 T) :
    Ty.up (T := T) (.bag t) h xs = xs.map (Ty.up t ht) := by
  unfold Ty.up; exact cast_list _ _ xs

theorem cast_table_val (K K' V V' : Carrier) (hk : K = K') (hv : V = V') (e : (Carrier.table K V).1 = (Carrier.table K' V').1)
    (x : (Carrier.table K V).1) :
    (cast e x).1 = x.1.map fun p => (cast (congrArg Sigma.fst hk) p.1, cast (congrArg Sigma.fst hv) p.2) := by
  subst hk; subst hv
  simp

theorem Ty.up_table (k w : Ty) (h : (Ty.table k w).isStructureFree T = true) (hk : k.isStructureFree T = true) (hw : w.isStructureFree T = true)
    (x : (Ty.table k w).den0 T) : (Ty.up (T := T) (.table k w) h x).1 = x.1.map fun p => (Ty.up k hk p.1, Ty.up w hw p.2) := by
  unfold Ty.up
  exact cast_table_val _ _ _ _ (Ty.semWith_isStructureFree Dsl.val_fresh k hk).symm (Ty.semWith_isStructureFree Dsl.val_fresh w hw).symm _ x

theorem Ty.deq_up (t : Ty) (h : t.isStructureFree T = true) (a b : t.den0 T) :
    (Ty.semWith (Dsl.val T) T t).2 (Ty.up t h a) (Ty.up t h b) = (Ty.semWith Dsl.base T t).2 a b := by
  unfold Ty.up; exact cast_sem _ _ (Ty.semWith_isStructureFree Dsl.val_fresh t h).symm a b

def MachineV.table {d e : Ty} (m : MachineV T d e) : Ty := .table m.key m.state

theorem Fun.args_isStructureFree {ps : List Ty} {r : Ty} (f : Fun T (.fn ps r)) : (Ty.tuple ps).isStructureFree T = true := by
  have := f.ht
  simp at this
  simp [this]

section
variable {d e : Ty}

theorem MachineV.key_isStructureFree (m : MachineV T d e) : m.key.isStructureFree T = true := by
  have h := m.on.ht
  simp [Ty.machineContext] at h
  simp [h]
theorem MachineV.state_isStructureFree (m : MachineV T d e) : m.state.isStructureFree T = true := by
  have h := m.on.ht
  simp [Ty.machineContext] at h
  simp [h]
theorem MachineV.data_isStructureFree (m : MachineV T d e) : d.isStructureFree T = true := by
  have h := m.on.ht
  simp [Ty.machineContext] at h
  simp [h]
theorem MachineV.table_isStructureFree (m : MachineV T d e) : m.table.isStructureFree T = true := by
  simp [MachineV.table, m.key_isStructureFree, m.state_isStructureFree]

theorem MachineV.ctx_isStructureFree (m : MachineV T d e) : (Ty.machineContext d m.key m.state).isStructureFree T = true := by
  have h := m.on.ht
  simp at h
  simp [h]

theorem MachineV.timer_isStructureFree (m : MachineV T d e) : (Ty.option (Ty.timer m.state)).isStructureFree T = true := by
  simp [Ty.option, Ty.timer, m.state_isStructureFree]

theorem MachineV.next_isStructureFree (m : MachineV T d e) : (Ty.next m.state).isStructureFree T = true := by
  simp [Ty.next, m.state_isStructureFree]

theorem MachineV.event_isStructureFree (m : MachineV T d e) : e.isStructureFree T = true := by
  have h := m.on.ht
  simp at h
  simp [h]

theorem MachineV.tctx_isStructureFree (m : MachineV T d e) : (Ty.timerContext d m.key m.state).isStructureFree T = true := by
  simp [Ty.timerContext, m.key_isStructureFree, m.state_isStructureFree, m.data_isStructureFree]

theorem ServiceIn.data_isStructureFree {O N : Type} (v : ServiceIn T O N) : v.data.isStructureFree T = true := by
  have h := v.apply.ht
  simp at h
  simp [h]
theorem ServiceIn.event_isStructureFree {O N : Type} (v : ServiceIn T O N) : v.event.isStructureFree T = true := by
  have h := v.apply.ht
  simp at h
  simp [h]
theorem ServiceIn.applyContext_isStructureFree {O N : Type} (v : ServiceIn T O N) :
    (Ty.applyContext v.data).isStructureFree T = true := by
  simp [Ty.applyContext, v.data_isStructureFree]
theorem CommandEntry.payload_isStructureFree {d e : Ty} {s : Side} (x : CommandEntry T d e s) :
    x.payload.isStructureFree T = true := by
  have h := x.decide.ht
  cases s <;>
    simp_all [Side.commandContext, Ty.commandContext, Ty.ownCommandContext, Ty.result]
theorem QueryEntry.payload_isStructureFree {d : Ty} {s : Side} (q : QueryEntry T d s) : q.payload.isStructureFree T = true := by
  have h := q.resolve.ht
  cases s <;>
    simp_all [Side.queryContext, Ty.queryContext, Ty.ownQueryContext]
theorem SubscriptionV.event_isStructureFree {O : Type} {e : Ty} (x : SubscriptionV T O e) : x.event.isStructureFree T = true := by
  have h := x.wrap.ht
  simp at h
  simp [h]

end

end Tazuna.Ir

