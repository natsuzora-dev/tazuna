import Tazuna.Semantics.Uses

/-! The places a program writes kept functions, and the pending requests a state can hold. A kept function is a
closure record (`Fun`): a site's source with the values it captured. A pending request holds such records, so the
requests a program's states can hold are finitely many shapes: who sent it, which external command or query of the
service's `declared` it asks for, and which sites its `on_answer` and its query's `ensures` come from: the shape of
the effect that started it (`RequestShape`) with its requester. A shape's fields are the data that varies (the requester's key, the input, the captured values), so a pending request is a shape
with its fields (`PendingShape.pending`), the form a symbolic state holds it in. -/

namespace Tazuna.Ir

/-- The data sites of the type `t`, in the order of their content (`SiteId.digest`), so the pending shapes they give
and every variant number those take in a script follow what the sites are, not where the program writes them: two
case clauses in the other order write the same sites. -/
def sitesOf (sites : List AnySite) (t : Ty) : List ((Γ : List Ty) × DataSite Γ t) :=
  byName (·.2.site.digest) ((dataSites sites).filterMap fun ⟨Γ, u, s⟩ => (Ty.same u t).map fun ⟨h⟩ => ⟨Γ, h ▸ s⟩)

/-- A site is one of the sites of its type exactly when its source is one of `sites`. -/
theorem mem_sitesOf {sites : List AnySite} {t : Ty} {x : (Γ : List Ty) × DataSite Γ t} :
    x ∈ sitesOf sites t ↔ x.2.any ∈ sites := by
  obtain ⟨Γ, s⟩ := x
  simp only [sitesOf, mem_byName, List.mem_filterMap]
  constructor
  · rintro ⟨⟨Γ', u, s'⟩, hm, hs⟩
    cases hu : Ty.same u t with
    | none => rw [hu] at hs; cases hs
    | some p =>
      obtain ⟨rfl⟩ := p
      simp only [hu, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      cases hs
      exact mem_dataSites.1 hm
  · intro h
    exact ⟨⟨Γ, t, s⟩, mem_dataSites.2 h, by simp [Ty_same_rfl]⟩

theorem mem_sitesOf_self {sites : List AnySite} {t : Ty} {f : Fun t} (h : (⟨f.Γ, t, f.source⟩ : AnySite) ∈ sites) :
    (⟨f.Γ, f.toDataSite⟩ : (Γ : List Ty) × DataSite Γ t) ∈ sitesOf sites t :=
  mem_sitesOf.2 h

/-- What sent a pending request, with the types of what varies: a machine's instance by its key, or a reaction. -/
inductive RequesterShape : List Ty → Type where
  | machine (name : String) (key : Ty) : RequesterShape [key]
  | reaction (name : String) : RequesterShape []

def RequesterShape.requester : {ks : List Ty} → RequesterShape ks → (Ty.tuple ks).den0 → Requester
  | _, .machine n k, (key, ()) => .machine n ⟨k, key⟩
  | _, .reaction n, () => .reaction n

/-- The types of the values a query's `ensures` site captures; none for a command, which has no `ensures`. -/
def Ensures.capturedΓ {i o : Ty} : {j : Option Ty} → Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j → List Ty
  | _, .command => []
  | _, .query s => s.1

/-- The `ensures` closure record of the site with the captured values `env`. -/
def Ensures.fn {i o : Ty} : {j : Option Ty} → (k : Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j) →
    (Ty.tuple k.capturedΓ).den0 → Ensures Fun i o j
  | _, .command, _ => .command
  | _, .query ⟨_, s⟩, env => .query (s.fn env)

/-- One shape of request an effect makes: the external command or query of the service's `declared` it asks for,
and the sites of its `on_answer` and, for a query, of its `ensures`. -/
structure RequestShape (e : Ty) where
  external : String
  name : String
  input : Ty
  output : Ty
  rejection : Option Ty
  /-- A query's `ensures` site, with the types of the values it captured. -/
  ensures : Ensures (fun t => (Γ : List Ty) × DataSite Γ t) input output rejection
  answerΓ : List Ty
  onAnswer : DataSite answerΓ (Ty.fn [answerTy output rejection] (.list e))
  /-- What varies, each value data: the input, and the values each site captured. -/
  hfields : (Ty.tuple [input, .tuple ensures.capturedΓ, .tuple answerΓ]).isData = true

/-- An answer is data: the `on_answer` site's type takes it, and a site's type is data. -/
theorem RequestShape.answer_data {e : Ty} (sh : RequestShape e) : (answerTy sh.output sh.rejection).isData = true := by
  have h := sh.onAnswer.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.1.1

theorem Ensures.capturedΓ_cases {i o : Ty} {j : Option Ty} (k : Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j) :
    k.capturedΓ = [] ∨ ∃ s ∈ k.get?, k.capturedΓ = s.1 := by
  cases k with
  | command => exact .inl rfl
  | query s => exact .inr ⟨s, rfl, rfl⟩

theorem Ensures.capturedΓ_of_get? {i o : Ty} {j : Option Ty} {k : Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j}
    {s : (Γ : List Ty) × DataSite Γ (Ty.fn [i, answerTy o j] Ty.rules)} (h : k.get? = some s) : k.capturedΓ = s.1 := by
  cases k with
  | command => cases h
  | query f => cases h; rfl

/-- The types of the values the `ensures` captured; none without one. -/
abbrev RequestShape.ensuresΓ {e : Ty} (sh : RequestShape e) : List Ty := sh.ensures.capturedΓ

/-- The types of what varies among the requests of a shape, as an effect value holds them. -/
def RequestShape.fields {e : Ty} (sh : RequestShape e) : List Ty := [sh.input, .tuple sh.ensuresΓ, .tuple sh.answerΓ]

/-- One shape of pending request: an effect's request shape with its requester. -/
structure PendingShape (e : Ty) extends RequestShape e where
  ks : List Ty
  requester : RequesterShape ks
  hks : (Ty.tuple ks).isData = true

/-- The types of what varies among the requests of a shape: the requester's key, then the request's fields. -/
def PendingShape.fields {e : Ty} (sh : PendingShape e) : List Ty := .tuple sh.ks :: sh.toRequestShape.fields

theorem PendingShape.hdata {e : Ty} (sh : PendingShape e) : (Ty.tuple sh.fields).isData = true := by
  have h1 := sh.hks; have h2 := sh.hfields
  simp only [PendingShape.fields, RequestShape.fields, Ty.isData, Ty.isDatas, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- The pending request of the shape with the wire id `id` and the fields `x`. -/
def PendingShape.pending {e : Ty} (sh : PendingShape e) (id : Nat) (x : Ty.dens sh.fields) : Step.Pending e :=
  let y := Ty.down (.tuple sh.fields) sh.hdata x
  ⟨id, sh.requester.requester y.1, sh.external,
    { name := sh.name, input := sh.input, output := sh.output, rejection := sh.rejection, value := y.2.1,
      ensures := sh.ensures.fn y.2.2.1, onAnswer := sh.onAnswer.fn y.2.2.2.1 }⟩


/-- The requesters a service's states can name, each with the kept functions its requests can hold: a machine's
instance by its key, or a reaction, with the sites its effect function can reach. -/
def requesterShapes (v : ServiceV) : List ((ks : List Ty) × RequesterShape ks × List AnySite) :=
  v.machines.map (fun m => ⟨[m.key], .machine m.name m.key, m.effect.uses sitesC⟩) ++
    v.reactions.map fun x => ⟨[], .reaction x.name, x.react.uses sitesC⟩

/-- Every shape of request the effects of the event type `e` can make, given the program's sites: each external
command or query `declared` lists, and each site of the type its `on_answer` and `ensures` must have, whose fields
are data. -/
def requestShapesAt (declared : List (String × ExternalDeclaredV)) (e : Ty) (sites : List AnySite) : List (RequestShape e) :=
  declared.flatMap fun (x, d) =>
    let mk (name : String) (i o : Ty) (j : Option Ty) (ens : Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j) :
        List (RequestShape e) :=
      (sitesOf sites (Ty.fn [answerTy o j] (.list e))).filterMap fun ⟨aΓ, a⟩ =>
        if h : (Ty.tuple [i, .tuple ens.capturedΓ, .tuple aΓ]).isData = true then
          some ⟨x, name, i, o, j, ens, aΓ, a, h⟩
        else none
    match d with
    | .externalCommand n i o j => mk n i o (some j) .command
    | .externalQuery n i o _ => (sitesOf sites (Ty.fn [i, o] Ty.rules)).flatMap fun s => mk n i o none (.query s)
    | _ => []

/-- Every shape of request a service's effects can make, given the program's sites. -/
def requestShapes (v : ServiceV) (sites : List AnySite) : List (RequestShape v.event) :=
  requestShapesAt v.declared v.event sites

/-- Each shape of pending request a service can hold, as often as its requesters reach its sites: each requester whose
key is data, with each request shape of the sites it can reach. -/
def allShapes (v : ServiceV) : List (PendingShape v.event) :=
  (requesterShapes v).flatMap fun ⟨ks, snd, sites⟩ =>
    if h : (Ty.tuple ks).isData = true then (requestShapes v sites).map fun r => { r with ks, requester := snd, hks := h }
    else []

/-- A requester shape by its name and, for a machine's instance, its key type. -/
def RequesterShape.key : {ks : List Ty} → RequesterShape ks → String × Option Ty
  | _, .machine n k => (n, some k)
  | _, .reaction n => (n, none)

/-- What a pending request tells of its shape: its requester, external, name and types, and its sites' ids with the
types of the values they captured. Among a program's sites (`SitesUnique`) it fixes the shape. -/
structure ShapeKey where
  requester : String × Option Ty
  external : String
  name : String
  input : Ty
  output : Ty
  rejection : Option Ty
  ensures : Option (SiteId × List Ty)
  answer : SiteId × List Ty
deriving DecidableEq

def PendingShape.key {e : Ty} (sh : PendingShape e) : ShapeKey :=
  ⟨sh.requester.key, sh.external, sh.name, sh.input, sh.output, sh.rejection,
    sh.ensures.get?.map (fun s => (s.2.site, s.1)), (sh.onAnswer.site, sh.answerΓ)⟩

/-- Every shape of pending request a service can hold, each once by its key: a site two of a requester's paths reach
gives one shape, so a pending request has one shape to be coded by. -/
def shapes (v : ServiceV) : List (PendingShape v.event) :=
  dedupBy (fun a b => decide (a.key = b.key)) (allShapes v)

theorem allShapes_of_mem {v : ServiceV} {sh : PendingShape v.event} (h : sh ∈ shapes v) : sh ∈ allShapes v :=
  mem_of_mem_dedupBy _ _ h

/-- The index of the type that codes pending requests: past any type table a program declares. -/
def pendingDecl : Nat := 1000000

/-- The type that codes a pending request of the shapes `shs`: one variant per shape, holding its fields. Its index
names no type of the program; the variants tell it apart. -/
def pendingEntry {e : Ty} (shs : List (PendingShape e)) : Ty := .adt pendingDecl [] (shs.map PendingShape.fields)

theorem pendingEntry_data {e : Ty} (shs : List (PendingShape e)) : (pendingEntry shs).isData = true := by
  induction shs with
  | nil => rfl
  | cons sh shs ih =>
    have h := sh.hdata
    simp only [pendingEntry, Ty.isData, List.map_cons, Ty.isDatass, Bool.and_eq_true] at ih h ⊢
    exact ⟨h, ih⟩

/-- The table type that codes pending requests of the shapes: wire ids to entries. Wire ids are naturals, as the
fresh counter's values are, so the keys have the counter's type. -/
def pendingTable {e : Ty} (shs : List (PendingShape e)) : Ty := .table (.dsl .fresh []) (pendingEntry shs)

/-- The pending request a value of `pendingEntry shs` codes, with the wire id `id`. -/
def pendingOf {e : Ty} : (shs : List (PendingShape e)) → Nat → Ty.alts (shs.map PendingShape.fields) → Step.Pending e
  | sh :: _, id, .inl x => sh.pending id x
  | _ :: shs, id, .inr y => pendingOf shs id y

theorem pendingOf_id {e : Ty} : (shs : List (PendingShape e)) → (id : Nat) → (x : Ty.alts (shs.map PendingShape.fields)) →
    (pendingOf shs id x).id = id
  | _ :: _, _, .inl _ => rfl
  | _ :: shs, id, .inr y => pendingOf_id shs id y

section
variable {e : Ty}

/-- The value of the pending entry type for the shape `sh` at index `j`, with the fields `fx`. -/
def pendingInj : (shs : List (PendingShape e)) → (j : Nat) → {sh : PendingShape e} → shs[j]? = some sh →
    Ty.dens sh.fields → Ty.alts (shs.map PendingShape.fields)
  | _ :: _, 0, _, h, fx => .inl ((Option.some.inj h).symm ▸ fx)
  | _ :: shs, j + 1, _, h, fx => .inr (pendingInj shs j h fx)

theorem pendingOf_inj (id : Nat) : (shs : List (PendingShape e)) → (j : Nat) → {sh : PendingShape e} →
    (h : shs[j]? = some sh) → (fx : Ty.dens sh.fields) → pendingOf shs id (pendingInj shs j h fx) = sh.pending id fx
  | s :: _, 0, sh, h, fx => by
    obtain rfl : s = sh := Option.some.inj h
    rfl
  | _ :: shs, j + 1, _, h, fx => pendingOf_inj id shs j h fx

end

/-- A pending request is of one of the shapes: some value of the shapes' entry type codes it. -/
def AtShapes {e : Ty} (shs : List (PendingShape e)) (p : Step.Pending e) : Prop :=
  ∃ x, pendingOf shs p.id x = p

theorem pendingOf_mem {e : Ty} : (shs : List (PendingShape e)) → (id : Nat) → (y : Ty.alts (shs.map PendingShape.fields)) →
    ∃ sh ∈ shs, ∃ fx, pendingOf shs id y = sh.pending id fx
  | sh :: _, id, .inl fx => ⟨sh, List.mem_cons_self, fx, rfl⟩
  | _ :: shs, id, .inr y => by
    obtain ⟨sh, hm, fx, h⟩ := pendingOf_mem shs id y
    exact ⟨sh, List.mem_cons_of_mem _ hm, fx, h⟩

/-- The sites a shape names are sites of `P`. -/
def PendingShape.InSites {e : Ty} (P : List AnySite) (sh : PendingShape e) : Prop :=
  sh.onAnswer.any ∈ P ∧ ∀ s ∈ sh.ensures.get?, s.2.any ∈ P

/-- Where each shape a service's states can hold comes from: a requester, whose key types it holds and whose reached
sites it names, and an external command or query of the service's `declared`, whose wire types hold its input. -/
theorem shapes_from {v : ServiceV} {sh : PendingShape v.event} (h : sh ∈ allShapes v) :
    ∃ x ∈ requesterShapes v, sh.ks = x.1 ∧ sh.InSites x.2.2 ∧ ∃ xd ∈ v.declared, sh.input ∈ xd.2.wireTypes := by
  simp only [allShapes, List.mem_flatMap] at h
  obtain ⟨⟨ks, snd, S⟩, hS, h⟩ := h
  refine ⟨⟨ks, snd, S⟩, hS, ?_⟩
  split at h
  · simp only [List.mem_map] at h
    obtain ⟨rq, hrq, rfl⟩ := h
    simp only [requestShapes, requestShapesAt, List.mem_flatMap] at hrq
    obtain ⟨⟨x, d⟩, hd, hrq⟩ := hrq
    have hmk : ∀ (name : String) (i o : Ty) (j : Option Ty) (ens : Ensures (fun t => (Γ : List Ty) × DataSite Γ t) i o j),
        (∀ s ∈ ens.get?, s.2.any ∈ S) → ∀ rq' ∈ ((sitesOf S (Ty.fn [answerTy o j] (.list v.event))).filterMap
          fun (⟨aΓ, a⟩ : (Γ : List Ty) × DataSite Γ _) =>
          if h : (Ty.tuple [i, .tuple ens.capturedΓ, .tuple aΓ]).isData = true then
            some (⟨x, name, i, o, j, ens, aΓ, a, h⟩ : RequestShape v.event) else none),
        rq'.input = i ∧ (rq'.onAnswer.any : AnySite) ∈ S ∧
          ∀ s ∈ rq'.ensures.get?, s.2.any ∈ S := by
      intro name i o j ens hens rq' hrq'
      simp only [List.mem_filterMap] at hrq'
      obtain ⟨⟨aΓ, a⟩, ha, hrq'⟩ := hrq'
      split at hrq'
      · cases hrq'; exact ⟨rfl, mem_sitesOf.1 ha, hens⟩
      · cases hrq'
    split at hrq
    · rename_i hdq
      simp only at hdq; subst hdq
      obtain ⟨hi, hin⟩ := hmk _ _ _ _ .command (by intro s hs; cases hs) rq hrq
      exact ⟨rfl, hin, ⟨x, _⟩, hd, by simp [hi, DeclaredV.wireTypes, DeclaredV.types]⟩
    · rename_i hdq
      simp only at hdq; subst hdq
      obtain ⟨es, hes, hrq⟩ := List.mem_flatMap.1 hrq
      obtain ⟨hi, hin⟩ := hmk _ _ _ none (.query es) (by
        intro s hs; cases hs; exact mem_sitesOf.1 hes) rq hrq
      exact ⟨rfl, hin, ⟨x, _⟩, hd, by simp [hi, DeclaredV.wireTypes, DeclaredV.types]⟩
    · cases hrq
  · cases h

/-- Whether the expression is a built-in that builds a scenario or one of its steps, which no step of a service runs. -/
def ExprAt.scenarioPrim {G Γ : List Ty} {t : Ty} : Expr G Γ t → Bool
  | .prim p _ _ => p.scenarioPart
  | _ => false

end Tazuna.Ir
