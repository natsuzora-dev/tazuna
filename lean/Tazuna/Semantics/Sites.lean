import Tazuna.Semantics.Uses

namespace Tazuna.Ir

variable {T : List TypeDecl}

def sitesOf (sites : List (AnySite T)) (t : Ty) : List ((Γ : List Ty) × StructureFreeSite T Γ t) :=
  byName (·.2.site.digest) ((structureFreeSites sites).filterMap fun ⟨Γ, u, s⟩ => (Ty.same u t).map fun ⟨h⟩ => ⟨Γ, h ▸ s⟩)

/-- `sitesOf`, each type read by `p` (`structureFreeSitesWith`). -/
def sitesOfWith (p : Ty → Bool) (hp : p = Ty.isStructureFree T) (sites : List (AnySite T)) (t : Ty) :
    List ((Γ : List Ty) × StructureFreeSite T Γ t) :=
  byName (·.2.site.digest) ((structureFreeSitesWith p hp sites).filterMap fun ⟨Γ, u, s⟩ =>
    (Ty.same u t).map fun ⟨h⟩ => ⟨Γ, h ▸ s⟩)

theorem sitesOfWith_eq {p : Ty → Bool} (hp : p = Ty.isStructureFree T) (sites : List (AnySite T)) (t : Ty) :
    sitesOfWith p hp sites t = sitesOf sites t := by
  subst hp; rfl

/-- `sitesOf`, each type read from the table's facts `F`. -/
abbrev sitesOfBy (F : DeclFacts T) : List (AnySite T) → (t : Ty) → List ((Γ : List Ty) × StructureFreeSite T Γ t) :=
  sitesOfWith (Ty.isStructureFreeBy F) (Ty.isStructureFreeBy_funext F)

theorem sitesOfBy_eq (F : DeclFacts T) (sites : List (AnySite T)) (t : Ty) : sitesOfBy F sites t = sitesOf sites t :=
  sitesOfWith_eq _ sites t

theorem mem_sitesOf {sites : List (AnySite T)} {t : Ty} {x : (Γ : List Ty) × StructureFreeSite T Γ t} :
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
      exact mem_structureFreeSites.1 hm
  · intro h
    exact ⟨⟨Γ, t, s⟩, mem_structureFreeSites.2 h, by simp [Ty_same_rfl]⟩

theorem mem_sitesOf_self {sites : List (AnySite T)} {t : Ty} {f : Fun T t} (h : (⟨f.Γ, t, f.source⟩ : AnySite T) ∈ sites) :
    (⟨f.Γ, f.toStructureFreeSite⟩ : (Γ : List Ty) × StructureFreeSite T Γ t) ∈ sitesOf sites t :=
  mem_sitesOf.2 h

inductive RequesterShape : List Ty → Type where
  | machine (name : String) (key : Ty) : RequesterShape [key]
  | reaction (name : String) : RequesterShape []

def RequesterShape.requester : {ks : List Ty} → RequesterShape ks → (Ty.tuple ks).den0 T → Requester T
  | _, .machine n k, (key, ()) => .machine n ⟨k, key⟩
  | _, .reaction n, () => .reaction n

def Ensures.capturedΓ {i o : Ty} : {j : Option Ty} → Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j → List Ty
  | _, .command => []
  | _, .query s => s.1

def Ensures.fn {i o : Ty} : {j : Option Ty} → (k : Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j) →
    (Ty.tuple k.capturedΓ).den0 T → Ensures (Fun T) i o j
  | _, .command, _ => .command
  | _, .query ⟨_, s⟩, env => .query (s.fn env)

structure ExternalShape (T : List TypeDecl) (e : Ty) where
  external : String
  handle : HandleName
  payload : Ty
  result : Ty
  rejection : Option Ty
  ensures : Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) payload result rejection
  responseΓ : List Ty
  onResponse : StructureFreeSite T responseΓ (Ty.fn [responseTy result rejection] (.list e))
  hfields : (Ty.tuple [payload, .tuple ensures.capturedΓ, .tuple responseΓ]).isStructureFree T = true

abbrev ExternalShape.name {e : Ty} (sh : ExternalShape T e) : String := sh.handle.name

theorem ExternalShape.response_isStructureFree {e : Ty} (sh : ExternalShape T e) : (responseTy sh.result sh.rejection).isStructureFree T = true := by
  have h := sh.onResponse.ht
  simp only [Ty.isStructureFree_fn, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_true,
    Bool.and_eq_true] at h
  exact h.1

theorem Ensures.capturedΓ_cases {i o : Ty} {j : Option Ty} (k : Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j) :
    k.capturedΓ = [] ∨ ∃ s ∈ k.get?, k.capturedΓ = s.1 := by
  cases k with
  | command => exact .inl rfl
  | query s => exact .inr ⟨s, rfl, rfl⟩

theorem Ensures.capturedΓ_of_get? {i o : Ty} {j : Option Ty} {k : Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j}
    {s : (Γ : List Ty) × StructureFreeSite T Γ (Ty.fn [i, responseTy o j] .bool)} (h : k.get? = some s) : k.capturedΓ = s.1 := by
  cases k with
  | command => cases h
  | query f => cases h; rfl

abbrev ExternalShape.ensuresΓ {e : Ty} (sh : ExternalShape T e) : List Ty := sh.ensures.capturedΓ

def ExternalShape.fields {e : Ty} (sh : ExternalShape T e) : List Ty := [sh.payload, .tuple sh.ensuresΓ, .tuple sh.responseΓ]

structure PendingShape (T : List TypeDecl) (e : Ty) extends ExternalShape T e where
  ks : List Ty
  requester : RequesterShape ks
  hks : (Ty.tuple ks).isStructureFree T = true

def PendingShape.fields {e : Ty} (sh : PendingShape T e) : List Ty := .tuple sh.ks :: sh.toExternalShape.fields

def PendingShape.alt {e : Ty} (sh : PendingShape T e) : Alt Ty := ⟨sh.name, Fields.positional sh.fields⟩

theorem PendingShape.hStructureFree {e : Ty} (sh : PendingShape T e) : (Ty.tuple sh.fields).isStructureFree T = true := by
  have h1 := sh.hks; have h2 := sh.hfields
  simp only [PendingShape.fields, ExternalShape.fields, Ty.isStructureFree_tuple, Ty.isStructureFrees_cons,
    Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

def PendingShape.pending {e : Ty} (sh : PendingShape T e) (id : Nat) (x : Ty.dens T sh.fields) : Step.Pending T e :=
  let y := Ty.down (.tuple sh.fields) sh.hStructureFree x
  ⟨id, sh.requester.requester y.1, sh.external,
    { handle := sh.handle, payload := sh.payload, result := sh.result, rejection := sh.rejection, value := y.2.1,
      ensures := sh.ensures.fn y.2.2.1, onResponse := sh.onResponse.fn y.2.2.2.1 }⟩


def requesterShapes {O N : Type} (v : ServiceIn T O N) : List ((ks : List Ty) × RequesterShape ks × List (AnySite T)) :=
  v.machines.map (fun m => ⟨[m.key], .machine m.name m.key, m.entry.uses sitesC⟩) ++
    v.reactions.map fun x => ⟨[], .reaction x.name, x.react.uses sitesC⟩

def externalShapesAt (declared : List (String × (ExternalDeclaredV T))) (e : Ty) (sites : List (AnySite T)) : List (ExternalShape T e) :=
  declared.flatMap fun (x, d) =>
    let mk (name : HandleName) (i o : Ty) (j : Option Ty) (ens : Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j) :
        List (ExternalShape T e) :=
      (sitesOf sites (Ty.fn [responseTy o j] (.list e))).filterMap fun ⟨aΓ, a⟩ =>
        if h : (Ty.tuple [i, .tuple ens.capturedΓ, .tuple aΓ]).isStructureFree T = true then
          some ⟨x, name, i, o, j, ens, aΓ, a, h⟩
        else none
    match d with
    | .externalCommand n i o j _ => mk n i o (some j) .command
    | .externalQuery n i o _ _ => (sitesOf sites (Ty.fn [i, o] .bool)).flatMap fun s => mk n i o none (.query s)
    | _ => []

/-- `externalShapesAt`, each type read by `p` (`structureFreeSitesWith`). -/
def externalShapesAtWith (p : Ty → Bool) (hp : p = Ty.isStructureFree T) (declared : List (String × (ExternalDeclaredV T))) (e : Ty) (sites : List (AnySite T)) :
    List (ExternalShape T e) :=
  declared.flatMap fun (x, d) =>
    let mk (name : HandleName) (i o : Ty) (j : Option Ty) (ens : Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j) :
        List (ExternalShape T e) :=
      (sitesOfWith p hp sites (Ty.fn [responseTy o j] (.list e))).filterMap fun ⟨aΓ, a⟩ =>
        if h : p (Ty.tuple [i, .tuple ens.capturedΓ, .tuple aΓ]) = true then
          some ⟨x, name, i, o, j, ens, aΓ, a, hp ▸ h⟩
        else none
    match d with
    | .externalCommand n i o j _ => mk n i o (some j) .command
    | .externalQuery n i o _ _ => (sitesOfWith p hp sites (Ty.fn [i, o] .bool)).flatMap fun s => mk n i o none (.query s)
    | _ => []

theorem externalShapesAtWith_eq {p : Ty → Bool} (hp : p = Ty.isStructureFree T)
    (declared : List (String × (ExternalDeclaredV T))) (e : Ty) (sites : List (AnySite T)) :
    externalShapesAtWith p hp declared e sites = externalShapesAt declared e sites := by
  subst hp; rfl

abbrev externalShapesAtBy (F : DeclFacts T) :
    List (String × (ExternalDeclaredV T)) → (e : Ty) → List (AnySite T) → List (ExternalShape T e) :=
  externalShapesAtWith (Ty.isStructureFreeBy F) (Ty.isStructureFreeBy_funext F)

theorem externalShapesAtBy_eq (F : DeclFacts T) (declared : List (String × (ExternalDeclaredV T))) (e : Ty)
    (sites : List (AnySite T)) : externalShapesAtBy F declared e sites = externalShapesAt declared e sites :=
  externalShapesAtWith_eq _ declared e sites

def externalShapes {O N : Type} (v : ServiceIn T O N) (sites : List (AnySite T)) : List (ExternalShape T v.event) :=
  externalShapesAt v.declared v.event sites

def allShapes {O N : Type} (v : ServiceIn T O N) : List (PendingShape T v.event) :=
  (requesterShapes v).flatMap fun ⟨ks, snd, sites⟩ =>
    if h : (Ty.tuple ks).isStructureFree T = true then (externalShapes v sites).map fun r => { r with ks, requester := snd, hks := h }
    else []

/-- `allShapes`, each type read by `p` (`structureFreeSitesWith`). -/
def allShapesWith {O N : Type} (p : Ty → Bool) (hp : p = Ty.isStructureFree T) (v : ServiceIn T O N) :
    List (PendingShape T v.event) :=
  (requesterShapes v).flatMap fun ⟨ks, snd, sites⟩ =>
    if h : p (Ty.tuple ks) = true then
      (externalShapesAtWith p hp v.declared v.event sites).map fun r => { r with ks, requester := snd, hks := hp ▸ h }
    else []

theorem allShapesWith_eq {O N : Type} {p : Ty → Bool} (hp : p = Ty.isStructureFree T) (v : ServiceIn T O N) :
    allShapesWith p hp v = allShapes v := by
  subst hp; rfl

def RequesterShape.key : {ks : List Ty} → RequesterShape ks → String × Option Ty
  | _, .machine n k => (n, some k)
  | _, .reaction n => (n, none)

structure ShapeKey where
  requester : String × Option Ty
  external : String
  name : HandleName
  payload : Ty
  result : Ty
  rejection : Option Ty
  ensures : Option (SiteId × List Ty)
  response : SiteId × List Ty
deriving DecidableEq

def PendingShape.key {e : Ty} (sh : PendingShape T e) : ShapeKey :=
  ⟨sh.requester.key, sh.external, sh.handle, sh.payload, sh.result, sh.rejection,
    sh.ensures.get?.map (fun s => (s.2.site, s.1)), (sh.onResponse.site, sh.responseΓ)⟩

def shapes {O N : Type} (v : ServiceIn T O N) : List (PendingShape T v.event) :=
  dedupBy (fun a b => decide (a.key = b.key)) (allShapes v)

/-- `shapes`, each type read from the table's facts `F`. -/
def shapesBy {O N : Type} (F : DeclFacts T) (v : ServiceIn T O N) : List (PendingShape T v.event) :=
  dedupBy (fun a b => decide (a.key = b.key)) (allShapesWith (Ty.isStructureFreeBy F) (Ty.isStructureFreeBy_funext F) v)

theorem shapesBy_eq {O N : Type} (F : DeclFacts T) (v : ServiceIn T O N) : shapesBy F v = shapes v := by
  rw [shapesBy, allShapesWith_eq]; rfl

theorem allShapes_of_mem {O N : Type} {v : ServiceIn T O N} {sh : PendingShape T v.event} (h : sh ∈ shapes v) : sh ∈ allShapes v :=
  mem_of_mem_dedupBy _ _ h

/-- The pending-request type of the service named `name` with the request shapes `shs`. -/
def pendingDeclOf {e : Ty} (name : String) (shs : List (PendingShape T e)) : TypeDecl :=
  { name := s!"{name}.PendingEntry", params := [], variants := shs.map PendingShape.alt }

/-- The service's pending-request type, one variant per request shape. The engine declares it, one declaration per
service after the spec's declarations, as rustc declares each closure's type: no spec names it. -/
def pendingDecl {O N : Type} (v : ServiceIn T O N) : TypeDecl := pendingDeclOf v.name (shapes v)

/-- The type of a service's pending entries: the declaration at index `T.length`, the service's `pendingDecl` in the
table its layout reads (`T ++ [pendingDecl v]`). Its meaning is read there; the semantics reads the entries' variants
as `Ty.alts T ((shapes v).map PendingShape.alt)` (`pendingOf`). -/
def pendingEntry (T : List TypeDecl) : Ty := .adt T.length []

def pendingTable (T : List TypeDecl) : Ty := .table (.dsl .fresh []) (pendingEntry T)

/-- The types the service's pending entries hold: each request shape's fields. -/
def pendingTys {O N : Type} (v : ServiceIn T O N) : List Ty := (shapes v).flatMap PendingShape.fields

def pendingOf {e : Ty} : (shs : List (PendingShape T e)) → Nat → Ty.alts T (shs.map PendingShape.alt) → Step.Pending T e
  | sh :: _, id, .inl x => sh.pending id (Fields.toPositional x)
  | _ :: shs, id, .inr y => pendingOf shs id y

theorem pendingOf_id {e : Ty} : (shs : List (PendingShape T e)) → (id : Nat) → (x : Ty.alts T (shs.map PendingShape.alt)) →
    (pendingOf shs id x).id = id
  | _ :: _, _, .inl _ => rfl
  | _ :: shs, id, .inr y => pendingOf_id shs id y

section
variable {e : Ty}

def pendingInj : (shs : List (PendingShape T e)) → (j : Nat) → {sh : PendingShape T e} → shs[j]? = some sh →
    Ty.dens T sh.fields → Ty.alts T (shs.map PendingShape.alt)
  | _ :: _, 0, _, h, fx => .inl (Fields.ofPositional ((Option.some.inj h).symm ▸ fx))
  | _ :: shs, j + 1, _, h, fx => .inr (pendingInj shs j h fx)

theorem pendingOf_inj (id : Nat) : (shs : List (PendingShape T e)) → (j : Nat) → {sh : PendingShape T e} →
    (h : shs[j]? = some sh) → (fx : Ty.dens T sh.fields) → pendingOf shs id (pendingInj shs j h fx) = sh.pending id fx
  | s :: _, 0, sh, h, fx => by
    obtain rfl : s = sh := Option.some.inj h
    simp [pendingOf, pendingInj]
  | _ :: shs, j + 1, _, h, fx => pendingOf_inj id shs j h fx

end

def AtShapes {e : Ty} (shs : List (PendingShape T e)) (p : Step.Pending T e) : Prop :=
  ∃ x, pendingOf shs p.id x = p

theorem pendingOf_mem {e : Ty} : (shs : List (PendingShape T e)) → (id : Nat) → (y : Ty.alts T (shs.map PendingShape.alt)) →
    ∃ sh ∈ shs, ∃ fx, pendingOf shs id y = sh.pending id fx
  | sh :: _, id, .inl fx => ⟨sh, List.mem_cons_self, fx, rfl⟩
  | _ :: shs, id, .inr y => by
    obtain ⟨sh, hm, fx, h⟩ := pendingOf_mem shs id y
    exact ⟨sh, List.mem_cons_of_mem _ hm, fx, h⟩

def PendingShape.InSites {e : Ty} (P : List (AnySite T)) (sh : PendingShape T e) : Prop :=
  sh.onResponse.any ∈ P ∧ ∀ s ∈ sh.ensures.get?, s.2.any ∈ P

theorem shapes_from {O N : Type} {v : ServiceIn T O N} {sh : PendingShape T v.event} (h : sh ∈ allShapes v) :
    ∃ x ∈ requesterShapes v, sh.ks = x.1 ∧ sh.InSites x.2.2 ∧ ∃ xd ∈ v.declared, sh.payload ∈ xd.2.wireTypes := by
  simp only [allShapes, List.mem_flatMap] at h
  obtain ⟨⟨ks, snd, S⟩, hS, h⟩ := h
  refine ⟨⟨ks, snd, S⟩, hS, ?_⟩
  split at h
  · simp only [List.mem_map] at h
    obtain ⟨rq, hrq, rfl⟩ := h
    simp only [externalShapes, externalShapesAt, List.mem_flatMap] at hrq
    obtain ⟨⟨x, d⟩, hd, hrq⟩ := hrq
    have hmk : ∀ (name : HandleName) (i o : Ty) (j : Option Ty) (ens : Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j),
        (∀ s ∈ ens.get?, s.2.any ∈ S) → ∀ rq' ∈ ((sitesOf S (Ty.fn [responseTy o j] (.list v.event))).filterMap
          fun (⟨aΓ, a⟩ : (Γ : List Ty) × StructureFreeSite T Γ _) =>
          if h : (Ty.tuple [i, .tuple ens.capturedΓ, .tuple aΓ]).isStructureFree T = true then
            some (⟨x, name, i, o, j, ens, aΓ, a, h⟩ : ExternalShape T v.event) else none),
        rq'.payload = i ∧ (rq'.onResponse.any : AnySite T) ∈ S ∧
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

end Tazuna.Ir
