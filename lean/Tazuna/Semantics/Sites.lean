import Tazuna.Semantics.TyPredicates
import Tazuna.Semantics.Uses

namespace Tazuna.Ir

variable {T : Program}

def sitesOf (sites : List (AnySite T)) (t : Ty) : List (SiteOf T t) :=
  byName (fun x => (T.info x.2.site).digest) ((structureFreeSites sites).filterMap fun ⟨Γ, u, s⟩ =>
      (Ty.same u t).map fun ⟨h⟩ => ⟨Γ, h ▸ s⟩)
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

theorem mem_sitesOf_self {sites : List (AnySite T)} {t : Ty} {f : Fun T t} (h : (⟨f.Γ, t, f.site⟩ : AnySite T) ∈ sites) :
    (⟨f.Γ, f.toStructureFreeSite⟩ : (Γ : List Ty) × StructureFreeSite T Γ t) ∈ sitesOf sites t :=
  mem_sitesOf.2 h

section
variable {T : Signatures}

inductive RequesterShape : List Ty → Type where
  | machine (name : String) (key : Ty) : RequesterShape [key]
  | reaction (name : String) : RequesterShape []
deriving DecidableEq

def RequesterShape.requester : {ks : List Ty} → RequesterShape ks → (Ty.tuple ks).den0 T → Requester T
  | _, .machine n k, (key, ()) => .machine n ⟨k, key⟩
  | _, .reaction n, () => .reaction n

def Ensures.capturedΓ {i o : Ty} : {j : Option Ty} → Ensures (SiteOf T) i o j → List Ty
  | _, .command => []
  | _, .query s => s.1

def Ensures.fn {i o : Ty} : {j : Option Ty} → (k : Ensures (SiteOf T) i o j) →
    (Ty.tuple k.capturedΓ).den0 T → Ensures (Fun T) i o j
  | _, .command, _ => .command
  | _, .query ⟨_, s⟩, env => .query (s.fn env)

/-- A kind of request to an external: a request is one at a payload and at what its functions captured. -/
structure ExternalKind (T : Signatures) (e : Ty) where
  handle : HandleName
  payload : Ty
  result : Ty
  rejection : Option Ty
  ensures : Ensures (SiteOf T) payload result rejection
  responseΓ : List Ty
  onResponse : StructureFreeSite T responseΓ (Ty.fn [responseTy result rejection] (.list e))
  structureFree : payload.isStructureFree T = true
deriving DecidableEq

abbrev ExternalKind.name {e : Ty} (sh : ExternalKind T e) : String := sh.handle.name

theorem ExternalKind.response_isStructureFree {e : Ty} (sh : ExternalKind T e) : (responseTy sh.result sh.rejection).isStructureFree T = true := by
  have h := sh.onResponse.ht
  simp only [Ty.isStructureFree_fn, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_true,
    Bool.and_eq_true] at h
  exact h.1

theorem Ensures.capturedΓ_cases {i o : Ty} {j : Option Ty} (k : Ensures (SiteOf T) i o j) :
    k.capturedΓ = [] ∨ ∃ s ∈ k.get?, k.capturedΓ = s.1 := by
  cases k with
  | command => exact .inl rfl
  | query s => exact .inr ⟨s, rfl, rfl⟩

theorem Ensures.capturedΓ_of_get? {i o : Ty} {j : Option Ty} {k : Ensures (SiteOf T) i o j}
    {s : (Γ : List Ty) × StructureFreeSite T Γ (Ty.fn [i, responseTy o j] .bool)} (h : k.get? = some s) : k.capturedΓ = s.1 := by
  cases k with
  | command => cases h
  | query f => cases h; rfl

abbrev ExternalKind.ensuresΓ {e : Ty} (sh : ExternalKind T e) : List Ty := sh.ensures.capturedΓ

def ExternalKind.fields {e : Ty} (sh : ExternalKind T e) : List Ty := [sh.payload, .tuple sh.ensuresΓ, .tuple sh.responseΓ]

theorem ExternalKind.hfields {e : Ty} (k : ExternalKind T e) : (Ty.tuple k.fields).isStructureFree T = true := by
  have hr := k.onResponse.site.hΓ
  have he : (Ty.tuple k.ensures.capturedΓ).isStructureFree T = true := by
    rcases k.ensures.capturedΓ_cases with h | ⟨s, -, h⟩ <;> rw [h]
    · simp
    · exact s.2.site.hΓ
  simp only [Ty.isStructureFree_tuple] at hr he
  simp [ExternalKind.fields, k.structureFree, hr, he]

def ExternalKind.request {e : Ty} (k : ExternalKind T e) (x : (Ty.tuple k.fields).den0 T) : ExternalRequestV T e where
  handle := k.handle
  payload := k.payload
  result := k.result
  rejection := k.rejection
  value := x.1
  ensures := k.ensures.fn x.2.1
  onResponse := k.onResponse.fn x.2.2.1
  structureFree := k.structureFree

theorem SiteOf.eq_of_fn {t : Ty} {s s' : SiteOf T t} {env : (Ty.tuple s.1).den0 T} {env' : (Ty.tuple s'.1).den0 T}
    (h : s.2.fn env = s'.2.fn env') : s = s' :=
  congrArg (fun f : Fun T t => (⟨f.Γ, f.toStructureFreeSite⟩ : SiteOf T t)) h

theorem ExternalKind.eq_of_request {e : Ty} {k k' : ExternalKind T e} {x : (Ty.tuple k.fields).den0 T}
    {x' : (Ty.tuple k'.fields).den0 T} (h : k.request x = k'.request x') : k = k' := by
  obtain ⟨n, i, o, j, ens, Γ, s, hi⟩ := k
  obtain ⟨n', i', o', j', ens', Γ', s', hi'⟩ := k'
  simp only [ExternalKind.request, ExternalRequestV.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, -, he, hs⟩ := h
  cases SiteOf.eq_of_fn (s := ⟨_, s⟩) (s' := ⟨_, s'⟩) (eq_of_heq hs)
  cases ens with
  | command => cases ens'; rfl
  | query f => cases ens' with
    | query f' => cases SiteOf.eq_of_fn (Ensures.query.inj (eq_of_heq he)); rfl

/-- A kind of request that runs an own command or own query of the service. -/
inductive OwnKind (T : Signatures) (e : Ty) where
  | command (handle : HandleName) (payload rejection : Ty) (onResponse : SiteOf T (Ty.fn [Ty.result Ty.nil rejection] (.list e)))
      (comparable : payload.comparable T = true)
  | query (handle : HandleName) (payload result : Ty) (onResponse : SiteOf T (Ty.fn [result] (.list e)))
      (comparable : payload.comparable T = true)
deriving DecidableEq

def OwnKind.handle {e : Ty} : OwnKind T e → HandleName
  | .command n .. | .query n .. => n

def OwnKind.payload {e : Ty} : OwnKind T e → Ty
  | .command _ i .. | .query _ i .. => i

def OwnKind.site {e : Ty} : OwnKind T e → AnySite T
  | .command _ _ _ s _ | .query _ _ _ s _ => s.2.any

def OwnKind.fields {e : Ty} (k : OwnKind T e) : List Ty := [k.payload, .tuple k.site.Γ]

theorem OwnKind.comparable_payload {e : Ty} : (k : OwnKind T e) → k.payload.comparable T = true
  | .command _ _ _ _ h | .query _ _ _ _ h => h

theorem OwnKind.hfields {e : Ty} (k : OwnKind T e) : (Ty.tuple k.fields).isStructureFree T = true := by
  have hr := k.site.site.hΓ
  simp only [Ty.isStructureFree_tuple] at hr
  simp [OwnKind.fields, Ty.isStructureFree_of_comparable _ k.comparable_payload, hr]

def OwnKind.request {e : Ty} : (k : OwnKind T e) → (Ty.tuple k.fields).den0 T → OwnRequestV T e
  | .command n i j s h, (x, env, ()) => .command n i j x (s.2.fn env) h
  | .query n i o s h, (x, env, ()) => .query n i o x (s.2.fn env) h

/-- The types a step meets in running a request of the kind: what its response is read from, and what the site captured. -/
def OwnKind.stepTys {e : Ty} (k : OwnKind T e) : List Ty :=
  match k with
  | .command _ _ j _ _ => [Ty.nil, Ty.result Ty.nil j, .tuple k.site.Γ]
  | .query .. => [.tuple k.site.Γ]

/-- A kind of request the service makes. A request of the kind is coded by the constructor at the kind's place among
those of its event type, whose fields are the payload and what each function captured. -/
inductive RequestKind (T : Signatures) (e : Ty) where
  | external (k : ExternalKind T e)
  | own (k : OwnKind T e)
deriving DecidableEq

def RequestKind.fields {e : Ty} : RequestKind T e → List Ty
  | .external k => k.fields
  | .own k => k.fields

theorem RequestKind.hfields {e : Ty} : (k : RequestKind T e) → (Ty.tuple k.fields).isStructureFree T = true
  | .external k => k.hfields
  | .own k => k.hfields

def RequestKind.handle {e : Ty} : RequestKind T e → HandleName
  | .external k => k.handle
  | .own k => k.handle

def RequestKind.request {e : Ty} : (k : RequestKind T e) → (Ty.tuple k.fields).den0 T → RequestV T e
  | .external k, x => .external (k.request x)
  | .own k, x => .own (k.request x)

structure ExternalShape (T : Signatures) (e : Ty) extends ExternalKind T e where
  external : String
deriving DecidableEq

structure PendingShape (T : Signatures) (e : Ty) extends ExternalShape T e where
  ks : List Ty
  requester : RequesterShape ks
  hks : (Ty.tuple ks).isStructureFree T = true
deriving DecidableEq

def PendingShape.fields {e : Ty} (sh : PendingShape T e) : List Ty := .tuple sh.ks :: sh.toExternalKind.fields

theorem PendingShape.hStructureFree {e : Ty} (sh : PendingShape T e) : (Ty.tuple sh.fields).isStructureFree T = true := by
  have h1 := sh.hks; have h2 := sh.hfields
  simp only [PendingShape.fields, ExternalKind.fields, Ty.isStructureFree_tuple, Ty.isStructureFrees_cons,
    Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

def PendingShape.pending {e : Ty} (sh : PendingShape T e) (id : Nat) (x : Ty.dens T sh.fields) : Step.Pending T e :=
  let y := Ty.down (.tuple sh.fields) sh.hStructureFree x
  ⟨id, sh.requester.requester y.1, sh.external, sh.toExternalKind.request y.2⟩

end

def requesterShapes {O N : Type} (v : ServiceIn T O N) : List ((ks : List Ty) × RequesterShape ks × List (AnySite T)) :=
  let S := T.code.reached sitesC
  v.machines.map (fun m => ⟨[m.key], .machine m.name m.key, m.entry.row S⟩) ++
    v.reactions.map fun x => ⟨[], .reaction x.name, x.react.row S⟩

def externalShapesAt (declared : List (String × (ExternalDeclaredV T))) (e : Ty) (sites : List (AnySite T)) : List (ExternalShape T e) :=
  declared.flatMap fun (x, d) =>
    let mk (name : HandleName) (i o : Ty) (j : Option Ty) (ens : Ensures (SiteOf T) i o j) :
        List (ExternalShape T e) :=
      (sitesOf sites (Ty.fn [responseTy o j] (.list e))).filterMap fun ⟨aΓ, a⟩ =>
        if h : i.isStructureFree T = true then
          some ⟨⟨name, i, o, j, ens, aΓ, a, h⟩, x⟩
        else none
    match d with
    | .externalCommand n i o j _ => mk n i o (some j) .command
    | .externalQuery n i o _ _ => (sitesOf sites (Ty.fn [i, o] .bool)).flatMap fun s => mk n i o none (.query s)
    | _ => []
def externalShapes {O N : Type} (v : ServiceIn T O N) (sites : List (AnySite T)) : List (ExternalShape T v.event) :=
  externalShapesAt v.declared v.event sites

def allShapes {O N : Type} (v : ServiceIn T O N) : List (PendingShape T v.event) :=
  (requesterShapes v).flatMap fun ⟨ks, snd, sites⟩ =>
    if h : (Ty.tuple ks).isStructureFree T = true then (externalShapes v sites).map fun r => { r with ks, requester := snd, hks := h }
    else []

def shapes {O N : Type} (v : ServiceIn T O N) : List (PendingShape T v.event) :=
  dedupBy (· == ·) (allShapes v)
theorem allShapes_of_mem {O N : Type} {v : ServiceIn T O N} {sh : PendingShape T v.event} (h : sh ∈ shapes v) : sh ∈ allShapes v :=
  mem_of_mem_dedupBy _ _ h

/-- The pending declaration's variants from index `k` on: one per request shape, its fields the shape's, named by its
index and handle (`indexedName`), so that the names and atoms are distinct as every declaration's are
(`TypeDecl.Distinct`). The semantics reads a pending entry as a value of these variants (`pendingOf`), the SMT layout as
a constructor of the same index. -/
def pendingAlts {e : Ty} (k : Nat) : List (PendingShape T e) → List (Alt Ty)
  | [] => []
  | sh :: shs => ⟨indexedName k sh.name, Fields.positional sh.fields⟩ :: pendingAlts (k + 1) shs

def pendingDeclOf {e : Ty} (shs : List (PendingShape T e)) : TypeDecl :=
  { params := [], variants := pendingAlts 0 shs }

section
variable {e : Ty}

theorem pendingAlts_eq (k : Nat) (shs : List (PendingShape T e)) :
    pendingAlts k shs = shs.mapIdx fun i sh => ⟨indexedName (k + i) sh.name, Fields.positional sh.fields⟩ := by
  induction shs generalizing k with
  | nil => rfl
  | cons sh shs ih => simp only [pendingAlts, ih, List.mapIdx_cons, Nat.add_zero]; congr 2; funext i sh; congr 2; omega

theorem mem_pendingAlts {k : Nat} {shs : List (PendingShape T e)} {a : Alt Ty} (h : a ∈ pendingAlts k shs) :
    ∃ sh ∈ shs, a = ⟨a.name, Fields.positional sh.fields⟩ := by
  rw [pendingAlts_eq] at h
  obtain ⟨_, sh, hsh, rfl⟩ := mem_mapIdx' h
  exact ⟨sh, hsh, rfl⟩

theorem mem_pendingAlts_tys {k : Nat} {shs : List (PendingShape T e)} {a : Alt Ty} (h : a ∈ pendingAlts k shs) :
    ∃ sh ∈ shs, a.tys = sh.fields := by
  obtain ⟨sh, hsh, e⟩ := mem_pendingAlts h
  refine ⟨sh, hsh, ?_⟩
  rw [e]; simp [Alt.tys, Fields.positional, Function.comp_def]

theorem exists_pendingAlts {k : Nat} {shs : List (PendingShape T e)} {sh : PendingShape T e} (h : sh ∈ shs) :
    ∃ a ∈ pendingAlts k shs, a.tys = sh.fields := by
  induction shs generalizing k with
  | nil => cases h
  | cons s shs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, by simp [Alt.tys, Fields.positional, Function.comp_def]⟩
    · obtain ⟨a, ha, e⟩ := ih (k := k + 1) h
      exact ⟨a, List.mem_cons_of_mem _ ha, e⟩

theorem pendingDeclOf_within {shs : List (PendingShape T e)} {n : DeclaredName → Bool}
    (h : ∀ sh ∈ shs, ∀ t ∈ sh.fields, t.within n = true) : (pendingDeclOf shs).within n = true := by
  simp only [TypeDecl.within, List.all_eq_true]
  intro a ha f hf
  obtain ⟨sh, hsh, he⟩ := mem_pendingAlts (by simpa [pendingDeclOf] using ha)
  rw [he] at hf
  simp only [Fields.positional, List.mem_map] at hf
  obtain ⟨t, ht, rfl⟩ := hf
  exact h sh hsh t ht

theorem pendingDeclOf_params {shs : List (PendingShape T e)}
    (h : ∀ sh ∈ shs, ∀ t ∈ sh.fields, t.paramsBelow 0 = true) : (pendingDeclOf shs).paramsBelow = true := by
  simp only [TypeDecl.paramsBelow, List.all_eq_true]
  intro a ha f hf
  obtain ⟨sh, hsh, he⟩ := mem_pendingAlts (by simpa [pendingDeclOf] using ha)
  rw [he] at hf
  simp only [Fields.positional, List.mem_map] at hf
  obtain ⟨t, ht, rfl⟩ := hf
  exact h sh hsh t ht

theorem pendingDeclOf_distinct (shs : List (PendingShape T e)) : (pendingDeclOf shs).Distinct := by
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · rw [pendingDeclOf, pendingAlts_eq, map_mapIdx']
    exact nodup_mapIdx (fun _ _ _ _ h => by have := indexedName_inj h; omega) _
  · rw [pendingDeclOf, pendingAlts_eq, map_mapIdx']
    exact nodup_mapIdx (fun _ _ _ _ h => by have := atom_indexedName_inj h; omega) _
  · obtain ⟨sh, -, hf⟩ := mem_pendingAlts ha
    have : a.labels = List.replicate sh.fields.length none := by
      rw [hf]; simp [Alt.labels, Fields.positional, Function.comp_def, List.map_const']
    rw [this, wireKeys_none]
    exact List.Pairwise.map _ (fun _ _ hab he => hab (toString_inj he)) List.nodup_range

end

/-- The service's pending-request type, one variant per request shape. The engine declares it, one declaration per
service, under a name no spec's type has. -/
def pendingDecl {e : Ty} {n : DeclaredName → Bool} (fresh : n .pending = false) (shs : List (PendingShape T e))
    (h : ∀ sh ∈ shs, ∀ t ∈ sh.fields, t.within n = true) (hg : ∀ sh ∈ shs, ∀ t ∈ sh.fields, t.paramsBelow 0 = true) :
    CheckedDecl n :=
  { name := .pending, decl := pendingDeclOf shs, fresh, distinct := pendingDeclOf_distinct _
    params := pendingDeclOf_params hg, within := pendingDeclOf_within h }

/-- Its meaning is read in the table the service's layout reads, which holds the service's `pendingDecl`; the semantics
reads the entries' variants as `Ty.alts T (pendingAlts 0 (shapes v))` (`pendingOf`). -/
def pendingEntry : Ty := .adt (.declared .pending) []

def pendingTable : Ty := .table (.dsl .fresh []) pendingEntry

/-- The types the service's pending entries hold: each request shape's fields. -/
def pendingTys {O N : Type} (v : ServiceIn T O N) : List Ty := (shapes v).flatMap PendingShape.fields

def pendingOf {e : Ty} : {k : Nat} → (shs : List (PendingShape T e)) → Nat → Ty.alts T (pendingAlts k shs) →
    Step.Pending T e
  | _, sh :: _, id, .inl x => sh.pending id (Fields.toPositional x)
  | _, _ :: shs, id, .inr y => pendingOf shs id y

theorem pendingOf_id {e : Ty} : {k : Nat} → (shs : List (PendingShape T e)) → (id : Nat) →
    (x : Ty.alts T (pendingAlts k shs)) →
    (pendingOf shs id x).id = id
  | _, _ :: _, _, .inl _ => rfl
  | _, _ :: shs, id, .inr y => pendingOf_id shs id y

section
variable {e : Ty}

def pendingInj : {k : Nat} → (shs : List (PendingShape T e)) → (j : Nat) → {sh : PendingShape T e} → shs[j]? = some sh →
    Ty.dens T sh.fields → Ty.alts T (pendingAlts k shs)
  | _, _ :: _, 0, _, h, fx => .inl (Fields.ofPositional ((Option.some.inj h).symm ▸ fx))
  | _, _ :: shs, j + 1, _, h, fx => .inr (pendingInj shs j h fx)

theorem pendingOf_inj (id : Nat) : {k : Nat} → (shs : List (PendingShape T e)) → (j : Nat) → {sh : PendingShape T e} →
    (h : shs[j]? = some sh) → (fx : Ty.dens T sh.fields) →
    pendingOf shs id (pendingInj (k := k) shs j h fx) = sh.pending id fx
  | _, s :: _, 0, sh, h, fx => by
    obtain rfl : s = sh := Option.some.inj h
    simp [pendingOf, pendingInj]
  | _, _ :: shs, j + 1, _, h, fx => pendingOf_inj id shs j h fx

end

def AtShapes {e : Ty} (shs : List (PendingShape T e)) (p : Step.Pending T e) : Prop :=
  ∃ x : Ty.alts T (pendingAlts 0 shs), pendingOf shs p.id x = p

theorem pendingOf_mem {e : Ty} : {k : Nat} → (shs : List (PendingShape T e)) → (id : Nat) →
    (y : Ty.alts T (pendingAlts k shs)) →
    ∃ sh ∈ shs, ∃ fx, pendingOf shs id y = sh.pending id fx
  | _, sh :: _, id, .inl fx => ⟨sh, List.mem_cons_self, fx, rfl⟩
  | _, _ :: shs, id, .inr y => by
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
    have hmk : ∀ (name : HandleName) (i o : Ty) (j : Option Ty) (ens : Ensures (SiteOf T) i o j),
        (∀ s ∈ ens.get?, s.2.any ∈ S) → ∀ rq' ∈ ((sitesOf S (Ty.fn [responseTy o j] (.list v.event))).filterMap
          fun (⟨aΓ, a⟩ : (Γ : List Ty) × StructureFreeSite T Γ _) =>
          if h : i.isStructureFree T = true then
            some (⟨⟨name, i, o, j, ens, aΓ, a, h⟩, x⟩ : ExternalShape T v.event) else none),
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
