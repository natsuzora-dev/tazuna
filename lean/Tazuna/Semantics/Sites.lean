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

inductive RequesterShape (T : Signatures) where
  | machine (name : String) (key : Ty) (key_isStructureFree : key.isStructureFree T = true)
  | reaction (name : String)
deriving DecidableEq

def RequesterShape.fields : RequesterShape T → List Ty
  | .machine _ k _ => [k]
  | .reaction _ => []

theorem RequesterShape.fields_isStructureFree : (r : RequesterShape T) → (Ty.tuple r.fields).isStructureFree T = true
  | .machine _ _ h => by simp [fields, h]
  | .reaction _ => by simp [fields]

def RequesterShape.requester : (r : RequesterShape T) → (Ty.tuple r.fields).den0 T → Requester T
  | .machine n k _, (key, ()) => .machine n ⟨k, key⟩
  | .reaction n, () => .reaction n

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
  onResponse : SiteOf T (Ty.fn [responseTy result rejection] (.list e))
  payload_isStructureFree : payload.isStructureFree T = true
deriving DecidableEq

abbrev ExternalKind.name {e : Ty} (k : ExternalKind T e) : String := k.handle.name

theorem ExternalKind.response_isStructureFree {e : Ty} (k : ExternalKind T e) : (responseTy k.result k.rejection).isStructureFree T = true := by
  have h := k.onResponse.2.ht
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

abbrev ExternalKind.ensuresΓ {e : Ty} (k : ExternalKind T e) : List Ty := k.ensures.capturedΓ

abbrev ExternalKind.responseΓ {e : Ty} (k : ExternalKind T e) : List Ty := k.onResponse.1

def ExternalKind.fields {e : Ty} (k : ExternalKind T e) : List Ty := [k.payload, .tuple k.ensuresΓ, .tuple k.responseΓ]

theorem ExternalKind.fields_isStructureFree {e : Ty} (k : ExternalKind T e) : (Ty.tuple k.fields).isStructureFree T = true := by
  have hr := k.onResponse.2.site.hΓ
  have he : (Ty.tuple k.ensures.capturedΓ).isStructureFree T = true := by
    rcases k.ensures.capturedΓ_cases with h | ⟨s, -, h⟩ <;> rw [h]
    · simp
    · exact s.2.site.hΓ
  simp only [Ty.isStructureFree_tuple] at hr he
  simp [ExternalKind.fields, k.payload_isStructureFree, hr, he]

def ExternalKind.request {e : Ty} (k : ExternalKind T e) (x : (Ty.tuple k.fields).den0 T) : ExternalRequestV T e where
  handle := k.handle
  payload := k.payload
  result := k.result
  rejection := k.rejection
  value := x.1
  ensures := k.ensures.fn x.2.1
  onResponse := k.onResponse.2.fn x.2.2.1
  structureFree := k.payload_isStructureFree

theorem SiteOf.eq_of_fn {t : Ty} {s s' : SiteOf T t} {env : (Ty.tuple s.1).den0 T} {env' : (Ty.tuple s'.1).den0 T}
    (h : s.2.fn env = s'.2.fn env') : s = s' :=
  congrArg (fun f : Fun T t => (⟨f.Γ, f.toStructureFreeSite⟩ : SiteOf T t)) h

theorem ExternalKind.eq_of_request {e : Ty} {k k' : ExternalKind T e} {x : (Ty.tuple k.fields).den0 T}
    {x' : (Ty.tuple k'.fields).den0 T} (h : k.request x = k'.request x') : k = k' := by
  obtain ⟨n, i, o, j, ens, s, hi⟩ := k
  obtain ⟨n', i', o', j', ens', s', hi'⟩ := k'
  simp only [ExternalKind.request, ExternalRequestV.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, -, he, hs⟩ := h
  cases SiteOf.eq_of_fn (eq_of_heq hs)
  cases ens with
  | command => cases ens'; rfl
  | query f => cases ens' with
    | query f' => cases SiteOf.eq_of_fn (Ensures.query.inj (eq_of_heq he)); rfl

/-- What an own request runs: an own command with its rejection, or an own query with its result. -/
inductive OwnRuns where
  | command (rejection : Ty)
  | query (result : Ty)
deriving DecidableEq

abbrev OwnRuns.response : OwnRuns → Ty
  | .command j => Ty.result Ty.nil j
  | .query o => o

/-- A kind of request that runs an own command or own query of the service. -/
structure OwnKind (T : Signatures) (e : Ty) where
  handle : HandleName
  payload : Ty
  runs : OwnRuns
  onResponse : SiteOf T (Ty.fn [runs.response] (.list e))
  payload_comparable : payload.comparable T = true
deriving DecidableEq

abbrev OwnKind.site {e : Ty} (k : OwnKind T e) : AnySite T := k.onResponse.2.any

def OwnKind.fields {e : Ty} (k : OwnKind T e) : List Ty := [k.payload, .tuple k.onResponse.1]

theorem OwnKind.fields_isStructureFree {e : Ty} (k : OwnKind T e) : (Ty.tuple k.fields).isStructureFree T = true := by
  have hr := k.onResponse.2.site.hΓ
  simp only [Ty.isStructureFree_tuple] at hr
  simp [OwnKind.fields, Ty.isStructureFree_of_comparable _ k.payload_comparable, hr]

def OwnKind.request {e : Ty} : (k : OwnKind T e) → (Ty.tuple k.fields).den0 T → OwnRequestV T e
  | ⟨n, i, .command j, s, h⟩, (x, env, ()) => .command n i j x (s.2.fn env) h
  | ⟨n, i, .query o, s, h⟩, (x, env, ()) => .query n i o x (s.2.fn env) h

/-- The types a step meets in running a request of the kind: what its response is read from, and what the site captured. -/
def OwnKind.stepTys {e : Ty} (k : OwnKind T e) : List Ty :=
  (match k.runs with
    | .command j => [Ty.nil, Ty.result Ty.nil j]
    | .query _ => []) ++ [.tuple k.onResponse.1]

/-- A kind of request the service makes. A request of the kind is coded by the constructor at the kind's place among
those of its event type, whose fields are the payload and what each function captured. -/
inductive RequestKind (T : Signatures) (e : Ty) where
  | external (k : ExternalKind T e)
  | own (k : OwnKind T e)
deriving DecidableEq

def RequestKind.fields {e : Ty} : RequestKind T e → List Ty
  | .external k => k.fields
  | .own k => k.fields

theorem RequestKind.fields_isStructureFree {e : Ty} : (k : RequestKind T e) → (Ty.tuple k.fields).isStructureFree T = true
  | .external k => k.fields_isStructureFree
  | .own k => k.fields_isStructureFree

def RequestKind.handle {e : Ty} : RequestKind T e → HandleName
  | .external k => k.handle
  | .own k => k.handle

def RequestKind.request {e : Ty} : (k : RequestKind T e) → (Ty.tuple k.fields).den0 T → RequestV T e
  | .external k, x => .external (k.request x)
  | .own k, x => .own (k.request x)

def ExternalKind.InSites {e : Ty} (P : List (AnySite T)) (k : ExternalKind T e) : Prop :=
  k.onResponse.2.any ∈ P ∧ ∀ s ∈ k.ensures.get?, s.2.any ∈ P

/-- The first of the externals `ds` that declares what a request of the kind asks for. -/
abbrev ExternalKind.owner {e : Ty} (k : ExternalKind T e) : List (String × ExternalDeclaredV T) → Option String :=
  Step.requestOwner k.handle k.payload k.result k.rejection

/-- A kind of request to one of the externals `ds`. -/
structure ExternalShape (T : Signatures) (ds : List (String × ExternalDeclaredV T)) (e : Ty) extends ExternalKind T e where
  external : String
  owned : toExternalKind.owner ds = some external
deriving DecidableEq

structure PendingShape (T : Signatures) (ds : List (String × ExternalDeclaredV T)) (e : Ty) extends ExternalShape T ds e where
  requester : RequesterShape T
deriving DecidableEq

section
variable {ds : List (String × ExternalDeclaredV T)} {e : Ty}

def PendingShape.fields (sh : PendingShape T ds e) : List Ty := .tuple sh.requester.fields :: sh.toExternalKind.fields

theorem PendingShape.fields_isStructureFree (sh : PendingShape T ds e) : (Ty.tuple sh.fields).isStructureFree T = true := by
  have h1 := sh.requester.fields_isStructureFree; have h2 := sh.toExternalKind.fields_isStructureFree
  simp only [PendingShape.fields, ExternalKind.fields, Ty.isStructureFree_tuple, Ty.isStructureFrees_cons,
    Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

def PendingShape.pending (sh : PendingShape T ds e) (id : Nat) (x : Ty.dens T sh.fields) : Step.Pending T e :=
  let y := Ty.down (.tuple sh.fields) sh.fields_isStructureFree x
  ⟨id, sh.requester.requester y.1, sh.external, sh.toExternalKind.request y.2⟩

end

end

def requesterShapes {O N : Type} (v : ServiceIn T O N) : List (RequesterShape T × List (AnySite T)) :=
  let S := T.code.reached sitesC
  v.machines.map (fun m => ⟨.machine m.name m.key m.key_isStructureFree, m.entry.row S⟩) ++
    v.reactions.map fun x => ⟨.reaction x.name, x.react.row S⟩

/-- The kinds of request with the event type `e` that `ds` declares and whose functions are among `sites`. -/
def externalKindsAt (ds : List (String × ExternalDeclaredV T)) (e : Ty) (sites : List (AnySite T)) : List (ExternalKind T e) :=
  ds.flatMap fun (_, d) =>
    let mk (name : HandleName) (i o : Ty) (j : Option Ty) (ens : Ensures (SiteOf T) i o j) : List (ExternalKind T e) :=
      if h : i.isStructureFree T = true then
        (sitesOf sites (Ty.fn [responseTy o j] (.list e))).map fun s => ⟨name, i, o, j, ens, s, h⟩
      else []
    match d with
    | .externalCommand n i o j _ => mk n i o (some j) .command
    | .externalQuery n i o _ _ => (sitesOf sites (Ty.fn [i, o] .bool)).flatMap fun s => mk n i o none (.query s)
    | _ => []

variable {ds : List (String × ExternalDeclaredV T)}

theorem ExternalKind.owner_mem {e : Ty} {k : ExternalKind T e} {x : String}
    (h : k.owner ds = some x) :
    ∃ d, (x, d) ∈ ds ∧ Step.requestDeclaredBy k.handle k.payload k.result k.rejection (x, d) = true := by
  simp only [ExternalKind.owner, Step.requestOwner, Option.map_eq_some_iff] at h
  obtain ⟨⟨x', d⟩, hf, rfl⟩ := h
  exact ⟨d, List.mem_of_find?_eq_some hf, List.find?_some hf⟩

theorem mem_externalKindsAt {e : Ty} {S : List (AnySite T)} {k : ExternalKind T e} :
    k ∈ externalKindsAt ds e S ↔ (k.owner ds).isSome = true ∧ k.InSites S := by
  obtain ⟨n, i, o, j, ens, s, hi⟩ := k
  simp only [externalKindsAt, List.mem_flatMap, ExternalKind.owner, Step.requestOwner, Option.isSome_map,
    List.find?_isSome, ExternalKind.InSites]
  constructor
  · rintro ⟨⟨x, d⟩, hd, h⟩
    cases d with
    | externalCommand n' i' o' j' _ =>
      dsimp only at h
      split at h
      · obtain ⟨s', hs', he⟩ := List.mem_map.1 h
        cases he
        exact ⟨⟨_, hd, by simp [Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key, DeclaredV.kind, DeclaredV.handle, DeclaredV.types]⟩,
          mem_sitesOf.1 hs', nofun⟩
      · cases h
    | externalQuery n' i' o' _ _ =>
      obtain ⟨f, hf, h⟩ := List.mem_flatMap.1 h
      split at h
      · obtain ⟨s', hs', he⟩ := List.mem_map.1 h
        cases he
        exact ⟨⟨_, hd, by simp [Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key, DeclaredV.kind, DeclaredV.handle, DeclaredV.types]⟩,
          mem_sitesOf.1 hs', fun _ h => by cases h; exact mem_sitesOf.1 hf⟩
      · cases h
    | _ => cases h
  · rintro ⟨⟨⟨x, d⟩, hd, hby⟩, hs, he⟩
    refine ⟨(x, d), hd, ?_⟩
    simp only [Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key] at hby
    cases d with
    | externalCommand n' i' o' j' _ =>
      cases ens with
      | query => simp [DeclaredV.kind] at hby
      | command =>
        simp only [DeclaredV.handle, DeclaredV.types, Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq, and_true] at hby
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hby
        simp only [hi, dite_true]
        exact List.mem_map.2 ⟨s, mem_sitesOf.2 hs, rfl⟩
    | externalQuery n' i' o' _ _ =>
      cases ens with
      | command => simp [DeclaredV.kind] at hby
      | query f =>
        simp only [DeclaredV.handle, DeclaredV.types, Option.toList_none, List.append_nil, List.cons.injEq, and_true] at hby
        obtain ⟨-, rfl, rfl, rfl⟩ := hby
        simp only [hi, dite_true]
        exact List.mem_flatMap.2 ⟨f, mem_sitesOf.2 (he f rfl), List.mem_map.2 ⟨s, mem_sitesOf.2 hs, rfl⟩⟩
    | _ => cases j <;> simp [DeclaredV.kind] at hby

/-- What the external declares is what the kind asks for. -/
theorem ExternalShape.declared {e : Ty} (sh : ExternalShape T ds e) :
    ∃ d, (sh.external, d) ∈ ds ∧ d.wireTypes = [sh.payload, sh.result] ++ sh.rejection.toList := by
  obtain ⟨d, hd, hby⟩ := ExternalKind.owner_mem sh.owned
  obtain ⟨hk, -, ht⟩ := HandleKey.same_iff.1 hby
  refine ⟨d, hd, .trans ?_ ht⟩
  cases d <;> first | rfl | (simp only [DeclaredV.key, DeclaredV.kind] at hk; split at hk <;> cases hk)

/-- The service's request shapes: each requester's kinds of request, where an external declares them. -/
def shapes {O N : Type} (v : ServiceIn T O N) : List (PendingShape T v.declared v.event) :=
  dedupBy (· == ·) ((requesterShapes v).flatMap fun (r, sites) =>
    (externalKindsAt v.declared v.event sites).filterMap fun k =>
      match h : k.owner v.declared with
      | some x => some ⟨⟨k, x, h⟩, r⟩
      | none => none)

theorem mem_shapes {O N : Type} {v : ServiceIn T O N} {sh : PendingShape T v.declared v.event} :
    sh ∈ shapes v ↔ ∃ S, (sh.requester, S) ∈ requesterShapes v ∧ sh.toExternalKind.InSites S := by
  simp only [shapes, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_flatMap, List.mem_filterMap, mem_externalKindsAt]
  constructor
  · rintro ⟨⟨r, S⟩, hS, k, ⟨-, hk⟩, h⟩
    split at h
    · cases h; exact ⟨S, hS, hk⟩
    · cases h
  · rintro ⟨S, hS, hk⟩
    obtain ⟨⟨k, x, h⟩, r⟩ := sh
    refine ⟨(r, S), hS, k, ⟨by simp [h], hk⟩, ?_⟩
    split
    · rename_i h'; cases h.symm.trans h'; rfl
    · rename_i h'; cases h.symm.trans h'

theorem key_of_requester_field {O N : Type} {v : ServiceIn T O N} {sh : PendingShape T v.declared v.event} (h : sh ∈ shapes v)
    {t : Ty} (ht : t ∈ sh.requester.fields) : ∃ m ∈ v.machines, t = m.key := by
  obtain ⟨S, hS, -⟩ := mem_shapes.1 h
  generalize sh.requester = r at hS ht
  simp only [requesterShapes, List.mem_append, List.mem_map] at hS
  rcases hS with ⟨m, hm, he⟩ | ⟨x, -, he⟩ <;> cases he
  · exact ⟨m, hm, by simpa [RequesterShape.fields] using ht⟩
  · cases ht

/-- The pending declaration's variants from index `k` on: one per request shape, its fields the shape's, named by its
index and handle (`indexedName`), so that the names and atoms are distinct as every declaration's are
(`TypeDecl.Distinct`). The semantics reads a pending entry as a value of these variants (`pendingOf`), the SMT layout as
a constructor of the same index. -/
def pendingAlts {e : Ty} (k : Nat) : List (PendingShape T ds e) → List (Alt Ty)
  | [] => []
  | sh :: shs => ⟨indexedName k sh.name, Fields.positional sh.fields⟩ :: pendingAlts (k + 1) shs

def pendingDeclOf {e : Ty} (shs : List (PendingShape T ds e)) : TypeDecl :=
  { params := [], variants := pendingAlts 0 shs }

section
variable {e : Ty}

theorem pendingAlts_eq (k : Nat) (shs : List (PendingShape T ds e)) :
    pendingAlts k shs = shs.mapIdx fun i sh => ⟨indexedName (k + i) sh.name, Fields.positional sh.fields⟩ := by
  induction shs generalizing k with
  | nil => rfl
  | cons sh shs ih => simp only [pendingAlts, ih, List.mapIdx_cons, Nat.add_zero]; congr 2; funext i sh; congr 2; omega

theorem mem_pendingAlts {k : Nat} {shs : List (PendingShape T ds e)} {a : Alt Ty} (h : a ∈ pendingAlts k shs) :
    ∃ sh ∈ shs, a = ⟨a.name, Fields.positional sh.fields⟩ := by
  rw [pendingAlts_eq] at h
  obtain ⟨_, sh, hsh, rfl⟩ := mem_mapIdx' h
  exact ⟨sh, hsh, rfl⟩

theorem mem_pendingAlts_tys {k : Nat} {shs : List (PendingShape T ds e)} {a : Alt Ty} (h : a ∈ pendingAlts k shs) :
    ∃ sh ∈ shs, a.tys = sh.fields := by
  obtain ⟨sh, hsh, e⟩ := mem_pendingAlts h
  refine ⟨sh, hsh, ?_⟩
  rw [e]; simp [Alt.tys, Fields.positional, Function.comp_def]

theorem exists_pendingAlts {k : Nat} {shs : List (PendingShape T ds e)} {sh : PendingShape T ds e} (h : sh ∈ shs) :
    ∃ a ∈ pendingAlts k shs, a.tys = sh.fields := by
  induction shs generalizing k with
  | nil => cases h
  | cons s shs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, by simp [Alt.tys, Fields.positional, Function.comp_def]⟩
    · obtain ⟨a, ha, e⟩ := ih (k := k + 1) h
      exact ⟨a, List.mem_cons_of_mem _ ha, e⟩

theorem pendingDeclOf_within {shs : List (PendingShape T ds e)} {n : DeclaredName → Bool}
    (h : ∀ sh ∈ shs, ∀ t ∈ sh.fields, t.within n = true) : (pendingDeclOf shs).within n = true := by
  simp only [TypeDecl.within, List.all_eq_true]
  intro a ha f hf
  obtain ⟨sh, hsh, he⟩ := mem_pendingAlts (by simpa [pendingDeclOf] using ha)
  rw [he] at hf
  simp only [Fields.positional, List.mem_map] at hf
  obtain ⟨t, ht, rfl⟩ := hf
  exact h sh hsh t ht

theorem pendingDeclOf_params {shs : List (PendingShape T ds e)}
    (h : ∀ sh ∈ shs, ∀ t ∈ sh.fields, t.paramsBelow 0 = true) : (pendingDeclOf shs).paramsBelow = true := by
  simp only [TypeDecl.paramsBelow, List.all_eq_true]
  intro a ha f hf
  obtain ⟨sh, hsh, he⟩ := mem_pendingAlts (by simpa [pendingDeclOf] using ha)
  rw [he] at hf
  simp only [Fields.positional, List.mem_map] at hf
  obtain ⟨t, ht, rfl⟩ := hf
  exact h sh hsh t ht

theorem pendingDeclOf_distinct (shs : List (PendingShape T ds e)) : (pendingDeclOf shs).Distinct := by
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
def pendingDecl {e : Ty} {n : DeclaredName → Bool} (fresh : n .pending = false) (shs : List (PendingShape T ds e))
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

def pendingOf {e : Ty} : {k : Nat} → (shs : List (PendingShape T ds e)) → Nat → Ty.alts T (pendingAlts k shs) →
    Step.Pending T e
  | _, sh :: _, id, .inl x => sh.pending id (Fields.toPositional x)
  | _, _ :: shs, id, .inr y => pendingOf shs id y

theorem pendingOf_id {e : Ty} : {k : Nat} → (shs : List (PendingShape T ds e)) → (id : Nat) →
    (x : Ty.alts T (pendingAlts k shs)) →
    (pendingOf shs id x).id = id
  | _, _ :: _, _, .inl _ => rfl
  | _, _ :: shs, id, .inr y => pendingOf_id shs id y

section
variable {e : Ty}

def pendingInj : {k : Nat} → (shs : List (PendingShape T ds e)) → (j : Nat) → {sh : PendingShape T ds e} → shs[j]? = some sh →
    Ty.dens T sh.fields → Ty.alts T (pendingAlts k shs)
  | _, _ :: _, 0, _, h, fx => .inl (Fields.ofPositional ((Option.some.inj h).symm ▸ fx))
  | _, _ :: shs, j + 1, _, h, fx => .inr (pendingInj shs j h fx)

theorem pendingOf_inj (id : Nat) : {k : Nat} → (shs : List (PendingShape T ds e)) → (j : Nat) → {sh : PendingShape T ds e} →
    (h : shs[j]? = some sh) → (fx : Ty.dens T sh.fields) →
    pendingOf shs id (pendingInj (k := k) shs j h fx) = sh.pending id fx
  | _, s :: _, 0, sh, h, fx => by
    obtain rfl : s = sh := Option.some.inj h
    simp [pendingOf, pendingInj]
  | _, _ :: shs, j + 1, _, h, fx => pendingOf_inj id shs j h fx

end

def AtShapes {e : Ty} (shs : List (PendingShape T ds e)) (p : Step.Pending T e) : Prop :=
  ∃ x : Ty.alts T (pendingAlts 0 shs), pendingOf shs p.id x = p

theorem pendingOf_mem {e : Ty} : {k : Nat} → (shs : List (PendingShape T ds e)) → (id : Nat) →
    (y : Ty.alts T (pendingAlts k shs)) →
    ∃ sh ∈ shs, ∃ fx, pendingOf shs id y = sh.pending id fx
  | _, sh :: _, id, .inl fx => ⟨sh, List.mem_cons_self, fx, rfl⟩
  | _, _ :: shs, id, .inr y => by
    obtain ⟨sh, hm, fx, h⟩ := pendingOf_mem shs id y
    exact ⟨sh, List.mem_cons_of_mem _ hm, fx, h⟩

end Tazuna.Ir
