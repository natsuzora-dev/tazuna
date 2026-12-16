import Tazuna.Smt.EventMachines
import Tazuna.Semantics.PendingInv

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

/-- The layout's relation on a pending entry (read under `layoutTable v`) is the semantics' relation on its variants
(read under `T`): the entry's fields are structure-free and within `T`. -/
theorem LayoutFacts.relV_entry {L : Layout} {v : ServiceV T} (lf : LayoutFacts v)
    (y : (pendingEntry T).den (layoutTable v)) (w : Val) :
    RelV (T := layoutTable v) L (pendingEntry T) y w ↔
      ∃ dd n, L.find? (pendingEntry T) = some (dd, n) ∧
        RelAlts (T := T) L dd 0 (lf.shapes.map PendingShape.alt) (lf.entry y) w := by
  have hsf := lf.structureFree_spec
  have hw : ∀ a ∈ lf.shapes.map PendingShape.alt, ∀ u ∈ a.tys, u.within T.length = true := by
    intro a ha u hu
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
    exact lf.fields_within a ha f hf
  have hsf' : Ty.isStructureFreess (layoutTable v) (lf.shapes.map PendingShape.alt) = true := by
    rw [Ty.isStructureFreess, Ty.structureFreeAlg.foldAlts_push (pendingDecl v) lf.fields_within]; exact hsf
  have e : (pendingEntry T).den (layoutTable v) = (Ty.semAltsWith Dsl.base T (lf.shapes.map PendingShape.alt)).1 :=
    congrArg Sigma.fst (lf.sem_eq.trans (Ty.semAltsWith_isStructureFree (D := Dsl.val T) (fun _ => rfl) _ hsf))
  have hy : Adt.toAlts (i := T.length) (args := []) y =
      cast (congrArg (fun vs => (Ty.semAltsWith (Dsl.val (layoutTable v)) (layoutTable v) vs).1) lf.altsAt.symm)
        (Ty.upAlts (T := layoutTable v) _ hsf' (Ty.pullAlts (pendingDecl v) hw (cast e y))) := by
    simp only [Adt.toAlts, Ty.upAlts, Ty.pullAlts, cast_cast]
    rfl
  have hent : lf.entry y = Ty.upAlts (T := T) _ hsf (cast e y) := by
    simp only [LayoutFacts.entry, Ty.upAlts, cast_cast]
  refine (RelWith_adt (i := T.length) (a := []) L).trans (exists_congr fun dd => exists_congr fun n =>
    and_congr_right fun _ => ?_)
  rw [hy, hent]
  refine (altsRelMem_cast dd 0 lf.altsAt.symm _ w).trans ?_
  refine (altsRel_up (T := layoutTable v) dd 0 _ hsf' _ w _ _
    (fun _ _ t _ hs z u => relV_up_iff (T := layoutTable v) t hs z u)).trans ?_
  refine (altsRel_pull (pendingDecl v) dd 0 _ hw _ w _ _
    (fun _ _ t _ hwt z u => relWith_pull (pendingDecl v) t hwt z u)).trans ?_
  exact (altsRel_up (T := T) dd 0 _ hsf _ w _ _ (fun _ _ t _ hs z u => relV_up_iff (T := T) t hs z u)).symm

theorem eq_of_same {a b : Ty} (h : (Ty.same a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e

theorem eq_of_sames {a b : List Ty} (h : (Ty.sames a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e

section
variable {e : Ty} {L : Layout}

def siteMatch {Γ : List Ty} {t : Ty} (s : StructureFreeSite T Γ t) (k : SiteKey) : Bool :=
  s.site == k.site && (Ty.sames Γ k.Γ).isSome

def requesterSame {ks ks' : List Ty} : RequesterShape ks → RequesterShape ks' → Bool
  | .machine n k, .machine n' k' => n == n' && (Ty.same k k').isSome
  | .reaction n, .reaction n' => n == n'
  | _, _ => false

theorem requesterSame_eq : {ks ks' : List Ty} → (a : RequesterShape ks) → (b : RequesterShape ks') → requesterSame a b = true →
    (⟨ks, a⟩ : (ks : List Ty) × RequesterShape ks) = ⟨ks', b⟩
  | _, _, .machine n k, .machine n' k', h => by
    simp only [requesterSame, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hk⟩ := h
    obtain rfl := eq_of_same hk
    rfl
  | _, _, .reaction n, .reaction n', h => by
    simp only [requesterSame, beq_iff_eq] at h
    subst h
    rfl
  | _, _, .machine _ _, .reaction _, h | _, _, .reaction _, .machine _ _, h => by simp [requesterSame] at h

def _root_.Tazuna.Ir.PendingShape.fits (sh : PendingShape T e) (snd : (ks : List Ty) × RequesterShape ks) (key : ExternalKey)
    (x : String) : Bool :=
  requesterSame sh.requester snd.2 &&
  sh.external == x && sh.handle == key.name && (Ty.same sh.payload key.payload).isSome &&
  (Ty.same sh.result key.result).isSome && sh.rejection == key.rejection &&
  (match sh.ensures.get?, key.ensures.get? with
    | none, none => true
    | some ⟨_, s⟩, some k => siteMatch s k
    | _, _ => false) &&
  siteMatch sh.onResponse key.response

abbrev _root_.Tazuna.Smt.ExternalKey.owner (key : ExternalKey) : List (String × (ExternalDeclaredV T)) → Option String :=
  Step.requestOwner key.name key.payload key.result key.rejection

theorem owner_eq {key : ExternalKey} {r : ExternalRequestV T e} {vals : List Val} (h : key.Holds L r vals)
    (ds : List (String × (ExternalDeclaredV T))) : r.ownerIn ds = key.owner ds := by
  obtain ⟨name, payload, result, rej, value, ens, onA⟩ := r
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem machineKey_rel {d e : Ty} (m : MachineV T d e) (k : m.key.den0 T) {zk : Val}
    (hzk : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) zk) {dk nk : Nat} (hdk : L.find? (.tuple [m.key]) = some (dk, nk)) :
    RelStructureFree L (.tuple [m.key]) (k, ()) (.ctor dk 0 [zk]) :=
  (RelWith_tuple L).2 ⟨dk, nk, [zk], hdk, rfl, zk, [], rfl, relV_up _ _ _ _ hzk, rfl⟩

theorem fits_pending {P : List (AnySite T)} (hP : SitesUnique P) {e : Ty} {sh : PendingShape T e}
    (hsh : sh.InSites P) {ks : List Ty} {sd : RequesterShape ks} {key : ExternalKey} {x : String}
    (hfit : sh.fits ⟨ks, sd⟩ key x = true)
    {xr : ExternalRequestV T e} (hreach : (RequestV.external xr).Reach P) {vals : List Val}
    (hh : key.Holds L xr vals) (kv : (Ty.tuple ks).den0 T) {zkv : Val}
    (hK : RelStructureFree L (.tuple ks) kv zkv) (id : Nat) :
    ∃ fx : Ty.dens T sh.fields, RelVs L sh.fields fx (zkv :: vals) ∧
      sh.pending id fx = ⟨id, sd.requester kv, x, xr⟩ := by
  obtain ⟨⟨ext, name, payload, result, rej, ens, aΓ, onA, hf⟩, ks0, snd, hks⟩ := sh
  obtain ⟨rname, rpayload, rresult, rrej, rvalue, rens, ronA⟩ := xr
  obtain ⟨kev, kname, kpayload, kresult, krej, kens, ⟨ksite, kΓ⟩⟩ := key
  obtain ⟨⟨rΓ, ⟨rs, rG, rdefs, rhΓ, rbody⟩, renv⟩, rht⟩ := ronA
  obtain ⟨h1, h2, h3, h4, h5, h6, vi, ve, va, rfl, hvi, hva, hens⟩ := hh
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4
  simp only [PendingShape.fits, Bool.and_eq_true, beq_iff_eq, siteMatch] at hfit
  obtain ⟨⟨⟨⟨⟨⟨⟨hsnd, rfl⟩, rfl⟩, hin⟩, hout⟩, hrej⟩, hensm⟩, hans1, hans2⟩ := hfit
  cases requesterSame_eq snd sd hsnd
  · obtain rfl := eq_of_same hin
    obtain rfl := eq_of_same hout
    subst hrej
    subst h5 h6 hans1
    obtain rfl := eq_of_sames hans2
    dsimp only at hvi hva hens hreach
    obtain ⟨hrA, hrE, -⟩ := hreach
    obtain ⟨hsA, hsE⟩ := hsh
    obtain ⟨⟨⟩, hA⟩ := Fun.eq_siteFn hP _ onA hrA hsA rfl
    cases rens with
    | command =>
      cases kens
      cases ens with
      | command =>
        obtain ⟨d0, n0, hd0, rfl⟩ := hens
        refine ⟨Ty.up (.tuple _) (PendingShape.hStructureFree _) (kv, rvalue, (), renv, ()),
          relStructureFrees_up _ _ _ _ ⟨_, _, rfl, hK, _, _, rfl, hvi, _, _, rfl, (RelWith_tuple L).2 ⟨d0, n0, [], hd0, rfl, rfl⟩, _, _, rfl, (RelWith_tuple L).2 hva, rfl⟩,
          ?_⟩
        simp only [PendingShape.pending]
        erw [Ty.down_up]
        dsimp only at hA
        rw [hA]
        rfl
    | query f =>
      obtain ⟨⟨fΓ, ⟨fs, fG, fdefs, fhΓ, fbody⟩, fenv⟩, fht⟩ := f
      cases kens with
      | query sk =>
        obtain ⟨sks, skΓ⟩ := sk
        cases ens with
        | query es =>
          obtain ⟨eΓ, es⟩ := es
          obtain ⟨rfl, rfl, hve⟩ := hens
          obtain ⟨hes, hesΓ⟩ : es.site = fs ∧ (Ty.sames eΓ fΓ).isSome = true := by
            cases h : es.site == fs <;> simp_all [Ensures.get?]
          obtain rfl := eq_of_sames hesΓ
          obtain ⟨⟨⟩, hE⟩ := Fun.eq_siteFn hP _ es (hrE _ rfl) (hsE ⟨eΓ, es⟩ rfl) hes.symm
          refine ⟨Ty.up (.tuple _) (PendingShape.hStructureFree _) (kv, rvalue, fenv, renv, ()),
            relStructureFrees_up _ _ _ _ ⟨_, _, rfl, hK, _, _, rfl, hvi, _, _, rfl, (RelWith_tuple L).2 hve, _, _, rfl, (RelWith_tuple L).2 hva, rfl⟩, ?_⟩
          simp only [PendingShape.pending]
          erw [Ty.down_up]
          dsimp only at hA hE
          rw [hA, hE]
          rfl

end

section
variable {e : Ty} {L : Layout}

theorem relAlts_pendingInj (d : Nat) : (shs : List (PendingShape T e)) → (k j : Nat) → {sh : PendingShape T e} →
    (h : shs[j]? = some sh) → (fx : Ty.dens T sh.fields) → {vals : List Val} → RelVs L sh.fields fx vals →
    RelAlts L d k (shs.map PendingShape.alt) (pendingInj shs j h fx) (.ctor d (k + j) vals)
  | s :: _, k, 0, sh, h, fx, vals, hr => by
    obtain rfl : s = sh := Option.some.inj h
    exact ⟨vals, rfl, hr⟩
  | _ :: shs, k, j + 1, _, h, fx, vals, hr => by
    have := relAlts_pendingInj d shs (k + 1) j h fx hr
    simp only [pendingInj]
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

variable (L) in
/-- The owner among `ds` of each request key the layout codes for events `e`. -/
abbrev Owners (e : Ty) (ds : List (String × (ExternalDeclaredV T))) : Type :=
  ∀ key ∈ L.externalsOf e, {x : String // key.owner ds = some x}

variable (L) in
def Owners.of (e : Ty) (ds : List (String × (ExternalDeclaredV T))) : Except EncodeGap (Owners L e ds) :=
  needAll (fun key => .layout (.externalKind key.name.name)) (fun key => key.owner ds) (L.externalsOf e)

def shapeIdxs (shs : List (PendingShape T e)) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L e ds)
    (snd : (ks : List Ty) × RequesterShape ks) : List (Option Nat) :=
  (L.externalsOf e).attach.map fun ⟨key, hk⟩ => shs.findIdx? (·.fits snd key (os key hk).1)

theorem shapeIdxs_getElem? {shs : List (PendingShape T e)} {ds : List (String × (ExternalDeclaredV T))} (os : Owners L e ds)
    (snd : (ks : List Ty) × RequesterShape ks) {i : Nat} {key : ExternalKey} (hki : (L.externalsOf e)[i]? = some key) :
    ∃ hk, (shapeIdxs shs os snd)[i]? = some (shs.findIdx? (·.fits snd key (os key hk).1)) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hki
  refine ⟨List.getElem_mem hi, ?_⟩
  simp only [shapeIdxs, List.getElem?_map, List.getElem?_attach, hki, Option.pmap_some, Option.map_some]

variable (L) in
def entryAt (dE dP dk : Nat) (keyT : List (Σ s, Term s)) (req : Term (.dt dE)) (key : ExternalKey) (i j : Nat) :
    Term (.dt dP) :=
  .ctor dP j [⟨_, .ctor dk 0 keyT⟩, ⟨L.sort key.payload, .sel dE i 0 req⟩, ⟨L.sort (.tuple key.ensures.keyΓ), .sel dE i 1 req⟩,
    ⟨L.sort (.tuple key.response.Γ), .sel dE i 2 req⟩]

variable (L) in
def entryT (dE dP dk : Nat) (dflt : Term (.dt dP)) (keyT : List (Σ s, Term s)) (req : Term (.dt dE)) :
    Nat → List (ExternalKey × Option Nat) → Term (.dt dP)
  | _, [] => dflt
  | i, (_, none) :: js => entryT dE dP dk dflt keyT req (i + 1) js
  | i, [(key, some j)] => entryAt L dE dP dk keyT req key i j
  | i, (key, some j) :: js =>
    .ite (.is dE i req) (entryAt L dE dP dk keyT req key i j) (entryT dE dP dk dflt keyT req (i + 1) js)

theorem entryT_den {M : SolverModel} (dE dP dk : Nat) (dflt : Term (.dt dP)) (keyT : List (Σ s, Term s))
    (req : Term (.dt dE)) {vals : List Val} :
    (js : List (ExternalKey × Option Nat)) → (i0 i : Nat) → req.denote M = .ctor dE (i0 + i) vals → (key : ExternalKey) →
    (j : Nat) → js[i]? = some (key, some j) →
    (entryT L dE dP dk dflt keyT req i0 js).denote M = (entryAt L dE dP dk keyT req key (i0 + i) j).denote M
  | [], _, _, _, _, _, h => by cases h
  | (_, none) :: _, _, 0, _, _, _, h => by cases h
  | (_, none) :: js, i0, i + 1, he, key, j, h => by
    rw [show i0 + (i + 1) = i0 + 1 + i by omega]
    exact entryT_den dE dP dk dflt keyT req js (i0 + 1) i (by rw [he]; congr 1; omega) key j (by simpa using h)
  | [(_, some j')], i0, 0, _, key, j, h => by cases h; rfl
  | [(_, some _)], _, _ + 1, _, _, _, h => by cases h
  | (_, some j') :: j'' :: js, i0, 0, he, key, j, h => by
    cases h
    simp [entryT, Term.denote, he, Val.toBool]
  | (_, some j') :: j'' :: js, i0, i + 1, he, key, j, h => by
    have ih := entryT_den dE dP dk dflt keyT req (j'' :: js) (i0 + 1) i (by rw [he]; congr 1; omega) key j
      (by simpa using h)
    have hne : (Term.is dE i0 req).denote M = .bool false := by simp [Term.denote, he]
    rw [show i0 + (i + 1) = i0 + 1 + i by omega, ← ih]
    show (if (Term.denote M (.is dE i0 req)).toBool then _ else _) = _
    rw [hne]
    rfl

def ShapedFrom (shs : List (PendingShape T e)) (ds : List (String × (ExternalDeclaredV T))) (snd : Requester T) (req : RequestV T e) :
    Prop :=
  ∀ xr x, req = .external xr → xr.ownerIn ds = some x → ∀ id, AtShapes shs ⟨id, snd, x, xr⟩

theorem requesterSame_of_requester : {ks ks' : List Ty} → (a : RequesterShape ks) → (b : RequesterShape ks') →
    (ka : (Ty.tuple ks).den0 T) → (kb : (Ty.tuple ks').den0 T) → a.requester ka = b.requester kb → requesterSame a b = true
  | _, _, .machine n k, .machine n' k', (_, ()), (_, ()), h => by
    simp only [RequesterShape.requester, Requester.machine.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    simp [requesterSame, Ty_same_self]
  | _, _, .reaction n, .reaction n', (), (), h => by
    simp only [RequesterShape.requester, Requester.reaction.injEq] at h
    simp [requesterSame, h]
  | _, _, .machine _ _, .reaction _, (_, ()), (), h | _, _, .reaction _, .machine _ _, (), (_, ()), h => by
    simp [RequesterShape.requester] at h

theorem fits_of_atShapes {shs : List (PendingShape T e)} {ks : List Ty} {sd : RequesterShape ks}
    {kv : (Ty.tuple ks).den0 T} {x : String} {xr : ExternalRequestV T e} {id : Nat} (hat : AtShapes shs ⟨id, sd.requester kv, x, xr⟩)
    {key : ExternalKey} {vals : List Val} (hh : key.Holds L xr vals) :
    (shs.findIdx? (·.fits ⟨ks, sd⟩ key x)).isSome = true := by
  obtain ⟨y, hy⟩ := hat
  obtain ⟨sh, hsh, fx, hp⟩ := pendingOf_mem shs id y
  rw [hp] at hy
  rw [List.findIdx?_isSome, List.any_eq_true]
  refine ⟨sh, hsh, ?_⟩
  clear hsh hp
  obtain ⟨⟨ext, name, payload, result, rej, ens, aΓ, onA, hf⟩, ks0, snd, hks⟩ := sh
  simp only [PendingShape.pending, Step.Pending.mk.injEq] at hy
  obtain ⟨-, hsnd, rfl, rfl⟩ := hy
  obtain ⟨kev, kname, kpayload, kresult, krej, kens, kans⟩ := key
  obtain ⟨h1, h2, h3, h4, h5, h6, vi, ve, va, -, -, -, hens⟩ := hh
  dsimp only at h1 h2 h3 h4 h5 h6 hens hsnd
  subst h1 h2 h3 h4
  simp only [PendingShape.fits, Bool.and_eq_true, beq_iff_eq, Ty_same_self, requesterSame_of_requester _ _ _ _ hsnd, siteMatch, true_and]
  refine ⟨?_, ?_, ?_⟩
  · revert hens
    cases ens with
    | command => cases kens; simp [Ensures.fn, Ensures.get?]
    | query s =>
      obtain ⟨sΓ, s⟩ := s
      cases kens with
      | query sk =>
        rintro ⟨h7, h8, -⟩
        simp only [StructureFreeSite.fn] at h7 h8
        simp only [Ensures.get?, h7, beq_self_eq_true, Bool.true_and]
        rw [h8]; exact Ty_sames_self _
  · exact h5
  · have h : aΓ = kans.Γ := h6
    rw [← h]; exact Ty_sames_self _

def ShapesHold {v : ServiceV T} (shs : List (PendingShape T v.event)) (ds : List (String × (ExternalDeclaredV T))) : Prop :=
  ∀ x, Tazuna.Ir.FromRequester v x → ShapedFrom shs ds x.1 x.2

theorem shapesHold_shapes {v : ServiceV T} {P : List (AnySite T)} (hP : SitesUnique P) (hv : v.Reach P) :
    ShapesHold (shapes v) v.declared := by
  intro ⟨snd, req⟩ hf xr x h hx id
  dsimp only at h hf
  subst h
  exact atShapes_start hP hv hf hx id

theorem LayoutFacts.shapesHold {v : ServiceV T} (lf : LayoutFacts v) {P : List (AnySite T)} (hP : SitesUnique P)
    (hv : v.Reach P) : ShapesHold lf.shapes v.declared :=
  lf.shapes_eq ▸ shapesHold_shapes hP hv

theorem entry_rel {M : SolverModel} {Q : List (AnySite T)} (hQ : SitesUnique Q) {v : ServiceV T} (lf : LayoutFacts v)
    {ks : List Ty} (sd : RequesterShape ks) (hshs : ∀ sh ∈ lf.shapes, sh.InSites Q)
    {ds : List (String × (ExternalDeclaredV T))} {os : Owners L v.event ds} {js : List (Option Nat)}
    (hjs : shapeIdxs lf.shapes os ⟨ks, sd⟩ = js)
    {dE nE dP nP dk : Nat} (hE : L.find? (.dsl .request [v.event]) = some (dE, nE))
    (hPE : L.find? (pendingEntry T) = some (dP, nP))
    (kv : (Ty.tuple ks).den0 T) {keyT : List (Σ s, Term s)}
    (hK : RelStructureFree L (.tuple ks) kv (.ctor dk 0 (keyT.map (·.2.denote M))))
    {req : RequestV T v.event} (hr : req.Reach Q) (hat : ShapedFrom lf.shapes ds (sd.requester kv) req)
    (hreq : req.isExternal = true) {reqT : Term (.dt dE)}
    (heff : RelV L (.dsl .request [v.event]) req (reqT.denote M)) (id : Nat) (dflt : Term (.dt dP)) :
    ∃ xr x, req = .external xr ∧ xr.ownerIn ds = some x ∧ ∃ y,
      RelV (T := layoutTable v) L (pendingEntry T) y
          ((entryT L dE dP dk dflt keyT reqT 0 ((L.externalsOf v.event).zip js)).denote M) ∧
        pendingOf lf.shapes id (lf.entry y) = ⟨id, sd.requester kv, x, xr⟩ := by
  cases req with
  | own => cases hreq
  | external xr =>
    have heff : RequestRel L (RequestV.external xr) (reqT.denote M) := (RelWith_dsl L).1 heff
    obtain ⟨d, n, hd, i, key, vals, hki, hz, hh⟩ := heff
    obtain rfl : dE = d := find_det hE hd
    obtain ⟨hk, hj⟩ := shapeIdxs_getElem? (shs := lf.shapes) os ⟨ks, sd⟩ hki
    rw [hjs] at hj
    have hown : xr.ownerIn ds = some (os key hk).1 := (owner_eq hh ds).trans (os key hk).2
    obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.1 (fits_of_atShapes (hat xr _ rfl hown 0) hh)
    rw [hfind] at hj
    obtain ⟨hlt, hfit, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hfind
    have hsh : lf.shapes[j]? = some lf.shapes[j] := List.getElem?_eq_getElem hlt
    obtain ⟨fx, hrel, hpend⟩ := fits_pending hQ (hshs _ (List.getElem_mem hlt)) hfit hr hh kv hK id
    refine ⟨xr, _, rfl, hown, lf.unentry (pendingInj lf.shapes j hsh fx), ?_, ?_⟩
    · obtain ⟨-, -, -, -, -, -, vi, ve, va, rfl, -⟩ := hh
      rw [entryT_den dE dP dk dflt keyT reqT (vals := [vi, ve, va]) _ 0 i (by rw [hz, Nat.zero_add]) key j
        (List.getElem?_zip_eq_some.2 ⟨hki, hj⟩)]
      have := relAlts_pendingInj (L := L) dP lf.shapes 0 j hsh fx hrel
      simp only [Nat.zero_add] at this
      refine (lf.relV_entry _ _).2 ⟨dP, nP, hPE, ?_⟩
      rw [LayoutFacts.entry_unentry]
      simp only [entryAt, Term.denote, Term.denotes, hz, Term.denotes_eq_map]
      simpa using this
    · rw [LayoutFacts.entry_unentry, pendingOf_inj id lf.shapes j hsh fx, hpend]
end

end Tazuna.Smt
