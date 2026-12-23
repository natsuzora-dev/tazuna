import Tazuna.Smt.EventMachines
import Tazuna.Semantics.PendingInv

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- The layout's relation on a pending entry (read under `lf.table`) is the semantics' relation on its variants
(read under `T`): the entry's fields are structure-free and within `T`. -/
theorem LayoutFacts.relV_entry {L : Layout} {v : ServiceV T} (lf : LayoutFacts v)
    (y : pendingEntry.den lf.table) (w : Val) :
    RelV (T := lf.table) L pendingEntry y w ↔
      ∃ dd n, L.find? pendingEntry = some (dd, n) ∧
        RelAlts (T := T) L dd 0 (pendingAlts 0 lf.shapes) (lf.entry y) w := by
  obtain ⟨shs, hs, ht, hsw, hsg, fresh, _, rfl⟩ := lf
  let lf : LayoutFacts v := ⟨shs, hs, ht, hsw, hsg, fresh, _, rfl⟩
  have hsf := lf.structureFree_spec
  have hw : ∀ a ∈ pendingAlts 0 lf.shapes, ∀ u ∈ a.tys, u.within T.has = true := by
    intro a ha u hu
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
    exact lf.fields_within a ha f hf
  have hsf' : Ty.isStructureFreess lf.table (pendingAlts 0 lf.shapes) = true := by
    rw [lf.isStructureFreess_push lf.fields_within]; exact hsf
  have e : pendingEntry.den lf.table = (Ty.semAltsWith Dsl.base T (pendingAlts 0 lf.shapes)).1 :=
    congrArg Sigma.fst (lf.sem_eq.trans (Ty.semAltsWith_isStructureFree (D := Dsl.val T) (fun _ => rfl) _ hsf))
  have hy : Adt.toAlts (i := .declared .pending) (args := []) y =
      cast (congrArg (fun vs => (Ty.semAltsWith (Dsl.val lf.table) lf.table vs).1) lf.altsAt.symm)
        (Ty.upAlts (T := lf.table) _ hsf' (Ty.pullAlts lf.decl hw (cast e y))) := by
    simp only [Adt.toAlts, Ty.upAlts, Ty.pullAlts, cast_cast]
    rfl
  have hent : lf.entry y = Ty.upAlts (T := T) _ hsf (cast e y) := by
    simp only [LayoutFacts.entry, Ty.upAlts, cast_cast]
  refine (RelWith_adt (i := .declared .pending) (a := []) L).trans (exists_congr fun dd => exists_congr fun n =>
    and_congr_right fun _ => ?_)
  rw [hy, hent]
  refine (altsRelMem_cast dd 0 lf.altsAt.symm _ w).trans ?_
  refine (altsRel_up (T := lf.table) dd 0 _ hsf' _ w _ _
    (fun _ _ t _ hs z u => relV_up_iff (T := lf.table) t hs z u)).trans ?_
  refine (altsRel_pull lf.decl dd 0 _ hw _ w _ _
    (fun _ _ t _ hwt z u => relWith_pull lf.decl t hwt z u)).trans ?_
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
    RelAlts L d k (pendingAlts k shs) (pendingInj shs j h fx) (.ctor d (k + j) vals)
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
def Owners.of (e : Ty) (ds : List (String × (ExternalDeclaredV T))) : Except EncodeGaps (Owners L e ds) :=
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
def entryAt {t : TermTable} (dE dP dk : Nat) (keyT : ArgsIn t) (req : TmIn t (.dt dE)) (key : ExternalKey) (i j : Nat) :
    Build t (TmIn · (.dt dP)) :=
  (G.ctor dk 0 keyT).bind fun h1 k =>
  (G.sel (s := L.sort key.payload) dE i 0 (req.lift h1)).bind fun h2 a =>
  (G.sel (s := L.sort (.tuple key.ensures.keyΓ)) dE i 1 (req.lift (by le_chain))).bind fun h3 b =>
  (G.sel (s := L.sort (.tuple key.response.Γ)) dE i 2 (req.lift (by le_chain))).bind fun h4 c =>
  G.ctor dP j (.cons (k.lift (by le_chain)) <| .cons (a.lift (by le_chain)) <| .cons (b.lift h4) <| .cons c .nil)

/-- A term by the constructor `i` of `dE` that `req` has: `one` of it and the number `js` gives it, or `dflt` where `js`
gives it none. `one` is a parameter so that this unfolds without it. -/
def byConstructor {α : Type} {s : SmtSort} (dE : Nat)
    (one : {u : TermTable} → ArgsIn u → TmIn u (.dt dE) → α → Nat → Nat → Build u (TmIn · s)) :
    {t : TermTable} → TmIn t s → ArgsIn t → TmIn t (.dt dE) → Nat → List (α × Option Nat) → Build t (TmIn · s)
  | _, dflt, _, _, _, [] => .pure dflt
  | _, dflt, as, req, i, (_, none) :: js => byConstructor dE one dflt as req (i + 1) js
  | _, _, as, req, i, [(key, some j)] => one as req key i j
  | _, dflt, as, req, i, (key, some j) :: js =>
    (G.is dE i req).bind fun h1 g =>
    (one (as.lift h1) (req.lift h1) key i j).bind fun h2 a =>
    (byConstructor dE one (dflt.lift (by le_chain)) (as.lift (by le_chain)) (req.lift (by le_chain)) (i + 1) js).bind fun h3 b =>
    G.ite (g.lift (by le_chain)) (a.lift h3) b

variable (L) in
/-- A request's pending entry: at each constructor `js` gives a shape, the entry of that shape. -/
def entryT {t : TermTable} (dE dP dk : Nat) (dflt : TmIn t (.dt dP)) (keyT : ArgsIn t) (req : TmIn t (.dt dE))
    (js : List (ExternalKey × Option Nat)) : Build t (TmIn · (.dt dP)) :=
  byConstructor dE (entryAt L dE dP dk) dflt keyT req 0 js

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

theorem shapesHold_shapes {v : ServiceV T} {P : List (AnySite T)} {W : NodeRef → Prop} (hP : SitesUnique P)
    (hv : v.Reach P W) :
    ShapesHold (shapes v) v.declared := by
  intro ⟨snd, req⟩ hf xr x h hx id
  dsimp only at h hf
  subst h
  exact atShapes_start hP hv hf hx id

theorem LayoutFacts.shapesHold {v : ServiceV T} (lf : LayoutFacts v) {P : List (AnySite T)} {W : NodeRef → Prop}
    (hP : SitesUnique P)
    (hv : v.Reach P W) : ShapesHold lf.shapes v.declared :=
  lf.shapes_eq ▸ shapesHold_shapes hP hv

theorem LayoutFacts.inSites {v : ServiceV T} (lf : LayoutFacts v) {P : List (AnySite T)} {W : NodeRef → Prop}
    (hv : v.Reach P W) :
    ∀ sh ∈ lf.shapes, sh.InSites P :=
  fun _ h => shapes_inSites hv (lf.mem_shapes h)

end

section
variable {L : Layout} {e : Ty}
open TermTable

/-- The pending entry value built for the request `req` at constructor `i` whose shape index is `j`. -/
noncomputable abbrev entryVal (X : TermTable) (M : SolverModel) (dE dP dk : Nat) (keyT : List (Σ s, Tm s)) (req : Tm (.dt dE))
    (i j : Nat) : Val :=
  .ctor dP j [.ctor dk 0 (X.dens M keyT), M.sel dE i 0 (X.den M req.id), M.sel dE i 1 (X.den M req.id),
    M.sel dE i 2 (X.den M req.id)]

theorem entryAt_keeps {t : TermTable} (dE dP dk : Nat) (keyT : ArgsIn t) (req : TmIn t (.dt dE)) (key : ExternalKey)
    (i j : Nat) : (entryAt L dE dP dk keyT req key i j).Keeps fun X r =>
      ∀ M, X.den M r.id = entryVal X M dE dP dk keyT.val req.tm i j := by
  unfold entryAt
  refine .bind (G.ctor_keeps _ _ _) fun h1 k hk => .bind (G.sel_keeps _) fun h2 a ha => .bind (G.sel_keeps _) fun h3 b hb =>
    .bind (G.sel_keeps _) fun h4 c hc X hX M => ?_
  have h5 := (Build.le _).trans hX
  have e := G.ctor_keeps _ _ _ X hX M
  refine e.trans ?_
  have e1 := hk X (by le_chain) M
  have e2 := ha X (by le_chain) M
  have e3 := hb X (by le_chain) M
  have e4 := hc X h5 M
  simp only [ArgsIn.cons, ArgsIn.nil, TermTable.dens, List.map_cons, List.map_nil, TmIn.lift, TmIn.tm, entryVal]
  simp only [TmIn.lift] at e2 e3 e4
  rw [e1, e2, e3, e4]; rfl

theorem byConstructor_keeps {α : Type} {s : SmtSort} {dE : Nat} {V : TermTable → SolverModel → List (Σ s, Tm s) → Tm (.dt dE) → Nat → Nat → Val}
    {one : {u : TermTable} → ArgsIn u → TmIn u (.dt dE) → α → Nat → Nat → Build u (TmIn · s)}
    (hone : ∀ {u : TermTable} (as : ArgsIn u) (req : TmIn u (.dt dE)) key i j, (one as req key i j).Keeps fun X r =>
      ∀ M, X.den M r.id = V X M as.val req.tm i j) :
    {t : TermTable} → (dflt : TmIn t s) → (as : ArgsIn t) → (req : TmIn t (.dt dE)) → (i0 : Nat) →
    (js : List (α × Option Nat)) → (byConstructor dE one dflt as req i0 js).Keeps fun X r => ∀ M vals i key j,
      X.den M req.id = .ctor dE (i0 + i) vals → js[i]? = some (key, some j) →
      X.den M r.id = V X M as.val req.tm (i0 + i) j
  | _, _, _, _, _, [] => fun _ _ _ _ _ _ _ _ h => by cases h
  | _, dflt, as, req, i0, (_, none) :: js => by
    rw [byConstructor]
    refine (byConstructor_keeps hone dflt as req (i0 + 1) js).mono fun X _ h M vals i key j he hj => ?_
    cases i with
    | zero => cases hj
    | succ i =>
      rw [show i0 + (i + 1) = i0 + 1 + i by omega] at he ⊢
      exact h M vals i key j he (by simpa using hj)
  | _, _, as, req, i0, [(key, some j)] => by
    rw [byConstructor]
    refine (hone as req key i0 j).mono fun X _ h M vals i key' j' he hj => ?_
    cases i with
    | zero => cases hj; exact h M
    | succ i => cases hj
  | _, dflt, as, req, i0, (key, some j) :: j2 :: js => by
    rw [byConstructor]
    · refine .bind (G.is_keeps _) fun h1 g hg => .bind (hone _ _ _ _ _) fun h2 a ha =>
        .bind (byConstructor_keeps hone _ _ _ (i0 + 1) (j2 :: js)) fun h3 b hb X hX M vals i key' j' he hj => ?_
      have l3 := (Build.le _).trans hX
      rw [G.ite_keeps _ _ _ X hX M, TmIn.lift_id, TmIn.lift_id, hg X (by le_chain) M, he]
      cases i with
      | zero =>
        cases hj
        simp only [Nat.add_zero, Val.is, beq_self_eq_true, Bool.and_self, Val.toBool, ite_true]
        exact ha X (by le_chain) M
      | succ i =>
        have hne : (i0 + (i + 1) == i0) = false := by simp
        simp only [Val.is, beq_self_eq_true, Bool.true_and, hne, Val.toBool]
        rw [show i0 + (i + 1) = i0 + 1 + i by omega] at he ⊢
        exact hb X l3 M vals i key' j' he (by simpa using hj)
    · simp

/-- The pending entry for a request: at the constructor `i` the request has, the entry of its shape. -/
theorem entryT_keeps {t : TermTable} (dE dP dk : Nat) (dflt : TmIn t (.dt dP)) (keyT : ArgsIn t) (req : TmIn t (.dt dE))
    (js : List (ExternalKey × Option Nat)) : (entryT L dE dP dk dflt keyT req js).Keeps fun X r => ∀ M vals i key j,
      X.den M req.id = .ctor dE (0 + i) vals → js[i]? = some (key, some j) →
      X.den M r.id = entryVal X M dE dP dk keyT.val req.tm (0 + i) j :=
  byConstructor_keeps (V := fun X M as req i j => entryVal X M dE dP dk as req i j) (entryAt_keeps dE dP dk) dflt keyT req 0 js

/-- An external request's pending entry, as `entryT_keeps` gives its value `w`: related to the entry of the shape the
request was made in, whose pending is the request's. -/
theorem entry_rel {X : TermTable} {M : SolverModel} {Q : List (AnySite T)} (hQ : SitesUnique Q) {v : ServiceV T}
    (lf : LayoutFacts v) {ks : List Ty} (sd : RequesterShape ks) (hshs : ∀ sh ∈ lf.shapes, sh.InSites Q)
    {ds : List (String × (ExternalDeclaredV T))} {os : Owners L v.event ds} {js : List (Option Nat)}
    (hjs : shapeIdxs lf.shapes os ⟨ks, sd⟩ = js)
    {dE nE dP nP dk : Nat} (hE : L.find? (.dsl .request [v.event]) = some (dE, nE))
    (hPE : L.find? pendingEntry = some (dP, nP))
    (kv : (Ty.tuple ks).den0 T) {keyT : List (Σ s, Tm s)}
    (hK : RelStructureFree L (.tuple ks) kv (.ctor dk 0 (X.dens M keyT)))
    {req : RequestV T v.event} (hr : req.Reach Q) (hat : ShapedFrom lf.shapes ds (sd.requester kv) req)
    (hreq : req.isExternal = true) {reqT : Tm (.dt dE)}
    (heff : RelV L (.dsl .request [v.event]) req (X.den M reqT.id)) (id : Nat) {w : Val}
    (hw : ∀ vals i key j, X.den M reqT.id = .ctor dE (0 + i) vals →
      ((L.externalsOf v.event).zip js)[i]? = some (key, some j) → w = entryVal X M dE dP dk keyT reqT (0 + i) j) :
    ∃ xr x, req = .external xr ∧ xr.ownerIn ds = some x ∧ ∃ y,
      RelV (T := lf.table) L pendingEntry y w ∧
        pendingOf lf.shapes id (lf.entry y) = ⟨id, sd.requester kv, x, xr⟩ := by
  cases req with
  | own => cases hreq
  | external xr =>
    have heff : RequestRel L (RequestV.external xr) (X.den M reqT.id) := (RelWith_dsl L).1 heff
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
      rw [hw [vi, ve, va] i key j (by rw [hz, Nat.zero_add]) (List.getElem?_zip_eq_some.2 ⟨hki, hj⟩)]
      have := relAlts_pendingInj (L := L) dP lf.shapes 0 j hsh fx hrel
      simp only [Nat.zero_add] at this
      refine (lf.relV_entry _ _).2 ⟨dP, nP, hPE, ?_⟩
      rw [LayoutFacts.entry_unentry]
      simp only [entryVal, Nat.zero_add, hz]
      simpa [SolverModel.sel] using this
    · rw [LayoutFacts.entry_unentry, pendingOf_inj id lf.shapes j hsh fx, hpend]

end

end Tazuna.Smt
