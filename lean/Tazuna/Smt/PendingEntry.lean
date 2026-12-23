import Tazuna.Smt.EventMachines
import Tazuna.Semantics.PendingInv

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

/-- The layout's relation on a pending entry (read under `lf.table`) is the semantics' relation on its variants
(read under `T`): the entry's fields are structure-free and within `T`. -/
theorem LayoutFacts.relV_entry {L : Layout T} {v : ServiceV T} (lf : LayoutFacts v)
    (y : pendingEntry.den lf.table) (w : Val) :
    RelV L.toLayoutTypes.bare pendingEntry y w ↔
      ∃ dd n, L.find? pendingEntry = some (dd, n) ∧
        RelAlts (T := T) L dd 0 (pendingAlts 0 lf.shapes) (lf.entry y) w := by
  obtain ⟨U, shs, hs, ht, hsw, hsg, fresh, _, rfl⟩ := lf
  let lf : LayoutFacts v := ⟨U, shs, hs, ht, hsw, hsg, fresh, _, rfl⟩
  have hsf := lf.structureFree_spec
  have hw : ∀ a ∈ pendingAlts 0 lf.shapes, ∀ u ∈ a.tys, u.within T.has = true := by
    intro a ha u hu
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
    exact lf.fields_within a ha f hf
  have hsf' : Ty.isStructureFreess lf.table (pendingAlts 0 lf.shapes) = true := by
    rw [lf.isStructureFreess_push lf.fields_within]; exact hsf
  have e : pendingEntry.den lf.table = (Ty.semAltsWith Dsl.base T (pendingAlts 0 lf.shapes)).1 :=
    congrArg Sigma.fst (lf.sem_eq.trans (Ty.semAltsWith_isStructureFree (D := Dsl.val T) (fun _ => rfl) _ hsf))
  have hy : Adt.toAlts (n := .declared .pending) (args := []) y =
      cast (congrArg (fun vs => (Ty.semAltsWith (Dsl.val lf.table) lf.table vs).1) lf.altsAt.symm)
        (Ty.upAlts (T := lf.table) _ hsf' (Ty.pullAlts lf.decl hw (cast e y))) := by
    simp only [Adt.toAlts, Ty.upAlts, Ty.pullAlts]
    exact eq_of_heq ((cast_heq _ _).trans
      ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))).symm)
  have hent : lf.entry y = Ty.upAlts (T := T) _ hsf (cast e y) := by
    simp only [LayoutFacts.entry, Ty.upAlts, cast_cast]
  refine (RelWith_adt (m := .declared .pending) (a := []) L).trans (exists_congr fun dd => exists_congr fun n =>
    and_congr_right fun _ => ?_)
  rw [hy, hent]
  refine (altsRelMem_cast dd 0 lf.altsAt.symm _ w).trans ?_
  refine (altsRel_up (T := lf.table) dd 0 _ hsf' _ w _ _
    (fun _ _ t _ hs z u => relV_up_iff (L := L.toLayoutTypes.bare) t hs z u)).trans ?_
  refine (altsRel_pull lf.decl dd 0 _ hw _ w _ _
    (fun _ _ t _ hwt z u => relWith_pull lf.decl t hwt z u)).trans ?_
  exact (altsRel_up (T := T) dd 0 _ hsf _ w _ _ (fun _ _ t _ hs z u => relV_up_iff (T := T) t hs z u)).symm

theorem eq_of_same {a b : Ty} (h : (Ty.same a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e

theorem eq_of_sames {a b : List Ty} (h : (Ty.sames a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e

section
variable {e : Ty} {L : Layout T}

/-- The shape is of a request of the kind `k`, to the external `x`, that `snd` makes. -/
def _root_.Tazuna.Ir.PendingShape.fits (sh : PendingShape T e) (snd : (ks : List Ty) × RequesterShape ks) (k : ExternalKind T e)
    (x : String) : Bool :=
  decide ((⟨sh.ks, sh.requester⟩ : (ks : List Ty) × RequesterShape ks) = snd ∧ sh.toExternalShape = ⟨k, x⟩)

abbrev _root_.Tazuna.Ir.ExternalKind.owner (k : ExternalKind T e) : List (String × (ExternalDeclaredV T)) → Option String :=
  Step.requestOwner k.handle k.payload k.result k.rejection

theorem machineKey_rel {d e : Ty} (m : MachineV T d e) (k : m.key.den0 T) {zk : Val}
    (hzk : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) zk) {dk nk : Nat} (hdk : L.find? (.tuple [m.key]) = some (dk, nk)) :
    RelStructureFree L (.tuple [m.key]) (k, ()) (.ctor dk 0 [zk]) :=
  (RelWith_tuple L).2 ⟨dk, nk, [zk], hdk, rfl, zk, [], rfl, relV_up _ _ _ _ hzk, rfl⟩

theorem fits_pending {sh : PendingShape T e} {ks : List Ty} {sd : RequesterShape ks} {k : ExternalKind T e} {x : String}
    (hfit : sh.fits ⟨ks, sd⟩ k x = true) {y : (Ty.tuple k.fields).den0 T} {vals : List Val}
    (hy : RelStructureFrees L k.fields y vals) (kv : (Ty.tuple ks).den0 T) {zkv : Val}
    (hK : RelStructureFree L (.tuple ks) kv zkv) (id : Nat) :
    ∃ fx : Ty.dens T sh.fields, RelVs L sh.fields fx (zkv :: vals) ∧
      sh.pending id fx = ⟨id, sd.requester kv, x, k.request y⟩ := by
  obtain ⟨sh, ks0, snd, hks⟩ := sh
  obtain ⟨h1, h2⟩ := of_decide_eq_true hfit
  cases h1
  subst h2
  refine ⟨Ty.up (.tuple _) (PendingShape.hStructureFree _) (kv, y), relStructureFrees_up _ _ _ _ ⟨_, _, rfl, hK, hy⟩, ?_⟩
  simp only [PendingShape.pending]
  erw [Ty.down_up]

end

section
variable {e : Ty} {L : Layout T}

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
/-- The owner among `ds` of each external kind the layout codes for events `e`. -/
abbrev Owners (e : Ty) (ds : List (String × (ExternalDeclaredV T))) : Type :=
  ∀ k ∈ L.externalsOf e, {x : String // k.owner ds = some x}

variable (L) in
def Owners.of (e : Ty) (ds : List (String × (ExternalDeclaredV T))) : Except EncodeGaps (Owners L e ds) :=
  needAll (fun k => .layout (.externalKind k.name)) (fun k => k.owner ds) (L.externalsOf e)

/-- At each request kind of the layout, the external kind there and the first of the shapes `shs` that a request of it
made by `snd` has. -/
def shapeIdxs (shs : List (PendingShape T e)) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L e ds)
    (snd : (ks : List Ty) × RequesterShape ks) : List (Option (ExternalKind T e × Nat)) :=
  (L.requestsOf e).attach.map fun
    | ⟨.external k, hk⟩ => (shs.findIdx? (·.fits snd k (os k (Layout.mem_externalsOf.2 hk)).1)).map (k, ·)
    | ⟨.own _, _⟩ => none

theorem shapeIdxs_getElem? {shs : List (PendingShape T e)} {ds : List (String × (ExternalDeclaredV T))} (os : Owners L e ds)
    (snd : (ks : List Ty) × RequesterShape ks) {i : Nat} {k : ExternalKind T e} (hki : (L.requestsOf e)[i]? = some (.external k)) :
    ∃ hk, (shapeIdxs shs os snd)[i]? = some ((shs.findIdx? (·.fits snd k (os k hk).1)).map (k, ·)) := by
  refine ⟨Layout.mem_externalsOf.2 (List.mem_of_getElem? hki), ?_⟩
  simp only [shapeIdxs, List.getElem?_map, List.getElem?_attach, hki, Option.pmap_some, Option.map_some]

variable (L) in
def entryAt {t : TermTable} (dE dP dk : Nat) (keyT : ArgsIn t) (req : TmIn t (.dt dE)) (k : ExternalKind T e) (i j : Nat) :
    Build t (TmIn · (.dt dP)) :=
  (G.ctor dk 0 keyT).bind fun h1 key =>
  (G.sel (s := L.sort k.payload) dE i 0 (req.lift h1)).bind fun h2 a =>
  (G.sel (s := L.sort (.tuple k.ensuresΓ)) dE i 1 (req.lift (by le_chain))).bind fun h3 b =>
  (G.sel (s := L.sort (.tuple k.responseΓ)) dE i 2 (req.lift (by le_chain))).bind fun h4 c =>
  G.ctor dP j (.cons (key.lift (by le_chain)) <| .cons (a.lift (by le_chain)) <| .cons (b.lift h4) <| .cons c .nil)

/-- A term by the constructor `i` of `dE` that `req` has: `one` of what `js` gives it, or `dflt` where `js` gives it
nothing. `one` is a parameter so that this unfolds without it. -/
def byConstructor {α : Type} {s : SmtSort} (dE : Nat)
    (one : {u : TermTable} → ArgsIn u → TmIn u (.dt dE) → α → Nat → Build u (TmIn · s)) :
    {t : TermTable} → TmIn t s → ArgsIn t → TmIn t (.dt dE) → Nat → List (Option α) → Build t (TmIn · s)
  | _, dflt, _, _, _, [] => .pure dflt
  | _, dflt, as, req, i, none :: js => byConstructor dE one dflt as req (i + 1) js
  | _, dflt, as, req, i, some a :: js =>
    if js.all (·.isNone) then one as req a i else
    (G.is dE i req).bind fun h1 g =>
    (one (as.lift h1) (req.lift h1) a i).bind fun h2 a =>
    (byConstructor dE one (dflt.lift (by le_chain)) (as.lift (by le_chain)) (req.lift (by le_chain)) (i + 1) js).bind fun h3 b =>
    G.ite (g.lift (by le_chain)) (a.lift h3) b

variable (L) in
/-- A request's pending entry: at each constructor `js` gives a shape, the entry of that shape. -/
def entryT {t : TermTable} (dE dP dk : Nat) (dflt : TmIn t (.dt dP)) (keyT : ArgsIn t) (req : TmIn t (.dt dE))
    (js : List (Option (ExternalKind T e × Nat))) : Build t (TmIn · (.dt dP)) :=
  byConstructor dE (fun as req a i => entryAt L dE dP dk as req a.1 i a.2) dflt keyT req 0 js

def ShapedFrom (shs : List (PendingShape T e)) (ds : List (String × (ExternalDeclaredV T))) (snd : Requester T) (req : RequestV T e) :
    Prop :=
  ∀ xr x, req = .external xr → xr.ownerIn ds = some x → ∀ id, AtShapes shs ⟨id, snd, x, xr⟩

theorem requesterShape_eq : {ks ks' : List Ty} → {a : RequesterShape ks} → {b : RequesterShape ks'} →
    {ka : (Ty.tuple ks).den0 T} → {kb : (Ty.tuple ks').den0 T} → a.requester ka = b.requester kb →
    (⟨ks, a⟩ : (ks : List Ty) × RequesterShape ks) = ⟨ks', b⟩
  | _, _, .machine n k, .machine n' k', (_, ()), (_, ()), h => by
    simp only [RequesterShape.requester, Requester.machine.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    rfl
  | _, _, .reaction n, .reaction n', (), (), h => by
    simp only [RequesterShape.requester, Requester.reaction.injEq] at h
    rw [h]
  | _, _, .machine _ _, .reaction _, (_, ()), (), h | _, _, .reaction _, .machine _ _, (), (_, ()), h => by
    simp [RequesterShape.requester] at h

theorem fits_of_atShapes {shs : List (PendingShape T e)} {ks : List Ty} {sd : RequesterShape ks}
    {kv : (Ty.tuple ks).den0 T} {x : String} {k : ExternalKind T e} {y : (Ty.tuple k.fields).den0 T} {id : Nat}
    (hat : AtShapes shs ⟨id, sd.requester kv, x, k.request y⟩) :
    (shs.findIdx? (·.fits ⟨ks, sd⟩ k x)).isSome = true := by
  obtain ⟨z, hz⟩ := hat
  obtain ⟨sh, hsh, fx, hp⟩ := pendingOf_mem shs id z
  rw [hp] at hz
  rw [List.findIdx?_isSome, List.any_eq_true]
  refine ⟨sh, hsh, decide_eq_true ?_⟩
  simp only [PendingShape.pending, Step.Pending.mk.injEq] at hz
  obtain ⟨-, hsnd, hx, hr⟩ := hz
  refine ⟨requesterShape_eq hsnd, ?_⟩
  obtain ⟨⟨k', x'⟩, ks0, snd, hks⟩ := sh
  exact congr (congrArg ExternalShape.mk (ExternalKind.eq_of_request hr)) hx

def ShapesHold {v : ServiceV T} (shs : List (PendingShape T v.event)) (ds : List (String × (ExternalDeclaredV T))) : Prop :=
  ∀ x, Tazuna.Ir.FromRequester v x → ShapedFrom shs ds x.1 x.2

theorem shapesHold_shapes {v : ServiceV T} : ShapesHold (shapes v) v.declared := by
  intro ⟨snd, req⟩ hf xr x h hx id
  dsimp only at h hf
  subst h
  exact atShapes_start hf hx id

theorem LayoutFacts.shapesHold {v : ServiceV T} (lf : LayoutFacts v) : ShapesHold lf.shapes v.declared :=
  lf.shapes_eq ▸ shapesHold_shapes

theorem LayoutFacts.inSites {v : ServiceV T} (lf : LayoutFacts v) {P : List (AnySite T)} {W : NodeRef → Prop}
    (hv : v.Reach P W) :
    ∀ sh ∈ lf.shapes, sh.InSites P :=
  fun _ h => shapes_inSites hv (lf.mem_shapes h)

end

section
variable {L : Layout T} {e : Ty}
open TermTable

/-- The pending entry value built for the request `req` at constructor `i` whose shape index is `j`. -/
noncomputable abbrev entryVal (X : TermTable) (M : SolverModel) (dE dP dk : Nat) (keyT : List (Σ s, Tm s)) (req : Tm (.dt dE))
    (i j : Nat) : Val :=
  .ctor dP j [.ctor dk 0 (X.dens M keyT), M.sel dE i 0 (X.den M req.id), M.sel dE i 1 (X.den M req.id),
    M.sel dE i 2 (X.den M req.id)]

theorem entryAt_keeps {t : TermTable} (dE dP dk : Nat) (keyT : ArgsIn t) (req : TmIn t (.dt dE)) (k : ExternalKind T e)
    (i j : Nat) : (entryAt L dE dP dk keyT req k i j).Keeps fun X r =>
      ∀ M, X.den M r.id = entryVal X M dE dP dk keyT.val req.tm i j := by
  unfold entryAt
  refine .bind (G.ctor_keeps _ _ _) fun h1 key hk => .bind (G.sel_keeps _) fun h2 a ha => .bind (G.sel_keeps _) fun h3 b hb =>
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

theorem byConstructor_keeps {α : Type} {s : SmtSort} {dE : Nat} {V : TermTable → SolverModel → List (Σ s, Tm s) → Tm (.dt dE) → α → Nat → Val}
    {one : {u : TermTable} → ArgsIn u → TmIn u (.dt dE) → α → Nat → Build u (TmIn · s)}
    (hone : ∀ {u : TermTable} (as : ArgsIn u) (req : TmIn u (.dt dE)) a i, (one as req a i).Keeps fun X r =>
      ∀ M, X.den M r.id = V X M as.val req.tm a i) :
    {t : TermTable} → (dflt : TmIn t s) → (as : ArgsIn t) → (req : TmIn t (.dt dE)) → (i0 : Nat) →
    (js : List (Option α)) → (byConstructor dE one dflt as req i0 js).Keeps fun X r => ∀ M vals i a,
      X.den M req.id = .ctor dE (i0 + i) vals → js[i]? = some (some a) →
      X.den M r.id = V X M as.val req.tm a (i0 + i)
  | _, _, _, _, _, [] => fun _ _ _ _ _ _ _ h => by cases h
  | _, dflt, as, req, i0, none :: js => by
    rw [byConstructor]
    refine (byConstructor_keeps hone dflt as req (i0 + 1) js).mono fun X _ h M vals i a he hj => ?_
    cases i with
    | zero => cases hj
    | succ i =>
      rw [show i0 + (i + 1) = i0 + 1 + i by omega] at he ⊢
      exact h M vals i a he (by simpa using hj)
  | _, dflt, as, req, i0, some a :: js => by
    rw [byConstructor]
    split
    · rename_i hn
      refine (hone as req a i0).mono fun X _ h M vals i a' he hj => ?_
      cases i with
      | zero => cases hj; exact h M
      | succ i => exact absurd (List.all_eq_true.1 hn _ (List.mem_of_getElem? (by simpa using hj))) (by simp)
    · refine .bind (G.is_keeps _) fun h1 g hg => .bind (hone _ _ _ _) fun h2 a' ha =>
        .bind (byConstructor_keeps hone _ _ _ (i0 + 1) js) fun h3 b hb X hX M vals i a'' he hj => ?_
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
        exact hb X l3 M vals i a'' he (by simpa using hj)

/-- The pending entry for a request: at the constructor `i` the request has, the entry of its shape. -/
theorem entryT_keeps {t : TermTable} (dE dP dk : Nat) (dflt : TmIn t (.dt dP)) (keyT : ArgsIn t) (req : TmIn t (.dt dE))
    (js : List (Option (ExternalKind T e × Nat))) : (entryT L dE dP dk dflt keyT req js).Keeps fun X r => ∀ M vals i a,
      X.den M req.id = .ctor dE (0 + i) vals → js[i]? = some (some a) →
      X.den M r.id = entryVal X M dE dP dk keyT.val req.tm (0 + i) a.2 := by
  unfold entryT
  exact byConstructor_keeps (V := fun X M as req (a : ExternalKind T e × Nat) i => entryVal X M dE dP dk as req i a.2)
    (fun as req a i => entryAt_keeps dE dP dk as req a.1 i a.2) dflt keyT req 0 js

/-- An external request's pending entry, as `entryT_keeps` gives its value `w`: related to the entry of the shape the
request was made in, whose pending is the request's. -/
theorem entry_rel {X : TermTable} {M : SolverModel} {v : ServiceV T}
    (lf : LayoutFacts v) {ks : List Ty} (sd : RequesterShape ks)
    {ds : List (String × (ExternalDeclaredV T))} {os : Owners L v.event ds} {js : List (Option (ExternalKind T v.event × Nat))}
    (hjs : shapeIdxs lf.shapes os ⟨ks, sd⟩ = js)
    {dE nE dP nP dk : Nat} (hE : L.find? (.dsl .request [v.event]) = some (dE, nE))
    (hPE : L.find? pendingEntry = some (dP, nP))
    (kv : (Ty.tuple ks).den0 T) {keyT : List (Σ s, Tm s)}
    (hK : RelStructureFree L (.tuple ks) kv (.ctor dk 0 (X.dens M keyT)))
    {req : RequestV T v.event} (hat : ShapedFrom lf.shapes ds (sd.requester kv) req)
    (hreq : req.isExternal = true) {reqT : Tm (.dt dE)}
    (heff : RelV L (.dsl .request [v.event]) req (X.den M reqT.id)) (id : Nat) {w : Val}
    (hw : ∀ vals i a, X.den M reqT.id = .ctor dE (0 + i) vals → js[i]? = some (some a) →
      w = entryVal X M dE dP dk keyT reqT (0 + i) a.2) :
    ∃ xr x, req = .external xr ∧ xr.ownerIn ds = some x ∧ ∃ y,
      RelV L.toLayoutTypes.bare pendingEntry y w ∧
        pendingOf lf.shapes id (lf.entry y) = ⟨id, sd.requester kv, x, xr⟩ := by
  obtain ⟨d, n, i, k, vals, hd, hki, hz, x, rfl, hx⟩ : RequestRel L req (X.den M reqT.id) := (RelWith_dsl L).1 heff
  cases k with
  | own => cases hreq
  | external k =>
    obtain rfl : dE = d := find_det hE hd
    obtain ⟨hk, hj⟩ := shapeIdxs_getElem? (shs := lf.shapes) os ⟨ks, sd⟩ hki
    rw [hjs] at hj
    have hown : (k.request x).ownerIn ds = some (os k hk).1 := (os k hk).2
    obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.1 (fits_of_atShapes (hat _ _ rfl hown 0))
    rw [hfind] at hj
    obtain ⟨hlt, hfit, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hfind
    have hsh : lf.shapes[j]? = some lf.shapes[j] := List.getElem?_eq_getElem hlt
    obtain ⟨fx, hrel, hpend⟩ := fits_pending hfit hx kv hK id
    refine ⟨_, _, rfl, hown, lf.unentry (pendingInj lf.shapes j hsh fx), ?_, ?_⟩
    · obtain ⟨vi, _, rfl, -, ve, _, rfl, -, va, _, rfl, -, rfl⟩ := hx
      rw [hw _ i (k, j) (by rw [hz, Nat.zero_add]) hj]
      have := relAlts_pendingInj (L := L) dP lf.shapes 0 j hsh fx hrel
      simp only [Nat.zero_add] at this
      refine (lf.relV_entry _ _).2 ⟨dP, nP, hPE, ?_⟩
      rw [LayoutFacts.entry_unentry]
      simp only [entryVal, Nat.zero_add, hz]
      simpa [SolverModel.sel] using this
    · rw [LayoutFacts.entry_unentry, pendingOf_inj id lf.shapes j hsh fx, hpend]

end

end Tazuna.Smt
