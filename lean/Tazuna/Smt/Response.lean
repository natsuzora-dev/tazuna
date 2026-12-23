import Tazuna.Smt.Finish

namespace Tazuna.Smt

open Tazuna.Ir

variable {T : Ir.Program}

section
variable {M : SolverModel} {L : Layout T} {P : List (AnySite T)} {W : NodeRef → Prop}

/-- The `j`th slot of a table's value. -/
theorem sel_slotsVal (d dt : Nat) {sv : List (Bool × List Val)} {j : Nat} (hj : j < sv.length) :
    M.sel d 0 j (slotsVal d dt sv) = .ctor dt 0 (.bool sv[j].1 :: sv[j].2) := by
  rw [slotsVal, SolverModel.sel_self _ (by simpa using hj)]
  simp

theorem relAlts_pending {ds : List (String × ExternalDeclaredV T)} {e : Ty} {d : Nat} (id : Nat) : (shs : List (PendingShape T ds e)) → (k0 : Nat) →
    (x : Ty.alts T (pendingAlts k0 shs)) → (w : Val) → RelAlts L d k0 (pendingAlts k0 shs) x w →
    ∃ j sh fx vals, shs[j]? = some sh ∧ w = .ctor d (k0 + j) vals ∧ RelVs L sh.fields fx vals ∧
      pendingOf shs id x = sh.pending id fx
  | sh :: _, k0, .inl fx, _, ⟨vals, hw, h⟩ => ⟨0, sh, fx, vals, rfl, by simpa using hw, h, rfl⟩
  | _ :: shs, k0, .inr y, w, h => by
    obtain ⟨j, sh, fx, vals, hj, hw, h, hp⟩ := relAlts_pending id shs (k0 + 1) y w h
    exact ⟨j + 1, sh, fx, vals, by simpa using hj, by rw [hw]; congr 1; omega, h, hp⟩

theorem find?_perm_ids {e : Ty} {l l' : List (Step.Pending T e)} (h : l.Perm l') (hnd : (l.map (·.id)).Nodup)
    (to : Nat) : l'.find? (·.id == to) = l.find? (·.id == to) := by
  cases hf : l.find? (·.id == to) with
  | none => exact List.find?_eq_none.2 fun x hx => List.find?_eq_none.1 hf x (h.mem_iff.2 hx)
  | some a =>
    have ha := List.mem_of_find?_eq_some hf
    have hpa := List.find?_some hf
    cases hf' : l'.find? (·.id == to) with
    | none => exact absurd hpa (List.find?_eq_none.1 hf' a (h.mem_iff.1 ha))
    | some b =>
      have hb := h.mem_iff.2 (List.mem_of_find?_eq_some hf')
      have hpb := List.find?_some hf'
      simp only [beq_iff_eq] at hpa hpb
      exact congrArg some (nodup_map_inj hnd hb ha (hpb.trans hpa.symm))

theorem find_pending {v : ServiceV T} (lf : LayoutFacts v) :
    (tbl : List (Nat × pendingEntry.den lf.table)) →
    tbl.Pairwise (fun a b => (a.1 == b.1) = false ∧ (b.1 == a.1) = false) → (a : Nat × _) → a ∈ tbl →
    (tbl.map fun x => pendingOf lf.shapes x.1 (lf.entry x.2)).find? (·.id == a.1) = some (pendingOf lf.shapes a.1 (lf.entry a.2))
  | [], _, _, h => by simp at h
  | b :: tbl, hu, a, ha => by
    rw [List.pairwise_cons] at hu
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [pendingOf_id]
    · have hne : (b.1 == a.1) = false := (hu.1 a ha).1
      rw [List.map_cons, List.find?_cons, pendingOf_id, hne]
      exact find_pending lf tbl hu.2 a ha

theorem down_tuple (t : Ty) (ts : List Ty) (h : (Ty.tuple (t :: ts)).isStructureFree T = true) (ht : t.isStructureFree T = true)
    (hts : (Ty.tuple ts).isStructureFree T = true) (x : Ty.dens T (t :: ts)) :
    Ty.down (.tuple (t :: ts)) h x = (Ty.down t ht x.1, Ty.down (.tuple ts) hts x.2) := by
  have hu := Ty.up_tuple (T := T) t ts h ht hts (Ty.down (.tuple (t :: ts)) h x)
  erw [Ty.up_down] at hu
  have e1 : x.1 = Ty.up t ht (Ty.down (.tuple (t :: ts)) h x).1 := congrArg Prod.fst hu
  have e2 : x.2 = Ty.up (.tuple ts) hts (Ty.down (.tuple (t :: ts)) h x).2 := congrArg Prod.snd hu
  rw [e1, e2]; erw [Ty.down_up, Ty.down_up]; rfl

end

/-- Whether the slot `i` of the pending table `w` holds the request `to` names, of the shape `k` (`dP` the entries'
datatype): the case a response's step asks about. -/
def pendingHit (M : SolverModel) (d dt dP k i : Nat) (w to : Val) : Bool :=
  (pendingSlotV M d dt i w).1.toBool && ((pendingSlotV M d dt i w).2.1 == to && (pendingSlotV M d dt i w).2.2.is dP k)

section
variable (L : Layout T) {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}

/-- A request's `ensures` at the entry's captured environment and payload and the response `vc`: whether it holds,
and the condition its run fits the bounds under. A request without one holds. -/
def ensuresTerm {e : Ty} (r : ExternalKind T e) (hi : r.payload.termCoded = true) {X0 : TermTable}
    (ed : Option ((Γ : List Ty) × SiteDef T L Γ [r.payload, responseTy r.result r.rejection] .bool))
    (hed : ∀ d, ed = some d → d.2.Built X0) (E : Found L (.tuple r.ensuresΓ)) (de k : Nat) {t : TermTable}
    (h0 : X0.Le t) (entry : TmIn t (.dt de)) (vc : CodeIn L (responseTy r.result r.rejection) t) :
    Build t fun u => TmIn u .bool × TmIn u .bool :=
  match ed, hed with
  | none, _ => (G.lit true).bind fun _ b => .pure (b, b)
  | some ⟨Γ, d⟩, hd =>
    (G.sel (s := .dt E.d) de k 2 entry).bind fun h1 b2 =>
    (tupleCodes Γ d.hΓ b2 0).bind fun h2 σe =>
    (G.sel de k 1 (entry.lift (by le_chain))).bind fun h3 b1 =>
    let ic := CodeIn.ofTerm hi b1
    (SiteDef.call (hd _ rfl) (by le_chain) (σe.lift h3) (.cons ic (vc.up (by le_chain)).single)).bind
      fun _ o =>
    (G.andT o.2.1 o.2.2).bind fun h5 c => .pure ((CodeIn.term rfl o.1).lift h5, c)

end

section
variable {M : SolverModel} {L : Layout T} {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}

theorem filter_pendingList {v : ServiceV T} (lf : LayoutFacts v) (to : Nat)
    (xs : List (Nat × pendingEntry.den lf.table)) :
    (xs.filter fun e => !((to == e.1) || (e.1 == to))).map (fun x => pendingOf lf.shapes x.1 (lf.entry x.2)) =
      (xs.map fun x => pendingOf lf.shapes x.1 (lf.entry x.2)).filter (·.id != to) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp, pendingOf_id, bne]
  by_cases h : e.1 = to
  · simp [h]
  · simp [h, Ne.symm h]

end

section
variable {v : ServiceV T}

def ensuresFits (S : Ty → Nat) {i a : Ty} : Option (Fun T (Ty.fn [i, a] .bool)) → i.den0 T → a.den0 T → Prop
  | none, _, _ => True
  | some f, x, y => (f.fits S).1 ∧ f.appFits S (x, y, ())

end

section
variable {L : Layout T}
open TermTable

theorem EnsuresOk.built {e : Ty} {r : ExternalKind T e} {X : TermTable}
    {ed : Option ((Γ : List Ty) × SiteDef T L Γ [r.payload, responseTy r.result r.rejection] .bool)}
    (h : EnsuresOk X r ed) : ∀ d, ed = some d → d.2.Built X := fun d hd => by
  rcases h with ⟨-, h⟩ | ⟨Γ, _, dΓ, -, h, hok⟩
  · rw [h] at hd; cases hd
  · rw [h] at hd; cases hd; exact hok.built

/-- A request's `ensures` at an entry holding the payload and the captured environment: the condition is exact for
the check fitting, and where it holds the term is whether the check holds. -/
theorem ensuresTerm_keeps {e : Ty} (r : ExternalKind T e) (hi : r.payload.termCoded = true)
    {ed : Option ((Γ : List Ty) × SiteDef T L Γ [r.payload, responseTy r.result r.rejection] .bool)}
    {X0 : TermTable} (hed : EnsuresOk X0 r ed) (E : Found L (.tuple r.ensuresΓ)) (de k : Nat)
    {t : TermTable} (h0 : X0.Le t) (entry : TmIn t (.dt de)) (vc : CodeIn L (responseTy r.result r.rejection) t)
    (hd1 : r.payload.isStructureFree T = true) (hd2 : (Ty.tuple r.ensuresΓ).isStructureFree T = true)
    (hans : (responseTy r.result r.rejection).isStructureFree T = true) :
    (ensuresTerm L r hi ed hed.built E de k h0 entry vc).Keeps fun X o =>
      ∀ M (x : r.payload.den0 T) (env : (Ty.tuple r.ensuresΓ).den0 T)
        (a : (responseTy r.result r.rejection).den0 T) (v0 v1 v2 v3 : Val),
        X.den M entry.id = .ctor de k [v0, v1, v2, v3] →
        RelV (T := T) L r.payload (Ty.up _ hd1 x) v1 → RelV (T := T) L (.tuple r.ensuresΓ) (Ty.up _ hd2 env) v2 →
        Smt.Rel (T := T) M L t _ (Ty.up _ hans a) vc.val →
        (X.Holds M o.2.tm ↔ ensuresFits L.count (r.ensures.fn env).get? x a) ∧
        (X.Holds M o.2.tm → (X.den M o.1.id).toBool = ensuresHolds (r.ensures.fn env).get? x a) := by
  obtain ⟨_, si, so, sj, ens, _, _⟩ := r
  cases ens with
  | command =>
    obtain rfl : ed = none := by
      rcases hed with ⟨-, h⟩ | ⟨_, _, _, h, -⟩
      · exact h
      · simp [Ensures.get?] at h
    simp only [ensuresTerm]
    refine .bind (G.lit_keeps true) fun _ b hb => fun X hX M x env a _ _ _ _ _ _ _ _ =>
      ⟨iff_of_true (holds_of_true (c := b.tm) (hb X hX) M) trivial, fun _ => ?_⟩
    dsimp only [Build.pure]
    simp [hb X hX M, ensuresHolds, Ensures.fn, Ensures.get?]
  | query es =>
    have hb := hed.built
    rcases hed with ⟨h, -⟩ | ⟨Γ, es', dΓ, h, rfl, hd⟩
    · simp [Ensures.get?] at h
    obtain ⟨Γ', es⟩ := es
    simp only [Ensures.get?, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    simp only [ensuresTerm]
    refine .bind (G.sel_keeps _) fun {t1} h1 b2 hb2 => ?_
    refine .bind (tupleCodes_keeps (T := T) Γ' es.site.coded b2 0) fun {t2} h2 σe hσ => ?_
    refine .bind (G.sel_keeps _) fun {t3} h3 b1 hb1 => ?_
    refine .bind (SiteDef.call_exact hd (by le_chain) _ _) fun {t4} h4 o ho => ?_
    refine .bind (G.andT_holds _ _) fun {t5} h5 c hc => fun X hX M x env a v0 v1 v2 v3 hen hx henv ha => ?_
    dsimp only [Build.pure]
    have l3X : t3.Le X := by le_chain
    have l3 : t.Le t3 := by le_chain
    have hen3 : t3.den M entry.id = .ctor de k [v0, v1, v2, v3] := by
      rw [← den_le l3X M (entry.valid.le l3).1]; exact hen
    obtain ⟨dn, nn, vals, hfe, hv2e, hrel2⟩ := (RelWith_tuple L).1 henv
    obtain rfl := find_det hfe E.h
    have hσe : Rels M L t3 Γ' (Ty.up _ es.site.hΓ env) σe.val := hσ t3 h3 M [] vals _
      (by rw [hb2 t3 (by le_chain) M, hen3, SolverModel.sel_self _ (by simp)]; simpa using hv2e) rfl hrel2
    have hic : Smt.Rel (T := T) M L t3 si (Ty.up _ hd1 x) (CodeIn.ofTerm hi b1).val :=
      (rel_ofTerm (.refl _)).2
        (by rw [hb1 t3 (.refl _) M, TmIn.lift_id, hen3, SolverModel.sel_self _ (by simp)]; exact hx)
    have hte2 : (Ty.tuple [si, responseTy so none]).isStructureFree T = true := by simp [hd1, hans]
    have E := ho X (by le_chain) M env hσe _ (rels2 hd1 hans hte2 hic (ha.le l3))
    rw [hc X hX M]
    refine ⟨?_, fun hc3 => ?_⟩
    · simp only [Ensures.fn, Ensures.get?, ensuresFits]
      exact ⟨fun ⟨a, b⟩ => ⟨E.1.1 a, (E.2.1 a).1 b⟩, fun ⟨a, b⟩ => ⟨E.1.2 a, (E.2.1 (E.1.2 a)).2 b⟩⟩
    · have hrs := E.2.2 hc3.1 hc3.2
      erw [(es.fn env).eval_up hte2 (r := .bool) rfl] at hrs
      exact congrArg Val.toBool ((RelWith_bool L).1 ((rel_term rfl _ (by le_chain)).1 hrs))

end

structure ResponseOut (L : Layout T) (v : ServiceV T) (lf : LayoutFacts v) where
  hit : Tm .bool
  holds : Tm .bool
  finish : FinishOut L v lf

structure ResponseOut.Valid {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : ResponseOut L v lf) : Prop where
  hit : o.hit.Valid X
  holds : o.holds.Valid X
  finish : o.finish.Valid X

theorem ResponseOut.Valid.le {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {o : ResponseOut L v lf}
    {X X' : TermTable} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨h.hit.le hle, h.holds.le hle, FinishOut.Valid.le h.finish hle⟩

/-- A response's out lines whose terms are in `u`: the plain record with one proof. -/
abbrev ResponseIn (L : Layout T) (v : ServiceV T) (lf : LayoutFacts v) := In (α := ResponseOut L v lf) ResponseOut.Valid

section
variable (L : Layout T) {P : List (AnySite T)} {W : NodeRef → Prop}

/-- A response step from `S`, answering with `answer` the request `request` names, read from the pending slot `j` as one of
shape `k`: whether the slot holds that request, whether its ensures holds, the second half, and its condition. -/
def encodeResponse {v : ServiceV T} [Runnable v] {lf : LayoutFacts v} (senv : ServiceEnv L v lf)
    (k : Fin (shapes v).length) (j : Fin senv.nT) (live : Option (List SiteName)) {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (request : TmIn t .int)
    (answer : TmIn t (L.sort (responseTy (lf.shape k).result (lf.shape k).rejection))) :
    Build t (fun u => ResponseIn L v lf u × TmIn u .bool) :=
  have hm : (lf.shape k) ∈ lf.shapes := List.getElem_mem _
  have hsh := senv.tys.shapes _ (lf.mem_shapes hm)
  have hrd := senv.ok.responses _ (PerItem.get_mem _ (lf.shapeAt k))
  have hans := (lf.shape k).response_isStructureFree
  have hd : (lf.shape k).payload.isStructureFree T = true ∧ (Ty.tuple (lf.shape k).ensuresΓ).isStructureFree T = true := by
    have h := (lf.shape k).toExternalKind.fields_isStructureFree
    simp only [ExternalKind.fields, Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_eq_true,
      Bool.and_true] at h
    exact ⟨h.1, by rw [Ty.isStructureFree_tuple]; exact h.2.1⟩
  have hpv := S.valid.pending
  let PE : Found L pendingEntry := ⟨senv.dP, senv.nP, senv.hPE⟩
  (G.slotsOf (L.dtOf pendingTable) senv.dtT senv.nT [L.sort (.dsl .fresh []), L.sort pendingEntry]
    S.pending).bind fun {t1} h1 PS =>
  (pendingSlotAt L T (L.dtOf pendingTable) senv.dtT j (S.pending.lift h1)).bind fun {t2} h2 sl =>
  have hev : (PE.view sl.val.entry).Valid t2 := found_view_valid _ sl.2.2.2.1
  have hid : sl.val.id.Valid t2 := sl.2.2.1
  (G.eq ⟨sl.val.id.id, hid⟩ (request.lift (by le_chain))).bind fun {t3} h3 eqT =>
  (G.is PE.d k ⟨(PE.view sl.val.entry).id, hev.le h3⟩).bind fun {t4} h4 isT =>
  (G.and (eqT.lift h4) isT).bind fun {t5} h5 a1 =>
  (G.and ⟨sl.val.flag.id, sl.2.1.le (by le_chain)⟩ a1).bind fun {t6} h6 hit =>
  (G.sel (s := .dt (senv.responseΓs _ hm).d) PE.d k 3
    ⟨(PE.view sl.val.entry).id, hev.le (by le_chain)⟩).bind fun {t7} h7 b3 =>
  (tupleCodes (lf.shape k).responseΓ (lf.shape k).onResponse.2.site.coded b3 0).bind fun {t8} h8 σa =>
  let vc : CodeIn L (responseTy (lf.shape k).result (lf.shape k).rejection) t8 :=
    CodeIn.ofTerm (responseTy_termCoded hsh.2 _) (answer.lift (by le_chain))
  (encodeOnResponse L senv.events hrd.onResponse (X0 := senv.tab) (h0.trans (by le_chain)) σa vc).bind fun {t9} h9 oe =>
  (ensuresTerm L (lf.shape k).toExternalKind hsh.1 _ hrd.ensures.built (senv.ensuresΓs _ hm) senv.dP k (h0.trans (by le_chain))
    ⟨(PE.view sl.val.entry).id, hev.le (by le_chain)⟩ (vc.lift h9)).bind fun {t10} h10 en =>
  (G.int 0).bind fun {t11} h11 q =>
  have l11 : t.Le t11 := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans
    (by le_chain)))))))))
  (encodeEvents L senv oe.1.val (by le_chain) (oe.1.valid.le (by le_chain)) (S.now.lift l11)
    (StateIn.running (S.lift l11) q)).bind fun {t12} h12 eo =>
  have hPS12 : SlotsValid t12 PS.val := PS.valid.le
    (by le_chain)
  (G.keepQs (.made fun _ p => G.eq p.1 p.2) (request.lift (by le_chain)) ⟨PS.val, hPS12⟩).bind fun {t13} h13 qs =>
  (G.filterSlots PS.val qs.val (hPS12.le h13) qs.valid).bind fun {t14} h14 kept =>
  (G.slotsTerm (L.dtOf pendingTable) senv.dtT kept).bind fun {t15} h15 pT =>
  (encodeFinish L senv live (by le_chain) (S.now.lift (by le_chain))
    (S.fresh.lift (by le_chain)) pT
    (eo.1.lift (by le_chain))).bind fun {t16} h16 fr =>
  (G.lit true).bind fun {t17} h17 tu =>
  (G.andT (eo.2.lift (by le_chain)) (fr.2.lift h17)).bind fun {t18} h18 a4 =>
  (G.ite (en.1.lift (by le_chain)) a4 (tu.lift h18)).bind fun {t19} h19 i1 =>
  (G.andT (en.2.lift (by le_chain)) i1).bind fun {t20} h20 a3 =>
  (G.andT (oe.2.2.lift (by le_chain)) a3).bind fun {t21} h21 a2 =>
  (G.andT (oe.2.1.lift (by le_chain)) a2).bind
    fun {t22} h22 a1' =>
  (G.ite (hit.lift (by le_chain)) a1' (tu.lift (by le_chain))).bind
    fun {t23} h23 cond =>
  .pure (⟨⟨hit.tm, en.1.tm, fr.1.val⟩, (hit.lift (by le_chain)).valid,
    en.1.valid.le (by le_chain),
    fr.1.valid.le (by le_chain)⟩, cond)

end

section
variable {v : ServiceV T}

def responseFits {v : ServiceV T} [Runnable v] (S : Ty → Nat) (w : Written) (s : State v)
    (p : Step.Pending T v.event) (to : Nat) (a : (t : Ty) × t.den0 T) : Prop :=
  match Ty.same a.1 (responseTy p.request.result p.request.rejection) with
  | none => True
  | some ⟨h⟩ =>
    let evs := p.request.onResponse.fn (h ▸ a.2, ())
    (p.request.onResponse.fits S).1 ∧ p.request.onResponse.appFits S (h ▸ a.2, ()) ∧
      ensuresFits S p.request.ensures.get? p.request.value (h ▸ a.2) ∧
      (p.request.holds (h ▸ a.2) = true →
        eventsFit S (s.filterPending (·.id != to)) evs ∧
          finishFits S w (Step.applyEvents { state := s.filterPending (·.id != to) } evs))

end

def ResponseOut.Rel (X : TermTable) (M : SolverModel) (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v)
    (s : State v) (to : Nat) (o : ResponseOut L v lf) (r : Stepped v) : Prop :=
  if (X.den M o.holds.id).toBool then Finished X M L lf o.finish s { state := s.filterPending (·.id != to) } r
  else r = ⟨s, .halted (.notEnabled .responseBreaks), [], []⟩

section
variable {L : Layout T} {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
open TermTable

theorem holds_guarded {X : TermTable} {M : SolverModel} {c h a : Tm .bool} {B C : Prop}
    (hc : X.Holds M c ↔ (X.Holds M h → X.Holds M a)) (H : X.Holds M h → (X.Holds M a ↔ B) ∧ (X.Holds M a → C)) :
    (X.Holds M c ↔ (X.Holds M h → B)) ∧ (X.Holds M c → X.Holds M h → C) :=
  ⟨hc.trans ⟨fun g hh => (H hh).1.1 (g hh), fun g hh => (H hh).1.2 (g hh)⟩, fun g hh => (H hh).2 (hc.1 g hh)⟩

theorem encodeResponse_keeps [Runnable v] (chk : Checked P W v) {lf : LayoutFacts v} (senv : ServiceEnv L v lf)
    (k : Fin (shapes v).length) (j : Fin senv.nT) {live : Option (List SiteName)} {J : Step.Acc v → Prop}
        (hJc : CascadeInv live J) {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (request : TmIn t .int)
    (answer : TmIn t (L.sort (responseTy (lf.shape k).result (lf.shape k).rejection))) :
    (encodeResponse L senv k j live h0 S request answer).Keeps fun X r =>
      (∀ M, X.den M r.1.val.hit.id = .bool (pendingHit M (L.dtOf pendingTable) senv.dtT senv.dP k j
        (X.den M S.val.pending.id) (X.den M request.id))) ∧
      ∀ M, (v.apply.toClosure.fits L.count).1 → RuleV.fits L.count v.invariants → SitesFit L v →
      ∀ (s : State v), Step.PendingInv P s → StateRel X M L lf S.val s → ∀ (to : Nat)
        (value : (responseTy (lf.shape k).result (lf.shape k).rejection).den0 T), X.den M request.id = .int (Int.ofNat to) →
        RelV (T := T) L _ (Ty.up _ (lf.shape k).response_isStructureFree value) (X.den M answer.id) →
        (∀ env : (Ty.tuple (lf.shape k).responseΓ).den0 T,
          J (Step.applyEvents { state := s.filterPending (·.id != to) } (((lf.shape k).onResponse.2.fn env).fn (value, ())))) →
        (X.Holds M r.2.tm ↔ (X.Holds M r.1.val.hit →
          ∀ p, s.pending.find? (·.id == to) = some p → responseFits L.count L.written s p to ⟨_, value⟩)) ∧
        (X.Holds M r.2.tm → X.Holds M r.1.val.hit →
          r.1.val.Rel X M L lf s to (step v s (.response to ⟨_, value⟩)) ∧
          ∀ p, s.pending.find? (·.id == to) = some p →
            ∀ h : responseTy (lf.shape k).result (lf.shape k).rejection = responseTy p.request.result p.request.rejection,
            p.request.holds (h ▸ value) = true →
            QueueCoded L (Step.applyEvents { state := s.filterPending (·.id != to) }
              (p.request.onResponse.fn (h ▸ value, ())))) := by
  let sh := (lf.shape k)
  have hk : lf.shapes[(k : Nat)]? = some sh := List.getElem?_eq_getElem (lf.shapeAt k).2
  have hm : sh ∈ lf.shapes := List.getElem_mem _
  have hsh := senv.tys.shapes _ (lf.mem_shapes hm)
  have hrd := senv.ok.responses _ (PerItem.get_mem _ (lf.shapeAt k))
  have hans := sh.response_isStructureFree
  have hev0 : v.event.isStructureFree T = true := by
    have := sh.onResponse.2.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.2
  have hStructureFree := sh.toExternalKind.fields_isStructureFree
  simp only [ExternalKind.fields, Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_eq_true,
    Bool.and_true] at hStructureFree
  obtain ⟨hd1, hd2, hd3⟩ := hStructureFree
  replace hd2 : (Ty.tuple sh.ensuresΓ).isStructureFree T = true := by rw [Ty.isStructureFree_tuple]; exact hd2
  replace hd3 : (Ty.tuple sh.responseΓ).isStructureFree T = true := by rw [Ty.isStructureFree_tuple]; exact hd3
  unfold encodeResponse
  refine Build.Keeps.bind (G.slotsOf_keeps _) fun {t1} h1 PS hPS => ?_
  refine Build.Keeps.bind (pendingSlotAt_keeps L T _ _) fun {t2} h2 sl hslb => ?_
  refine Build.Keeps.bind (G.eq_keeps _ _) fun {t3} h3 eqT heq => ?_
  refine Build.Keeps.bind (G.is_keeps _) fun {t4} h4 isT his => ?_
  refine Build.Keeps.bind (G.and_keeps _ _) fun {t5} h5 a1 ha1 => ?_
  refine Build.Keeps.bind (G.and_keeps _ _) fun {t6} h6 hit hhit => ?_
  refine Build.Keeps.bind (G.sel_keeps _) fun {t7} h7 b3 hb3 => ?_
  refine Build.Keeps.bind (tupleCodes_keeps (T := T) _ _ b3 0) fun {t8} h8 σa hσa => ?_
  refine Build.Keeps.bind (encodeOnResponse_keeps (site := sh.onResponse.2) _ _ hev0 hans _ _ _) fun {t9} h9 oe hoe => ?_
  refine Build.Keeps.bind (ensuresTerm_keeps sh.toExternalKind hsh.1 hrd.ensures (senv.ensuresΓs _ hm) senv.dP k _ _ _ hd1 hd2 hans)
    fun {t10} h10 en hen => ?_
  refine Build.Keeps.bind (G.int_keeps _) fun {t11} h11 q hq => ?_
  refine Build.Keeps.bind (encodeEvents_acc chk senv _ _ _ _ _) fun {t12} h12 eo heo => ?_
  refine Build.Keeps.bind (.forall fun M => G.keepQs_keeps (T := lf.table) (M := M) (k := .dsl .fresh []) (eq := .made fun _ p => G.eq p.1 p.2)
    (E := ETab (L.toLayoutTypes.bare (T := lf.table)) (.dsl .fresh []) pendingEntry) (G.eqMeans_eq rfl) _ _ Prod.fst G.etab_first) fun {t13} h13 qs hqs => ?_
  refine Build.Keeps.bind (G.filterSlots_keeps _ _ _ _) fun {t14} h14 kept hkept => ?_
  refine Build.Keeps.bind (G.slotsTerm_keeps _) fun {t15} h15 pT hpT => ?_
  refine Build.Keeps.bind (encodeFinish_keeps chk _ hJc _ _ _ _ _) fun {t16} h16 fr hfr => ?_
  refine Build.Keeps.bind (G.lit_keeps _) fun {t17} h17 tu ht => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun {t18} h18 a4 ha4 => ?_
  refine Build.Keeps.bind (G.ite_holds _ _ _) fun {t19} h19 i1 hi1 => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun {t20} h20 a3 ha3 => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun {t21} h21 a2 ha2 => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun {t22} h22 a1' ha1' => ?_
  refine Build.Keeps.bind (G.ite_holds _ _ _) fun {t23} h23 cond hcond => fun X hX => ?_
  dsimp only [Build.pure]
  obtain ⟨PS, PSh⟩ := PS
  obtain ⟨sl, slh⟩ := sl
  obtain ⟨evs, c1, c2⟩ := oe
  obtain ⟨holds, c3⟩ := en
  obtain ⟨⟨o, eoh⟩, c4⟩ := eo
  obtain ⟨qs, qsh⟩ := qs
  obtain ⟨kept, kepth⟩ := kept
  obtain ⟨⟨fo, hfoV⟩, cf⟩ := fr
  have hev : (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ sl.entry).Valid t2 := found_view_valid _ slh.2.2.1
  have x22 : t22.Le X := by le_chain
  have x21 : t21.Le X := by le_chain
  have x20 : t20.Le X := by le_chain
  have x19 : t19.Le X := by le_chain
  have x18 : t18.Le X := by le_chain
  have x17 : t17.Le X := by le_chain
  have x16 : t16.Le X := by le_chain
  have x15 : t15.Le X := by le_chain
  have x14 : t14.Le X := by le_chain
  have x13 : t13.Le X := by le_chain
  have x12 : t12.Le X := by le_chain
  have x11 : t11.Le X := by le_chain
  have x10 : t10.Le X := by le_chain
  have x9 : t9.Le X := by le_chain
  have x8 : t8.Le X := by le_chain
  have x7 : t7.Le X := by le_chain
  have x6 : t6.Le X := by le_chain
  have x5 : t5.Le X := by le_chain
  have x4 : t4.Le X := by le_chain
  have x3 : t3.Le X := by le_chain
  have x2 : t2.Le X := by le_chain
  have x1 : t1.Le X := by le_chain
  have x0 : t.Le X := by le_chain
  refine ⟨fun M => ?_, fun M hfA hfI hcfx s hsinv hR to value hto hval hJ => ?_⟩
  · have hD : (X.den M sl.flag.id, X.den M sl.id.id, X.den M sl.entry.id) =
        pendingSlotV M (L.dtOf pendingTable) senv.dtT j (X.den M S.val.pending.id) := hslb X x2 M
    simp only [pendingSlotV, Prod.mk.injEq] at hD
    obtain ⟨hd1, hd2, hd3⟩ := hD
    show X.den M hit.id = _
    rw [hhit X x6 M, ha1 X x5 M, TmIn.lift_id, heq X x3 M, his X x4 M]
    simp only [pendingHit, pendingSlotV, TmIn.lift_id, ← hd1, ← hd2, ← hd3, toBool_bool]
    rfl
  have htX : X.Holds M tu.tm := holds_of_true (c := tu.tm) (ht X x17) M
  have hcondH : X.Holds M cond.tm ↔ (X.Holds M hit.tm → X.Holds M a1'.tm) := by
    rw [hcond X hX M]; simp only [TmIn.lift_tm, htX, implies_true, and_true]
  have ha1H := ha1' X x22 M
  have ha2H := ha2 X x21 M
  have ha3H := ha3 X x20 M
  have ha4H := ha4 X x18 M
  have hi1H : X.Holds M i1.tm ↔ (X.Holds M holds.tm → X.Holds M a4.tm) := by
    rw [hi1 X x19 M]; simp only [TmIn.lift_tm, htX, implies_true, and_true]
  refine holds_guarded hcondH fun hhitH => ?_
  have hhb := hhitH
  simp only [Holds, TmIn.tm, TmIn.lift_id, hhit X x6 M, ha1 X x5 M, heq X x3 M,
    his X x4 M, toBool_bool, Bool.and_eq_true] at hhb
  obtain ⟨hhf, hheq, hhis⟩ := hhb
  obtain ⟨tbl, htbl, hlist⟩ := hR.pending
  obtain ⟨sv, ys, hv, hl, hw, hperm, hh⟩ := table_val htbl senv.hT
  have hjl : (j : Nat) < sv.length := by rw [hl]; exact j.2
  have hD : (X.den M sl.flag.id, X.den M sl.id.id, X.den M sl.entry.id) =
      pendingSlotV M (L.dtOf pendingTable) senv.dtT j (X.den M S.val.pending.id) := hslb X x2 M
  have hsel : M.sel (L.dtOf pendingTable) 0 j (X.den M S.val.pending.id) =
      .ctor senv.dtT 0 (.bool (sv[(j : Nat)]'hjl).1 :: (sv[(j : Nat)]'hjl).2) := by
    rw [hv]; exact sel_slotsVal _ _ hjl
  obtain ⟨hflag, hdens⟩ : X.den M sl.slot.1.id = .bool (sv[(j : Nat)]'hjl).1 ∧
      sl.slot.2.dens X M = (sv[(j : Nat)]'hjl).2 := by
    have hl2 := hw _ (List.getElem_mem hjl)
    generalize sv[(j : Nat)]'hjl = p at hsel hl2 ⊢
    obtain ⟨b, vs⟩ := p
    match vs, hl2 with
    | [y, z], _ => rw [pendingSlotV, hsel] at hD; simpa [PendingSlot.slot, SlotItems.dens] using hD
  have hmem : sv[(j : Nat)]'hjl ∈ sv := List.getElem_mem hjl
  generalize sv[(j : Nat)]'hjl = pj at hflag hdens hmem
  obtain ⟨b, vs⟩ := pj
  simp only [PendingSlot.slot] at hflag
  rw [hflag, toBool_bool] at hhf
  subst hhf
  obtain ⟨y, hy, zk, zv, hxs, hzk, hzv⟩ := forall2_mem_right hh _ (by
    simp only [occupied, List.mem_filterMap]; exact ⟨_, hmem, rfl⟩)
  subst hxs
  simp only [PendingSlot.slot, SlotItems.dens, List.cons.injEq, and_true] at hdens
  obtain ⟨htk, hte⟩ := hdens
  have hkey : (y.1 : Nat) = to := by
    have e := Val.eq_of_beq _ _ hheq
    replace hzk : zk = Val.int (Int.ofNat y.1) := (RelWith_dsl L).1 hzk
    rw [htk, hzk, hto] at e
    exact Int.ofNat.inj (Val.int.inj e)
  obtain ⟨d', n', hf', hra⟩ := (lf.relV_entry _ _).1 hzv
  obtain rfl := find_det hf' senv.hPE
  obtain ⟨j', sh', fx, vals, hj', hzv', hfx, hpo⟩ := relAlts_pending (L := L) to lf.shapes 0 (lf.entry y.2) zv hra
  have hjk : j' = k := by
    have := hhis
    erw [hte, hzv'] at this
    simp [Val.is] at this; omega
  subst j'
  have hfind : s.pending.find? (·.id == to) = some (sh'.pending to fx) := by
    rw [find?_perm_ids hlist (pendingList_nodup _ tbl), ← hpo, ← hkey]
    exact find_pending lf tbl.1 tbl.2 y (hperm.mem_iff.1 hy)
  have hsh' := Option.some.inj (hj'.symm.trans hk)
  subst hsh'
  obtain ⟨f0, f1, f2, f3, ⟨⟩⟩ := fx
  obtain ⟨v0, vs0, rfl, -, v1, vs1, rfl, hv1, v2, vs2, rfl, hv2, v3, vs3, rfl, hv3, rfl⟩ := hfx
  have hentX : X.den M (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ sl.entry).id = .ctor senv.dP (k : Nat) [v0, v1, v2, v3] := by
    erw [hte, hzv']; simp
  have hd0 : (Ty.tuple sh.requester.fields).isStructureFree T = true := sh.requester.fields_isStructureFree
  have hdown : Ty.down (.tuple sh.fields) sh.fields_isStructureFree (f0, f1, f2, f3, ()) =
      (Ty.down _ hd0 f0, Ty.down _ hd1 f1, Ty.down _ hd2 f2, Ty.down _ hd3 f3, ()) := by
    simp only [PendingShape.fields, ExternalKind.fields]
    have e2 : (Ty.tuple [Ty.tuple sh.ensuresΓ, Ty.tuple sh.responseΓ]).isStructureFree T = true := by
      simp [hd2, hd3]
    have e1 : (Ty.tuple [sh.payload, Ty.tuple sh.ensuresΓ, Ty.tuple sh.responseΓ]).isStructureFree T = true := by
      simp [hd1, hd2, hd3]
    have e3 : (Ty.tuple [Ty.tuple sh.responseΓ]).isStructureFree T = true := by
      simp [hd3]
    erw [down_tuple _ _ _ hd0 e1, down_tuple _ _ _ hd1 e2, down_tuple _ _ _ hd2 e3, down_tuple _ _ _ hd3 rfl]
    rfl
  have hY1 : (Ty.down (.tuple sh.fields) sh.fields_isStructureFree (f0, f1, f2, f3, ())).2.1 = Ty.down _ hd1 f1 := by rw [hdown]
  have hY2 : (Ty.down (.tuple sh.fields) sh.fields_isStructureFree (f0, f1, f2, f3, ())).2.2.1 = Ty.down _ hd2 f2 := by
    rw [hdown]
  have hY3 : (Ty.down (.tuple sh.fields) sh.fields_isStructureFree (f0, f1, f2, f3, ())).2.2.2.1 = Ty.down _ hd3 f3 := by
    rw [hdown]
  obtain ⟨da', na', vals3, hfa, hv3e, hrel3⟩ := (RelWith_tuple L).1 hv3
  obtain rfl := find_det hfa (senv.responseΓs sh hm).h
  have l8X : t8.Le X := x8
  have hent8 : t8.den M (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ sl.entry).id =
      .ctor senv.dP (k : Nat) [v0, v1, v2, v3] := by
    rw [← den_le l8X M (hev.le (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))).1]; exact hentX
  have hσa8 : Rels M L t8 sh.responseΓ f3 σa.val := hσa t8 (Le.refl _) M [] vals3 f3
    (by rw [hb3 t8 h8 M, hent8, SolverModel.sel_self _ (by simp)]; simpa [sh, Fin.getElem_fin] using hv3e) rfl hrel3
  have x08 : t.Le t8 := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))
  have hvcR8 : Smt.Rel M L t8 _ (Ty.up _ hans value)
      (CodeIn.ofTerm (L := L) (responseTy_termCoded hsh.2 _) (answer.lift x08)).val :=
    (rel_ofTerm (.refl _)).2 (by erw [← den_le l8X M (answer.valid.le x08).1]; exact hval)
  have hOA : (sh.pending to (f0, f1, f2, f3, ())).request.onResponse = sh.onResponse.2.fn (Ty.down _ hd3 f3) := by
    show sh.onResponse.2.fn _ = _; rw [hY3]
  have hEns : (sh.pending to (f0, f1, f2, f3, ())).request.ensures = sh.ensures.fn (Ty.down _ hd2 f2) := by
    show Ensures.fn _ _ = _; rw [hY2]
  have hValR : (sh.pending to (f0, f1, f2, f3, ())).request.value = Ty.down _ hd1 f1 := hY1
  have hholds : (sh.pending to (f0, f1, f2, f3, ())).request.holds value =
      (ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value) := by
    simp only [ExternalRequestV.holds, hEns, hValR]
    exact rfl
  have OA := hoe X x9 M (Ty.down _ hd3 f3) value (by rw [Ty.up_down]; exact hσa8) hvcR8
  have hens := hen X x10 M (Ty.down _ hd1 f1) (Ty.down _ hd2 f2) value v0 v1 v2 v3 hentX
    (by rw [Ty.up_down]; exact hv1) (by rw [Ty.up_down]; exact hv2) (hvcR8.le h9)
  have FN := (hfr X x16).2 M hfA hfI hcfx s
  have hq0 : X.den M q.id = .int ((0 : Nat) : Int) := hq X x11 M
  have hrem : PendingRel L lf (X.den M pT.id) (s.pending.filter (·.id != to)) := by
    have hkeyR : RelV (L.toLayoutTypes.bare (T := lf.table)) (.dsl .fresh []) (show (Ty.dsl .fresh []).den lf.table from to)
        (X.den M request.id) := (RelWith_dsl L).2 hto
    have hA := (hqs X x13 M).2 _ sv ys hkeyR ((hPS X x1).2 M sv hv hl hw) hh
    obtain ⟨sv', hS', hh', hsnd⟩ := (hkept X x14).2 M sv ys hA
    have hl' : sv'.length = senv.nT := by rw [← hl]; simpa using congrArg List.length hsnd
    have hw' : ∀ p ∈ sv', p.2.length = 2 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    let Q := fun (e : (Ty.dsl .fresh []).den lf.table × pendingEntry.den lf.table) =>
      !((Ty.dsl .fresh []).deq lf.table (to : Nat) e.1 || (Ty.dsl .fresh []).deq lf.table e.1 (to : Nat))
    let tbl' : PendingVal lf := ⟨tbl.1.filter Q, tbl.2.filter _⟩
    have hrel := table_rel (x := tbl') senv.hT (hpT X x15 M sv' hS') hl' hw'
      (hperm.filter _) hh'
    exact ⟨tbl', hrel, (List.Perm.of_eq (filter_pendingList lf to tbl.1)).trans (hlist.filter _)⟩
  let s' : State v := s.filterPending (·.id != to)
  have EV := fun sv hS evs hev => (heo X x12).2 M hfA { state := s' } sv hS evs hev hR.now ⟨hR.data, hR.machines⟩
  have hinv' : Step.PendingInv P s' := hsinv.filterPending _
  have hok' := applyEvents_ok chk.reach { state := s' } rfl hinv'
  have hb : X.Holds M c3.tm → (X.Holds M holds.tm ↔
      ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value = true) := fun hc3 => by
    exact iff_of_eq (congrArg (· = true) (hens.2 hc3))
  refine ⟨?_, fun hc => ?_⟩
  · have hdom : (∀ p, s.pending.find? (·.id == to) = some p → responseFits L.count L.written s p to ⟨_, value⟩) ↔
        responseFits L.count L.written s (sh.pending to (f0, f1, f2, f3, ())) to ⟨_, value⟩ :=
      ⟨fun h => h _ hfind, fun h p hp => by rw [hfind] at hp; cases hp; exact h⟩
    rw [hdom]
    show _ ↔ responseFits L.count L.written s (sh.pending to (f0, f1, f2, f3, ())) to
      ⟨responseTy (sh.pending to (f0, f1, f2, f3, ())).request.result (sh.pending to (f0, f1, f2, f3, ())).request.rejection,
        value⟩
    simp only [responseFits, Ty_same_rfl]
    rw [hOA, hEns, hValR, hholds]
    have e45 : X.Holds M c1.tm → X.Holds M c2.tm → X.Holds M c3.tm →
        (X.Holds M i1.tm ↔
        (ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value = true →
          eventsFit L.count s' ((sh.onResponse.2.fn (Ty.down _ hd3 f3)).fn (value, ())) ∧
            finishFits L.count L.written (Step.applyEvents { state := s' }
              ((sh.onResponse.2.fn (Ty.down _ hd3 f3)).fn (value, ()))))) := by
      intro hc1 hc2 hc3
      obtain ⟨svl, hSl, hhl⟩ := OA.2.2 hc1 hc2
      rw [hi1H, hb hc3]
      refine imp_congr_right fun _ => ?_
      rw [ha4H]
      have e4 := (EV svl hSl _ hhl).1
      have ef := fun hc4 => (FN { state := s' } _ rfl hR.now hrem ((EV svl hSl _ hhl).2 S.val.fresh 0 ⟨hR.nextId, hq0⟩ hR.fresh hc4).1 (hok' _).1 (hok' _).2 (hJ _)).1
      constructor
      · rintro ⟨hc4, hcf⟩
        exact ⟨e4.1 hc4, (ef hc4).1 hcf⟩
      · rintro ⟨p4, pf⟩
        have hc4 := e4.2 p4
        exact ⟨hc4, (ef hc4).2 pf⟩
    rw [ha1H, ha2H, ha3H]
    constructor
    · rintro ⟨hc1, hc2, hc3, hc45⟩
      exact ⟨OA.1.1 hc1, (OA.2.1 hc1).1 hc2, hens.1.1 hc3, (e45 hc1 hc2 hc3).1 hc45⟩
    · rintro ⟨p1, p2, p3, p45⟩
      have hc1 := OA.1.2 p1
      have hc2 := (OA.2.1 hc1).2 p2
      have hc3 := hens.1.2 p3
      exact ⟨hc1, hc2, hc3, (e45 hc1 hc2 hc3).2 p45⟩
  · rw [ha1H, ha2H, ha3H] at hc
    obtain ⟨hc1, hc2, hc3, hc45⟩ := hc
    obtain ⟨svl, hSl, hhl⟩ := OA.2.2 hc1 hc2
    rw [← hOA] at hhl
    have hbroken : (X.den M holds.tm.id).toBool = (sh.pending to (f0, f1, f2, f3, ())).request.holds value := by
      rw [hholds]; exact hens.2 hc3
    have hstep : step v s (.response to ⟨_, value⟩) = if (sh.pending to (f0, f1, f2, f3, ())).request.holds value then
          Step.finish s (Step.applyEvents { state := s.filterPending (·.id != to) }
            ((sh.pending to (f0, f1, f2, f3, ())).request.onResponse.fn (value, ())))
        else ⟨s, .halted (.notEnabled .responseBreaks), [], []⟩ := by
      have e : (responseTy sh.result sh.rejection).same
          (responseTy (sh.pending to (f0, f1, f2, f3, ())).request.result
            (sh.pending to (f0, f1, f2, f3, ())).request.rejection) = some ⟨rfl⟩ :=
        Ty_same_rfl _
      have hb : Step.begin s (.response to ⟨_, value⟩) =
          if (sh.pending to (f0, f1, f2, f3, ())).request.holds value then
            .cascade (Step.applyEvents { state := s.filterPending (·.id != to) }
              ((sh.pending to (f0, f1, f2, f3, ())).request.onResponse.fn (value, ())))
          else .done (.notEnabled .responseBreaks) := by
        simp only [Step.begin, hfind]
        rw [e]
      show Step.Begun.finish _ _ = _
      rw [hb]
      split <;> rfl
    have hnil : (sh.pending to (f0, f1, f2, f3, ())).request.holds value = true →
        X.Holds M cf.tm ∧ AccRel X M L lf { state := s' } o S.val.fresh 0
          (.ok (Step.applyEvents { state := s' } ((sh.pending to (f0, f1, f2, f3, ())).request.onResponse.fn
            (value, ())))) := by
      intro hhold
      have hhH : X.Holds M holds.tm := by unfold Holds; rw [hbroken, hhold]
      obtain ⟨hc4, hcf⟩ := ha4H.1 (hi1H.1 hc45 hhH)
      exact ⟨hcf, ((EV svl hSl _ hhl).2 S.val.fresh 0 ⟨hR.nextId, hq0⟩ hR.fresh hc4).1⟩
    refine ⟨?_, fun p hp h hhold => ?_⟩
    · show ResponseOut.Rel X M L lf s to ⟨hit.tm, holds.tm, fo⟩ _
      rw [ResponseOut.Rel, hstep]
      dsimp only
      rw [hbroken]
      cases hhb : (sh.pending to (f0, f1, f2, f3, ())).request.holds value with
      | false => rfl
      | true =>
      simp only [ite_true]
      obtain ⟨hcf, hdone⟩ := hnil hhb
      exact (FN { state := s' } _ rfl hR.now hrem hdone (hok' _).1 (hok' _).2 (hJ _)).2 hcf
    · rw [hfind] at hp
      cases hp
      exact (hnil hhold).2.queueCoded rfl _ rfl

end

end Tazuna.Smt
