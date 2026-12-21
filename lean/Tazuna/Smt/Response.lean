import Tazuna.Smt.Finish

namespace Tazuna.Smt

open Tazuna.Ir

variable {T : Ir.TypeTable}

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)}

/-- The `j`th slot of a table's value. -/
theorem sel_slotsVal (d dt : Nat) {sv : List (Bool × List Val)} {j : Nat} (hj : j < sv.length) :
    M.sel d 0 j (slotsVal d dt sv) = .ctor dt 0 (.bool sv[j].1 :: sv[j].2) := by
  rw [slotsVal, SolverModel.sel_self _ (by simpa using hj)]
  simp

theorem relAlts_pending {e : Ty} {d : Nat} (id : Nat) : (shs : List (PendingShape T e)) → (k0 : Nat) →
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
    (tbl : List (Nat × (pendingEntry T).den lf.table)) →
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
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

/-- A request's `ensures` at the entry's captured environment and payload and the response `vc`: whether it holds,
and the condition its run fits the bounds under. A request without one holds. -/
def ensuresTerm {e : Ty} (sh : PendingShape T e) (hi : sh.payload.termCoded = true)
    (ed : Option ((Γ : List Ty) × SiteDef T L Γ [sh.payload, responseTy sh.result sh.rejection] .bool))
    (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat) (entry : Tm (.dt de))
    (vc : Code L (responseTy sh.result sh.rejection)) : B (Tm .bool × Tm .bool) :=
  match ed with
  | none => do let t ← tt; pure (t, t)
  | some ⟨Γ, d⟩ => do
    let σe ← tupleCodes E.d Γ d.hΓ d.hF (← B.sel de k 2 entry) 0
    let ic := Code.ofSorted sh.payload (← B.sel de k 1 entry) hi
    let o ← d.call σe (ic, vc, ())
    pure (o.1, ← B.andT o.2.1 o.2.2)

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem filter_pendingList {v : ServiceV T} (lf : LayoutFacts v) (to : Nat)
    (xs : List (Nat × (pendingEntry T).den lf.table)) :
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
variable {L : Layout}
open TermTable

/-- A request's `ensures` at an entry holding the payload and the captured environment: the condition is exact for
the check fitting, and where it holds the term is whether the check holds. -/
theorem ensuresTerm_made {e : Ty} (sh : PendingShape T e) (hi : sh.payload.termCoded = true)
    {ed : Option ((Γ : List Ty) × SiteDef T L Γ [sh.payload, responseTy sh.result sh.rejection] .bool)}
    {X0 : TermTable} (hed : EnsuresOk X0 sh.toExternalShape ed) (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat)
    {entry : Tm (.dt de)} {vc : Code L (responseTy sh.result sh.rejection)} {st : TermTable} (h0 : X0.Le st)
    (hent : entry.Valid st) (hvc : Code.Valid st _ vc) (hd1 : sh.payload.isStructureFree T = true)
    (hd2 : (Ty.tuple sh.ensuresΓ).isStructureFree T = true)
    (hans : (responseTy sh.result sh.rejection).isStructureFree T = true) :
    Made st (ensuresTerm L sh hi ed E de k entry vc st) fun X r => r.1.Valid X ∧ r.2.Valid X ∧
      ∀ M (x : sh.payload.den0 T) (env : (Ty.tuple sh.ensuresΓ).den0 T)
        (a : (responseTy sh.result sh.rejection).den0 T) (v0 v1 v2 v3 : Val),
        X.den M entry.id = .ctor de k [v0, v1, v2, v3] →
        RelV (T := T) L sh.payload (Ty.up _ hd1 x) v1 → RelV (T := T) L (.tuple sh.ensuresΓ) (Ty.up _ hd2 env) v2 →
        Smt.Rel (T := T) M L st _ (Ty.up _ hans a) vc →
        (X.Holds M r.2 ↔ ensuresFits L.count (sh.ensures.fn env).get? x a) ∧
        (X.Holds M r.2 → (X.den M r.1.id).toBool = ensuresHolds (sh.ensures.fn env).get? x a) := by
  obtain ⟨⟨_, _, si, so, sj, ens, _, _, _⟩, _, _, _⟩ := sh
  cases ens with
  | command =>
    rcases hed with ⟨-, rfl⟩ | ⟨_, _, _, h, -⟩
    · simp only [ensuresTerm]
      refine Made.bind' tt_made fun t st1 h1 ht => Made.pure' fun X hX => ?_
      have htX := ht X hX
      refine ⟨htX.1, htX.1, fun M x env a _ _ _ _ _ _ _ _ => ⟨iff_of_true ?_ trivial, fun _ => ?_⟩⟩
      · simp [Holds, htX.2 M]
      · simp [htX.2 M, ensuresHolds, Ensures.fn, Ensures.get?]
    · simp [Ensures.get?] at h
  | query es =>
    rcases hed with ⟨h, -⟩ | ⟨Γ, es', dΓ, h, rfl, hd⟩
    · simp [Ensures.get?] at h
    obtain ⟨Γ', es⟩ := es
    simp only [Ensures.get?, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    simp only [ensuresTerm]
    refine Made.bind' (B.sel_made (s := .dt E.d) (k := k) (j := 2) hent) fun b2 st1 h1 hb2 => ?_
    refine Made.bind' (tupleCodes_made Γ' es.hΓ es.hF 0 (hb2 _ (Le.refl _)).1) fun σe st2 h2 hσ => ?_
    refine Made.bind' (B.sel_made (s := L.sort si) (k := k) (j := 1) (hent.le (by le_chain))) fun b1 st3 h3 hb1 => ?_
    have hb13 := hb1 _ (Le.refl _)
    refine Made.bind' (SiteDef.call_exact hd (by le_chain) (hσ _ h3).1 (cs := (Code.ofSorted si b1 hi, vc, ()))
      ⟨Code.Valid.ofSorted hi hb13.1, hvc.le (by le_chain), trivial⟩) fun o st4 h4 ho => ?_
    have ho4 := ho _ (Le.refl _)
    refine Made.bind' (B.andT_holds ho4.2.1 ho4.2.2.1) fun c st5 h5 hc => Made.pure' fun X hX => ?_
    have hoX := ho X (h5.trans hX)
    refine ⟨hoX.1 _ rfl, (hc X hX).1, fun M x env a v0 v1 v2 v3 hen hx henv ha => ?_⟩
    have l3X : st3.Le X := by le_chain
    have hen3 : st3.den M entry.id = .ctor de k [v0, v1, v2, v3] := by
      rw [← den_le l3X M (hent.le (by le_chain)).1]; exact hen
    obtain ⟨dn, nn, vals, hfe, hv2e, hrel2⟩ := (RelWith_tuple L).1 henv
    obtain rfl := find_det hfe E.h
    have hσe : Rels M L st3 Γ' (Ty.up _ es.hΓ env) σe := (hσ st3 h3).2 M [] vals _
      (by rw [(hb2 st3 (h2.trans h3)).2 M, hen3, SolverModel.sel_self _ (by simp)]; simpa using hv2e) rfl hrel2
    have hic : Smt.Rel (T := T) M L st3 si (Ty.up _ hd1 x) (Code.ofSorted si b1 hi) :=
      (rel_ofSorted _).2 ⟨hb13.1, by rw [hb13.2 M, hen3, SolverModel.sel_self _ (by simp)]; exact hx⟩
    have hte2 : (Ty.tuple [si, responseTy so none]).isStructureFree T = true := by simp [hd1, hans]
    have hargs := rels2 hd1 hans hte2 hic (ha.le (by le_chain))
    have E := hoX.2.2.2 M env hσe _ hargs
    have hcX := (hc X hX).2 M
    refine ⟨?_, fun hc3 => ?_⟩
    · rw [hcX]
      simp only [Ensures.fn, Ensures.get?, ensuresFits]
      exact ⟨fun ⟨a, b⟩ => ⟨E.1.1 a, (E.2.1 a).1 b⟩, fun ⟨a, b⟩ => ⟨E.1.2 a, (E.2.1 (E.1.2 a)).2 b⟩⟩
    · rw [hcX] at hc3
      have hrs := E.2.2 hc3.1 hc3.2
      have e0 : (es.fn env).eval = Ty.up _ (es.fn env).ht (es.fn env).fn := by unfold Fun.fn; rw [Ty.up_down]
      erw [e0, Ty.up_fn _ Ty.bool _ hte2 rfl] at hrs
      exact congrArg Val.toBool ((rel_bool _ _).1 hrs).2

end

structure ResponseOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  hit : Tm .bool
  holds : Tm .bool
  finish : FinishOut L v lf

def ResponseOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : ResponseOut L v lf) :
    Prop :=
  o.hit.Valid X ∧ o.holds.Valid X ∧ o.finish.Valid X

theorem ResponseOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {o : ResponseOut L v lf}
    {X X' : TermTable} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, FinishOut.Valid.le h.2.2 hle⟩

/-- A response's out lines whose terms are in `u`: the plain record with one proof. -/
structure ResponseIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (u : TermTable) where
  val : ResponseOut L v lf
  valid : val.Valid u

section
variable (L : Layout) {P : List (AnySite T)}

/-- A response step from `S`, answering with `valT` the request `toT` names, read from the pending slot `j` as one of
shape `k`: whether the slot holds that request, whether its ensures holds, the second half, and its condition. -/
def encodeResponse {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (k : Fin lf.shapes.length) (j : Fin senv.nT) {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (toT : TmIn t .int)
    (valT : TmIn t (L.sort (responseTy lf.shapes[k].result lf.shapes[k].rejection))) :
    Grown t (fun u => ResponseIn L v lf u × TmIn u .bool) :=
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hfin := senv.ok.code.1
  have hm : lf.shapes[k] ∈ lf.shapes := List.getElem_mem _
  have hsh := senv.tys.shapes _ (lf.mem_shapes hm)
  have hrd := senv.ok.responses _ (PerItem.get_mem _ k)
  have hans := lf.shapes[k].response_isStructureFree
  have hev0 : v.event.isStructureFree T = true := v.event_isStructureFree
  have hd : lf.shapes[k].payload.isStructureFree T = true ∧ (Ty.tuple lf.shapes[k].ensuresΓ).isStructureFree T = true := by
    have h := lf.shapes[k].hfields
    simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_eq_true,
      Bool.and_true] at h
    exact ⟨h.1, by rw [Ty.isStructureFree_tuple]; exact h.2.1⟩
  have hpv := S.valid.2.2.2.2.1
  let PE : Found L (pendingEntry T) := ⟨senv.dP, senv.nP, senv.hPE⟩
  (B.grown _ (slotsOf_made (ss := [L.sort (.dsl .fresh []), L.sort (pendingEntry T)])
    (d := L.dtOf (pendingTable T)) (dt := senv.dtT) (n := senv.nT) hpv)).bind fun {t1} h1 PS =>
  (B.grown _ (Made.and (pendingSlotAt_made L T (d := L.dtOf (pendingTable T)) (dt := senv.dtT) (hpv.le h1) j)
    (pendingSlotAt_den L T (d := L.dtOf (pendingTable T)) (dt := senv.dtT) (hpv.le h1) j))).bind
    fun {t2} h2 sl =>
  have hsl2 := (sl.holds _ (.refl _)).1
  have hev : (PE.view sl.val.entry).Valid t2 := found_view_valid _ hsl2.1.2.2.1
  have hid : sl.val.id.Valid t2 := hsl2.1.2.1
  (G.eq ⟨sl.val.id.id, hid⟩ (toT.lift (h1.trans h2))).bind fun {t3} h3 eqT =>
  (G.is PE.d k ⟨(PE.view sl.val.entry).id, hev.le h3⟩).bind fun {t4} h4 isT =>
  (G.and (eqT.lift h4) isT).bind fun {t5} h5 a1 =>
  (G.and ⟨sl.val.flag.id, hsl2.1.1.le (h3.trans (h4.trans h5))⟩ a1).bind fun {t6} h6 hit =>
  (G.sel (s := .dt (senv.responseΓs _ hm).d) PE.d k 3
    ⟨(PE.view sl.val.entry).id, hev.le (h3.trans (h4.trans (h5.trans h6)))⟩).bind fun {t7} h7 b3 =>
  (B.grown _ (tupleCodes_made lf.shapes[k].responseΓ lf.shapes[k].onResponse.hΓ lf.shapes[k].onResponse.hF 0
    b3.valid)).bind fun {t8} h8 σa =>
  have hvc8 : Code.Valid t8 _ (Code.ofSorted (L := L) (responseTy lf.shapes[k].result lf.shapes[k].rejection) valT.tm
      (responseTy_termCoded hsh.2 _)) := Code.Valid.ofSorted _ (valT.valid.le (by le_chain))
  (B.grown _ (encodeOnResponse_made senv.events lf.shapes[k].onResponse hrd.1 hev0 hans (X0 := senv.tab)
    (by le_chain) (σa.holds _ (.refl _)).1 hvc8)).bind fun {t9} h9 oe =>
  have hoe9 : SlotsValid t9 oe.val.1 ∧ oe.val.2.1.Valid t9 ∧ oe.val.2.2.Valid t9 :=
    ⟨(oe.holds _ (.refl _)).1, (oe.holds _ (.refl _)).2.1, (oe.holds _ (.refl _)).2.2.1⟩
  (B.grown _ (ensuresTerm_made lf.shapes[k] hsh.1 hrd.2 (senv.ensuresΓs _ hm) senv.dP k (by le_chain)
    (hev.le (by le_chain)) (hvc8.le h9) hd.1 hd.2 hans)).bind fun {t10} h10 en =>
  have hen10 : en.val.1.Valid t10 ∧ en.val.2.Valid t10 := ⟨(en.holds _ (.refl _)).1, (en.holds _ (.refl _)).2.1⟩
  (G.int 0).bind fun {t11} h11 q =>
  have l11 : t.Le t11 := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans
    (h10.trans h11)))))))))
  have hS11 := S.valid.le l11
  have hevs11 : SlotsValid t11 oe.val.1 := hoe9.1.le (h10.trans h11)
  (B.grown _ (Made.and (encodeEvents_made chk hshs hshp senv hfin.1 oe.val.1 (h0.trans l11) (h0.trans l11) hevs11
    hS11.2.1 hS11.1 hS11.2.2.2.2.2 hS11.2.2.2.1 q.valid) (loop_acc chk hshs hshp senv hfin.1 oe.val.1 (h0.trans l11)
    (h0.trans l11) hevs11 hS11.2.1 hS11.1 hS11.2.2.2.2.2 hS11.2.2.2.1 q.valid))).bind fun {t12} h12 eo =>
  have heo12 : eo.val.1.Valid t12 ∧ eo.val.2.Valid t12 :=
    ⟨(eo.holds _ (.refl _)).1.2.1, (eo.holds _ (.refl _)).1.2.2.1⟩
  have l12 := l11.trans h12
  have hPS12 : SlotsValid t12 PS.val := (PS.holds _ (.refl _)).1.le
    (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans h12))))))))))
  (B.grown _ (Made.forall_models fun M => keepQs_made (T := lf.table) (M := M) (X0 := senv.tab)
    (k := .dsl .fresh []) (w := pendingEntry T) (eq := B.eq) (kt := toT.tm) (eqOk_eq rfl) (h0.trans l12)
    (toT.valid.le l12) hPS12)).bind fun {t13} h13 qs =>
  have hqs13 := (qs.holds _ (.refl _) SolverModel.arbitrary).1
  (B.grown _ (Made.forall (filterSlots_made (E := ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T))
    (P := fun _ => true) (hPS12.le h13) hqs13) fun key : (Ty.dsl .fresh []).den lf.table =>
    filterSlots_made (E := ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T))
      (P := fun e => !((Ty.dsl .fresh []).deq lf.table key e.1 || (Ty.dsl .fresh []).deq lf.table e.1 key))
      (hPS12.le h13) hqs13)).bind fun {t14} h14 kept =>
  (B.grown _ (slotsTerm_made (d := L.dtOf (pendingTable T)) (dt := senv.dtT)
    (kept.holds _ (.refl _)).1.1)).bind fun {t15} h15 pT =>
  have l15 := l12.trans (h13.trans (h14.trans h15))
  (B.grown _ (encodeFinish_made (live := live) chk hshs hshp senv hfin.1 hfin.2.1 J hJl hJr (h0.trans l15)
    (h0.trans l15) (S.valid.2.1.le l15) (S.valid.2.2.1.le l15) (pT.holds _ (.refl _)).1
    (heo12.1.le (h13.trans (h14.trans h15))))).bind fun {t16} h16 fr =>
  have hfr16 : fr.val.out.Valid t16 ∧ fr.val.cond.Valid t16 := ⟨(fr.holds _ (.refl _)).1, (fr.holds _ (.refl _)).2.1⟩
  (G.lit true).bind fun {t17} h17 tu =>
  have l12_17 := h13.trans (h14.trans (h15.trans (h16.trans h17)))
  (G.andT ⟨eo.val.2.id, heo12.2.le l12_17⟩ ⟨fr.val.cond.id, hfr16.2.le h17⟩).bind fun {t18} h18 a4 =>
  have l10_18 := h11.trans (h12.trans (l12_17.trans h18))
  (G.ite ⟨en.val.1.id, hen10.1.le l10_18⟩ a4 (tu.lift h18)).bind fun {t19} h19 i1 =>
  (G.andT ⟨en.val.2.id, hen10.2.le (l10_18.trans h19)⟩ i1).bind fun {t20} h20 a3 =>
  (G.andT ⟨oe.val.2.2.id, hoe9.2.2.le (h10.trans (l10_18.trans (h19.trans h20)))⟩ a3).bind fun {t21} h21 a2 =>
  (G.andT ⟨oe.val.2.1.id, hoe9.2.1.le (h10.trans (l10_18.trans (h19.trans (h20.trans h21))))⟩ a2).bind
    fun {t22} h22 a1' =>
  have l6_22 := h7.trans (h8.trans (h9.trans (h10.trans (l10_18.trans (h19.trans (h20.trans (h21.trans h22)))))))
  (G.ite (hit.lift l6_22) a1' (tu.lift (h18.trans (h19.trans (h20.trans (h21.trans h22)))))).bind
    fun {t23} h23 cond =>
  .pure (⟨⟨hit.tm, en.val.1, fr.val.out⟩, (hit.lift (l6_22.trans h23)).valid,
    hen10.1.le (l10_18.trans (h19.trans (h20.trans (h21.trans (h22.trans h23))))),
    hfr16.1.le (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans h23))))))⟩, cond)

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

def ResponseOut.Rel (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v)
    (s : State v) (to : Nat) (o : ResponseOut L v lf) (r : Stepped v) : Prop :=
  if (X.den M o.holds.id).toBool then Finished X M L lf o.finish s { state := s.filterPending (·.id != to) } r
  else r = ⟨s, .halted (.notEnabled .responseBreaks), [], []⟩

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}
open TermTable

theorem holds_guarded {X : TermTable} {M : SolverModel} {c h a : Tm .bool} {B C : Prop}
    (hc : X.Holds M c ↔ (X.Holds M h → X.Holds M a)) (H : X.Holds M h → (X.Holds M a ↔ B) ∧ (X.Holds M a → C)) :
    (X.Holds M c ↔ (X.Holds M h → B)) ∧ (X.Holds M c → X.Holds M h → C) :=
  ⟨hc.trans ⟨fun g hh => (H hh).1.1 (g hh), fun g hh => (H hh).1.2 (g hh)⟩, fun g hh => (H hh).2 (hc.1 g hh)⟩

/-- A response step: where the slot holds the request the response names, the condition is exact for the step
fitting, and where it holds the terms read off are the step's (`ResponseOut.Rel`) and an accepted response's queue is
coded. -/
theorem encodeResponse_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (k : Fin lf.shapes.length) (j : Fin senv.nT) {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (toT : TmIn t .int)
    (valT : TmIn t (L.sort (responseTy lf.shapes[k].result lf.shapes[k].rejection))) :
    (encodeResponse L chk senv k j J hJl hJr h0 S toT valT).Keeps fun X r =>
      (∀ M, X.den M r.1.val.hit.id = .bool (pendingHit M (L.dtOf (pendingTable T)) senv.dtT senv.dP k j
        (X.den M S.val.pending.id) (X.den M toT.id))) ∧
      ∀ M, (v.apply.toClosure.fits L.count).1 → RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s : State v), Step.PendingInv P s → StateRel X M L lf S.val s → ∀ (to : Nat)
        (value : (responseTy lf.shapes[k].result lf.shapes[k].rejection).den0 T), X.den M toT.id = .int (Int.ofNat to) →
        RelV (T := T) L _ (Ty.up _ lf.shapes[k].response_isStructureFree value) (X.den M valT.id) →
        (∀ env : (Ty.tuple lf.shapes[k].responseΓ).den0 T,
          J (Step.applyEvents { state := s.filterPending (·.id != to) } ((lf.shapes[k].onResponse.fn env).fn (value, ())))) →
        (X.Holds M r.2.tm ↔ (X.Holds M r.1.val.hit →
          ∀ p, s.pending.find? (·.id == to) = some p → responseFits L.count L.written s p to ⟨_, value⟩)) ∧
        (X.Holds M r.2.tm → X.Holds M r.1.val.hit →
          r.1.val.Rel X M L lf s to (step v s (.response to ⟨_, value⟩)) ∧
          ∀ p, s.pending.find? (·.id == to) = some p →
            ∀ h : responseTy lf.shapes[k].result lf.shapes[k].rejection = responseTy p.request.result p.request.rejection,
            p.request.holds (h ▸ value) = true →
            QueueCoded L (Step.applyEvents { state := s.filterPending (·.id != to) }
              (p.request.onResponse.fn (h ▸ value, ())))) := by
  let sh := lf.shapes[k]
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hk : lf.shapes[(k : Nat)]? = some sh := List.getElem?_eq_getElem k.2
  have hm : sh ∈ lf.shapes := List.getElem_mem _
  have hsh := senv.tys.shapes _ (lf.mem_shapes hm)
  have hans := sh.response_isStructureFree
  have hev0 : v.event.isStructureFree T = true := by
    have := sh.onResponse.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.2
  have hStructureFree := sh.hfields
  simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_eq_true,
    Bool.and_true] at hStructureFree
  obtain ⟨hd1, hd2, hd3⟩ := hStructureFree
  replace hd2 : (Ty.tuple sh.ensuresΓ).isStructureFree T = true := by rw [Ty.isStructureFree_tuple]; exact hd2
  replace hd3 : (Ty.tuple sh.responseΓ).isStructureFree T = true := by rw [Ty.isStructureFree_tuple]; exact hd3
  unfold encodeResponse
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 PS hPS => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t2} h2 sl hslb => ?_
  refine Grown.Keeps.bind (G.eq_keeps _ _) fun {t3} h3 eqT heq => ?_
  refine Grown.Keeps.bind (G.is_keeps _) fun {t4} h4 isT his => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      .bool ((X.den M eqT.id).toBool && (X.den M isT.id).toBool)) (fun X hX M => G.and_den_at _ _ hX M)
    fun {t5} h5 a1 ha1 => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      .bool ((X.den M sl.val.flag.id).toBool && (X.den M a1.id).toBool)) (fun X hX M => G.and_den_at _ _ hX M)
    fun {t6} h6 hit hhit => ?_
  refine Grown.Keeps.bind (G.sel_keeps _) fun {t7} h7 b3 hb3 => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t8} h8 σa hσa => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t9} h9 oe hoe => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t10} h10 en hen => ?_
  refine Grown.Keeps.bind (G.int_keeps _) fun {t11} h11 q hq => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t12} h12 eo heo => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t13} h13 qs hqs => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t14} h14 kept hkept => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t15} h15 pT hpT => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t16} h16 fr hfr => ?_
  refine Grown.Keeps.bind (G.lit_keeps _) fun {t17} h17 tu ht => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t18} h18 a4 ha4 => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      if (X.den M en.val.1.id).toBool then X.den M a4.id else X.den M tu.id)
    (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t19} h19 i1 hi1 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t20} h20 a3 ha3 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t21} h21 a2 ha2 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t22} h22 a1' ha1' => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      if (X.den M hit.id).toBool then X.den M a1'.id else X.den M tu.id)
    (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t23} h23 cond hcond => fun X hX => ?_
  dsimp only [Grown.pure]
  obtain ⟨PS, PSh⟩ := PS
  obtain ⟨sl, slh⟩ := sl
  obtain ⟨σa, σah⟩ := σa
  obtain ⟨⟨evs, c1, c2⟩, oeh⟩ := oe
  obtain ⟨⟨holds, c3⟩, enh⟩ := en
  obtain ⟨⟨o, c4⟩, eoh⟩ := eo
  obtain ⟨qs, qsh⟩ := qs
  obtain ⟨kept, kepth⟩ := kept
  obtain ⟨pT, pTh⟩ := pT
  obtain ⟨⟨fo, cf⟩, frh⟩ := fr
  have hsl := fun X h => (hslb X h).1
  have hsl2 := hsl _ (Le.refl _)
  have hev : (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ sl.entry).Valid t2 := found_view_valid _ hsl2.1.2.2.1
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
  · have hD := (hslb X x2).2 M
    simp only [pendingSlotV, Prod.mk.injEq] at hD
    obtain ⟨hd1, hd2, hd3⟩ := hD
    show X.den M hit.id = _
    rw [hhit X x6 M, ha1 X x5 M, heq X x3 M, his X x4 M]
    simp only [pendingHit, pendingSlotV, TmIn.lift_id, ← hd1, ← hd2, ← hd3, toBool_bool]
    rfl
  have htX : X.Holds M tu.tm := holds_of_true (c := tu.tm) (ht X x17) M
  have hcondH : X.Holds M cond.tm ↔ (X.Holds M hit.tm → X.Holds M a1'.tm) := by
    rw [holds_ite (r := cond.tm) (c := hit.tm) (a := a1'.tm) (b := tu.tm) (hcond X hX M)]; simp only [htX, implies_true, and_true]
  have ha1H := ha1' X x22 M
  have ha2H := ha2 X x21 M
  have ha3H := ha3 X x20 M
  have ha4H := ha4 X x18 M
  simp only [TmIn.tm_mk] at ha1H ha2H ha3H ha4H
  have hi1H : X.Holds M i1.tm ↔ (X.Holds M holds → X.Holds M a4.tm) := by
    rw [holds_ite (r := i1.tm) (c := holds) (a := a4.tm) (b := tu.tm) (hi1 X x19 M)]; simp only [htX, implies_true, and_true]
  refine holds_guarded hcondH fun hhitH => ?_
  have hhb := hhitH
  simp only [Holds, TmIn.tm, TmIn.lift_id, hhit X x6 M, ha1 X x5 M, heq X x3 M,
    his X x4 M, toBool_bool, Bool.and_eq_true] at hhb
  obtain ⟨hhf, hheq, hhis⟩ := hhb
  obtain ⟨tbl, htbl, hlist⟩ := hR.pending
  obtain ⟨sv, ys, hv, hl, hw, hperm, hh⟩ := table_view (M := M) (X := X)
    ⟨S.valid.2.2.2.2.1.le x0, htbl⟩ senv.hT
  have hjl : (j : Nat) < sv.length := by rw [hl]; exact j.2
  obtain ⟨hflag, hdens⟩ := (hsl X x2).2 M (sv[(j : Nat)]'hjl).1 (sv[(j : Nat)]'hjl).2
    (by rw [hv]; exact sel_slotsVal _ _ hjl) (hw _ (List.getElem_mem hjl))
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
  have hd0 : (Ty.tuple sh.ks).isStructureFree T = true := sh.hks
  have hdown : Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ()) =
      (Ty.down _ hd0 f0, Ty.down _ hd1 f1, Ty.down _ hd2 f2, Ty.down _ hd3 f3, ()) := by
    simp only [PendingShape.fields, ExternalShape.fields]
    have e2 : (Ty.tuple [Ty.tuple sh.ensuresΓ, Ty.tuple sh.responseΓ]).isStructureFree T = true := by
      simp [hd2, hd3]
    have e1 : (Ty.tuple [sh.payload, Ty.tuple sh.ensuresΓ, Ty.tuple sh.responseΓ]).isStructureFree T = true := by
      simp [hd1, hd2, hd3]
    have e3 : (Ty.tuple [Ty.tuple sh.responseΓ]).isStructureFree T = true := by
      simp [hd3]
    erw [down_tuple _ _ _ hd0 e1, down_tuple _ _ _ hd1 e2, down_tuple _ _ _ hd2 e3, down_tuple _ _ _ hd3 rfl]
    rfl
  have hY1 : (Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ())).2.1 = Ty.down _ hd1 f1 := by rw [hdown]
  have hY2 : (Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ())).2.2.1 = Ty.down _ hd2 f2 := by
    rw [hdown]
  have hY3 : (Ty.down (.tuple sh.fields) sh.hStructureFree (f0, f1, f2, f3, ())).2.2.2.1 = Ty.down _ hd3 f3 := by
    rw [hdown]
  obtain ⟨da', na', vals3, hfa, hv3e, hrel3⟩ := (RelWith_tuple L).1 hv3
  obtain rfl := find_det hfa (senv.responseΓs sh hm).h
  have l8X : t8.Le X := x8
  have hent8 : t8.den M (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ sl.entry).id =
      .ctor senv.dP (k : Nat) [v0, v1, v2, v3] := by
    rw [← den_le l8X M (hev.le (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))).1]; exact hentX
  have hσa8 : Rels M L t8 sh.responseΓ f3 σa := (hσa t8 (Le.refl _)).2 M [] vals3 f3
    (by rw [hb3 t8 h8 M, hent8, SolverModel.sel_self _ (by simp)]; simpa [sh, Fin.getElem_fin] using hv3e) rfl hrel3
  have hvcR8 : Smt.Rel M L t8 _ (Ty.up _ hans value)
      (Code.ofSorted (L := L) (responseTy sh.result sh.rejection) valT.tm (responseTy_termCoded hsh.2 _)) :=
    (rel_ofSorted _).2 ⟨valT.valid.le (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))), by erw [← den_le l8X M (valT.valid.le (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))))).1]; exact hval⟩
  have hOA : (sh.pending to (f0, f1, f2, f3, ())).request.onResponse = sh.onResponse.fn (Ty.down _ hd3 f3) := by
    show sh.onResponse.fn _ = _; rw [hY3]
  have hEns : (sh.pending to (f0, f1, f2, f3, ())).request.ensures = sh.ensures.fn (Ty.down _ hd2 f2) := by
    show Ensures.fn _ _ = _; rw [hY2]
  have hValR : (sh.pending to (f0, f1, f2, f3, ())).request.value = Ty.down _ hd1 f1 := hY1
  have hholds : (sh.pending to (f0, f1, f2, f3, ())).request.holds value =
      (ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value) := by
    simp only [ExternalRequestV.holds, hEns, hValR]
    exact rfl
  have OA := (hoe X x9).2.2.2 M (Ty.down _ hd3 f3) value (by rw [Ty.up_down]; exact hσa8) hvcR8
  have hens := (hen X x10).2.2 M (Ty.down _ hd1 f1) (Ty.down _ hd2 f2) value v0 v1 v2 v3 hentX
    (by rw [Ty.up_down]; exact hv1) (by rw [Ty.up_down]; exact hv2) (hvcR8.le h9)
  have EV := (heo X x12).1.2.2.2 M hfA
  have LA := (heo X x12).2 M hfA
  have FN := (hfr X x16).2.2.2 M hfA hfI hcfx s
  have hq0 : X.den M q.id = .int ((0 : Nat) : Int) := hq X x11 M
  have hrem : PendingRel L lf (X.den M pT.id) (s.pending.filter (·.id != to)) := by
    have hkeyR : RelV (T := lf.table) L (.dsl .fresh []) (show (Ty.dsl .fresh []).den lf.table from to)
        (X.den M toT.id) := (RelWith_dsl L).2 hto
    have hA := (hqs X x13 M).2.2 _ sv ys hkeyR ((hPS X x1).2.2 M sv hv hl hw) hh
    obtain ⟨sv', hS', hh', hsnd⟩ := ((hkept X x14).2 _).2 M sv ys hA
    have hl' : sv'.length = senv.nT := by rw [← hl]; simpa using congrArg List.length hsnd
    have hw' : ∀ p ∈ sv', p.2.length = 2 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    let Q := fun (e : (Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table) =>
      !((Ty.dsl .fresh []).deq lf.table (to : Nat) e.1 || (Ty.dsl .fresh []).deq lf.table e.1 (to : Nat))
    let tbl' : PendingVal lf := ⟨tbl.1.filter Q, tbl.2.filter _⟩
    have hrel := table_mk (x := tbl') senv.hT (hpT X x15).1 ((hpT X x15).2 M sv' hS') hl' hw'
      (hperm.filter _) hh'
    exact ⟨tbl', hrel.2, (List.Perm.of_eq (filter_pendingList lf to tbl.1)).trans (hlist.filter _)⟩
  let s' : State v := s.filterPending (·.id != to)
  have hinv' : Step.PendingInv P s' := hsinv.filterPending _
  have hok' := applyEvents_ok chk.sites chk.reach { state := s' } rfl hinv'
  have hb : X.Holds M c3 → (X.Holds M holds ↔
      ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value = true) := fun hc3 => by
    unfold Holds; rw [hens.2 hc3]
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
    have e45 : X.Holds M c1 → X.Holds M c2 → X.Holds M c3 →
        (X.Holds M i1.tm ↔
        (ensuresHolds (sh.ensures.fn (Ty.down _ hd2 f2)).get? (Ty.down _ hd1 f1) value = true →
          eventsFit L.count s' ((sh.onResponse.fn (Ty.down _ hd3 f3)).fn (value, ())) ∧
            finishFits L.count L.written (Step.applyEvents { state := s' }
              ((sh.onResponse.fn (Ty.down _ hd3 f3)).fn (value, ()))))) := by
      intro hc1 hc2 hc3
      obtain ⟨svl, hSl, hhl⟩ := OA.2.2 hc1 hc2
      rw [hi1H, hb hc3]
      refine imp_congr_right fun _ => ?_
      rw [ha4H]
      have e4 := (EV svl hSl _ hhl s' hR.now hR.data hR.machines).1
      have ef := fun hc4 => (FN { state := s' } _ rfl hR.now hrem (LA { state := s' } svl hSl _ hhl hR.now hR.data
        hR.machines S.val.fresh 0 hR.nextId hq0 hR.fresh hc4) (hok' _).1 (hok' _).2 (hJ _)).1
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
    have hbroken : (X.den M holds.id).toBool = (sh.pending to (f0, f1, f2, f3, ())).request.holds value := by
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
        X.Holds M cf ∧ AccRel X M L lf { state := s' } o S.val.fresh 0
          (.ok (Step.applyEvents { state := s' } ((sh.pending to (f0, f1, f2, f3, ())).request.onResponse.fn
            (value, ())))) := by
      intro hhold
      have hhH : X.Holds M holds := by unfold Holds; rw [hbroken, hhold]
      obtain ⟨hc4, hcf⟩ := ha4H.1 (hi1H.1 hc45 hhH)
      exact ⟨hcf, LA { state := s' } svl hSl _ hhl hR.now hR.data hR.machines S.val.fresh 0 hR.nextId hq0 hR.fresh hc4⟩
    refine ⟨?_, fun p hp h hhold => ?_⟩
    · show ResponseOut.Rel X M L lf s to ⟨hit.tm, holds, fo⟩ _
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
