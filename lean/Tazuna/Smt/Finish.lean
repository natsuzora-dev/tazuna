import Tazuna.Smt.Cascade
import Tazuna.Smt.Written
import Tazuna.Smt.ServiceCode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {P : List (AnySite T)}

def instFitsT {d e : Ty} (hd : d.termCoded = true) : (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms →
    (data : Tm (L.sort d)) → B (Tm .bool)
  | [], .nil, _ => tt
  | _ :: ms, .cons me mes, data => do
    let ic := me.code.instances
    let (_, c0) ← ic.call (Code.ofSorted d data hd, ())
    B.andT (← B.andT ic.fits c0) (← instFitsT hd ms mes data)

end

def instFitsAt (S : Ty → Nat) {d e : Ty} (ms : List (MachineV T d e)) (dat : d.den0 T) : Prop :=
  ∀ m ∈ ms, (m.instances.fits S).1 ∧ m.instances.appFits S (dat, ())

section
variable {L : Layout} {P : List (AnySite T)}
open TermTable

variable (L) in
/-- The rules over the data applied, in place: each rule's condition by name, and their fitting condition. -/
def encodeInvariants {d : Ty} (hd : d.isStructureFree T = true) {hdT : d.termCoded = true} {rs : List (RuleV T d)}
    {X0 : TermTable} (inv : RulesCode L d) (hinv : RulesCode.Ok X0 rs inv) {t : TermTable} (hX : X0.Le t)
    (data : TmIn t (L.sort d)) : Grown t (fun u => RulesIn u × TmIn u .bool) :=
  (B.grown _ (RulesCode.apply_made hd hinv hX (Code.Valid.ofSorted hdT data.valid))).bind fun _ r =>
  have hr : r.val.2.Valid _ ∧ ∀ p ∈ r.val.1, p.2.Valid _ := ⟨(r.holds _ (.refl _)).1, (r.holds _ (.refl _)).2.1⟩
  .pure (⟨r.val.1, hr.2⟩, ⟨r.val.2.id, hr.1⟩)

/-- The rules over the data applied: what `RulesCode.apply_made` says, for data related to a value. -/
theorem encodeInvariants_keeps {d : Ty} (hd : d.isStructureFree T = true) {hdT : d.termCoded = true}
    {rs : List (RuleV T d)} {X0 : TermTable} (inv : RulesCode L d) (hinv : RulesCode.Ok X0 rs inv) {t : TermTable}
    (hX : X0.Le t) (data : TmIn t (L.sort d)) :
    (encodeInvariants L hd (hdT := hdT) inv hinv hX data).Keeps fun X r =>
      ∀ M, RuleV.fits L.count rs → ∀ dat, RelV (T := T) L d (Ty.up _ hd dat) (X.den M data.id) →
        (X.Holds M r.2.tm ↔ RuleV.appFits L.count rs dat) ∧
        (X.Holds M r.2.tm → brokenIn X M r.1.val = Step.broken (rulesAt rs dat)) := by
  unfold encodeInvariants
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 r hr => fun X hX => ?_
  dsimp only [Grown.pure]
  intro M hf dat hdat
  exact (hr X hX).2.2 M hf dat ((rel_ofSorted _).2 ⟨data.valid, by
    erw [← TermTable.den_le (h1.trans hX) M data.valid.1]; exact hdat⟩)

/-- Each machine's instances function: the condition is exact for each one fitting at the data. -/
theorem instFitsT_made {d e : Ty} (hd : d.isStructureFree T = true) {hdT : d.termCoded = true} {X0 : TermTable} :
    (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) → (∀ p ∈ mes.toSigma, p.2.Ok X0) →
    {data : Tm (L.sort d)} → {st : TermTable} → X0.Le st → data.Valid st →
    Made st (instFitsT L hdT ms mes data st) fun X c => c.Valid X ∧ ∀ M (dat : d.den0 T),
      RelV (T := T) L d (Ty.up _ hd dat) (X.den M data.id) → (X.Holds M c ↔ instFitsAt L.count ms dat)
  | [], .nil, _, data, st, _, _ => by
    rw [instFitsT]
    exact tt_made.mono fun X c _ h => ⟨h.1, fun M _ _ => iff_of_true (holds_of_true h.2 M)
      (fun _ h => nomatch h)⟩
  | m :: ms, .cons me mes, hme, data, st, h0, hdv => by
    rw [instFitsT]
    have hic : me.code.instances.Ok X0 m.instances.toClosure := (hme ⟨m, me⟩ List.mem_cons_self).1.1.1
    refine Made.bind' (HandlerDef.call_exact hic h0 (cs := (Code.ofSorted d data hdT, ()))
      ⟨Code.Valid.ofSorted hdT hdv, trivial⟩) fun oc st1 h1 hoc => ?_
    obtain ⟨o, c0⟩ := oc
    refine Made.bind' (B.andT_holds ((hic.le (h0.trans h1)).1.2.1) (hoc _ (Le.refl _)).2.1) fun a st2 h2 ha => ?_
    refine Made.bind' (instFitsT_made hd ms mes (fun p hp => hme p (List.mem_cons_of_mem _ hp))
      (h0.trans (h1.trans h2)) (hdv.le (h1.trans h2))) fun r st3 h3 hr => ?_
    have hm := B.andT_holds ((ha _ h3).1) (hr _ (Le.refl _)).1
    refine hm.mono fun X c hX hc => ⟨hc.1, fun M dat hdat => ?_⟩
    have l3 := hm.le.trans hX
    have lX : st.Le X := h1.trans (h2.trans (h3.trans l3))
    have hargs : (Ty.tuple [d]).isStructureFree T = true := by simp [hd]
    have hdc : Smt.Rel (T := T) M L st d (Ty.up _ hd dat) (Code.ofSorted d data hdT) :=
      (rel_ofSorted _).2 ⟨hdv, by rw [← den_le lX M hdv.1]; exact hdat⟩
    have hfX : X.Holds M me.code.instances.fits ↔ (m.instances.toClosure.fits L.count).1 :=
      ((hic.le (h0.trans lX)).2 M).1
    have E := fun hf => (hoc X (h2.trans (h3.trans l3))).2.2 M (((hic.2 M).1).2 hf) _ (rels1 hd hargs hdc)
    rw [hc.2 M, (ha X (h3.trans l3)).2 M, (hr X l3).2 M dat hdat, hfX]
    simp only [instFitsAt, List.mem_cons, forall_eq_or_imp]
    exact and_congr_left fun _ => ⟨fun ⟨hf, hc0⟩ => ⟨hf, (E hf).1.1 hc0⟩, fun ⟨hf, hf0⟩ => ⟨hf, (E hf).1.2 hf0⟩⟩

end

structure FinishOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  settle : SettleOut L v lf
  pending : Tm (L.sort (pendingTable T))
  events : List (Slot [L.sort v.event])
  news : List (PendingSlot L T)
  invariants : List (String × Tm .bool)
  checks : PerMachine (fun _ => InstanceChecks) v.machines

def FinishOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (fo : FinishOut L v lf) : Prop :=
  fo.settle.Valid X ∧ fo.pending.Valid X ∧ SlotsValid X fo.events ∧ SlotsValid X (fo.news.map PendingSlot.slot) ∧
    (∀ p ∈ fo.invariants, p.2.Valid X) ∧
    ∀ p ∈ fo.checks.toSigma, ∀ c ∈ p.2.slots, c.occupied.Valid X ∧ c.key.Valid X ∧ ∀ q ∈ c.rules, q.2.Valid X

theorem FinishOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf} {X X' : TermTable} (h : fo.Valid X) (hle : X.Le X') :
    fo.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.1.le hle, fun p hp => (h.2.2.2.2.1 p hp).le hle,
    fun p hp c hc => ⟨(h.2.2.2.2.2 p hp c hc).1.le hle, (h.2.2.2.2.2 p hp c hc).2.1.le hle,
      fun q hq => ((h.2.2.2.2.2 p hp c hc).2.2 q hq).le hle⟩⟩

/-- A step's second half whose terms are in `t`: the plain record with one proof. -/
structure FinishIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (t : TermTable) where
  val : FinishOut L v lf
  valid : val.Valid t

section
variable (L : Layout) {P : List (AnySite T)}

/-- A step's second half from the events' output `o`: the cascade settled from it, the pending table, the invariants,
the instances' checks and fittings and the written bounds. -/
def encodeFinish {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (now fresh : TmIn t .int) (pending : TmIn t (L.sort (pendingTable T))) (o : EventsIn L v lf t) :
    Grown t (fun u => FinishIn L v lf u × TmIn u .bool) :=
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hfin := senv.ok.code.1
  (G.lit false).bind fun {t1} h1 f0 =>
  have l1 : senv.tab.Le t1 := h0.trans h1
  (B.grown _ (encodeSettle_made (live := live) chk hshs hshp senv hfin.1 J hJl hJr v.cascadeLimit 0 o.val.owns
    ⟨f0.tm, o.val, fresh.tm⟩ l1 l1 (senv.ok.dflt.le l1) (now.valid.le h1) (o.valid.2.2.2.2.1.le h1)
    ⟨f0.valid, o.valid.le h1, fresh.valid.le h1⟩)).bind fun {t2} h2 sc =>
  have hso : sc.val.out.Valid t2 ∧ sc.val.cond.Valid t2 := ⟨(sc.holds _ (.refl _)).1, (sc.holds _ (.refl _)).2.1⟩
  have hdone : sc.val.out.terms.done.Valid t2 := hso.1.2.2.2.1
  have l02 : t.Le t2 := h1.trans h2
  (B.grown _ (encodePending_made (ds := v.declared) senv.toStepEnv (pending.valid.le l02)
    (by rw [List.map_append, slotsValid_append]; exact ⟨o.valid.2.2.2.1.le l02, hdone.2.2.2.1⟩))).bind fun {t3} h3 pp =>
  have hpp : pp.val.1.Valid t3 ∧ pp.val.2.Valid t3 := ⟨(pp.holds _ (.refl _)).1, (pp.holds _ (.refl _)).2.1⟩
  (encodeInvariants L v.data_isStructureFree (hdT := senv.tys.data) senv.code.service.invariants hfin.2.1
    (l1.trans (h2.trans h3)) ⟨sc.val.out.terms.done.data.id, hdone.1.le h3⟩).bind fun {t4} h4 ri =>
  have l24 : t2.Le t4 := h3.trans h4
  (encodeInstChecks L v.machines senv.machines senv.ok.machines (l1.trans (h2.trans l24))
    ⟨sc.val.out.terms.done.tables, fun p hp => (hdone.2.1 p hp).le l24⟩ ⟨sc.val.out.terms.done.data.id, hdone.1.le l24⟩
    (now.lift (l02.trans l24))).bind fun {t5} h5 rk =>
  have l25 : t2.Le t5 := l24.trans h5
  (B.grown _ (instFitsT_made v.data_isStructureFree (hdT := senv.tys.data) v.machines senv.machines senv.ok.machines
    (l1.trans (h2.trans l25)) (hdone.1.le l25))).bind fun {t6} h6 cf =>
  have hcf : cf.val.Valid t6 := (cf.holds _ (.refl _)).1
  have l26 : t2.Le t6 := l25.trans h6
  (boundsT L ⟨sc.val.out.terms.done.data.id, hdone.1.le l26⟩
    ⟨sc.val.out.terms.done.tables, fun p hp => (hdone.2.1 p hp).le l26⟩).bind fun {t7} h7 cb =>
  have l27 : t2.Le t7 := l26.trans h7
  (B.grown _ (SettleOut.faultT_made (hso.1.le l27))).bind fun {t8} h8 ft =>
  (G.lit true).bind fun {t9} h9 tu =>
  have l79 : t7.Le t9 := h8.trans h9
  (G.andT ⟨cf.val.id, hcf.le (h7.trans l79)⟩ (cb.lift l79)).bind fun {t10} h10 a1 =>
  have l5_10 : t5.Le t10 := h6.trans (h7.trans (l79.trans h10))
  (G.andT (rk.2.lift l5_10) a1).bind fun {t11} h11 a2 =>
  have l4_11 : t4.Le t11 := h5.trans (l5_10.trans h11)
  (G.andT (ri.2.lift l4_11) a2).bind fun {t12} h12 a3 =>
  have l3_12 : t3.Le t12 := h4.trans (l4_11.trans h12)
  (G.andT ⟨pp.val.2.id, hpp.2.le l3_12⟩ a3).bind fun {t13} h13 a4 =>
  have l9_13 : t9.Le t13 := h10.trans (h11.trans (h12.trans h13))
  (G.ite ⟨ft.val.id, (ft.holds _ (h9.trans l9_13)).1⟩ (tu.lift l9_13) a4).bind fun {t14} h14 a5 =>
  have l2_14 : t2.Le t14 := h3.trans (l3_12.trans (h13.trans h14))
  (G.andT ⟨sc.val.cond.id, hso.2.le l2_14⟩ a5).bind fun {t15} h15 c =>
  have l2_15 : t2.Le t15 := l2_14.trans h15
  have l4_15 : t4.Le t15 := l4_11.trans (h12.trans (h13.trans (h14.trans h15)))
  .pure (⟨⟨sc.val.out, pp.val.1, o.val.events ++ sc.val.out.terms.done.events,
      o.val.news ++ sc.val.out.terms.done.news, ri.1.val, rk.1.val⟩,
    hso.1.le l2_15, hpp.1.le (l3_12.trans (h13.trans (h14.trans h15))),
    by rw [slotsValid_append]; exact ⟨o.valid.2.2.2.2.2.2.le (l02.trans l2_15), hdone.2.2.2.2.2.2.le l2_15⟩,
    by rw [List.map_append, slotsValid_append]; exact ⟨o.valid.2.2.2.1.le (l02.trans l2_15), hdone.2.2.2.1.le l2_15⟩,
    fun p hp => (ri.1.valid p hp).le l4_15,
    fun p hp c hc' => let h := rk.1.valid p hp c hc'; have l := h6.trans (h7.trans (l79.trans
      (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans h15)))))))
      ⟨h.1.le l, h.2.1.le l, fun q hq => (h.2.2 q hq).le l⟩⟩, c)

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

structure EndVals (v : ServiceV T) where
  data : v.data.den0 T
  machines : Step.Machines v.machines
  fresh : Nat
  events : List (v.event.den0 T)
  written : List (Step.Pending T v.event)

def EndVals.result {v : ServiceV T} (e : EndVals v) (a : Step.Acc v)
    (hw : ∃ reqs : List (Requester T × RequestV T v.event), Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) e.written) :
    Stepped v :=
  ⟨{ a.state with data := e.data, machines := e.machines, fresh := e.fresh, pending := a.state.pending ++ e.written,
                  nextId := a.state.nextId + e.written.length,
                  pending_lt := hw.elim fun _ h =>
                    Step.lt_of_append a.state.pending_lt (Nat.le_add_right _ _) (Step.writes_lt_length h),
                  pending_nodup := hw.elim fun _ h =>
                    Step.nodup_of_append a.state.pending_nodup a.state.pending_lt (Step.writes_nodup h) (Step.writes_ge h) },
    .accepted, a.events ++ e.events, a.out ++ e.written.map Step.Pending.line⟩

structure Ended {v : ServiceV T} (X : TermTable) (M : SolverModel) (L : Layout) (lf : LayoutFacts v)
    (fo : FinishOut L v lf) (a : Step.Acc v) (r : Stepped v) (e : EndVals v) : Prop where
  written : ∃ reqs : List (Requester T × RequestV T v.event), Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) e.written
  result : r = e.result a written
  data : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree e.data) (X.den M fo.settle.terms.done.data.id)
  machines : MachinesRel X M L v.machines fo.settle.terms.done.tables e.machines
  fresh : X.den M fo.settle.terms.fresh.id = .int (e.fresh : Int)
  nextId : X.den M fo.settle.terms.done.nextId.id = .int ((a.state.nextId + e.written.length : Nat) : Int)
  pending : PendingRel L lf (X.den M fo.pending.id) (a.state.pending ++ e.written)
  events : EventsRel X M L fo.events e.events
  news : ∃ reqs, NewsRel X M L lf v.declared fo.news reqs a.state.nextId ∧
    Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) e.written
  fits : instFitsAt L.count v.machines e.data
  bounded : (L.written.data v.data e.data && L.written.instances v.machines e.machines) = true

def Finished {v : ServiceV T} (X : TermTable) (M : SolverModel) (L : Layout)
    (lf : LayoutFacts v) (fo : FinishOut L v lf) (s0 : State v) (a : Step.Acc v)
    (r : Stepped v) : Prop :=
  ((X.den M fo.settle.terms.fault.id).toBool || (X.den M fo.settle.over.id).toBool) = (fo.settle.fault? X M).isSome ∧
  match fo.settle.fault? X M with
  | some f => r = ⟨s0, .halted (.fault f), [], []⟩
  | none => match (brokenIn X M fo.invariants).map (InvariantRule.mk none) ++ checksBroken X M v.machines fo.checks with
    | b :: bs => r = ⟨s0, .halted (.fault (.invariant (b :: bs))), [], []⟩
    | [] => ∃ e, Ended X M L lf fo a r e

def finishFits {v : ServiceV T} [Runnable v] (S : Ty → Nat) (w : Written) (a1 : Step.Acc v) :
    Prop :=
  settleFits S v.cascadeLimit 0 a1 ∧
    ∀ a2, Step.settleFrom v.cascadeLimit 0 a1 = .ok a2 →
      a2.state.pending.length ≤ S (pendingTable T) ∧ RuleV.appFits S v.invariants a2.state.data ∧
      instChecksFit S a2.state.data a2.state.now a2.state.machines ∧ instFitsAt S v.machines a2.state.data ∧
      w.state a2.state = true

open TermTable in
/-- A step's second half: the condition is exact for the cascade, the pending table, the invariants and the
instances fitting and the state staying written; where it holds, the terms read off are `Step.finish`'s. -/
theorem encodeFinish_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (now fresh : TmIn t .int) (pending : TmIn t (L.sort (pendingTable T))) (o : EventsIn L v lf t) :
    (encodeFinish L chk senv J hJl hJr h0 now fresh pending o).Keeps fun X r =>
      (∃ rest, r.1.val.events = o.val.events ++ rest) ∧
      ∀ M, (v.apply.toClosure.fits L.count).1 → RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s0 : State v) (a r1 : Step.Acc v), a.own = [] → X.den M now.id = .int a.state.now →
        PendingRel L lf (X.den M pending.id) a.state.pending → AccRel X M L lf a o.val fresh.tm 0 (.ok r1) →
        Step.PendingInv P r1.state → Step.QueueOk P r1 → J r1 →
        (X.Holds M r.2.tm ↔ finishFits L.count L.written r1) ∧
        (X.Holds M r.2.tm → Finished X M L lf r.1.val s0 a (Step.finish s0 r1)) := by
  unfold encodeFinish
  refine Grown.Keeps.bind (G.lit_keeps _) fun {t1} h1 f0 hf0 => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t2} h2 sc hsc => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t3} h3 pp hpp => ?_
  refine Grown.Keeps.bind (encodeInvariants_keeps _ _ _ _ _) fun {t4} h4 ri hri => ?_
  refine Grown.Keeps.bind (encodeInstChecks_keeps _ _ _ _ _ _ _) fun {t5} h5 rk hrk => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t6} h6 cf hcf => ?_
  refine Grown.Keeps.bind (boundsT_keeps _ _) fun {t7} h7 cb hcb => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t8} h8 ft hft => ?_
  refine Grown.Keeps.bind (G.lit_holds _) fun {t9} h9 tu htu => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t10} h10 a1 ha1 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t11} h11 a2 ha2 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t12} h12 a3 ha3 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t13} h13 a4 ha4 => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      if (X.den M ft.val.id).toBool then X.den M tu.id else X.den M a4.id)
    (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t14} h14 a5 ha5 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t15} h15 c hc => fun X hX => ?_
  dsimp only [Grown.pure]
  obtain ⟨⟨so, cs⟩, sch⟩ := sc
  obtain ⟨⟨pT, cp⟩, pph⟩ := pp
  obtain ⟨⟨rules, rih⟩, ci⟩ := ri
  obtain ⟨⟨checks, rkh⟩, ck⟩ := rk
  obtain ⟨cfT, cfh⟩ := cf
  refine ⟨⟨_, rfl⟩, fun M hfA hfI hcx s0 a r1 hown hnow hpend hacc hinv1 hq1 hJ1 => ?_⟩
  obtain ⟨dat1, ms1, fr1, evs1, reqs1, os1, hr1, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hacc
  obtain ⟨ps1, hps1⟩ := newsRel_writes e5
  have hl1 := forall2_zipIdx_length _ _ hps1
  have hra := Except.ok.inj (hr1 ps1 hps1)
  subst hra
  have hf0X : X.den M f0.id = .bool false := hf0 X (by le_chain) M
  obtain ⟨-, hset⟩ := (hsc X (by le_chain)).2.2 M hfA hcx
  have hS := hset _ hinv1 hq1 hJ1 (by simpa [hown] using e7) hnow hf0X e1 e2 e3 (by rw [e4, ← hl1]; rfl)
    (by simpa [hown] using e6)
  have ht1X : X.Holds M tu.tm := (htu X (by le_chain) M).2 rfl
  have hcond : X.Holds M c.tm ↔ X.Holds M cs ∧ (¬ X.Holds M ft.val → X.Holds M cp ∧ X.Holds M ci.tm ∧ X.Holds M ck.tm ∧
      X.Holds M cfT ∧ X.Holds M cb.tm) := by
    rw [hc X hX M, TmIn.tm_mk, holds_ite (r := a5.tm) (c := ft.val) (a := tu.tm) (b := a4.tm) (ha5 X (by le_chain) M),
      ha4 X (by le_chain) M, ha3 X (by le_chain) M, ha2 X (by le_chain) M, ha1 X (by le_chain) M]
    simp only [TmIn.tm_mk, TmIn.lift_tm, ht1X, implies_true, true_and]
  have hftH : X.Holds M cs → (X.Holds M ft.val ↔ (so.fault? X M).isSome = true) := fun hcs => by
    rw [(hft X (by le_chain)).2 M]
    unfold Holds; rw [← Bool.or_eq_true, ← (hS.2 hcs).1]
  refine ⟨?_, fun hc => ?_⟩
  · have congr : ∀ {p q p' q' : Prop}, (p ↔ p') → (p → (q ↔ q')) → (p ∧ q ↔ p' ∧ q') :=
      fun h1 h2 => ⟨fun ⟨x, y⟩ => ⟨h1.1 x, (h2 x).1 y⟩, fun ⟨x, y⟩ => ⟨h1.2 x, (h2 (h1.2 x)).2 y⟩⟩
    rw [hcond, finishFits]
    refine congr hS.1 fun hcs => ?_
    have hF := hftH hcs
    have hm := (hS.2 hcs).2
    revert hm
    cases hfo : so.fault? X M with
    | some f =>
      intro hm
      rw [hfo] at hF
      refine iff_of_true (fun h => absurd (hF.2 rfl) h) fun a2 h => ?_
      rw [hm] at h; cases h
    | none =>
      intro hm
      rw [hfo] at hF
      have hnf : ¬ X.Holds M ft.val := fun h => by simpa using hF.1 h
      obtain ⟨dat2, ms2, fr2, evs2, reqs2, os2, hr2, f1, f2, f3, f4, f5, -, -, -⟩ := hm
      obtain ⟨ps2, hps2⟩ := newsRel_writes f5
      have hl2 := forall2_zipIdx_length _ _ hps2
      obtain ⟨sv, zs, hSd, hw, hh, xs, hp, hq⟩ := newsRel_append e5 (by simpa [hl1] using f5)
      have ep := ((hpp X (by le_chain)).2.2 M _ _ sv zs xs _ hpend hSd hw hh hp hq).1
      have ei := ((hri X (by le_chain)) M hfI dat2 f1).1
      have ek := ((hrk X (by le_chain)) M dat2 a.state.now ms2 f1 hnow f2).1
      have ef := (hcf X (by le_chain)).2 M dat2 f1
      have eb := (hcb X (by le_chain)) M dat2 ms2 f1 f2
      have hall : ∀ a2, Step.settleFrom v.cascadeLimit 0 _ = .ok a2 ↔ a2 = _ := fun a2 => by
        rw [hr2 ps2 hps2]; exact ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩
      simp only [hall, forall_eq, hnf, not_false_eq_true, forall_const]
      rw [ep, ei, ek, ef, eb]
      simp [hl1, hl2, Written.state]
  · obtain ⟨hcs, hrest⟩ := hcond.1 hc
    have hF := hftH hcs
    obtain ⟨hFb, hm⟩ := hS.2 hcs
    refine ⟨hFb, ?_⟩
    unfold Step.finish Step.ended
    rw [Step.settle_eq_from]
    revert hm
    cases hfo : so.fault? X M with
    | some f =>
      intro hm
      simp only at hm
      rw [hm]
      rfl
    | none =>
      intro hm
      rw [hfo] at hF
      have hnf : ¬ X.Holds M ft.val := fun h => by simpa using hF.1 h
      obtain ⟨dat2, ms2, fr2, evs2, reqs2, os2, hr2, f1, f2, f3, f4, f5, -, -, f8⟩ := hm
      obtain ⟨ps2, hps2⟩ := newsRel_writes f5
      have hl2 := forall2_zipIdx_length _ _ hps2
      rw [hr2 ps2 hps2]
      simp only [Except.map]
      obtain ⟨hcp, hci, hck', hcf', hcbH⟩ := hrest hnf
      have hnews := newsRel_append e5 (by simpa [hl1] using f5)
      have hnews' := hnews
      obtain ⟨sv, zs, hSd, hw, hh, xs, hp, hq⟩ := hnews
      obtain ⟨ps, hps0, hrelP⟩ := ((hpp X (by le_chain)).2.2 M _ _ sv zs xs _ hpend hSd hw hh hp hq).2 hcp
        a.state.pending_lt a.state.pending_nodup
      have hps := hps0
      rw [List.zipIdx_append] at hps
      obtain ⟨ps1', ps2', rfl, hps1', hps2'⟩ := forall2_split _ _ hps
      obtain rfl := writes_unique hps1 hps1'
      obtain rfl := writes_unique hps2 (by simpa [hl1] using hps2')
      have hb := ((hri X (by le_chain)) M hfI dat2 f1).2 hci
      have hbs := ((hrk X (by le_chain)) M dat2 a.state.now ms2 f1 hnow f2).2 chk.keyComparable hck'
      have hinvs : ∀ s : State v, s.data = dat2 → s.machines = ms2 → s.now = a.state.now →
          Step.invariants s = (brokenIn X M rules).map (InvariantRule.mk none) ++ checksBroken X M v.machines checks := by
        intro s hd hms hn
        simp only [Step.invariants, hd, hms, hn]
        rw [hb, hbs]
        rfl
      simp (disch := rfl) only [hinvs]
      cases (brokenIn X M rules).map (InvariantRule.mk none) ++ checksBroken X M v.machines checks with
      | cons n ns => rfl
      | nil =>
        refine ⟨⟨dat2, ms2, fr2, evs1 ++ evs2, ps1 ++ ps2⟩, ⟨_, hps0⟩, ?_, f1, f2, f3, ?_, hrelP,
          eventsRel_append e8 f8, ⟨_, hnews', hps0⟩, ((hcf X (by le_chain)).2 M dat2 f1).1 hcf',
          ((hcb X (by le_chain)) M dat2 ms2 f1 f2).1 hcbH⟩
        · simp [EndVals.result, hl1, hl2, Nat.add_assoc]
        · rw [f4]; simp [hl1, hl2, Nat.add_assoc]

theorem applyEvents_ok [Runnable v] {P : List (AnySite T)} (hP : SitesUnique P) (hv : v.Reach P) (a : Step.Acc v)
    (hown : a.own = []) (hinv : Step.PendingInv P a.state) (evs : List (v.event.den0 T)) :
    Step.PendingInv P (Step.applyEvents a evs).state ∧ Step.QueueOk P (Step.applyEvents a evs) :=
  ⟨Step.applyEvents_inv hP hv evs a hinv, Step.applyEvents_queue hP hv evs a hinv (by simp [Step.QueueOk, hown])⟩

end

end Tazuna.Smt
