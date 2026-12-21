import Tazuna.Smt.Cascade
import Tazuna.Smt.Written
import Tazuna.Smt.ServiceCode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {P : List (AnySite T)}

def encodeInvariants {d : Ty} (hd : d.termCoded = true) (inv : RulesCode L d)
    (data : Tm (L.sort d)) : B (List (String × Tm .bool) × Tm .bool) :=
  inv.apply (Code.ofSorted d data hd)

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

/-- The rules over the data applied: what `RulesCode.apply_made` says, for data related to a value. -/
theorem encodeInvariants_made {d : Ty} (rs : List (RuleV T d)) (hd : d.isStructureFree T = true)
    {hdT : d.termCoded = true} {inv : RulesCode L d} {X0 : TermTable} (hinv : RulesCode.Ok X0 rs inv)
    {data : Tm (L.sort d)} {st : TermTable} (h0 : X0.Le st) (hdv : data.Valid st) :
    Made st (encodeInvariants L hdT inv data st) fun X a => a.2.Valid X ∧ (∀ p ∈ a.1, p.2.Valid X) ∧
      ∀ M, RuleV.fits L.count rs → ∀ dat, RelV (T := T) L d (Ty.up _ hd dat) (X.den M data.id) →
        (X.Holds M a.2 ↔ RuleV.appFits L.count rs dat) ∧
        (X.Holds M a.2 → brokenIn X M a.1 = Step.broken (rulesAt rs dat)) := by
  have hm := RulesCode.apply_made hd hinv h0 (Code.Valid.ofSorted hdT hdv)
  exact hm.mono fun X a hX h => ⟨h.1, h.2.1, fun M hf dat hdat => h.2.2 M hf dat
    ((rel_ofSorted _).2 ⟨hdv, by rw [← den_le (hm.le.trans hX) M hdv.1]; exact hdat⟩)⟩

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

/-- A step's second half, from the time, the counter before it, the pending table and the first half's events: the
cascade of own requests, the pending table, the invariants and the instance checks (`encodeFinish`). -/
abbrev FinishFn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) : Type :=
  Tm .int → Tm .int → Tm (L.sort (pendingTable T)) → EventsOut L v lf → B (Encoded (FinishOut L v lf))

section
variable (L : Layout) {P : List (AnySite T)}

def encodeFinish (P : List (AnySite T)) (live : Option (List SiteId)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data) (inv : RulesCode L v.data)
    (now : Tm .int) (fresh : Tm .int) (pending : Tm (L.sort (pendingTable T))) (o : EventsOut L v lf) :
    B (Encoded (FinishOut L v lf)) := do
  let ⟨so, cs⟩ ← encodeSettle L P live v lf senv apply senv.dflt now v.cascadeLimit 0 o.owns
    ⟨← B.lit false, o, fresh⟩
  let (pT, cp) ← encodePending L senv.toStepEnv pending (o.news ++ so.terms.done.news)
  let (rules, ci) ← encodeInvariants L senv.tys.data inv so.terms.done.data
  let (checks, ck) ← encodeInstChecks L v.machines senv.machines so.terms.done.tables so.terms.done.data now
  let cf ← instFitsT L senv.tys.data v.machines senv.machines so.terms.done.data
  let cb ← boundsT L so.terms.done.data so.terms.done.tables
  pure ⟨⟨so, pT, o.events ++ so.terms.done.events, o.news ++ so.terms.done.news, rules, checks⟩,
    ← B.andT cs (← B.ite (← so.faultT) (← tt) (← B.andT cp (← B.andT ci (← B.andT ck (← B.andT cf cb)))))⟩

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
theorem encodeFinish_made [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} {inv : RulesCode L v.data} {X0 : TermTable}
    (hap : apply.Ok X0 v.apply.toClosure) (hinv : RulesCode.Ok X0 v.invariants inv)
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b')
    {now fresh : Tm .int} {pending : Tm (L.sort (pendingTable T))} {o : EventsOut L v lf} {st : TermTable}
    (h0 : X0.Le st) (hs0 : senv.tab.Le st) (hnv : now.Valid st) (hfv : fresh.Valid st)
    (hpv : pending.Valid st) (hov : o.Valid st) :
    Made st (encodeFinish L P live v lf senv apply inv now fresh pending o st) fun X r =>
      r.out.Valid X ∧ r.cond.Valid X ∧ (∃ rest, r.out.events = o.events ++ rest) ∧
      ∀ M, (v.apply.toClosure.fits L.count).1 → RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s0 : State v) (a r1 : Step.Acc v), a.own = [] → X.den M now.id = .int a.state.now →
        PendingRel L lf (X.den M pending.id) a.state.pending → AccRel X M L lf a o fresh 0 (.ok r1) →
        Step.PendingInv P r1.state → Step.QueueOk P r1 → J r1 →
        (X.Holds M r.cond ↔ finishFits L.count L.written r1) ∧
        (X.Holds M r.cond → Finished X M L lf r.out s0 a (Step.finish s0 r1)) := by
  simp only [encodeFinish, SettleOut.faultT]
  refine Made.bind' (B.lit_made false) fun f0 st1 h1 hf0 => ?_
  have hf01 := hf0 _ (Le.refl _)
  refine Made.bind' (encodeSettle_made chk hshs hshp senv hap J hJl hJr v.cascadeLimit 0 o.owns ⟨f0, o, fresh⟩
    (by le_chain) (by le_chain) (senv.ok.dflt.le (by le_chain)) (hnv.le h1) (hov.2.2.2.2.1.le h1)
    ⟨hf01.1, hov.le h1, hfv.le h1⟩) fun sc st2 h2 hsc => ?_
  obtain ⟨so, cs⟩ := sc
  have hsc2 := hsc _ (Le.refl _)
  have hso := hsc2.1
  have hdone := hso.2.2.2.1
  refine Made.bind' (encodePending_made (ds := v.declared) senv.toStepEnv (hpv.le (by le_chain))
    (by rw [List.map_append, slotsValid_append]; exact ⟨hov.2.2.2.1.le (by le_chain), hdone.2.2.2.1⟩))
    fun pp st3 h3 hpp => ?_
  obtain ⟨pT, cp⟩ := pp
  have hpp3 := hpp _ (Le.refl _)
  refine Made.bind' (encodeInvariants_made v.invariants v.data_isStructureFree hinv (by le_chain)
    (hdone.1.le h3)) fun ri st4 h4 hri => ?_
  obtain ⟨rules, ci⟩ := ri
  have hri4 := hri _ (Le.refl _)
  refine Made.bind' (encodeInstChecks_made (X0 := senv.tab) v.machines senv.machines so.terms.done.tables
    senv.ok.machines (by le_chain) (fun p hp => (hdone.2.1 p hp).le (by le_chain)) (hdone.1.le (by le_chain))
    (hnv.le (by le_chain))) fun rk st5 h5 hrk => ?_
  obtain ⟨checks, ck⟩ := rk
  have hrk5 := hrk _ (Le.refl _)
  refine Made.bind' (instFitsT_made v.data_isStructureFree v.machines senv.machines senv.ok.machines
    (by le_chain) (hdone.1.le (by le_chain))) fun cf st6 h6 hcf => ?_
  have hcf6 := hcf _ (Le.refl _)
  refine Made.bind' (boundsT_made (hdone.1.le (by le_chain)) (fun p hp => (hdone.2.1 p hp).le (by le_chain)))
    fun cb st7 h7 hcb => ?_
  have hcb7 := hcb _ (Le.refl _)
  refine Made.bind' (B.or_made (hso.2.2.1.le (by le_chain)) (hso.2.1.le (by le_chain))) fun ft st8 h8 hft => ?_
  have hft8 := hft _ (Le.refl _)
  refine Made.bind' tt_made fun t1 st9 h9 ht1 => ?_
  have ht19 := ht1 _ (Le.refl _)
  refine Made.bind' (B.andT_holds (hcf6.1.le (by le_chain)) (hcb7.1.le (by le_chain))) fun a1 st10 h10 ha1 => ?_
  have ha1' := ha1 _ (Le.refl _)
  refine Made.bind' (B.andT_holds (hrk5.2.1.le (by le_chain)) ha1'.1) fun a2 st11 h11 ha2 => ?_
  have ha2' := ha2 _ (Le.refl _)
  refine Made.bind' (B.andT_holds (hri4.1.le (by le_chain)) ha2'.1) fun a3 st12 h12 ha3 => ?_
  have ha3' := ha3 _ (Le.refl _)
  refine Made.bind' (B.andT_holds (hpp3.2.1.le (by le_chain)) ha3'.1) fun a4 st13 h13 ha4 => ?_
  have ha4' := ha4 _ (Le.refl _)
  refine Made.bind' (B.ite_made (hft8.1.le (by le_chain)) (ht19.1.le (by le_chain)) ha4'.1) fun a5 st14 h14 ha5 => ?_
  have ha5' := ha5 _ (Le.refl _)
  refine Made.bind' (B.andT_holds (hsc2.2.1.le (by le_chain)) ha5'.1) fun c st15 h15 hc => Made.pure' fun X hX => ?_
  have hcX := hc X hX
  refine ⟨⟨hso.le (by le_chain), hpp3.1.le (by le_chain),
    by rw [slotsValid_append]; exact ⟨hov.2.2.2.2.2.2.le (by le_chain), hdone.2.2.2.2.2.2.le (by le_chain)⟩,
    by rw [List.map_append, slotsValid_append]; exact ⟨hov.2.2.2.1.le (by le_chain), hdone.2.2.2.1.le (by le_chain)⟩,
    fun p hp => (hri4.2.1 p hp).le (by le_chain),
    fun p hp c hc' => let h := hrk5.1 p hp c hc'; ⟨h.1.le (by le_chain), h.2.1.le (by le_chain),
      fun q hq => (h.2.2 q hq).le (by le_chain)⟩⟩, hcX.1, ⟨_, rfl⟩, fun M hfA hfI hcx s0 a r1 hown hnow hpend hacc hinv1 hq1 hJ1 => ?_⟩
  obtain ⟨dat1, ms1, fr1, evs1, reqs1, os1, hr1, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hacc
  obtain ⟨ps1, hps1⟩ := newsRel_writes e5
  have hl1 := forall2_zipIdx_length _ _ hps1
  have hra := Except.ok.inj (hr1 ps1 hps1)
  subst hra
  have hf0X : X.den M f0.id = .bool false := by rw [den_le (by le_chain) M hf01.1.1]; exact hf01.2 M
  obtain ⟨-, hset⟩ := (hsc X (by le_chain)).2.2 M hfA hcx
  have hS := hset _ hinv1 hq1 hJ1 (by simpa [hown] using e7) hnow hf0X e1 e2 e3 (by rw [e4, ← hl1]; rfl)
    (by simpa [hown] using e6)
  have hftX : X.den M ft.id = .bool ((X.den M so.terms.fault.id).toBool || (X.den M so.over.id).toBool) := by
    have e := (hft X (by le_chain)).2 M
    rw [e, den_le (by le_chain) M (hso.2.2.1.le (by le_chain)).1, den_le (by le_chain) M (hso.2.1.le (by le_chain)).1]
  have ht1X : X.Holds M t1 := holds_of_true (ht1 X (by le_chain)).2 M
  have hcond : X.Holds M c ↔ X.Holds M cs ∧ (¬ X.Holds M ft → X.Holds M cp ∧ X.Holds M ci ∧ X.Holds M ck ∧
      X.Holds M cf ∧ X.Holds M cb) := by
    rw [hcX.2 M, holds_ite ((ha5 X (by le_chain)).2 M), (ha4 X (by le_chain)).2 M,
      (ha3 X (by le_chain)).2 M, (ha2 X (by le_chain)).2 M, (ha1 X (by le_chain)).2 M]
    simp only [ht1X, implies_true, true_and]
  have hftH : X.Holds M cs → (X.Holds M ft ↔ (so.fault? X M).isSome = true) := fun hcs => by
    unfold Holds; rw [hftX, ← (hS.2 hcs).1]; rfl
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
      have hnf : ¬ X.Holds M ft := fun h => by simpa using hF.1 h
      obtain ⟨dat2, ms2, fr2, evs2, reqs2, os2, hr2, f1, f2, f3, f4, f5, -, -, -⟩ := hm
      obtain ⟨ps2, hps2⟩ := newsRel_writes f5
      have hl2 := forall2_zipIdx_length _ _ hps2
      obtain ⟨sv, zs, hSd, hw, hh, xs, hp, hq⟩ := newsRel_append e5 (by simpa [hl1] using f5)
      have ep := ((hpp X (by le_chain)).2.2 M _ _ sv zs xs _ hpend hSd hw hh hp hq).1
      have ei := ((hri X (by le_chain)).2.2 M hfI dat2 f1).1
      have ek := ((hrk X (by le_chain)).2.2 M dat2 a.state.now ms2 f1 hnow f2).1
      have ef := (hcf X (by le_chain)).2 M dat2 f1
      have eb := (hcb X (by le_chain)).2 M dat2 ms2 f1 f2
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
      have hnf : ¬ X.Holds M ft := fun h => by simpa using hF.1 h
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
      have hb := ((hri X (by le_chain)).2.2 M hfI dat2 f1).2 hci
      have hbs := ((hrk X (by le_chain)).2.2 M dat2 a.state.now ms2 f1 hnow f2).2 chk.keyComparable hck'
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
          ((hcb X (by le_chain)).2 M dat2 ms2 f1 f2).1 hcbH⟩
        · simp [EndVals.result, hl1, hl2, Nat.add_assoc]
        · rw [f4]; simp [hl1, hl2, Nat.add_assoc]

theorem applyEvents_ok [Runnable v] {P : List (AnySite T)} (hP : SitesUnique P) (hv : v.Reach P) (a : Step.Acc v)
    (hown : a.own = []) (hinv : Step.PendingInv P a.state) (evs : List (v.event.den0 T)) :
    Step.PendingInv P (Step.applyEvents a evs).state ∧ Step.QueueOk P (Step.applyEvents a evs) :=
  ⟨Step.applyEvents_inv hP hv evs a hinv, Step.applyEvents_queue hP hv evs a hinv (by simp [Step.QueueOk, hown])⟩

end

end Tazuna.Smt
