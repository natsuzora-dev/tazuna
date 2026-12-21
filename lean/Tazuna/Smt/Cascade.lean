import Tazuna.Smt.InternalDispatch

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure SettleOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  steps : List (Tm .bool × OwnStepOut L v lf)
  over : Tm .bool
  terms : StepTerms L v lf

noncomputable def SettleOut.fault? {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (M : SolverModel)
    (o : SettleOut L v lf) : Option Fault :=
  match o.steps.find? fun s => (X.den M s.1.id).toBool && (X.den M s.2.terms.fault.id).toBool with
  | some s => s.2.fault? X M
  | none => if (X.den M o.over.id).toBool then some .cascadeLimit else none

def SettleOut.faultT {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (o : SettleOut L v lf) : B (Tm .bool) :=
  B.or o.terms.fault o.over


def SettleOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : SettleOut L v lf) : Prop :=
  (∀ s ∈ o.steps, s.1.Valid X ∧ (∀ k ∈ s.2.kinds, k.1.Valid X ∧ k.2.Valid X) ∧ s.2.terms.Valid X) ∧ o.over.Valid X ∧
    o.terms.Valid X

theorem SettleOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {X X' : TermTable}
    {o : SettleOut L v lf} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨fun s hs => ⟨(h.1 s hs).1.le hle, fun k hk => ⟨((h.1 s hs).2.1 k hk).1.le hle, ((h.1 s hs).2.1 k hk).2.le hle⟩,
    (h.1 s hs).2.2.le hle⟩, h.2.1.le hle, h.2.2.le hle⟩

/-- A cascade's out lines whose terms are in `u`: the plain record with one proof. -/
structure SettleIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (u : TermTable) where
  val : SettleOut L v lf
  valid : val.Valid u

section
variable (L : Layout) {P : List (AnySite T)}

/-- The cascade from queue place `k` of the queue `S`, at most `fuel` own steps, from the terms `tm`: each step with
the condition it runs on, the fault of a queue left when the fuel is out, and the terms after. -/
def encodeSettle {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (live : Option (List SiteId)) : (fuel k : Nat) → {t : TermTable} → senv.tab.Le t → TmIn t .int →
    OwnsIn L v.event t → StepTermsIn L v lf t → Grown t (fun u => SettleIn L v lf u × TmIn u .bool)
  | 0, k, _, hs0, _, S, tm =>
    (G.not ⟨tm.val.fault.id, tm.valid.1⟩).bind fun h1 nf =>
    (B.grown _ (queueAt_made (T := T) senv.dflt (senv.ok.dflt.le (hs0.trans h1)) (S.valid.le h1) k)).bind fun h2 qa =>
    (G.and (nf.lift h2) ⟨qa.val.1.id, (qa.holds _ (.refl _)).1⟩).bind fun h3 ov =>
    (G.lit true).bind fun h4 c =>
    have htv := tm.valid.le (h1.trans (h2.trans (h3.trans h4)))
    .pure (⟨⟨[], ov.tm, ⟨tm.val.fault, { tm.val.done with news := [], owns := [], events := [] }, tm.val.fresh⟩⟩,
      by simp, ov.valid.le h4, htv.1, ⟨htv.2.1.1, htv.2.1.2.1, htv.2.1.2.2.1, by simp [SlotsValid],
        by simp [SlotsValid], htv.2.1.2.2.2.2.2.1, by simp [SlotsValid]⟩, htv.2.2⟩, c)
  | f + 1, k, _, hs0, now, S, tm =>
    have hshs := lf.inSites chk.reach
    have hshp := lf.shapesHold chk.sites chk.reach
    (B.grown _ (queueAt_made (T := T) senv.dflt (senv.ok.dflt.le hs0) S.valid k)).bind fun h1 qa =>
    have hqa : qa.val.1.Valid _ ∧ qa.val.2.Valid _ := ⟨(qa.holds _ (.refl _)).1, (qa.holds _ (.refl _)).2.1⟩
    (G.not ⟨tm.val.fault.id, tm.valid.1.le h1⟩).bind fun h2 nf =>
    (G.and nf ⟨qa.val.1.id, hqa.1.le h2⟩).bind fun h3 act =>
    have l3 := h1.trans (h2.trans h3)
    have htv := tm.valid.le l3
    (B.grown _ (encodeOwnStep_made chk hshs hshp senv live senv.requests senv.ok.code.1.1 (hs0.trans l3)
      (hs0.trans l3) htv.2.1.1 (now.valid.le l3) htv.2.2 htv.2.1.2.2.1 htv.2.1.2.2.2.2.2.1 (hqa.2.le (h2.trans h3))
      htv.2.1.2.1)).bind fun h4 oc =>
    have ho : (∀ k ∈ oc.val.out.kinds, k.1.Valid _ ∧ k.2.Valid _) ∧ oc.val.out.terms.Valid _ ∧ oc.val.cond.Valid _ :=
      ⟨(oc.holds _ (.refl _)).1, (oc.holds _ (.refl _)).2.1, (oc.holds _ (.refl _)).2.2.1⟩
    have hb := htv.le h4
    (B.grown _ (pickTerms_made (act.valid.le h4) ho.2.1
      (b := ⟨tm.val.fault, { tm.val.done with news := [], owns := [], events := [] }, tm.val.fresh⟩)
      ⟨hb.1, ⟨hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2.1, by simp [SlotsValid], by simp [SlotsValid], hb.2.1.2.2.2.2.2.1,
        by simp [SlotsValid]⟩, hb.2.2⟩)).bind fun h5 t1 =>
    have ht1 : t1.val.Valid _ := (t1.holds _ (.refl _)).1
    have l5 := l3.trans (h4.trans h5)
    (encodeSettle chk senv live f (k + 1) (hs0.trans l5) (now.lift l5)
      ⟨S.val ++ t1.val.done.owns, slotsValid_append_map (S.valid.le l5) ht1.2.1.2.2.2.2.1⟩ ⟨t1.val, ht1⟩).bind
      fun h6 rc =>
    (G.lit true).bind fun h7 tb =>
    (G.ite (act.lift (h4.trans (h5.trans (h6.trans h7)))) ⟨oc.val.cond.id, ho.2.2.le (h5.trans (h6.trans h7))⟩
      tb).bind fun h8 it =>
    (G.andT it (rc.2.lift (h7.trans h8))).bind fun h9 cc =>
    have l6 := h7.trans (h8.trans h9)
    have l4 := h5.trans (h6.trans l6)
    have hr := rc.1.valid.le l6
    have hrv := hr.2.2
    have ht1v := ht1.le (h6.trans l6)
    .pure (⟨⟨(act.tm, oc.val.out) :: rc.1.val.steps, rc.1.val.over,
        { rc.1.val.terms with done := { rc.1.val.terms.done with
            news := t1.val.done.news ++ rc.1.val.terms.done.news,
            owns := t1.val.done.owns ++ rc.1.val.terms.done.owns,
            events := t1.val.done.events ++ rc.1.val.terms.done.events } }⟩,
      List.forall_mem_cons.2 ⟨⟨act.valid.le (h4.trans l4), fun k hk => ⟨(ho.1 k hk).1.le l4, (ho.1 k hk).2.le l4⟩,
        ho.2.1.le l4⟩, hr.1⟩, hr.2.1, hrv.1,
      ⟨hrv.2.1.1, hrv.2.1.2.1, hrv.2.1.2.2.1, slotsValid_append_map ht1v.2.1.2.2.2.1 hrv.2.1.2.2.2.1,
        slotsValid_append_map ht1v.2.1.2.2.2.2.1 hrv.2.1.2.2.2.2.1, hrv.2.1.2.2.2.2.2.1,
        slotsValid_append.2 ⟨ht1v.2.1.2.2.2.2.2.2, hrv.2.1.2.2.2.2.2.2⟩⟩, hrv.2.2⟩, cc)

end

open TermTable in
theorem SettleOut.faultT_made {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {o : SettleOut L v lf}
    {st : TermTable} (ho : o.Valid st) :
    Made st (o.faultT st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ X.Holds M o.terms.fault ∨ X.Holds M o.over) :=
  (B.or_made ho.2.2.1 ho.2.1).mono fun _ _ _ h => ⟨h.1, fun M => by simp [Holds, h.2 M, Val.toBool]⟩

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T} {live : Option (List SiteId)}
  {X : TermTable}

theorem newsRel_nil {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} {n0 : Nat} :
    NewsRel X M L lf ds [] [] n0 :=
  ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩

theorem settleFrom_none [Runnable v] (fuel k : Nat) (a : Step.Acc v) (h : a.own[k]? = none) : Step.settleFrom fuel k a = .ok a := by
  unfold Step.settleFrom; rw [h]

theorem settle_fault_skip {lf : LayoutFacts v} {act : Tm .bool} {o : OwnStepOut L v lf}
    {steps : List (Tm .bool × OwnStepOut L v lf)} {over : Tm .bool} {t t' : StepTerms L v lf}
    (h : ((X.den M act.id).toBool && (X.den M o.terms.fault.id).toBool) = false) :
    SettleOut.fault? X M ⟨(act, o) :: steps, over, t⟩ = SettleOut.fault? X M ⟨steps, over, t'⟩ := by
  simp only [SettleOut.fault?, List.find?_cons, h]

/-- Outputs that add nothing over an accumulator relate it to itself. -/
theorem AccRel.stay {lf : LayoutFacts v} {a : Step.Acc v} {o : EventsOut L v lf} {f : Tm .int} {q0 : Nat}
    (hd : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M o.data.id))
    (hm : MachinesRel X M L v.machines o.tables a.state.machines)
    (hf : X.den M f.id = .int (Int.ofNat a.state.fresh)) (hn : X.den M o.nextId.id = .int (Int.ofNat a.state.nextId))
    (hq : X.den M o.queued.id = .int (q0 : Int)) (hnw : NewsRel X M L lf v.declared o.news [] a.state.nextId)
    (how : OwnRel X M L o.owns ([] : List (OwnRequestV T v.event)) q0)
    (hev : EventsRel X M L o.events ([] : List (v.event.den0 T))) : AccRel X M L lf a o f q0 (.ok a) := by
  refine ⟨a.state.data, a.state.machines, a.state.fresh, [], [], [], fun ps hps => ?_, hd, hm, hf, by simpa using hn,
    hnw, by simpa using hq, by simpa using how, hev⟩
  cases ps with
  | nil => simp
  | cons => exact hps.elim

def settleFits [Runnable v] (S : Ty → Nat) : Nat → Nat → Step.Acc v → Prop
  | 0, _, _ => True
  | f + 1, k, a => match a.own[k]? with
    | none => True
    | some req => ownFits S a.state req ∧ ∀ a', Step.runOwn a req = .ok a' → settleFits S f (k + 1) a'

theorem settleFits_none [Runnable v] (S : Ty → Nat) (fuel k : Nat) (a : Step.Acc v) (h : a.own[k]? = none) :
    settleFits S fuel k a := by
  cases fuel with
  | zero => trivial
  | succ f => simp only [settleFits, h]

open TermTable in
/-- The cascade from queue place `k`: where the fault before it holds, its condition holds and the fault stays;
otherwise its condition is exact for the cascade fitting, and where it holds the fault terms say whether the cascade
faults and otherwise the outputs are those of the cascade. -/
theorem encodeSettle_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (J : Step.Acc v → Prop) (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') :
    (fuel k : Nat) → {t : TermTable} → (hs0 : senv.tab.Le t) → (now : TmIn t .int) → (S : OwnsIn L v.event t) →
    (tm : StepTermsIn L v lf t) →
    (encodeSettle L chk senv live fuel k hs0 now S tm).Keeps fun X r =>
      ∀ M, (v.apply.toClosure.fits L.count).1 →
        (fuel ≠ 0 → ∀ key ∈ L.ownsOf v.event, ownCodesFit L.count (ownShape v P key)) →
        (X.den M tm.val.fault.id = .bool true → X.Holds M r.2.tm ∧ X.den M r.1.val.terms.fault.id = .bool true) ∧
        ∀ a : Step.Acc v, Step.PendingInv P a.state → Step.QueueOk P a → J a →
          OwnRel X M L S.val (a.own.map (·.1)) 0 → X.den M now.id = .int a.state.now →
          X.den M tm.val.fault.id = .bool false →
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M tm.val.done.data.id) →
          MachinesRel X M L v.machines tm.val.done.tables a.state.machines →
          X.den M tm.val.fresh.id = .int (Int.ofNat a.state.fresh) →
          X.den M tm.val.done.nextId.id = .int (Int.ofNat a.state.nextId) →
          X.den M tm.val.done.queued.id = .int ((a.own.length : Nat) : Int) →
          (X.Holds M r.2.tm ↔ settleFits L.count fuel k a) ∧
          (X.Holds M r.2.tm →
            ((X.den M r.1.val.terms.fault.id).toBool || (X.den M r.1.val.over.id).toBool) =
              (r.1.val.fault? X M).isSome ∧
            match r.1.val.fault? X M with
            | some f => Step.settleFrom fuel k a = .error f
            | none => AccRel X M L lf a r.1.val.terms.done r.1.val.terms.fresh a.own.length (Step.settleFrom fuel k a))
  | 0, k, t, hs0, now, S, tm => by
    unfold encodeSettle
    refine Grown.Keeps.bind (G.not_keeps _) fun {t1} h1 nf hnf => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t2} h2 qa hqa => ?_
    refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
        .bool ((X.den M nf.id).toBool && (X.den M qa.val.1.id).toBool)) (fun X hX M => G.and_den_at _ _ hX M)
      fun {t3} h3 ov hov => ?_
    refine Grown.Keeps.bind (G.lit_holds _) fun {t4} h4 c hc => fun X hX => ?_
    dsimp only [Grown.pure]
    intro M _ _
    refine ⟨fun htf => ⟨(hc X hX M).2 rfl, htf⟩, fun a _ _ _ hS _ htf hdata hms hfr hn hq => ?_⟩
    have hk := (hqa X (by le_chain)).2.2 M ((a.own.map (·.1)).map RequestV.own) 0 k hS (by simp)
    simp only [List.length_map] at hk
    have hovd : X.den M ov.tm.id = .bool (decide (k < a.own.length)) := by
      rw [show ov.tm.id = ov.id from rfl, hov X (by le_chain) M, hnf X (by le_chain) M]
      dsimp only
      rw [htf, hk.1]; rfl
    refine ⟨iff_of_true ((hc X hX M).2 rfl) trivial, fun _ => ?_⟩
    simp only [SettleOut.fault?, List.find?_nil, hovd, htf, toBool_bool, Bool.false_or]
    by_cases hlt : k < a.own.length
    · simp only [hlt, decide_true, ite_true, Option.isSome_some]
      refine ⟨by simp, ?_⟩
      unfold Step.settleFrom
      rw [List.getElem?_eq_getElem hlt]
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false, Option.isSome_none]
      refine ⟨by simp, ?_⟩
      rw [settleFrom_none 0 k a (List.getElem?_eq_none (by omega))]
      exact AccRel.stay hdata hms hfr hn hq newsRel_nil (ownRel_nil _) eventsRel_nil
  | f + 1, k, t, hs0, now, S, tm => by
    unfold encodeSettle
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 qa hqa => ?_
    refine Grown.Keeps.bind (G.not_keeps _) fun {t2} h2 nf hnf => ?_
    refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
        .bool ((X.den M nf.id).toBool && (X.den M qa.val.1.id).toBool)) (fun X hX M => G.and_den_at _ _ hX M)
      fun {t3} h3 act hact => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t4} h4 oc hoc => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t5} h5 t1 ht1 => ?_
    refine Grown.Keeps.bind (encodeSettle_keeps chk senv J hJl hJr f (k + 1) _ _ _ _) fun {t6} h6 rc hrc => ?_
    refine Grown.Keeps.bind (G.lit_holds _) fun {t7} h7 tb htb => ?_
    refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
        if (X.den M act.id).toBool then X.den M oc.val.cond.id else X.den M tb.id)
      (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t8} h8 it hit => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun {t9} h9 cc hcc => fun X hX => ?_
    dsimp only [Grown.pure]
    intro M hfA hfit
    have hoX := hoc X (by le_chain)
    have ht1X := ht1 X (by le_chain)
    have hrX := hrc X (by le_chain) M hfA fun _ => hfit (Nat.succ_ne_zero f)
    dsimp only at hrX
    have hquiet : StepTerms.Quiet X M L
        (⟨tm.val.fault, { tm.val.done with news := [], owns := [], events := [] }, tm.val.fresh⟩ : StepTerms L v lf) :=
      ⟨fun _ _ => newsRel_nil, fun q0 => ownRel_nil q0, eventsRel_nil⟩
    have hactd : X.den M act.id = .bool (!(X.den M tm.val.fault.id).toBool && (X.den M qa.val.1.id).toBool) := by
      rw [hact X (by le_chain) M, hnf X (by le_chain) M]; rfl
    have hcond : X.Holds M cc.tm ↔ (X.Holds M act.tm → X.Holds M oc.val.cond) ∧ (¬ X.Holds M act.tm → X.Holds M tb.tm) ∧
        X.Holds M rc.2.tm := by
      rw [hcc X hX M, holds_ite (r := it.tm) (c := act.tm) (a := oc.val.cond) (b := tb.tm) (hit X (by le_chain) M),
        TmIn.lift_tm, and_assoc]
    have htbX : X.Holds M tb.tm := (htb X (by le_chain) M).2 rfl
    refine ⟨fun htf => ?_, fun a hinv hqok hJ hS hnow htf hdata hms hfr hn hq => ?_⟩
    · have hactF : X.den M act.id = .bool false := by rw [hactd, htf]; rfl
      have hag := ((ht1X.2 M).2 hactF).1
      obtain ⟨hc', hfl⟩ := hrX.1 (hag.fault.trans htf)
      exact ⟨hcond.2 ⟨fun h => by simp [Holds, TmIn.tm, hactF] at h, fun _ => htbX, hc'⟩, hfl⟩
    have hk := (hqa X (by le_chain)).2.2 M ((a.own.map (·.1)).map RequestV.own) 0 k hS (by simp)
    simp only [List.length_map] at hk
    have hactd' : X.den M act.id = .bool (decide (k < a.own.length)) := by rw [hactd, htf, hk.1]; rfl
    by_cases hlt : k < a.own.length
    · have hactT : X.den M act.id = .bool true := by rw [hactd']; simp [hlt]
      have hact' : X.Holds M act.tm := by simp [Holds, TmIn.tm, hactT]
      have hmem := List.getElem_mem hlt
      have KM := hoX.2.2.2 M hfA (hfit (Nat.succ_ne_zero f)) a a.own.length a.own[k]
        (by simpa using hk.2 (by simpa using hlt)) (hqok _ hmem) (hJl a hJ _ hmem) hdata hnow hfr hn hq hms
      have hag := (ht1X.2 M).1 hactT hquiet
      have hsem : Step.settleFrom (f + 1) k a = Step.runOwn a a.own[k] >>= Step.settleFrom f (k + 1) :=
        Step.settleFrom.eq_3 k a a.own[k] f (List.getElem?_eq_getElem hlt)
      have hcc' : X.Holds M cc.tm ↔ X.Holds M oc.val.cond ∧ X.Holds M rc.2.tm := by
        rw [hcond]; exact ⟨fun h => ⟨h.1 hact', h.2.2⟩, fun h => ⟨fun _ => h.1, fun h' => (h' hact').elim, h.2⟩⟩
      have tail : X.Holds M oc.val.cond → (X.Holds M rc.2.tm ↔
            ∀ a', Step.runOwn a a.own[k] = .ok a' → settleFits L.count f (k + 1) a') ∧
          (X.Holds M rc.2.tm →
            ((X.den M rc.1.val.terms.fault.id).toBool || (X.den M rc.1.val.over.id).toBool) =
              (SettleOut.fault? X M ⟨(act.tm, oc.val.out) :: rc.1.val.steps, rc.1.val.over, rc.1.val.terms⟩).isSome ∧
            match SettleOut.fault? X M ⟨(act.tm, oc.val.out) :: rc.1.val.steps, rc.1.val.over, rc.1.val.terms⟩ with
            | some f' => Step.settleFrom (f + 1) k a = .error f'
            | none => AccRel X M L lf a
                { rc.1.val.terms.done with news := t1.val.done.news ++ rc.1.val.terms.done.news,
                                           owns := t1.val.done.owns ++ rc.1.val.terms.done.owns,
                                           events := t1.val.done.events ++ rc.1.val.terms.done.events }
                rc.1.val.terms.fresh a.own.length (Step.settleFrom (f + 1) k a)) := by
        intro hc
        obtain ⟨hfault, hrun⟩ := KM.2 hc
        revert hrun
        cases hof : oc.val.out.fault? X M with
        | some f' =>
          intro hrun
          have hft : X.den M t1.val.fault.id = .bool true := by rw [hag.fault, hfault, hof]; rfl
          obtain ⟨hc', hfl⟩ := hrX.1 hft
          have hof' : (X.den M oc.val.out.terms.fault.id).toBool = true := by rw [hfault, hof]; rfl
          have hfo : SettleOut.fault? X M ⟨(act.tm, oc.val.out) :: rc.1.val.steps, rc.1.val.over, rc.1.val.terms⟩ =
              some f' := by
            simp only [SettleOut.fault?, List.find?_cons, TmIn.tm, hactT, toBool_bool, hof', Bool.and_self, hof]
          refine ⟨iff_of_true hc' fun a' h => (by rw [hrun] at h; cases h), fun _ => ?_⟩
          rw [hfo, hfl]
          refine ⟨rfl, ?_⟩
          rw [hsem, hrun]; rfl
        | none =>
          intro hdone
          have hA1 := AccRel.congr hag hdone
          obtain ⟨a1, hrun0⟩ := hA1.ok
          obtain ⟨r1, r2, r3, r4, rnow, os0, hown1, r5, r6⟩ := (hrun0 ▸ hA1).ends
          have hff : (X.den M oc.val.out.terms.fault.id).toBool = false := by rw [hfault, hof]; rfl
          obtain ⟨E, R⟩ := hrX.2 a1 (Step.runOwn_inv chk.sites chk.reach a hinv _ hrun0)
            (Step.runOwn_queue chk.sites chk.reach a hinv hqok _ hrun0) (hJr a _ a1 hJ hmem hrun0)
            (by rw [hown1, List.map_append]; exact ownRel_append hS (by simpa using r6)) (by rw [rnow]; exact hnow)
            (by rw [hag.fault, hfault, hof]; rfl) r1 r2 r3 r4 (by rw [hown1, List.length_append]; exact r5)
          rw [settle_fault_skip (t' := rc.1.val.terms) (by simp [TmIn.tm, hactT, hff])]
          refine ⟨(by rw [E, hrun0]; exact ⟨fun h a' ha' => (by cases ha'; exact h), fun h => h _ rfl⟩),
            fun hc' => ⟨(R hc').1, ?_⟩⟩
          have R2 := (R hc').2
          rw [hsem]
          revert R2
          cases rc.1.val.fault? X M with
          | some f'' => intro R2; rw [hrun0]; exact R2
          | none =>
            intro R2
            refine AccRel.bind hA1 fun a1' os hr hown _ _ _ _ _ _ => ?_
            obtain rfl := Except.ok.inj (hrun0.symm.trans hr)
            rw [hown, List.length_append] at R2
            exact R2
      simp only [settleFits, List.getElem?_eq_getElem hlt]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => (tail (hcc'.1 h).1).2 (hcc'.1 h).2⟩
      · obtain ⟨hc, hc'⟩ := hcc'.1 h
        exact ⟨(KM.1.1 hc), (tail hc).1.1 hc'⟩
      · have hc := KM.1.2 h.1
        exact hcc'.2 ⟨hc, (tail hc).1.2 h.2⟩
    · have hactF : X.den M act.id = .bool false := by rw [hactd']; simp [hlt]
      have hnone : a.own[k]? = none := List.getElem?_eq_none (by omega)
      have hnone1 : a.own[k + 1]? = none := List.getElem?_eq_none (by omega)
      obtain ⟨hag, hq1⟩ := (ht1X.2 M).2 hactF
      have hq1 := hq1 hquiet
      have hS1 : OwnRel X M L (S.val ++ t1.val.done.owns) (a.own.map (·.1)) 0 := by
        simpa using ownRel_append hS (hq1.2.1 (0 + (a.own.map (·.1)).length))
      obtain ⟨E, R⟩ := hrX.2 a hinv hqok hJ hS1 hnow (hag.fault.trans htf) (by rw [hag.data]; exact hdata)
        (hag.tables _ hms) (hag.fresh.trans hfr) (hag.nextId.trans hn) (hag.queued.trans hq)
      have hc' := E.2 (settleFits_none _ f (k + 1) a hnone1)
      have hcc' : X.Holds M cc.tm := hcond.2 ⟨fun h => by simp [Holds, TmIn.tm, hactF] at h, fun _ => htbX, hc'⟩
      refine ⟨iff_of_true hcc' (settleFits_none _ _ k a hnone), fun _ => ?_⟩
      rw [settle_fault_skip (t' := rc.1.val.terms) (by simp [TmIn.tm, hactF]), settleFrom_none (f + 1) k a hnone]
      refine ⟨(R hc').1, ?_⟩
      have R2 := (R hc').2
      rw [settleFrom_none f (k + 1) a hnone1] at R2
      revert R2
      cases rc.1.val.fault? X M with
      | some f'' => exact id
      | none =>
        intro R2
        have hst : AccRel X M L lf a t1.val.done t1.val.fresh a.own.length (.ok a) :=
          AccRel.stay (by rw [hag.data]; exact hdata) (hag.tables _ hms) (hag.fresh.trans hfr) (hag.nextId.trans hn)
            (hag.queued.trans hq) (hq1.1 _ _) (hq1.2.1 _) hq1.2.2
        have := AccRel.bind (g := fun _ => .ok a) hst fun a1 os hr hown _ _ _ _ _ _ => by
          cases hr
          obtain rfl : os = [] := by simpa using hown
          simpa using R2
        exact this

end

def SitesFit (L : Layout) (P : List (AnySite T)) (v : ServiceV T) : Prop :=
  v.cascadeLimit ≠ 0 → ∀ key ∈ L.ownsOf v.event, ownCodesFit L.count (ownShape v P key)

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem ownCodesT_exact {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {key : OwnKey}
    {hk : key ∈ L.ownsOf v.event} {X : TermTable} (hX : senv.tab.Le X) :
    (ownCodesT L P v senv key hk).Valid X ∧
      ∀ M, (X.Holds M (ownCodesT L P v senv key hk) ↔ ownCodesFit L.count (ownShape v P key)) := by
  have hok := ((senv.owns_ok key hk).1).le hX
  unfold ownCodesT
  generalize senv.owns key hk = ent at hok ⊢
  obtain ⟨sh, hsh, code, resp⟩ := ent
  rw [hsh]
  cases sh with
  | command => exact ⟨hok.2.1, hok.2.2⟩
  | query => exact ⟨hok.2.1, hok.2.2⟩

/-- The own requests' condition, built from `t`: each owned key's codes fitting, where the service cascades. -/
def sitesT {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) {t : TermTable} (hs0 : senv.tab.Le t) :
    Grown t (TmIn · .bool) :=
  if v.cascadeLimit = 0 then G.lit true
  else G.allT ((L.ownsOf v.event).attach.map fun k => ownCodesT L P v senv k.1 k.2) fun y hy => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    exact (ownCodesT_exact hs0).1

theorem sitesT_keeps {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) {t : TermTable} (hs0 : senv.tab.Le t) :
    (sitesT senv hs0).Keeps fun X r => ∀ M, (X.Holds M r.tm ↔ SitesFit L P v) := by
  unfold sitesT SitesFit
  split
  · exact (G.lit_holds true).mono fun X _ h M => (h M).trans (iff_of_true rfl fun h' => absurd ‹_› h')
  · refine (G.allT_holds _ _).mono fun X hX h M => ?_
    have hX' := hs0.trans ((G.allT _ _).le.trans hX)
    rw [h M]
    simp only [List.mem_map]
    exact ⟨fun h _ key hk => ((ownCodesT_exact hX').2 M).1 (h _ ⟨⟨key, hk⟩, List.mem_attach _ _, rfl⟩),
      fun h _ ⟨k, _, he⟩ => he ▸ ((ownCodesT_exact hX').2 M).2 (h ‹_› k.1 k.2)⟩

end

end Tazuna.Smt
