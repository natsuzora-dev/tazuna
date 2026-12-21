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

section
variable (L : Layout) {P : List (AnySite T)}

def encodeSettle (P : List (AnySite T)) (live : Option (List SiteId)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data) (dflt : Tm (L.sort (.dsl .request [v.event]))) (now : Tm .int) :
    (fuel k : Nat) → (S : List (OwnSlot L v.event)) → (t : StepTerms L v lf) → B (Encoded (SettleOut L v lf))
  | 0, k, S, t => do
    let over ← B.and (← B.not t.fault) (← queueAt dflt S k).1
    pure ⟨⟨[], over, ⟨t.fault, { t.done with news := [], owns := [], events := [] }, t.fresh⟩⟩, ← tt⟩
  | f + 1, k, S, t => do
    let qa ← queueAt dflt S k
    let act ← B.and (← B.not t.fault) qa.1
    let ⟨o, c⟩ ← encodeOwnStep L P live v lf senv senv.requests apply t.done.data now t.fresh t.done.nextId t.done.queued qa.2
      t.done.tables
    let t1 ← pickTerms act o.terms ⟨t.fault, { t.done with news := [], owns := [], events := [] }, t.fresh⟩
    let ⟨rest, c'⟩ ← encodeSettle P live v lf senv apply dflt now f (k + 1) (S ++ t1.done.owns) t1
    pure ⟨⟨(act, o) :: rest.steps, rest.over,
        { rest.terms with done := { rest.terms.done with news := t1.done.news ++ rest.terms.done.news,
                                                         owns := t1.done.owns ++ rest.terms.done.owns,
                                                         events := t1.done.events ++ rest.terms.done.events } }⟩,
      ← B.andT (← B.ite act c (← tt)) c'⟩

end

def SettleOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : SettleOut L v lf) : Prop :=
  (∀ s ∈ o.steps, s.1.Valid X ∧ (∀ k ∈ s.2.kinds, k.1.Valid X ∧ k.2.Valid X) ∧ s.2.terms.Valid X) ∧ o.over.Valid X ∧
    o.terms.Valid X

theorem SettleOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {X X' : TermTable}
    {o : SettleOut L v lf} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨fun s hs => ⟨(h.1 s hs).1.le hle, fun k hk => ⟨((h.1 s hs).2.1 k hk).1.le hle, ((h.1 s hs).2.1 k hk).2.le hle⟩,
    (h.1 s hs).2.2.le hle⟩, h.2.1.le hle, h.2.2.le hle⟩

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
theorem encodeSettle_made [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} {X0 : TermTable}
    (hap : apply.Ok X0 v.apply.toClosure)
    {dflt : Tm (L.sort (.dsl .request [v.event]))} {now : Tm .int} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') :
    (fuel k : Nat) → (S : List (OwnSlot L v.event)) → (t : StepTerms L v lf) → {st : TermTable} →
    X0.Le st → senv.tab.Le st → dflt.Valid st → now.Valid st →
    SlotsValid st (S.map OwnSlot.slot) → t.Valid st →
    Made st (encodeSettle L P live v lf senv apply dflt now fuel k S t st) fun X r =>
      r.out.Valid X ∧ r.cond.Valid X ∧ ∀ M, (v.apply.toClosure.fits L.count).1 →
        (fuel ≠ 0 → ∀ key ∈ L.ownsOf v.event, ownCodesFit L.count (ownShape v P key)) →
        (X.den M t.fault.id = .bool true → X.Holds M r.cond ∧ X.den M r.out.terms.fault.id = .bool true) ∧
        ∀ a : Step.Acc v, Step.PendingInv P a.state → Step.QueueOk P a → J a →
          OwnRel X M L S (a.own.map (·.1)) 0 → X.den M now.id = .int a.state.now →
          X.den M t.fault.id = .bool false →
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M t.done.data.id) →
          MachinesRel X M L v.machines t.done.tables a.state.machines →
          X.den M t.fresh.id = .int (Int.ofNat a.state.fresh) →
          X.den M t.done.nextId.id = .int (Int.ofNat a.state.nextId) →
          X.den M t.done.queued.id = .int ((a.own.length : Nat) : Int) →
          (X.Holds M r.cond ↔ settleFits L.count fuel k a) ∧
          (X.Holds M r.cond →
            ((X.den M r.out.terms.fault.id).toBool || (X.den M r.out.over.id).toBool) = (r.out.fault? X M).isSome ∧
            match r.out.fault? X M with
            | some f => Step.settleFrom fuel k a = .error f
            | none => AccRel X M L lf a r.out.terms.done r.out.terms.fresh a.own.length (Step.settleFrom fuel k a))
  | 0, k, S, t, st, _, _, hdf, _, hSv, htv => by
    rw [encodeSettle]
    refine Made.bind' (B.not_made htv.1) fun nf st1 h1 hnf => ?_
    refine Made.bind' (queueAt_made (T := T) dflt (hdf.le h1) (hSv.le h1) k) fun qa st2 h2 hqa => ?_
    refine Made.bind' (B.and_made ((hnf _ (Le.refl _)).1.le h2) (hqa _ (Le.refl _)).1) fun ov st3 h3 hov => ?_
    refine Made.bind' tt_made fun c st4 h4 hc => Made.pure' fun X hX => ?_
    have x3 := h4.trans hX
    have x2 := h3.trans x3
    have x1 := h2.trans x2
    have htX := htv.le (h1.trans x1)
    refine ⟨⟨by simp, (hov X x3).1, htX.1, ⟨htX.2.1.1, htX.2.1.2.1, htX.2.1.2.2.1, by simp [SlotsValid],
      by simp [SlotsValid], htX.2.1.2.2.2.2.2.1, by simp [SlotsValid]⟩, htX.2.2⟩, (hc X hX).1,
      fun M _ _ => ⟨fun htf => ⟨holds_of_true (hc X hX).2 M, htf⟩,
        fun a _ _ _ hS _ htf hdata hms hfr hn hq => ?_⟩⟩
    have hk := (hqa X x2).2.2 M ((a.own.map (·.1)).map RequestV.own) 0 k hS (by simp)
    simp only [List.length_map] at hk
    have hovd : X.den M ov.id = .bool (decide (k < a.own.length)) := by
      rw [(hov X x3).2 M, (hnf X x1).2 M, htf, hk.1]; rfl
    refine ⟨iff_of_true (holds_of_true (hc X hX).2 M) trivial, fun _ => ?_⟩
    dsimp only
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
  | f + 1, k, S, t, st, h0, hs0, hdf, hnv, hSv, htv => by
    rw [encodeSettle]
    refine Made.bind' (queueAt_made (T := T) dflt hdf hSv k) fun qa st1 h1 hqa => ?_
    have hqa1 := hqa _ (Le.refl _)
    refine Made.bind' (B.not_made (htv.1.le h1)) fun nf st2 h2 hnf => ?_
    refine Made.bind' (B.and_made (hnf _ (Le.refl _)).1 (hqa1.1.le h2)) fun act st3 h3 hact => ?_
    have l3 := h1.trans (h2.trans h3)
    have htv3 := htv.le l3
    have hact3 := (hact _ (Le.refl _)).1
    refine Made.bind' (encodeOwnStep_made chk hshs hshp senv live senv.requests hap
      (h0.trans l3) (hs0.trans l3) htv3.2.1.1 (hnv.le l3) htv3.2.2 htv3.2.1.2.2.1 htv3.2.1.2.2.2.2.2.1
      (hqa1.2.1.le (h2.trans h3)) htv3.2.1.2.1) fun oc st4 h4 hoc => ?_
    obtain ⟨o, c⟩ := oc
    have ho4 := hoc _ (Le.refl _)
    have hbase : StepTerms.Valid st4
        (⟨t.fault, { t.done with news := [], owns := [], events := [] }, t.fresh⟩ : StepTerms L v lf) := by
      have h := htv3.le h4
      exact ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, by simp [SlotsValid], by simp [SlotsValid], h.2.1.2.2.2.2.2.1,
        by simp [SlotsValid]⟩, h.2.2⟩
    refine Made.bind' (pickTerms_made (hact3.le h4) ho4.2.1 hbase) fun t1 st5 h5 ht1 => ?_
    have ht15 := (ht1 _ (Le.refl _)).1
    have l5 := l3.trans (h4.trans h5)
    refine Made.bind' (encodeSettle_made chk hshs hshp senv hap J hJl hJr f (k + 1) (S ++ t1.done.owns) t1
      (h0.trans l5) (hs0.trans l5) (hdf.le l5) (hnv.le l5) (slotsValid_append_map (hSv.le l5) ht15.2.1.2.2.2.2.1) ht15)
      fun rc st6 h6 hrc => ?_
    obtain ⟨rest, c'⟩ := rc
    have hr6 := hrc _ (Le.refl _)
    refine Made.bind' tt_made fun tb st7 h7 htb => ?_
    refine Made.bind' (B.ite_made (hact3.le (h4.trans (h5.trans (h6.trans h7)))) (ho4.2.2.1.le (h5.trans (h6.trans h7)))
      (htb _ (Le.refl _)).1) fun it st8 h8 hit => ?_
    refine Made.bind' (B.andT_holds (hit _ (Le.refl _)).1 (hr6.2.1.le (h7.trans h8))) fun cc st9 h9 hcc =>
      Made.pure' fun X hX => ?_
    have x8 := h9.trans hX
    have x7 := h8.trans x8
    have x6 := h7.trans x7
    have x5 := h6.trans x6
    have x4 := h5.trans x5
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    have x1 := h2.trans x2
    have hoX := hoc X x4
    have ht1X := ht1 X x5
    have hrX := hrc X x6
    have hrv := hrX.1.2.2
    have ht1v := ht1X.1
    refine ⟨⟨List.forall_mem_cons.2 ⟨⟨(hact X x3).1, hoX.1, hoX.2.1⟩, hrX.1.1⟩, hrX.1.2.1, hrv.1,
      ⟨hrv.2.1.1, hrv.2.1.2.1, hrv.2.1.2.2.1, slotsValid_append_map ht1v.2.1.2.2.2.1 hrv.2.1.2.2.2.1,
        slotsValid_append_map ht1v.2.1.2.2.2.2.1 hrv.2.1.2.2.2.2.1, hrv.2.1.2.2.2.2.2.1,
        slotsValid_append.2 ⟨ht1v.2.1.2.2.2.2.2.2, hrv.2.1.2.2.2.2.2.2⟩⟩, hrv.2.2⟩, (hcc X hX).1, fun M hfA hfit => ?_⟩
    have hquiet : StepTerms.Quiet X M L
        (⟨t.fault, { t.done with news := [], owns := [], events := [] }, t.fresh⟩ : StepTerms L v lf) :=
      ⟨fun _ _ => newsRel_nil, fun q0 => ownRel_nil q0, eventsRel_nil⟩
    have hactd : X.den M act.id = .bool (!(X.den M t.fault.id).toBool && (X.den M qa.1.id).toBool) := by
      rw [(hact X x3).2 M, (hnf X x2).2 M]; rfl
    have hcond : X.Holds M cc ↔ (X.Holds M act → X.Holds M c) ∧ (¬ X.Holds M act → X.Holds M tb) ∧ X.Holds M c' := by
      rw [(hcc X hX).2 M, holds_ite ((hit X x8).2 M), and_assoc]
    have htbX : X.Holds M tb := holds_of_true (htb X x7).2 M
    refine ⟨fun htf => ?_, fun a hinv hqok hJ hS hnow htf hdata hms hfr hn hq => ?_⟩
    · have hactF : X.den M act.id = .bool false := by rw [hactd, htf]; rfl
      have hag := ((ht1X.2 M).2 hactF).1
      obtain ⟨hc', hfl⟩ := (hrX.2.2 M hfA fun _ => hfit (Nat.succ_ne_zero f)).1 (hag.fault.trans htf)
      refine ⟨hcond.2 ⟨fun h => by simp [Holds, hactF] at h, fun _ => htbX, hc'⟩, hfl⟩
    have hk := (hqa X x1).2.2 M ((a.own.map (·.1)).map RequestV.own) 0 k hS (by simp)
    simp only [List.length_map] at hk
    have hactd' : X.den M act.id = .bool (decide (k < a.own.length)) := by rw [hactd, htf, hk.1]; rfl
    dsimp only
    by_cases hlt : k < a.own.length
    · have hactT : X.den M act.id = .bool true := by rw [hactd']; simp [hlt]
      have hact' : X.Holds M act := by simp [Holds, hactT]
      have hmem := List.getElem_mem hlt
      have KM := hoX.2.2.2 M hfA (hfit (Nat.succ_ne_zero f)) a a.own.length a.own[k] (by simpa using hk.2 (by simpa using hlt)) (hqok _ hmem)
        (hJl a hJ _ hmem) hdata hnow hfr hn hq hms
      have hag := (ht1X.2 M).1 hactT hquiet
      have hsem : Step.settleFrom (f + 1) k a = Step.runOwn a a.own[k] >>= Step.settleFrom f (k + 1) :=
        Step.settleFrom.eq_3 k a a.own[k] f (List.getElem?_eq_getElem hlt)
      have hcc' : X.Holds M cc ↔ X.Holds M c ∧ X.Holds M c' := by
        rw [hcond]; exact ⟨fun h => ⟨h.1 hact', h.2.2⟩, fun h => ⟨fun _ => h.1, fun h' => (h' hact').elim, h.2⟩⟩
      have tail : X.Holds M c → (X.Holds M c' ↔ ∀ a', Step.runOwn a a.own[k] = .ok a' → settleFits L.count f (k + 1) a') ∧
          (X.Holds M c' →
            ((X.den M rest.terms.fault.id).toBool || (X.den M rest.over.id).toBool) =
              (SettleOut.fault? X M ⟨(act, o) :: rest.steps, rest.over, rest.terms⟩).isSome ∧
            match SettleOut.fault? X M ⟨(act, o) :: rest.steps, rest.over, rest.terms⟩ with
            | some f' => Step.settleFrom (f + 1) k a = .error f'
            | none => AccRel X M L lf a
                { rest.terms.done with news := t1.done.news ++ rest.terms.done.news,
                                       owns := t1.done.owns ++ rest.terms.done.owns,
                                       events := t1.done.events ++ rest.terms.done.events }
                rest.terms.fresh a.own.length (Step.settleFrom (f + 1) k a)) := by
        intro hc
        obtain ⟨hfault, hrun⟩ := KM.2 hc
        revert hrun
        cases hof : o.fault? X M with
        | some f' =>
          intro hrun
          have hft : X.den M t1.fault.id = .bool true := by rw [hag.fault, hfault, hof]; rfl
          obtain ⟨hc', hfl⟩ := (hrX.2.2 M hfA fun _ => hfit (Nat.succ_ne_zero f)).1 hft
          have hof' : (X.den M o.terms.fault.id).toBool = true := by rw [hfault, hof]; rfl
          have hfo : SettleOut.fault? X M ⟨(act, o) :: rest.steps, rest.over, rest.terms⟩ = some f' := by
            simp only [SettleOut.fault?, List.find?_cons, hactT, toBool_bool, hof', Bool.and_self, hof]
          refine ⟨iff_of_true hc' fun a' h => (by rw [hrun] at h; cases h), fun _ => ?_⟩
          rw [hfo, hfl]
          refine ⟨rfl, ?_⟩
          rw [hsem, hrun]; rfl
        | none =>
          intro hdone
          have hA1 := AccRel.congr hag hdone
          obtain ⟨a1, hrun0⟩ := hA1.ok
          obtain ⟨r1, r2, r3, r4, rnow, os0, hown1, r5, r6⟩ := (hrun0 ▸ hA1).ends
          have hff : (X.den M o.terms.fault.id).toBool = false := by rw [hfault, hof]; rfl
          obtain ⟨E, R⟩ := (hrX.2.2 M hfA fun _ => hfit (Nat.succ_ne_zero f)).2 a1 (Step.runOwn_inv chk.sites chk.reach a hinv _ hrun0)
            (Step.runOwn_queue chk.sites chk.reach a hinv hqok _ hrun0) (hJr a _ a1 hJ hmem hrun0)
            (by rw [hown1, List.map_append]; exact ownRel_append hS (by simpa using r6)) (by rw [rnow]; exact hnow)
            (by rw [hag.fault, hfault, hof]; rfl) r1 r2 r3 r4 (by rw [hown1, List.length_append]; exact r5)
          rw [settle_fault_skip (t' := rest.terms) (by simp [hactT, hff])]
          refine ⟨(by rw [E, hrun0]; exact ⟨fun h a' ha' => (by cases ha'; exact h), fun h => h _ rfl⟩),
            fun hc' => ⟨(R hc').1, ?_⟩⟩
          have R2 := (R hc').2
          rw [hsem]
          revert R2
          cases rest.fault? X M with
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
      have hS1 : OwnRel X M L (S ++ t1.done.owns) (a.own.map (·.1)) 0 := by
        simpa using ownRel_append hS (hq1.2.1 (0 + (a.own.map (·.1)).length))
      obtain ⟨E, R⟩ := (hrX.2.2 M hfA fun _ => hfit (Nat.succ_ne_zero f)).2 a hinv hqok hJ hS1 hnow (hag.fault.trans htf) (by rw [hag.data]; exact hdata)
        (hag.tables _ hms) (hag.fresh.trans hfr) (hag.nextId.trans hn) (hag.queued.trans hq)
      have hc' := E.2 (settleFits_none _ f (k + 1) a hnone1)
      have hcc' : X.Holds M cc := hcond.2 ⟨fun h => by simp [Holds, hactF] at h, fun _ => htbX, hc'⟩
      refine ⟨iff_of_true hcc' (settleFits_none _ _ k a hnone), fun _ => ?_⟩
      rw [settle_fault_skip (t' := rest.terms) (by simp [hactF]), settleFrom_none (f + 1) k a hnone]
      refine ⟨(R hc').1, ?_⟩
      have R2 := (R hc').2
      rw [settleFrom_none f (k + 1) a hnone1] at R2
      revert R2
      cases rest.fault? X M with
      | some f'' => exact id
      | none =>
        intro R2
        have hst : AccRel X M L lf a t1.done t1.fresh a.own.length (.ok a) :=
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
