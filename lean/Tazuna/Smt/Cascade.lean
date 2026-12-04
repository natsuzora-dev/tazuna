import Tazuna.Smt.InternalDispatch

/-! The cascade: the internal steps one input takes, unrolled up to `cascade`. Internal step `i` runs the own
effect at queue place `k + i` (`queueAt` over every own slot so far) when the place is occupied and no earlier internal
step faulted; each internal step's own slots join the queue, as `Step.settleFrom` walks a queue that is never popped.
A place past the bound that is occupied is `Fault.cascadeLimit`, exactly as the semantics says. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The terms of the cascade: each internal step's flag (it runs) and terms, whether a place past the bound is
occupied, and the step terms after the last internal step, whose slots are every internal step's news, own and event
slots. -/
structure SettleOut (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  steps : List (TTerm .bool × OwnStepOut L v shs)
  over : TTerm .bool
  terms : StepTerms L v shs

/-- The fault the model names: the first running internal step that faults, else the bound when a place past it is
occupied. -/
def SettleOut.fault? {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (M : Model) (o : SettleOut L v shs) : Option Fault :=
  match o.steps.find? fun s => (s.1.denote M).toBool && (s.2.terms.fault.denote M).toBool with
  | some s => s.2.fault? M
  | none => if (o.over.denote M).toBool then some .cascadeLimit else none

/-- Whether the cascade faults: an internal step it runs faults, or a place past the bound is occupied. -/
def SettleOut.faultT {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (o : SettleOut L v shs) : TTerm .bool := .or o.terms.fault o.over

section
variable (L : Layout) (T : List TypeDecl)

/-- The cascade from queue place `k` with `fuel` internal steps left, over the own slots `S` and the step terms `t`
(its slots are not read): its terms and its condition (each internal step's, where it runs). -/
def encodeSettle (P : List AnySite) (live : Option (List SiteId)) (v : ServiceV) (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs)
    (apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)) (dflt : TTerm (L.sort (.dsl .effect [v.event]))) (now : TTerm .int) :
    (fuel k : Nat) → (S : List (OwnSlot L v.event)) → (t : StepTerms L v shs) → Except EncodeGap (Encoded (SettleOut L v shs))
  | 0, k, S, t =>
    pure ⟨⟨[], .and (.not t.fault) (queueAt dflt S k).1, ⟨t.fault, { t.done with news := [], owns := [], events := [] }, t.fresh⟩⟩,
      tt⟩
  | f + 1, k, S, t => do
    let qa := queueAt dflt S k
    let act := TTerm.share (.and (.not t.fault) qa.1)
    let ⟨o, c⟩ ← encodeOwnStep L T P live v shs senv apply t.done.records now t.fresh t.done.nextId t.done.queued qa.2
      t.done.tables
    let t1 := pickTerms act o.terms ⟨t.fault, { t.done with news := [], owns := [], events := [] }, t.fresh⟩
    let ⟨rest, c'⟩ ← encodeSettle P live v shs senv apply dflt now f (k + 1) (S ++ t1.done.owns) t1
    pure ⟨⟨(act, o) :: rest.steps, rest.over,
        { rest.terms with done := { rest.terms.done with news := t1.done.news ++ rest.terms.done.news,
                                                         owns := t1.done.owns ++ rest.terms.done.owns,
                                                         events := t1.done.events ++ rest.terms.done.events } }⟩,
      andT (.ite act c tt) c'⟩

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV} {live : Option (List SiteId)}

theorem newsRel_nil {e : Ty} {shs : List (PendingShape e)} {ds : List (String × ExternalDeclaredV)} {n0 : Nat} :
    NewsRel M L shs ds [] [] n0 :=
  ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩

theorem settleFrom_none (fuel k : Nat) (a : Step.Acc v) (h : a.own[k]? = none) : Step.settleFrom T fuel k a = .ok a := by
  unfold Step.settleFrom; rw [h]

theorem settle_fault_skip {shs : List (PendingShape v.event)} {act : TTerm .bool} {o : OwnStepOut L v shs} {steps : List (TTerm .bool × OwnStepOut L v shs)} {over : TTerm .bool}
    {t t' : StepTerms L v shs} (h : ((act.raw.denote M).toBool && (o.terms.fault.raw.denote M).toBool) = false) :
    SettleOut.fault? M ⟨(act, o) :: steps, over, t⟩ = SettleOut.fault? M ⟨steps, over, t'⟩ := by
  simp only [SettleOut.fault?, TTerm.denote, List.find?_cons, h]

/-- Once an internal step faulted, the cascade's fault term stays true. -/
theorem settle_fault_stays {P : List AnySite} {shs : List (PendingShape v.event)} {senv : ServiceEnv L v shs}
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} {dflt : TTerm (L.sort (.dsl .effect [v.event]))} {now : TTerm .int} :
    (fuel k : Nat) → (S : List (OwnSlot L v.event)) → (t : StepTerms L v shs) → t.fault.raw.denote M = .bool true →
    {o : SettleOut L v shs} → {c : TTerm .bool} → encodeSettle L T P live v shs senv apply dflt now fuel k S t = .ok ⟨o, c⟩ →
    o.terms.fault.raw.denote M = .bool true
  | 0, _, _, _, htf, _, _, henc => by
    simp only [encodeSettle, pure, Except.pure, Except.ok.injEq] at henc
    obtain ⟨rfl, -⟩ := henc
    exact htf
  | f + 1, k, S, t, htf, _, _, henc => by
    obtain ⟨⟨o1, c1⟩, -, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, c2⟩, h2, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have hact : (TTerm.share (.and (.not t.fault) (queueAt dflt S k).1)).raw.denote M = .bool false := by
      simp [Term.denote, htf, toBool_bool]
    generalize TTerm.share (.and (.not t.fault) (queueAt dflt S k).1) = act at hact h2 ⊢
    have h1 : (pickTerms act o1.terms
        ⟨t.fault, { t.done with news := [], owns := [], events := [] }, t.fresh⟩).fault.raw.denote M = .bool true := by
      simp only [pickTerms, TTerm.raw_share, TTerm.raw, Term.denote_share, Term.denote, hact, toBool_bool, Bool.false_eq_true, ite_false]; exact htf
    have h3 := settle_fault_stays f (k + 1) _ _ h1 h2
    exact h3

/-- Whether the cascade from queue place `k` with `fuel` internal steps left fits from `a`: each internal step it runs,
until one faults. -/
def settleFits (S : Ty → Nat) (T : List TypeDecl) : Nat → Nat → Step.Acc v → Prop
  | 0, _, _ => True
  | f + 1, k, a => match a.own[k]? with
    | none => True
    | some eff => ownFits S T a.state eff ∧ ∀ a', Step.runOwn T a eff = .ok a' → settleFits S T f (k + 1) a'

/-- After a fault no internal step runs, so the cascade's condition asks for nothing. -/
theorem settle_cond_fault {P : List AnySite} {shs : List (PendingShape v.event)} {senv : ServiceEnv L v shs}
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} {dflt : TTerm (L.sort (.dsl .effect [v.event]))} {now : TTerm .int} :
    (fuel k : Nat) → (S : List (OwnSlot L v.event)) → (t : StepTerms L v shs) → t.fault.raw.denote M = .bool true →
    {o : SettleOut L v shs} → {c : TTerm .bool} → encodeSettle L T P live v shs senv apply dflt now fuel k S t = .ok ⟨o, c⟩ →
    Holds M c
  | 0, _, _, _, _, _, _, henc => by
    simp only [encodeSettle, pure, Except.pure, Except.ok.injEq] at henc
    obtain ⟨-, rfl⟩ := henc
    exact holds_tt
  | f + 1, k, S, t, htf, _, _, henc => by
    obtain ⟨⟨o1, c1⟩, -, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, c2⟩, h2, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have hact : (TTerm.share (.and (.not t.fault) (queueAt dflt S k).1)).raw.denote M = .bool false := by
      simp [Term.denote, htf, toBool_bool]
    generalize TTerm.share (.and (.not t.fault) (queueAt dflt S k).1) = act at hact h2 ⊢
    rw [holds_andT]
    refine ⟨by rw [holds_ite, hact]; exact holds_tt, settle_cond_fault f (k + 1) _ _ ?_ h2⟩
    simp only [pickTerms, TTerm.raw_share, TTerm.raw, Term.denote_share, Term.denote, hact, toBool_bool, Bool.false_eq_true, ite_false]
    exact htf

/-- The cascade: where, if an internal step may run, every own kind's functions fit, the condition holds exactly when every internal step the cascade
runs fits (`settleFits`), and wherever it holds the fault the model names is `Step.settleFrom`'s, and otherwise the
cascade runs to its end with what the terms denote (`AccRel`, own effects queued from `a`'s queue length). -/
theorem settle_encode {P : List AnySite} (chk : Checked P T v) {shs : List (PendingShape v.event)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} {ca : TTerm .bool} (happ : v.apply.code L = .ok (apply, ca))
    (hca : Holds M ca)
    (senv : ServiceEnv L v shs) {dflt : TTerm (L.sort (.dsl .effect [v.event]))} {now : TTerm .int} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn T b o = .ok b' → J b') :
    (fuel k : Nat) → (S : List (OwnSlot L v.event)) → (t : StepTerms L v shs) → (a : Step.Acc v) → Step.PendingInv P a.state →
    Step.QueueOk P a → J a → OwnRel M L S a.own 0 → now.raw.denote M = .int a.state.now → t.fault.raw.denote M = .bool false →
    RelV L v.records (Ty.up _ v.records_data a.state.records) (t.done.records.raw.denote M) →
    MachinesRel M L T v.machines t.done.tables a.state.machines →
    t.fresh.raw.denote M = .int (Int.ofNat a.state.fresh) → t.done.nextId.raw.denote M = .int (Int.ofNat a.state.nextId) →
    t.done.queued.raw.denote M = .int ((a.own.length : Nat) : Int) →
    {o : SettleOut L v shs} → {c : TTerm .bool} → encodeSettle L T P live v shs senv apply dflt now fuel k S t = .ok ⟨o, c⟩ →
    (fuel ≠ 0 → ∀ key ∈ L.ownsOf v.event, ownCodesFit L.count (ownShape v P key)) →
    (Holds M c ↔ settleFits L.count T fuel k a) ∧
    (Holds M c → o.faultT.raw.denote M = .bool (o.fault? M).isSome ∧
      match o.fault? M with
      | some f => Step.settleFrom T fuel k a = .error f
      | none => AccRel M L T shs a o.terms.done o.terms.fresh a.own.length (Step.settleFrom T fuel k a))
  | 0, k, S, t, a, _, _, _, hS, _, htf, hrec, hms, hfr, hn, hq, o, c, henc, _ => by
    simp only [encodeSettle, pure, Except.pure, Except.ok.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    refine ⟨iff_of_true holds_tt trivial, fun _ => ?_⟩
    have hk := queueAt_rel dflt hS (k := k) k (by simp)
    refine ⟨?_, ?_⟩
    · by_cases hlt : k < a.own.length <;>
        simp [SettleOut.faultT, SettleOut.fault?, TTerm.denote, Term.denote, htf, hk.1, toBool_bool, hlt]
    simp only [SettleOut.fault?, TTerm.denote, List.find?_nil, TTerm.raw, Term.denote, htf, hk.1, toBool_bool, Bool.not_false, Bool.true_and]
    by_cases hlt : k < a.own.length
    · simp only [hlt, decide_true, ite_true]
      unfold Step.settleFrom
      rw [List.getElem?_eq_getElem hlt]
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]
      rw [settleFrom_none 0 k a (List.getElem?_eq_none (by omega))]
      refine ⟨a.state.records, a.state.machines, a.state.fresh, [], [], [], fun ps hps => ?_, hrec, hms, hfr,
        by simpa using hn, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩,
        by simpa using hq, ownRel_nil _, eventsRel_nil⟩
      cases ps with
      | nil => simp
      | cons => exact hps.elim
  | f + 1, k, S, t, a, hinv, hqok, hJ, hS, hnow, htf, hrec, hms, hfr, hn, hq, o, c, henc, hcx => by
    obtain ⟨⟨o1, c1⟩, h1, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, c2⟩, h2, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have hcx1 := hcx (Nat.succ_ne_zero f)
    have hcx2 : f ≠ 0 → _ := fun _ => hcx1
    have hk := queueAt_rel dflt hS (k := k) k (by simp)
    have hact : (TTerm.share (.and (.not t.fault) (queueAt dflt S k).1)).raw.denote M =
        .bool (decide (k < a.own.length)) := by
      simp [Term.denote, htf, hk.1, toBool_bool]
    generalize TTerm.share (.and (.not t.fault) (queueAt dflt S k).1) = act at hact h2 ⊢
    refine ⟨?_, fun hc => ?_⟩
    · rw [holds_andT]
      by_cases hlt : k < a.own.length
      · have hact' := hact
        simp only [hlt, decide_true] at hact'
        have hreach := hqok _ (List.getElem_mem hlt)
        have e1 := (ownStep_encode chk hshs hshp a happ hca senv hrec hnow hfr hn hq hms
          a.own[k] (hk.2 hlt) hreach (hJl a hJ _ (List.getElem_mem hlt)) h1 hcx1).1
        have hite : Holds M (.ite act c1 tt) ↔ Holds M c1 := by
          rw [holds_ite, hact']; simp only [toBool_bool, ite_true]
        simp only [settleFits, List.getElem?_eq_getElem hlt]
        rw [hite, e1]
        have hpick : ∀ {σ : SmtSort} (x y : Term), (Term.share σ (.ite act.raw x y)).denote M =
            x.denote M := fun x y => by simp [Term.denote, hact', toBool_bool]
        have tail : Holds M c1 → (Holds M c2 ↔ ∀ a', Step.runOwn T a a.own[k] = .ok a' → settleFits L.count T f (k + 1) a') := by
          intro hc1
          obtain ⟨hfault, hrun⟩ := (ownStep_encode chk hshs hshp a happ hca senv hrec hnow hfr hn hq
            hms a.own[k] (hk.2 hlt) hreach (hJl a hJ _ (List.getElem_mem hlt)) h1 hcx1).2 hc1
          revert hrun
          cases hof : o1.fault? M with
          | some f' =>
            intro hrun
            refine iff_of_true (settle_cond_fault f (k + 1) _ _ ?_ h2) (fun a' h => by rw [hrun] at h; cases h)
            simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick, hfault, hof]; rfl
          | none =>
            intro hdone
            have hA1 := AccRel.pick (b := ⟨t.fault, { t.done with news := [], owns := [], events := [] }, t.fresh⟩) hact' ⟨rfl, rfl, rfl⟩ hdone
            obtain ⟨a1, hrun0⟩ := hA1.ok
            obtain ⟨r1, r2, r3, r4, rnow, os0, hown1, r5, r6⟩ := (hrun0 ▸ hA1).ends
            rw [(settle_encode chk hshs hshp happ hca senv J hJl hJr f (k + 1) _ _ _
              (Step.runOwn_inv T chk.sites chk.reach a hinv _ hrun0)
              (Step.runOwn_queue T chk.sites chk.reach a hinv hqok _ hrun0) (hJr a _ a1 hJ (List.getElem_mem hlt) hrun0)
              (by rw [hown1]; exact ownRel_append hS (by simpa using r6)) (by rw [rnow]; exact hnow)
              (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick, hfault, hof]; rfl) r1 r2 r3 r4
              (by rw [r5, hown1, List.length_append]) h2 hcx2).1]
            constructor
            · intro h a' ha'
              rw [hrun0] at ha'
              cases ha'
              exact h
            · intro h
              exact h _ hrun0
        constructor
        · rintro ⟨hc1, hc2⟩
          exact ⟨hc1, (tail (e1.2 hc1)).1 hc2⟩
        · rintro ⟨hc1, h⟩
          exact ⟨hc1, (tail (e1.2 hc1)).2 h⟩
      · have hact' := hact
        simp only [hlt, decide_false] at hact'
        have hnone : a.own[k]? = none := List.getElem?_eq_none (by omega)
        have hnone1 : a.own[k + 1]? = none := List.getElem?_eq_none (by omega)
        have hpick : ∀ {σ : SmtSort} (x y : Term), (Term.share σ (.ite act.raw x y)).denote M =
            y.denote M := fun x y => by simp [Term.denote, hact', toBool_bool]
        have hS1 : OwnRel M L (S ++ (gateOwns act
            o1.terms.done.owns ++ [])) a.own 0 := by
          have := ownRel_append hS (ownRel_append (ownRel_gate_false (L := L) (e := v.event) hact'
            (S := o1.terms.done.owns) (0 + a.own.length)) (ownRel_nil _))
          simpa using this
        have e2 := (settle_encode chk hshs hshp happ hca senv J hJl hJr f (k + 1) _ _ _ hinv hqok hJ hS1
          hnow (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact htf)
          (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact hrec)
          (by simp only [pickTerms]; exact machinesRel_congr _ _ _ _ (pick_tables_false hact' _ _).symm hms)
          (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact hfr)
          (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact hn)
          (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact hq)
          h2 hcx2).1
        have hf2 : settleFits L.count T f (k + 1) a := by
          cases f with
          | zero => trivial
          | succ f => simp only [settleFits, hnone1]
        simp only [settleFits, hnone]
        exact iff_of_true ⟨by rw [holds_ite, hact']; exact holds_tt, e2.2 hf2⟩ trivial
    · obtain ⟨hc1', hc2⟩ := (holds_andT _ _).1 hc
      by_cases hlt : k < a.own.length
      · have hact' := hact
        simp only [hlt, decide_true] at hact'
        have hc1 : Holds M c1 := by
          have := (holds_ite _ _ _).1 hc1'
          rw [hact'] at this
          simpa only [toBool_bool, ite_true] using this
        have hreach := hqok _ (List.getElem_mem hlt)
        obtain ⟨hfault, hrun⟩ := (ownStep_encode chk hshs hshp a happ hca senv hrec hnow hfr hn hq
          hms a.own[k] (hk.2 hlt) hreach (hJl a hJ _ (List.getElem_mem hlt)) h1 hcx1).2 hc1
        have hsem : Step.settleFrom T (f + 1) k a = (Step.runOwn T a a.own[k]) >>= Step.settleFrom T f (k + 1) := by
          exact Step.settleFrom.eq_3 T k a a.own[k] f (List.getElem?_eq_getElem hlt)
        rw [hsem]
        have hpick : ∀ {σ : SmtSort} (x y : Term), (Term.share σ (.ite act.raw x y)).denote M =
            x.denote M := fun x y => by simp [Term.denote, hact', toBool_bool]
        revert hrun
        cases hof : o1.fault? M with
        | some f' =>
          intro hrun
          have hft : (o1.terms.fault.raw.denote M).toBool = true := by rw [hfault, hof]; rfl
          have hst := settle_fault_stays (L := L) (T := T) (M := M) f (k + 1) _ _
            (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick, hfault, hof]; rfl) h2
          refine ⟨?_, ?_⟩
          · simp [SettleOut.faultT, SettleOut.fault?, TTerm.denote, hact', toBool_bool, hft, hof, Term.denote, hst]
          simp only [SettleOut.fault?, TTerm.denote, List.find?_cons, hact', toBool_bool, hft, Bool.and_self, hof, hrun, bind, Except.bind]
        | none =>
          intro hdone
          have hff : (o1.terms.fault.raw.denote M).toBool = false := by rw [hfault, hof]; rfl
          rw [settle_fault_skip (t' := rest.terms) (by simp [hact', hff, toBool_bool])]
          have hA1 := AccRel.pick (b := ⟨t.fault, { t.done with news := [], owns := [], events := [] }, t.fresh⟩) hact' ⟨rfl, rfl, rfl⟩ hdone
          obtain ⟨a1, hrun0⟩ := hA1.ok
          obtain ⟨r1, r2, r3, r4, rnow, os0, hown1, r5, r6⟩ := (hrun0 ▸ hA1).ends
          obtain ⟨IHF, IH⟩ := (settle_encode chk hshs hshp happ hca senv J hJl hJr f (k + 1) _ _ _
            (Step.runOwn_inv T chk.sites chk.reach a hinv _ hrun0)
            (Step.runOwn_queue T chk.sites chk.reach a hinv hqok _ hrun0) (hJr a _ a1 hJ (List.getElem_mem hlt) hrun0)
            (by rw [hown1]; exact ownRel_append hS (by simpa using r6)) (by rw [rnow]; exact hnow)
            (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick, hfault, hof]; rfl) r1 r2 r3 r4
            (by rw [r5, hown1, List.length_append]) h2 hcx2).2 hc2
          refine ⟨by simpa [SettleOut.faultT] using IHF, ?_⟩
          revert IH
          cases rest.fault? M with
          | some f'' => intro IH; rw [hrun0]; exact IH
          | none =>
            intro IH
            refine AccRel.bind hA1 fun a1' os hr hown _ _ _ _ _ _ => ?_
            obtain rfl := Except.ok.inj (hrun0.symm.trans hr)
            rw [hown, List.length_append] at IH
            exact IH
      · have hact' := hact
        simp only [hlt, decide_false] at hact'
        have hnone : a.own[k]? = none := List.getElem?_eq_none (by omega)
        have hnone1 : a.own[k + 1]? = none := List.getElem?_eq_none (by omega)
        rw [settleFrom_none (f + 1) k a hnone]
        have hpick : ∀ {σ : SmtSort} (x y : Term), (Term.share σ (.ite act.raw x y)).denote M =
            y.denote M := fun x y => by simp [Term.denote, hact', toBool_bool]
        rw [settle_fault_skip (t' := rest.terms) (by simp [hact', toBool_bool])]
        have hS1 : OwnRel M L (S ++ (gateOwns act
            o1.terms.done.owns ++ [])) a.own 0 := by
          have := ownRel_append hS (ownRel_append (ownRel_gate_false (L := L) (e := v.event) hact'
            (S := o1.terms.done.owns) (0 + a.own.length)) (ownRel_nil _))
          simpa using this
        have IH := (settle_encode chk hshs hshp happ hca senv J hJl hJr f (k + 1) _ _ _ hinv hqok hJ hS1
          hnow (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact htf)
          (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact hrec)
          (by simp only [pickTerms]; exact machinesRel_congr _ _ _ _ (pick_tables_false hact' _ _).symm hms)
          (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact hfr)
          (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact hn)
          (by simp only [pickTerms, TTerm.raw_share, TTerm.raw]; rw [hpick]; exact hq)
          h2 hcx2).2 hc2
        rw [settleFrom_none f (k + 1) a hnone1] at IH
        obtain ⟨IHF, IH⟩ := IH
        refine ⟨by simpa [SettleOut.faultT] using IHF, ?_⟩
        revert IH
        cases rest.fault? M with
        | some f'' => exact id
        | none =>
          rintro ⟨recs1, ms1, fr1, evs1, effs1, os1, hr1, s1, s2, s3, s4, s5, s6, s7, s8⟩
          refine ⟨recs1, ms1, fr1, evs1, effs1, os1, hr1, s1, s2, s3, s4, ?_, s6, ?_, ?_⟩
          · have h0 := newsRel_append (newsRel_gate_false (L := L) (shs := shs) (ds := v.declared) hact'
              (S := o1.terms.done.news) a.state.nextId) (newsRel_nil (L := L) (M := M))
            exact newsRel_append h0 s5
          · have h0 := ownRel_append (ownRel_gate_false (L := L) (e := v.event) hact' (S := o1.terms.done.owns)
              a.own.length) (ownRel_nil _)
            exact ownRel_append h0 s7
          · have h0 := eventsRel_append (eventsRel_gate_false (M := M) (L := L) (v := v) hact' o1.terms.done.events)
              eventsRel_nil
            simpa [pickTerms] using eventsRel_append h0 s8

end

/-! The cascade's codes condition is exact, as every side condition is: it fails only where a function the step really
applies outgrows a slot. It reads no state, so a step builds it once (`sitesT`): it holds exactly when the cascade may
run (a positive `cascade` bound) only where every own command's and query's functions fit their slots (`SitesFit`). A
script that asserts it loses no real step, and one where it fails is a bound reached, never a false proof. -/

/-- Whether every own kind of the layout runs functions that fit, wherever the cascade may run. -/
def SitesFit (L : Layout) (P : List AnySite) (v : ServiceV) : Prop :=
  v.cascadeNat ≠ 0 → ∀ key ∈ L.ownsOf v.event, ownCodesFit L.count (ownShape v P key)

/-- The cascade's codes condition: every own kind's (`ownCodesT`), where the cascade may run. A step builds it after
its end, whose cascade builds every own kind's codes at each place it may run, so its gaps are the end's. -/
def sitesT (L : Layout) (P : List AnySite) (v : ServiceV) : Except EncodeGap (TTerm .bool) :=
  if v.cascadeNat = 0 then pure tt else do pure (allT (← (L.ownsOf v.event).mapM (ownCodesT L P v)))

theorem forall2_forall_iff {α β : Type} {R : α → β → Prop} {p : α → Prop} {q : β → Prop}
    (hpq : ∀ a b, R a b → (p a ↔ q b)) : {as : List α} → {bs : List β} → Forall2 R as bs →
    ((∀ a ∈ as, p a) ↔ ∀ b ∈ bs, q b)
  | [], [], _ => by simp
  | a :: as, b :: bs, ⟨h, hs⟩ => by
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [hpq a b h, forall2_forall_iff hpq hs]

section
variable {M : Model} {L : Layout} {P : List AnySite} {v : ServiceV}

theorem ownCodesT_exact {key : OwnKey} {t : TTerm .bool} (h : ownCodesT L P v key = .ok t) :
    Holds M t ↔ ownCodesFit L.count (ownShape v P key) := by
  unfold ownCodesT at h
  obtain ⟨sh, hsh, h⟩ := bind_ok.1 h
  rw [need_ok.1 hsh]
  cases sh with
  | unreached _ => cases pure_ok.1 h; exact iff_of_true holds_tt trivial
  | command x Γ site =>
    obtain ⟨⟨cc, cx⟩, hcc, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact commandCode_exact hcc
  | query x Γ site =>
    obtain ⟨⟨qc, cq⟩, hqc, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact queryCode_exact hqc

theorem sitesT_exact {t : TTerm .bool} (h : sitesT L P v = .ok t) : Holds M t ↔ SitesFit L P v := by
  unfold sitesT at h
  unfold SitesFit
  split at h
  · cases pure_ok.1 h
    exact iff_of_true holds_tt fun h => absurd ‹_› h
  · obtain ⟨ts, hts, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    rw [holds_allT, ← forall2_forall_iff (p := fun key => ownCodesFit L.count (ownShape v P key)) (q := Holds M)
      (fun _ _ h => (ownCodesT_exact h).symm) (mapM_ok (ownCodesT L P v) _ _ hts)]
    exact ⟨fun h _ => h, fun h => h ‹_›⟩

end

end Tazuna.Smt
