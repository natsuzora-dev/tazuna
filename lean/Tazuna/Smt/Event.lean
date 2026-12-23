import Tazuna.Smt.Finish

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {P : List (AnySite T)} {W : NodeRef → Prop}

/-- An outside event's step: the second half after the event as the service's own, and its condition. -/
def encodeEvent {v : ServiceV T} [Runnable v] {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (i : Fin v.subscriptions.length) (live : Option (List SiteId)) {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (sv : TmIn t (L.sort (v.subscriptions.get i).event)) :
    Build t (fun u => FinishIn L v lf u × TmIn u .bool) :=
  have hw := senv.ok.code.wraps _ (PerItem.get_mem _ i)
  (HandlerDef.callOpenIn hw h0 ⟨(sv.tm, ()), sv.valid, trivial⟩).bind fun h1 wr =>
  (G.lit true).bind fun h2 f =>
  (G.int 0).bind fun h3 q =>
  have hev3 : SlotsValid _ ([(f.tm, wr.1.tm, ())] : List (Slot [L.sort v.event])) :=
    AllIn.cons_iff.2 ⟨⟨(f.lift h3).valid, wr.1.valid.le (by le_chain), trivial⟩, AllIn.nil⟩
  (encodeEvents L senv _ (by le_chain) hev3 (S.now.lift (by le_chain))
    (StateIn.running (S.lift (by le_chain)) q)).bind fun h4 eo =>
  (encodeFinish L senv live (by le_chain) (S.now.lift (by le_chain))
    (S.fresh.lift (by le_chain)) (S.pending.lift (by le_chain)) eo.1).bind fun h5 fr =>
  (G.andT (eo.2.lift h5) fr.2).bind fun h6 a =>
  (G.andT (wr.2.lift (by le_chain)) a).bind fun h7 cond =>
  .pure (fr.1.lift (by le_chain), cond)

end

section
variable {L : Layout} {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
open TermTable

def eventStepFits [Runnable v] (S : Ty → Nat) (w : Written) (s : State v) (i : Fin v.subscriptions.length)
    (value : (v.subscriptions.get i).event.den0 T) : Prop :=
  let ev := (v.subscriptions.get i).wrap.fn (value, ())
  (v.subscriptions.get i).wrap.appFits S (value, ()) ∧ eventsFit S s [ev] ∧
    finishFits S w (Step.applyEvents { state := s } [ev])

theorem encodeEvent_keeps [Runnable v] (chk : Checked P W v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (i : Fin v.subscriptions.length) {live : Option (List SiteId)} {J : Step.Acc v → Prop} (hJc : CascadeInv live J) {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (sv : TmIn t (L.sort (v.subscriptions.get i).event)) :
    (encodeEvent L senv i live h0 S sv).Keeps fun X r =>
      (∃ f y rest, r.1.val.events = (f, y, ()) :: rest ∧ ∀ M, X.den M f.id = .bool true) ∧
      ∀ M, ((v.subscriptions.get i).wrap.toClosure.fits L.count).1 → (v.apply.toClosure.fits L.count).1 →
        RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s : State v), Step.PendingInv P s → StateRel X M L lf S.val s → ∀ value,
        RelV (T := T) L _ (Ty.up _ (v.subscriptions.get i).event_isStructureFree value) (X.den M sv.id) →
        J (Step.applyEvents { state := s } [(v.subscriptions.get i).wrap.fn (value, ())]) →
        let ev := (v.subscriptions.get i).wrap.fn (value, ())
        (X.Holds M r.2.tm ↔ eventStepFits L.count L.written s i value) ∧
        (X.Holds M r.2.tm → Finished X M L lf r.1.val s { state := s } (step v s (.event i value))) ∧
        (X.Holds M r.2.tm → QueueCoded L (Step.applyEvents { state := s } [ev])) := by
  unfold encodeEvent
  refine Build.Keeps.bind (HandlerDef.callOpenIn_exact (senv.ok.code.wraps _ (PerItem.get_mem _ i))
    v.event_isStructureFree h0 _) fun {t1} h1 wr hwr => ?_
  refine Build.Keeps.bind (G.lit_keeps _) fun {t2} h2 f hf => ?_
  refine Build.Keeps.bind (G.int_keeps _) fun {t3} h3 q hq => ?_
  refine Build.Keeps.bind (encodeEvents_acc chk senv _ _ _ _ _) fun {t4} h4 eo heo => ?_
  refine Build.Keeps.bind (encodeFinish_keeps chk _ hJc _ _ _ _ _) fun {t5} h5 fr hfr => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun {t6} h6 a ha => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun {t7} h7 cond hcond => fun X hX => ?_
  dsimp only [Build.pure]
  obtain ⟨et, cw⟩ := wr
  obtain ⟨⟨o, eoh⟩, c⟩ := eo
  obtain ⟨fo, cf⟩ := fr
  have x6 : t6.Le X := h7.trans hX
  have x5 : t5.Le X := h6.trans x6
  have x4 : t4.Le X := h5.trans x5
  have x3 : t3.Le X := h4.trans x4
  have x2 : t2.Le X := h3.trans x3
  have x1 : t1.Le X := h2.trans x2
  have hfrX := hfr X x5
  obtain ⟨rest, hrest⟩ := hfrX.1
  refine ⟨⟨f.tm, et.tm, rest, by rw [In.lift_val, hrest, (heo X x4).1]; rfl, hf X x2⟩,
    fun M hfW hfA hfI hcfx s hinv hR value hsv hJ => ?_⟩
  let ev := (v.subscriptions.get i).wrap.fn (value, ())
  have ew := hwr X x1 M (((senv.ok.code.wraps _ (PerItem.get_mem _ i)).means M).1.2 hfW) (value, ())
    ⟨_, _, rfl, relV_up _ _ _ _ hsv, rfl⟩
  have hevT : X.Holds M cw.tm → Holds2 (EBag (T := T) L v.event) ([ev].map (Ty.up _ v.event_isStructureFree))
      [(true, [X.den M et.id])] := fun hcw => ⟨⟨_, rfl, ew.2 hcw⟩, trivial⟩
  have hSD : SlotsDen X M ([(f.tm, et.tm, ())] : List (Slot [L.sort v.event])) [(true, [X.den M et.id])] :=
    ⟨hf X x2 M, rfl, trivial⟩
  have hq0 : X.den M q.id = .int ((0 : Nat) : Int) := hq X x3 M
  have he := fun hcw : X.Holds M cw.tm =>
    (heo X x4).2 M hfA { state := s } _ hSD [ev] (hevT hcw) hR.now ⟨hR.data, hR.machines⟩
  have e2 : ∀ hcw : X.Holds M cw.tm, (X.Holds M c.tm ↔ eventsFit L.count s [ev]) := fun hcw => (he hcw).1
  have hacc := fun (hcw : X.Holds M cw.tm) (hc : X.Holds M c.tm) =>
    ((he hcw).2 S.val.fresh 0 ⟨hR.nextId, hq0⟩ hR.fresh hc).1
  have hok := applyEvents_ok chk.sites chk.reach { state := s } rfl hinv [ev]
  have ef := fun (hcw : X.Holds M cw.tm) (hc : X.Holds M c.tm) =>
    hfrX.2 M hfA hfI hcfx s { state := s } _ rfl hR.now hR.pending (hacc hcw hc) hok.1 hok.2 hJ
  rw [hcond X hX M, ha X x6 M]
  refine ⟨⟨fun ⟨hcw, hc, hcf⟩ => ⟨ew.1.1 hcw, (e2 hcw).1 hc, ((ef hcw hc).1).1 hcf⟩, fun ⟨p1, p2, p3⟩ => ?_⟩,
    fun ⟨hcw, hc, hcf⟩ => (ef hcw hc).2 hcf, fun ⟨hcw, hc, _⟩ => (hacc hcw hc).queueCoded rfl _ rfl⟩
  have hcw := ew.1.2 p1
  have hc := (e2 hcw).2 p2
  exact ⟨hcw, hc, (ef hcw hc).1.2 p3⟩

end

end Tazuna.Smt
