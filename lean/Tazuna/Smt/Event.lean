import Tazuna.Smt.Finish

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure EventStructureFree (v : ServiceV T) (i : Fin v.subscriptions.length) : Prop where
  data : v.data.isStructureFree T = true
  event : v.event.isStructureFree T = true
  value : (v.subscriptions.get i).event.isStructureFree T = true

theorem _root_.Tazuna.Ir.ServiceV.eventStructureFree (v : ServiceV T) (i : Fin v.subscriptions.length) : EventStructureFree v i :=
  ⟨v.data_isStructureFree, v.event_isStructureFree, (v.subscriptions.get i).event_isStructureFree⟩

section
variable {v : ServiceV T} {i : Fin v.subscriptions.length} (hd : EventStructureFree v i)
include hd

theorem EventStructureFree.wrapArgs : (Ty.tuple [(v.subscriptions.get i).event]).isStructureFree T = true := by
  simpa using hd.value

end

section
variable (L : Layout) {P : List (AnySite T)}

variable {L} in
/-- An event line's `wrap` at the value, in place: the event it makes and its condition. -/
def encodeWrap {v : ServiceV T} (i : Fin v.subscriptions.length) (tys : TermTys v)
    (w : HandlerDef L [(v.subscriptions.get i).event] v.event) {X0 : TermTable}
    (hw : w.Ok X0 (v.subscriptions.get i).wrap.toClosure) {t : TermTable} (h0 : X0.Le t)
    (value : TmIn t (L.sort (v.subscriptions.get i).event)) :
    Grown t (fun u => TmIn u (L.sort v.event) × TmIn u .bool) :=
  (B.grown _ (HandlerDef.callOpen_exact hw h0
    (cs := (Code.ofSorted _ value.tm (tys.subscriptions _ (List.get_mem _ i)), ()))
    ⟨Code.Valid.ofSorted _ value.valid, trivial⟩)).bind fun _ oc =>
  have ho := oc.holds _ (.refl _)
  .pure (⟨(Code.sorted v.event oc.val.1 tys.event).id, ho.1.sorted (Code.sorted?_eq (h := tys.event))⟩, ⟨oc.val.2.id, ho.2.1⟩)

end

section
variable {L : Layout} {P : List (AnySite T)}
open TermTable

/-- An event line's `wrap` at the value: the condition is exact for the application fitting, and where it holds the
term is the event the wrap makes. -/
theorem encodeWrap_keeps {v : ServiceV T} (i : Fin v.subscriptions.length) (tys : TermTys v)
    (w : HandlerDef L [(v.subscriptions.get i).event] v.event) {X0 : TermTable}
    (hw : w.Ok X0 (v.subscriptions.get i).wrap.toClosure) {t : TermTable} (h0 : X0.Le t)
    (value : TmIn t (L.sort (v.subscriptions.get i).event)) :
    (encodeWrap i tys w hw h0 value).Keeps fun X r =>
      ∀ M, ((v.subscriptions.get i).wrap.toClosure.fits L.count).1 → ∀ x : (v.subscriptions.get i).event.den0 T,
        RelV (T := T) L _ (Ty.up _ (v.eventStructureFree i).value x) (X.den M value.id) →
        (X.Holds M r.2.tm ↔ (v.subscriptions.get i).wrap.appFits L.count (x, ())) ∧
        (X.Holds M r.2.tm → RelV (T := T) L v.event
          (Ty.up _ v.event_isStructureFree ((v.subscriptions.get i).wrap.fn (x, ()))) (X.den M r.1.id)) := by
  unfold encodeWrap
  have hd := v.eventStructureFree i
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 oc hoc => fun X hX => ?_
  dsimp only [Grown.pure]
  obtain ⟨⟨ev, c⟩, och⟩ := oc
  have hoX := hoc X hX
  intro M hf x hx
  have hx0 : Smt.Rel (T := T) M L t _ (Ty.up _ hd.value x)
      (Code.ofSorted _ value.tm (tys.subscriptions _ (List.get_mem _ i))) :=
    (rel_ofSorted _).2 ⟨value.valid, by erw [← TermTable.den_le (h1.trans hX) M value.valid.1]; exact hx⟩
  obtain ⟨e1, e2⟩ := hoX.2.2 M (((hw.2 M).1).2 hf) _ (rels1 hd.value hd.wrapArgs hx0)
  refine ⟨e1, fun hc => ?_⟩
  have hr := e2 hc
  dsimp only at hr
  have e0 : (v.subscriptions.get i).wrap.eval = Ty.up _ (v.subscriptions.get i).wrap.ht
      (v.subscriptions.get i).wrap.fn := by unfold Fun.fn; rw [Ty.up_down]
  erw [e0, Ty.up_fn _ _ _ hd.wrapArgs v.event_isStructureFree] at hr
  exact ((rel_sorted (h := tys.event) _).1 hr).2

end

section
variable (L : Layout) {P : List (AnySite T)}

/-- An event line's step from `S`: the wrap's event, flagged true, as the only event slot, then the second half. -/
def encodeEvent {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (i : Fin v.subscriptions.length) {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (sv : TmIn t (L.sort (v.subscriptions.get i).event)) :
    Grown t (fun u => FinishIn L v lf u × TmIn u .bool) :=
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hfin := senv.ok.code.1
  have hw := senv.ok.code.2.2.2.2.2.1 _ (PerItem.get_mem _ i)
  (encodeWrap i senv.tys _ hw h0 sv).bind fun h1 wr =>
  (G.lit true).bind fun h2 f =>
  (G.int 0).bind fun h3 q =>
  have l3 := h1.trans (h2.trans h3)
  have hS3 := S.valid.le l3
  have hev3 : SlotsValid _ ([(f.tm, wr.1.tm, ())] : List (Slot [L.sort v.event])) :=
    slotsValid_cons.2 ⟨⟨(f.lift h3).valid, wr.1.valid.le (h2.trans h3), trivial⟩, slotsValid_nil⟩
  (B.grown _ (Made.and (encodeEvents_made chk hshs hshp senv hfin.1 _ (h0.trans l3) (h0.trans l3) hev3 hS3.2.1
    hS3.1 hS3.2.2.2.2.2 hS3.2.2.2.1 q.valid) (loop_acc chk hshs hshp senv hfin.1 _ (h0.trans l3) (h0.trans l3) hev3
    hS3.2.1 hS3.1 hS3.2.2.2.2.2 hS3.2.2.2.1 q.valid))).bind fun h4 eo =>
  have heo := (eo.holds _ (.refl _)).1
  have l4 := l3.trans h4
  (B.grown _ (encodeFinish_made (live := live) chk hshs hshp senv hfin.1 hfin.2.1 J hJl hJr (h0.trans l4)
    (h0.trans l4) (S.valid.2.1.le l4) (S.valid.2.2.1.le l4) (S.valid.2.2.2.2.1.le l4) heo.2.1)).bind fun h5 fr =>
  have hfr := fr.holds _ (.refl _)
  (G.andT ⟨eo.val.2.id, heo.2.2.1.le h5⟩ ⟨fr.val.cond.id, hfr.2.1⟩).bind fun h6 a =>
  (G.andT (wr.2.lift (h2.trans (h3.trans (h4.trans (h5.trans h6))))) a).bind fun h7 cond =>
  .pure (⟨fr.val.out, (hfr.1).le (h6.trans h7)⟩, cond)

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}
open TermTable

/-- An event line's step: the condition is exact for the wrap, the event and the second half fitting; where it holds,
the terms read off are the step's (`Finished`) and its queue is coded. The first event slot is the wrap's event,
flagged true in every model. -/
theorem encodeEvent_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (i : Fin v.subscriptions.length) {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (sv : TmIn t (L.sort (v.subscriptions.get i).event)) :
    (encodeEvent L chk senv i J hJl hJr h0 S sv).Keeps fun X r =>
      (∃ f y rest, r.1.val.events = (f, y, ()) :: rest ∧ ∀ M, X.den M f.id = .bool true) ∧
      ∀ M, ((v.subscriptions.get i).wrap.toClosure.fits L.count).1 → (v.apply.toClosure.fits L.count).1 →
        RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s : State v), Step.PendingInv P s → StateRel X M L lf S.val s → ∀ value,
        RelV (T := T) L _ (Ty.up _ (v.eventStructureFree i).value value) (X.den M sv.id) →
        J (Step.applyEvents { state := s } [(v.subscriptions.get i).wrap.fn (value, ())]) →
        let ev := (v.subscriptions.get i).wrap.fn (value, ())
        (X.Holds M r.2.tm ↔ (v.subscriptions.get i).wrap.appFits L.count (value, ()) ∧ eventsFit L.count s [ev] ∧
          finishFits L.count L.written (Step.applyEvents { state := s } [ev])) ∧
        (X.Holds M r.2.tm → Finished X M L lf r.1.val s { state := s } (step v s (.event i value))) ∧
        (X.Holds M r.2.tm → QueueCoded L (Step.applyEvents { state := s } [ev])) := by
  unfold encodeEvent
  refine Grown.Keeps.bind (encodeWrap_keeps _ _ _ _ _ _) fun {t1} h1 wr hwr => ?_
  refine Grown.Keeps.bind (G.lit_keeps _) fun {t2} h2 f hf => ?_
  refine Grown.Keeps.bind (G.int_keeps _) fun {t3} h3 q hq => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t4} h4 eo heo => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t5} h5 fr hfr => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t6} h6 a ha => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t7} h7 cond hcond => fun X hX => ?_
  dsimp only [Grown.pure]
  obtain ⟨et, cw⟩ := wr
  obtain ⟨⟨o, c⟩, eoh⟩ := eo
  obtain ⟨⟨fo, cf⟩, frh⟩ := fr
  have x6 : t6.Le X := h7.trans hX
  have x5 : t5.Le X := h6.trans x6
  have x4 : t4.Le X := h5.trans x5
  have x3 : t3.Le X := h4.trans x4
  have x2 : t2.Le X := h3.trans x3
  have x1 : t1.Le X := h2.trans x2
  have hfrX := hfr X x5
  obtain ⟨rest, hrest⟩ := hfrX.2.2.1
  refine ⟨⟨f.tm, et.tm, rest, by rw [hrest, (heo X x4).1.1]; rfl, hf X x2⟩,
    fun M hfW hfA hfI hcfx s hinv hR value hsv hJ => ?_⟩
  let ev := (v.subscriptions.get i).wrap.fn (value, ())
  have ew := hwr X x1 M hfW value hsv
  have hevT : X.Holds M cw.tm → Holds2 (EBag (T := T) L v.event) ([ev].map (Ty.up _ v.event_isStructureFree))
      [(true, [X.den M et.id])] := fun hcw => ⟨⟨_, rfl, ew.2 hcw⟩, trivial⟩
  have hSD : SlotsDen X M ([(f.tm, et.tm, ())] : List (Slot [L.sort v.event])) [(true, [X.den M et.id])] :=
    ⟨hf X x2 M, rfl, trivial⟩
  have hq0 : X.den M q.id = .int ((0 : Nat) : Int) := hq X x3 M
  have e2 : ∀ hcw : X.Holds M cw.tm, (X.Holds M c ↔ eventsFit L.count s [ev]) := fun hcw =>
    ((heo X x4).1.2.2.2 M hfA _ hSD [ev] (hevT hcw) s hR.now hR.data hR.machines).1
  have hacc := fun (hcw : X.Holds M cw.tm) (hc : X.Holds M c) =>
    (heo X x4).2 M hfA { state := s } _ hSD [ev] (hevT hcw) hR.now hR.data hR.machines S.val.fresh 0 hR.nextId hq0
      hR.fresh hc
  have hok := applyEvents_ok chk.sites chk.reach { state := s } rfl hinv [ev]
  have ef := fun (hcw : X.Holds M cw.tm) (hc : X.Holds M c) =>
    hfrX.2.2.2 M hfA hfI hcfx s { state := s } _ rfl hR.now hR.pending (hacc hcw hc) hok.1 hok.2 hJ
  rw [hcond X hX M, ha X x6 M]
  simp only [TmIn.tm_mk]
  refine ⟨⟨fun ⟨hcw, hc, hcf⟩ => ⟨ew.1.1 hcw, (e2 hcw).1 hc, ((ef hcw hc).1).1 hcf⟩, fun ⟨p1, p2, p3⟩ => ?_⟩,
    fun ⟨hcw, hc, hcf⟩ => (ef hcw hc).2 hcf, fun ⟨hcw, hc, _⟩ => (hacc hcw hc).queueCoded rfl _ rfl⟩
  have hcw := ew.1.2 p1
  have hc := (e2 hcw).2 p2
  exact ⟨hcw, hc, (ef hcw hc).1.2 p3⟩

end

end Tazuna.Smt
