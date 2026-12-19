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
def encodeWrap {v : ServiceV T} {i : Fin v.subscriptions.length} (tys : TermTys v)
    (w : HandlerDef L [(v.subscriptions.get i).event] v.event) (value : Tm (L.sort (v.subscriptions.get i).event)) :
    B (Tm (L.sort v.event) × Tm .bool) := do
  let (ev, c) ← w.callOpen (Code.ofSorted _ value (tys.subscriptions _ (List.get_mem _ i)), ())
  pure (Code.sorted v.event ev tys.event, c)

end

section
variable {L : Layout} {P : List (AnySite T)}
open TermTable

/-- An event line's `wrap` at the value: the condition is exact for the application fitting, and where it holds the
term is the event the wrap makes. -/
theorem encodeWrap_made {v : ServiceV T} (i : Fin v.subscriptions.length) (tys : TermTys v)
    {w : HandlerDef L [(v.subscriptions.get i).event] v.event} {X0 : TermTable}
    (hw : w.Ok X0 (v.subscriptions.get i).wrap.toClosure) {value : Tm (L.sort (v.subscriptions.get i).event)}
    {st : Interning} (h0 : X0.Le st.tab) (hv : value.Valid st.tab) :
    Made st (encodeWrap tys w value st) fun X r => r.1.Valid X ∧ r.2.Valid X ∧
      ∀ M, ((v.subscriptions.get i).wrap.toClosure.fits L.count).1 → ∀ x : (v.subscriptions.get i).event.den0 T,
        RelV (T := T) L _ (Ty.up _ (v.eventStructureFree i).value x) (X.den M value.id) →
        (X.Holds M r.2 ↔ (v.subscriptions.get i).wrap.appFits L.count (x, ())) ∧
        (X.Holds M r.2 → RelV (T := T) L v.event
          (Ty.up _ v.event_isStructureFree ((v.subscriptions.get i).wrap.fn (x, ()))) (X.den M r.1.id)) := by
  simp only [encodeWrap]
  have hd := v.eventStructureFree i
  refine Made.bind' (HandlerDef.callOpen_exact hw h0
    (cs := (Code.ofSorted _ value (tys.subscriptions _ (List.get_mem _ i)), ()))
    ⟨Code.Valid.ofSorted _ hv, trivial⟩) fun oc st1 h1 hoc => Made.pure' fun X hX => ?_
  obtain ⟨ev, c⟩ := oc
  have hoX := hoc X hX
  refine ⟨hoX.1.sorted (Code.sorted?_eq (h := tys.event)), hoX.2.1, fun M hf x hx => ?_⟩
  have hx0 : Smt.Rel (T := T) M L st.tab _ (Ty.up _ hd.value x)
      (Code.ofSorted _ value (tys.subscriptions _ (List.get_mem _ i))) :=
    (rel_ofSorted _).2 ⟨hv, by rw [← den_le (h1.trans hX) M hv.1]; exact hx⟩
  obtain ⟨e1, e2⟩ := hoX.2.2 M (((hw.2 M).1).2 hf) _ (rels1 hd.value hd.wrapArgs hx0)
  refine ⟨e1, fun hc => ?_⟩
  have hr := e2 hc
  have e0 : (v.subscriptions.get i).wrap.eval = Ty.up _ (v.subscriptions.get i).wrap.ht
      (v.subscriptions.get i).wrap.fn := by unfold Fun.fn; rw [Ty.up_down]
  erw [e0, Ty.up_fn _ _ _ hd.wrapArgs v.event_isStructureFree] at hr
  exact ((rel_sorted (h := tys.event) _).1 hr).2

end

section
variable (L : Layout) {P : List (AnySite T)}

def encodeEventWith (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (events : EventsFn L v lf) (finish : FinishFn L v lf)
    {i : Fin v.subscriptions.length} (w : HandlerDef L [(v.subscriptions.get i).event] v.event)
    (S : SymState L v) (value : Tm (L.sort (v.subscriptions.get i).event)) : B (Encoded (FinishOut L v lf)) := do
  let (et, cw) ← encodeWrap senv.tys w value
  let (o, c) ← events S.now [(← B.lit true, et, ())] S.data S.machines S.nextId (← B.int 0)
  let ⟨fo, cf⟩ ← finish S.now S.fresh S.pending o
  pure ⟨fo, ← B.andT cw (← B.andT c cf)⟩

def encodeEvent (P : List (AnySite T)) (live : Option (List SiteId)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (fin : ServiceCode L v) {i : Fin v.subscriptions.length} (w : HandlerDef L [(v.subscriptions.get i).event] v.event)
    (S : SymState L v) (value : Tm (L.sort (v.subscriptions.get i).event)) : B (Encoded (FinishOut L v lf)) :=
  encodeEventWith L P v lf senv (encodeEvents L v lf senv fin.apply)
    (encodeFinish L P live v lf senv fin.apply fin.invariants) w S value

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}
open TermTable

/-- An event line's step: the condition is exact for the wrap, the event and the second half fitting; where it holds,
the terms read off are the step's (`Finished`) and its queue is coded. The first event slot is the wrap's event,
flagged true in every model. -/
theorem encodeEvent_made [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    (i : Fin v.subscriptions.length) {fin : ServiceCode L v} (hfin : fin.Ok senv.tab)
    {w : HandlerDef L [(v.subscriptions.get i).event] v.event} (hw : w.Ok senv.tab (v.subscriptions.get i).wrap.toClosure)
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b')
    {S : SymState L v} {sv : Tm (L.sort (v.subscriptions.get i).event)} {st : Interning}
    (hs0 : senv.tab.Le st.tab) (hS : S.Valid st.tab) (hsv : sv.Valid st.tab) :
    Made st (encodeEvent L P live v lf senv fin w S sv st) fun X e =>
      e.out.Valid X ∧ e.cond.Valid X ∧
      (∃ f y rest, e.out.events = (f, y, ()) :: rest ∧ ∀ M, X.den M f.id = .bool true) ∧
      ∀ M, ((v.subscriptions.get i).wrap.toClosure.fits L.count).1 → (v.apply.toClosure.fits L.count).1 →
        RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s : State v), Step.PendingInv P s → StateRel X M L lf S s → ∀ value,
        RelV (T := T) L _ (Ty.up _ (v.eventStructureFree i).value value) (X.den M sv.id) →
        J (Step.applyEvents { state := s } [(v.subscriptions.get i).wrap.fn (value, ())]) →
        let ev := (v.subscriptions.get i).wrap.fn (value, ())
        (X.Holds M e.cond ↔ (v.subscriptions.get i).wrap.appFits L.count (value, ()) ∧ eventsFit L.count s [ev] ∧
          finishFits L.count L.written (Step.applyEvents { state := s } [ev])) ∧
        (X.Holds M e.cond → Finished X M L lf e.out s { state := s } (step v s (.event i value))) ∧
        (X.Holds M e.cond → QueueCoded L (Step.applyEvents { state := s } [ev])) := by
  simp only [encodeEvent, encodeEventWith]
  refine Made.bind' (encodeWrap_made i senv.tys hw hs0 hsv) fun wr st1 h1 hwr => ?_
  obtain ⟨et, cw⟩ := wr
  have hwr1 := hwr _ (Le.refl _)
  refine Made.bind' (B.lit_made true) fun f st2 h2 hf => ?_
  refine Made.bind' (B.int_made 0) fun q st3 h3 hq => ?_
  have hS3 := hS.le (by le_chain : st.tab.Le st3.tab)
  have hev3 : SlotsValid st3.tab ([(f, et, ())] : List (Slot [L.sort v.event])) := by
    exact slotsValid_cons.2 ⟨⟨(hf _ h3).1, hwr1.1.le (by le_chain), trivial⟩, slotsValid_nil⟩
  have hxs3 := hS3.2.2.2.2.2
  refine Made.bind' (Made.and (encodeEvents_made chk hshs hshp senv hfin.1 [(f, et, ())] (by le_chain) (by le_chain)
    hev3 hS3.2.1 hS3.1 hxs3 hS3.2.2.2.1 (hq _ (Le.refl _)).1) (loop_acc chk hshs hshp senv hfin.1 [(f, et, ())]
    (by le_chain) (by le_chain) hev3 hS3.2.1 hS3.1 hxs3 hS3.2.2.2.1 (hq _ (Le.refl _)).1)) fun eo st4 h4 heo => ?_
  obtain ⟨o, c⟩ := eo
  have heo4 := (heo _ (Le.refl _)).1
  refine Made.bind' (encodeFinish_made chk hshs hshp senv hfin.1 hfin.2.1 J hJl hJr (by le_chain)
    (by le_chain) (hS.2.1.le (by le_chain)) (hS.2.2.1.le (by le_chain)) (hS.2.2.2.2.1.le (by le_chain))
    heo4.2.1) fun fr st5 h5 hfr => ?_
  obtain ⟨fo, cf⟩ := fr
  have hfr5 := hfr _ (Le.refl _)
  refine Made.bind' (B.andT_holds (heo4.2.2.1.le h5) hfr5.2.1) fun a st6 h6 ha => ?_
  refine Made.bind' (B.andT_holds (hwr1.2.1.le (by le_chain)) (ha _ (Le.refl _)).1) fun cond st7 h7 hcond =>
    Made.pure' fun X hX => ?_
  have x6 : st6.tab.Le X := h7.trans hX
  have x5 : st5.tab.Le X := h6.trans x6
  have x4 : st4.tab.Le X := h5.trans x5
  have x3 : st3.tab.Le X := h4.trans x4
  have x2 : st2.tab.Le X := h3.trans x3
  have x1 : st1.tab.Le X := h2.trans x2
  have hfrX := hfr X x5
  obtain ⟨rest, hrest⟩ := hfrX.2.2.1
  refine ⟨hfrX.1, (hcond X hX).1, ⟨f, et, rest, by rw [hrest, (heo X x4).1.1]; rfl, (hf X x2).2⟩,
    fun M hfW hfA hfI hcfx s hinv hR value hsv hJ => ?_⟩
  let ev := (v.subscriptions.get i).wrap.fn (value, ())
  have ew := (hwr X x1).2.2 M hfW value hsv
  have hevT : X.Holds M cw → Holds2 (EBag (T := T) L v.event) ([ev].map (Ty.up _ v.event_isStructureFree))
      [(true, [X.den M et.id])] := fun hcw => ⟨⟨_, rfl, ew.2 hcw⟩, trivial⟩
  have hSD : SlotsDen X M ([(f, et, ())] : List (Slot [L.sort v.event])) [(true, [X.den M et.id])] := ⟨(hf X x2).2 M, rfl, trivial⟩
  have hq0 : X.den M q.id = .int ((0 : Nat) : Int) := (hq X x3).2 M
  have e2 : ∀ hcw : X.Holds M cw, (X.Holds M c ↔ eventsFit L.count s [ev]) := fun hcw =>
    ((heo X x4).1.2.2.2 M hfA _ hSD [ev] (hevT hcw) s hR.now hR.data hR.machines).1
  have hacc := fun (hcw : X.Holds M cw) (hc : X.Holds M c) =>
    (heo X x4).2 M hfA { state := s } _ hSD [ev] (hevT hcw) hR.now hR.data hR.machines S.fresh 0 hR.nextId hq0
      hR.fresh hc
  have hok := applyEvents_ok chk.sites chk.reach { state := s } rfl hinv [ev]
  have ef := fun (hcw : X.Holds M cw) (hc : X.Holds M c) =>
    hfrX.2.2.2 M hfA hfI hcfx s { state := s } _ rfl hR.now hR.pending (hacc hcw hc) hok.1 hok.2 hJ
  rw [(hcond X hX).2 M, (ha X x6).2 M]
  refine ⟨⟨fun ⟨hcw, hc, hcf⟩ => ⟨ew.1.1 hcw, (e2 hcw).1 hc, ((ef hcw hc).1).1 hcf⟩, fun ⟨p1, p2, p3⟩ => ?_⟩,
    fun ⟨hcw, hc, hcf⟩ => (ef hcw hc).2 hcf, fun ⟨hcw, hc, _⟩ => (hacc hcw hc).queueCoded rfl _ rfl⟩
  have hcw := ew.1.2 p1
  have hc := (e2 hcw).2 p2
  exact ⟨hcw, hc, (ef hcw hc).1.2 p3⟩

end

end Tazuna.Smt
