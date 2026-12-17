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
    (w : HandlerDef L [(v.subscriptions.get i).event] v.event) (value : Term (L.sort (v.subscriptions.get i).event)) :
    Term (L.sort v.event) × Term .bool :=
  let (ev, c) := w.callOpen (Code.ofSorted _ value (tys.subscriptions _ (List.get_mem _ i)), ())
  (Code.sorted v.event ev tys.event, c)

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel}

theorem wrap_encode {v : ServiceV T} (i : Fin v.subscriptions.length) (value : (v.subscriptions.get i).event.den0 T)
    {w : HandlerDef L [(v.subscriptions.get i).event] v.event} (hw : (v.subscriptions.get i).wrap.define L w.hps w.hr = .ok w)
    (hcw : Holds M w.fits) {sv : Term (L.sort _)} (hsv : RelV (T := T) L _ (Ty.up _ ((v.eventStructureFree i)).value value) (sv.denote M)) {et : Term (L.sort v.event)} {c : Term .bool}
    {tys : TermTys v} (henc : encodeWrap tys w sv = (et, c)) :
    (Holds M c ↔ (v.subscriptions.get i).wrap.appFits L.count (value, ())) ∧
    (Holds M c → RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ((v.subscriptions.get i).wrap.fn (value, ()))) (et.denote M)) := by
  unfold encodeWrap at henc
  have hO := HandlerDef.callOpen_denote (M := M) w (Code.ofSorted _ sv (tys.subscriptions _ (List.get_mem _ i)), ())
  have hF := HandlerDef.callOpen_fits w (Code.ofSorted _ sv (tys.subscriptions _ (List.get_mem _ i)), ())
  generalize hb : w.call (Code.ofSorted _ sv (tys.subscriptions _ (List.get_mem _ i)), ()) = bc at hO hF
  obtain ⟨ev, c1⟩ := bc
  have h2 : w.code _ = .ok (ev, c1) := congrArg Except.ok hb
  generalize w.callOpen (Code.ofSorted _ sv (tys.subscriptions _ (List.get_mem _ i)), ()) = bo at henc hO hF
  obtain ⟨evo, c1'⟩ := bo
  obtain rfl : c1 = c1' := hF.symm
  cases henc
  generalize hvcE : Code.ofSorted (L := L) _ sv (tys.subscriptions _ (List.get_mem _ i)) = vc at h2
  have h1 : Code.ofSorted? (L := L) _ sv = some vc := by rw [← hvcE]; exact Code.ofSorted?_some
  have hvc : Smt.Rel M L _ (Ty.up _ ((v.eventStructureFree i)).value value) vc := (rel_ofSorted? h1 _).2 hsv
  refine ⟨(v.subscriptions.get i).wrap.app_exact hw hcw (by simpa using ofSorted_notFn h1) _ _
    (rels1 ((v.eventStructureFree i)).value ((v.eventStructureFree i)).wrapArgs hvc) h2, fun hc => ?_⟩
  have hev := (v.subscriptions.get i).wrap.code_fn hw hcw _ (vc, ()) (rels1 ((v.eventStructureFree i)).value ((v.eventStructureFree i)).wrapArgs hvc) ev c h2 hc
  erw [Ty.up_fn _ _ _ ((v.eventStructureFree i)).wrapArgs v.event_isStructureFree] at hev
  erw [hO]
  exact (rel_sorted _).1 hev

end

section
variable (L : Layout) {P : List (AnySite T)}

def encodeEventWith (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (events : EventsFn L v lf) (finish : FinishFn L v lf)
    {i : Fin v.subscriptions.length} (w : HandlerDef L [(v.subscriptions.get i).event] v.event)
    (S : SymState L v) (value : Term (L.sort (v.subscriptions.get i).event)) : Encoded (FinishOut L v lf) :=
  let (et, cw) := encodeWrap senv.tys w value
  let (o, c) := events S.now [(.bool true, et, ())] S.data S.machines S.nextId (.int 0)
  let ⟨fo, cf⟩ := finish S.now S.fresh S.pending o
  ⟨fo, andT cw (andT c cf)⟩

def encodeEvent (P : List (AnySite T)) (live : Option (List SiteId)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (fin : ServiceCode L v) {i : Fin v.subscriptions.length} (w : HandlerDef L [(v.subscriptions.get i).event] v.event)
    (S : SymState L v) (value : Term (L.sort (v.subscriptions.get i).event)) : Encoded (FinishOut L v lf) :=
  encodeEventWith L P v lf senv (encodeEvents L v lf senv fin.apply)
    (encodeFinish L P live v lf senv fin.apply fin.invariants) w S value

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

/-- The first event slot of an event line's step holds the event its `wrap` makes, always. -/
theorem encodeEvent_events {v : ServiceV T} {live : Option (List SiteId)} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}
    {fin : ServiceCode L v} {i : Fin v.subscriptions.length} {w : HandlerDef L [(v.subscriptions.get i).event] v.event}
    {S : SymState L v} {value : Term (L.sort (v.subscriptions.get i).event)} {o : FinishOut L v lf} {c : Term .bool}
    (h : encodeEvent L P live v lf senv fin w S value = ⟨o, c⟩) : ∃ y rest, o.events = (.bool true, y, ()) :: rest := by
  unfold encodeEvent encodeEventWith at h
  generalize encodeWrap _ _ _ = wr at h
  obtain ⟨et, _⟩ := wr
  dsimp only at h
  generalize hev : encodeEvents L v lf senv fin.apply _ _ _ _ _ _ = er at h
  obtain ⟨eo, _⟩ := er
  have he := encodeEvents_events _ hev
  have ho := congrArg (fun e => e.out.events) h
  unfold encodeFinish at ho
  exact ⟨et, _, by rw [← ho, he]; rfl⟩

theorem event_encode {v : ServiceV T} [Runnable v] {P : List (AnySite T)} (chk : Checked P v)
    {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared)
    (s : State v) (hinv : Step.PendingInv P s) (i : Fin v.subscriptions.length)
    (value : (v.subscriptions.get i).event.den0 T) {fin : ServiceCode L v}
    {hdc : v.data.termCoded = true} {hec : v.event.termCoded = true} (hfin : ServiceCode.of L v hdc hec = .ok fin) (hcf0 : Holds M fin.fits)
    {w : HandlerDef L [(v.subscriptions.get i).event] v.event} (hw : (v.subscriptions.get i).wrap.define L w.hps w.hr = .ok w)
    (hcw0 : Holds M w.fits) {S : SymState L v} (hR : StateRel M L lf S s) {sv : Term (L.sort _)}
    (hsv : RelV (T := T) L _ (Ty.up _ ((v.eventStructureFree i)).value value) (sv.denote M))
    (senv : ServiceEnv L P v lf)
    {o : FinishOut L v lf} {c : Term .bool}
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b')
    (hJ : J (Step.applyEvents { state := s } [(v.subscriptions.get i).wrap.fn (value, ())]))
    (henc : encodeEvent L P live v lf senv fin w S sv = ⟨o, c⟩)
    (hcx : SitesFit L P v) :
    let ev := (v.subscriptions.get i).wrap.fn (value, ())
    (Holds M c ↔ (v.subscriptions.get i).wrap.appFits L.count (value, ()) ∧ eventsFit L.count s [ev] ∧
      finishFits L.count L.written (Step.applyEvents { state := s } [ev])) ∧
    (Holds M c → Finished M L lf o s { state := s } (step v s (.event i value))) ∧
    (Holds M c → QueueCoded L (Step.applyEvents { state := s } [ev])) := by
  intro ev
  obtain ⟨apply, inv, c3⟩ := fin
  obtain ⟨g1, g3⟩ := ServiceCode.of_ok hfin
  obtain ⟨hc1, hc3⟩ := (holds_andT _ _).1 hcf0
  unfold encodeEvent encodeEventWith at henc
  generalize hwr : encodeWrap _ _ _ = wr at henc
  obtain ⟨et, cw⟩ := wr
  dsimp only at henc
  generalize hev : encodeEvents L v lf senv _ _ _ _ _ _ _ = er at henc
  obtain ⟨eo, ce'⟩ := er
  dsimp only at henc
  generalize hf : encodeFinish L P live v lf senv _ _ _ _ _ _ = fr at henc
  obtain ⟨fo, cf⟩ := fr
  cases henc
  have ew := wrap_encode i value hw hcw0 hsv hwr
  have hevT : Holds M cw → Forall2 (fun ev y => ∃ z, y = [z] ∧ RelV L v.event (Ty.up _ v.event_isStructureFree ev) z) [ev]
      (occupied [(true, [et.denote M])]) := fun hcw => ⟨⟨_, rfl, ew.2 hcw⟩, trivial⟩
  have e2 : ∀ hcw : Holds M cw, (Holds M ce' ↔ eventsFit L.count s [ev]) := fun hcw =>
    (events_encode chk hshs hshp g1 hc1 senv [(.bool true, et, ())] [(true, [et.denote M])]
      ⟨rfl, rfl, trivial⟩ [ev] (hevT hcw) s hR.now hR.data hR.machines hev).1
  have hacc := fun (hcw : Holds M cw) (hc : Holds M ce') =>
    loop_acc chk hshs hshp g1 hc1 senv
      { state := s } hR.now (S := [(.bool true, et, ())]) (sv := [(true, [et.denote M])]) ⟨rfl, rfl, trivial⟩
      (evs := [ev]) (hevT hcw) hR.data hR.machines hR.nextId (q := .int 0) (q0 := 0) rfl hR.fresh hev hc
  have ef := fun (hcw : Holds M cw) (hc : Holds M ce') =>
    finish_encode chk hshs hshp g1 hc1 g3 hc3 senv s
      { state := s } rfl hR.now hR.pending (hacc hcw hc)
      (applyEvents_ok chk.sites chk.reach _ rfl hinv _) J hJl hJr hJ hf hcx
  rw [holds_andT, holds_andT]
  refine ⟨⟨fun ⟨hcw, hc, hcf⟩ => ⟨ew.1.1 hcw, (e2 hcw).1 hc, ((ef hcw hc).1).1 hcf⟩, fun ⟨p1, p2, p3⟩ => ?_⟩,
    fun ⟨hcw, hc, hcf⟩ => (ef hcw hc).2 hcf, fun ⟨hcw, hc, _⟩ => (hacc hcw hc).queueCoded rfl _ rfl⟩
  have hcw := ew.1.2 p1
  have hc := (e2 hcw).2 p2
  exact ⟨hcw, hc, (ef hcw hc).1.2 p3⟩

end

end Tazuna.Smt
