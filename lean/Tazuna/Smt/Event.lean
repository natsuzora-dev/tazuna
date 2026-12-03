import Tazuna.Smt.Finish

/-! The event step: the subscription wraps the received value into an event, the events loop applies it (machines and
reactions react), and the step ends (`encodeFinish`). `event_encode` proves `step_encode` and the exactness of the condition. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- An event step's types are data, as the `service` and `subscription` built-ins demand. -/
structure EventData (v : ServiceV) (i : Fin v.subscribes.length) : Prop where
  records : v.records.isData = true
  event : v.event.isData = true
  value : (v.subscribes.get i).event.isData = true

/-- An event step's types are data, since the service's `apply` and the subscription's wrap are. -/
theorem _root_.Tazuna.Ir.ServiceV.eventData (v : ServiceV) (i : Fin v.subscribes.length) : EventData v i :=
  ⟨v.records_data, v.event_data, (v.subscribes.get i).event_data⟩

section
variable {v : ServiceV} {i : Fin v.subscribes.length} (hd : EventData v i)
include hd

theorem EventData.wrapArgs : (Ty.tuple [(v.subscribes.get i).event]).isData = true := by
  simp only [Ty.isData, Ty.isDatas, hd.value, Bool.and_self]

end

section
variable (L : Layout)

variable {L} in
/-- The event a subscription wraps the received value into, with its condition. -/
def encodeWrap {v : ServiceV} {i : Fin v.subscribes.length} (tys : TermTys v)
    (w : Code L (Ty.fn [(v.subscribes.get i).event] v.event)) (value : TTerm (L.sort (v.subscribes.get i).event)) :
    Except EncodeGap (TTerm (L.sort v.event) × Term) := do
  let (ev, c) ← w (Code.ofSorted _ value (tys.subscribes _ (List.get_mem _ i)), ())
  pure (Code.sorted v.event ev tys.event, c)

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model}

/-- The wrap: its condition holds exactly when the wrap fits at the value, and wherever it holds the event term
denotes the event the wrap gives. -/
theorem wrap_encode {v : ServiceV} (i : Fin v.subscribes.length) (value : (v.subscribes.get i).event.den0)
    {w : Code L (Ty.fn [(v.subscribes.get i).event] v.event)} {cw : Term} (hw : (v.subscribes.get i).wrap.code L = .ok (w, cw))
    (hcw : HoldsRaw M cw) {sv : TTerm (L.sort _)} (hsv : RelV L _ (Ty.up _ ((v.eventData i)).value value) (sv.raw.denote M)) {et : TTerm (L.sort v.event)} {c : Term}
    {tys : TermTys v} (henc : encodeWrap tys w sv = .ok (et, c)) :
    (HoldsRaw M c ↔ (v.subscribes.get i).wrap.appFits L.count (value, ())) ∧
    (HoldsRaw M c → RelV L v.event (Ty.up _ v.event_data ((v.subscribes.get i).wrap.fn (value, ()))) (et.raw.denote M)) := by
  obtain ⟨⟨ev, c1⟩, h2, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  rw [Code.sorted_raw]
  generalize hvcE : Code.ofSorted (L := L) _ sv (tys.subscribes _ (List.get_mem _ i)) = vc at h2
  have h1 : Code.ofTerm? (L := L) _ sv.raw = some vc := by rw [← hvcE, Code.ofSorted_eq]; exact Code.ofTerm?_eq
  have hvc : Smt.Rel M L _ (Ty.up _ ((v.eventData i)).value value) vc := (rel_ofTerm h1 _).2 hsv
  refine ⟨(v.subscribes.get i).wrap.app_exact hw hcw (by simpa using ofTerm_notFn h1) _ _
    (rels1 ((v.eventData i)).value ((v.eventData i)).wrapArgs hvc) h2, fun hc => ?_⟩
  have hev := (v.subscribes.get i).wrap.code_fn hw hcw _ (vc, ()) (rels1 ((v.eventData i)).value ((v.eventData i)).wrapArgs hvc) ev c h2 hc
  erw [Ty.up_fn _ _ _ ((v.eventData i)).wrapArgs v.event_data] at hev
  exact (rel_term Code.term?_eq _).1 hev

end

section
variable (L : Layout) (T : List TypeDecl)

/-- An event step's end terms and its condition, from the service's codes, the subscription's
wrap code and the terms of the state and the received value. -/
def encodeEvent (P : List AnySite) (live : Option (List SiteId)) (v : ServiceV) (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs)
    (fin : ServiceCode L v) {i : Fin v.subscribes.length} (w : Code L (Ty.fn [(v.subscribes.get i).event] v.event))
    (S : SymState L v shs) (value : TTerm (L.sort (v.subscribes.get i).event)) : Except EncodeGap (Encoded (FinishOut L v shs)) := do
  let (et, cw) ← encodeWrap senv.tys w value
  let (o, c) ← encodeEvents L T v shs senv fin.apply S.now.raw [(.bool true, et, ())] S.records S.machines S.nextId (.int 0)
  let ⟨fo, cf⟩ ← encodeFinish L T P live v shs senv fin.apply fin.invariants S.now.raw S.fresh S.pending o
  pure ⟨fo, andTRaw cw (andTRaw c cf)⟩

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- An event step: where the codes' condition holds, its condition holds exactly when the wrap fits at the value, the
event's applications fit and the step's end fits, and wherever it holds the step ends as the end terms say and the
cascade it starts waits only on own effects the own slots code. -/
theorem event_encode {P : List AnySite} (chk : Checked P T v)
    {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (s : State v) (hinv : Step.PendingInv P s) (i : Fin v.subscribes.length)
    (value : (v.subscribes.get i).event.den0) {fin : ServiceCode L v}
    (hfin : ServiceCode.of L v = .ok fin) (hcf0 : HoldsRaw M fin.fits)
    {w : Code L (Ty.fn [(v.subscribes.get i).event] v.event)} {cw0 : Term} (hw : (v.subscribes.get i).wrap.code L = .ok (w, cw0))
    (hcw0 : HoldsRaw M cw0) {S : SymState L v shs} (hR : StateRel M L T shs S s) {sv : TTerm (L.sort _)}
    (hsv : RelV L _ (Ty.up _ ((v.eventData i)).value value) (sv.raw.denote M))
    (senv : ServiceEnv L v shs)
    {o : FinishOut L v shs} {c : Term}
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn T b o = .ok b' → J b')
    (hJ : ∀ a1, Step.applyEvents T { state := s } [(v.subscribes.get i).wrap.fn (value, ())] = .ok a1 → J a1)
    (henc : encodeEvent L T P live v shs senv fin w S sv = .ok ⟨o, c⟩)
    (hcx : SitesFit L P v) :
    let ev := (v.subscribes.get i).wrap.fn (value, ())
    (HoldsRaw M c ↔ (v.subscribes.get i).wrap.appFits L.count (value, ()) ∧ eventsFit L.count T s [ev] ∧
      finishFits L.count L.written T shs (Step.applyEvents T { state := s } [ev])) ∧
    (HoldsRaw M c → Finished M L T shs o s { state := s } (step T v s (.event i value))) ∧
    (HoldsRaw M c → ∀ a, Step.applyEvents T { state := s } [ev] = .ok a → QueueCoded L a) := by
  intro ev
  obtain ⟨apply, c1, inv, c3⟩ := fin
  obtain ⟨g1, g3⟩ := ServiceCode.of_ok hfin
  obtain ⟨hc1, hc3⟩ := (holds_andTRaw _ _).1 hcf0
  obtain ⟨⟨et, cw⟩, hwr, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨eo, ce'⟩, hev, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨fo, cf⟩, hf, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have ew := wrap_encode i value hw hcw0 hsv hwr
  have hevT : HoldsRaw M cw → Forall2 (fun ev y => ∃ z, y = [z] ∧ RelV L v.event (Ty.up _ v.event_data ev) z) [ev]
      (occupied [(true, [et.raw.denote M])]) := fun hcw => ⟨⟨_, rfl, ew.2 hcw⟩, trivial⟩
  have e2 : ∀ hcw : HoldsRaw M cw, (HoldsRaw M ce' ↔ eventsFit L.count T s [ev]) := fun hcw =>
    (events_encode chk hshs hshp g1 hc1 senv [(.bool true, et, ())] [(true, [et.raw.denote M])]
      ⟨rfl, rfl, trivial⟩ [ev] (hevT hcw) s hR.now hR.records hR.machines hev).1
  have hacc := fun (hcw : HoldsRaw M cw) (hc : HoldsRaw M ce') =>
    loop_acc (T := T) chk hshs hshp g1 hc1 senv
      { state := s } hR.now (S := [(.bool true, et, ())]) (sv := [(true, [et.raw.denote M])]) ⟨rfl, rfl, trivial⟩
      (evs := [ev]) (hevT hcw) hR.records hR.machines hR.nextId (q := .int 0) (q0 := 0) rfl hR.fresh hev hc
  have ef := fun (hcw : HoldsRaw M cw) (hc : HoldsRaw M ce') =>
    finish_encode chk hshs hshp g1 hc1 g3 hc3 senv s
      { state := s } rfl hR.now hR.pending (hacc hcw hc)
      (applyEvents_ok chk.sites chk.reach _ rfl hinv _) J hJl hJr hJ hf hcx
  rw [holds_andTRaw, holds_andTRaw]
  refine ⟨⟨fun ⟨hcw, hc, hcf⟩ => ⟨ew.1.1 hcw, (e2 hcw).1 hc, ((ef hcw hc).1).1 hcf⟩, fun ⟨p1, p2, p3⟩ => ?_⟩,
    fun ⟨hcw, hc, hcf⟩ => (ef hcw hc).2 hcf, fun ⟨hcw, hc, _⟩ => (hacc hcw hc).queueCoded rfl⟩
  have hcw := ew.1.2 p1
  have hc := (e2 hcw).2 p2
  exact ⟨hcw, hc, (ef hcw hc).1.2 p3⟩

end

end Tazuna.Smt
