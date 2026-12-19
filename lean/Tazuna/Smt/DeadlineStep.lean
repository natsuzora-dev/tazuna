import Tazuna.Smt.SearchGoal
import Tazuna.Smt.Reached
import Tazuna.Smt.Boundary
import Tazuna.Semantics.Deadline


namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {v : ServiceV T} {n : Nat}

variable {L : Layout} {P : List (AnySite T)} in
def predT {e : Ty} (he : e.termCoded = true) (f : HandlerDef L [e] Ty.bool) (ev : Tm (L.sort e)) :
    B (Tm .bool × Tm .bool) :=
  f.call (Code.ofSorted e ev he, ())

def slotHitsT {s : SmtSort} (pred : Tm s → B (Tm .bool × Tm .bool)) : List (Slot [s]) → B (Tm .bool × Tm .bool)
  | [] => do pure (← ff, ← tt)
  | (f, x, ()) :: S => do
    let (t, c) ← pred x
    let (h, k) ← slotHitsT pred S
    pure (← B.or (← B.andT f t) h, ← B.andT (← B.or (← B.not f) c) k)

def kindHitsT {L : Layout} {lf : LayoutFacts v} (pred : Tm (L.sort v.event) → B (Tm .bool × Tm .bool)) {k : StepKind}
    (out : StepOut L v lf k) : B (Tm .bool × Tm .bool) :=
  match out.finish? with
  | some fo => do
    let (h, c) ← slotHitsT pred fo.events
    let r ← out.reached
    pure (← B.andT r h, ← B.or (← B.not r) c)
  | none => do pure (← ff, ← tt)

section
variable (L : Layout) {P : List (AnySite T)}

def kindTimelyT {lf : LayoutFacts v} (mes : PerMachine (MachineEnv L) v.machines) (S : SymState L v) :
    SymInput L v lf n → B (Tm .bool)
  | .clock advance => do
    let (tmss, ct) ← timersAll L v.machines mes S.machines S.data
    let time ← B.add S.now (← B.var _ advance)
    B.andT ct (← timelyT S.now time (← lateAll L v.machines tmss time))
  | _ => tt

end

variable {L : Layout} {P : List (AnySite T)} in
def pred2T {e : Ty} (he : e.termCoded = true) (f : HandlerDef L [e, e] Ty.bool) (tr ev : Tm (L.sort e)) :
    B (Tm .bool × Tm .bool) :=
  f.call (Code.ofSorted e tr he, Code.ofSorted e ev he, ())

end

section
variable {L : Layout} {v : ServiceV T} {n : Nat}
open TermTable

/-- What a predicate's call on the event `ev`, built in `X`, means for each `i` where `G i` holds of the table and
model: its condition is exact for `F i` at the event `ev` relates to and, where it holds, its result is `p i`'s there. -/
def PredMeans {I : Type} (G : I → TermTable → SolverModel → Prop) (p : I → v.event.den0 T → Bool)
    (F : I → v.event.den0 T → Prop) (X : TermTable) (ev : Tm (L.sort v.event)) (r : Tm .bool × Tm .bool) : Prop :=
  r.1.Valid X ∧ r.2.Valid X ∧ ∀ i M, G i X M → ∀ x,
    RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree x) (X.den M ev.id) →
    (X.Holds M r.2 ↔ F i x) ∧ (X.Holds M r.2 → (X.Holds M r.1 ↔ p i x = true))

/-- A predicate builder whose call on every event built after `X0` means `p` and `F` (`PredMeans`). -/
def PredSpec {I : Type} (G : I → TermTable → SolverModel → Prop) (p : I → v.event.den0 T → Bool)
    (F : I → v.event.den0 T → Prop) (X0 : TermTable) (pred : Tm (L.sort v.event) → B (Tm .bool × Tm .bool)) : Prop :=
  ∀ {st : Interning} {ev : Tm (L.sort v.event)}, X0.Le st.tab → ev.Valid st.tab →
    Made st (pred ev st) fun X r => PredMeans G p F X ev r

theorem toBool_up_bool (y : Ty.bool.den0 T) (hb : (Ty.bool).isStructureFree T = true) :
    (Val.bool (Ty.toBool (Ty.up Ty.bool hb y))).toBool = true ↔ Ty.toBool y = true := by
  rcases y with _ | _ | e <;> rfl

theorem predT_spec (deadline : DeadlineV T Nat v.data v.event) {X0 : TermTable} {d : HandlerDef L [v.event] Ty.bool}
    (hd : d.Ok X0 deadline.after.toClosure) (he : v.event.termCoded = true) :
    PredSpec (L := L) (I := Unit) (fun _ _ M => X0.Holds M d.fits) (fun _ => deadline.opens)
      (fun _ x => deadline.after.appFits L.count (x, ())) X0 (predT he d) := by
  intro st ev hX hev
  unfold predT
  have hm := HandlerDef.call_exact hd hX (cs := (Code.ofSorted v.event ev he, ())) ⟨Code.Valid.ofSorted he hev, trivial⟩
  refine hm.mono fun X oc hX' h => ⟨h.1 _ rfl, h.2.1, fun _ M hf x hx => ?_⟩
  have hargs : (Ty.tuple [v.event]).isStructureFree T = true := deadline.after.args_isStructureFree
  have hxc : Smt.Rel (T := T) M L st.tab v.event (Ty.up _ v.event_isStructureFree x) (Code.ofSorted v.event ev he) :=
    (rel_ofSorted _).2 ⟨hev, by rw [← den_le (hm.le.trans hX') M hev.1]; exact hx⟩
  obtain ⟨e1, e2⟩ := h.2.2 M hf _ (rels1 v.event_isStructureFree hargs hxc)
  refine ⟨e1, fun hc => ?_⟩
  have hr := e2 hc
  have e0 : deadline.after.eval = Ty.up _ deadline.after.ht deadline.after.fn := by unfold Fun.fn; rw [Ty.up_down]
  erw [e0, Ty.up_fn _ Ty.bool _ hargs rfl] at hr
  have hb := (rel_bool _ _).1 hr
  simp only [TermTable.Holds, DeadlineV.opens]
  erw [hb.2]
  exact toBool_up_bool _ rfl

theorem pred2T_spec (deadline : DeadlineV T Nat v.data v.event) {X0 : TermTable} {d : HandlerDef L [v.event, v.event] Ty.bool}
    (hd : d.Ok X0 deadline.then_.toClosure) (he : v.event.termCoded = true) {tr : Tm (L.sort v.event)}
    (htr : tr.Valid X0) :
    PredSpec (L := L) (fun tv X M => X0.Holds M d.fits ∧
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tv) (X.den M tr.id))
      (fun tv x => Ty.toBool (deadline.then_.fn (tv, x, ()))) (fun tv x => deadline.then_.appFits L.count (tv, x, ())) X0
      (pred2T he d tr) := by
  intro st ev hX hev
  unfold pred2T
  have hm := HandlerDef.call_exact hd hX (cs := (Code.ofSorted v.event tr he, Code.ofSorted v.event ev he, ()))
    ⟨Code.Valid.ofSorted he (htr.le hX), Code.Valid.ofSorted he hev, trivial⟩
  refine hm.mono fun X oc hX' h => ⟨h.1 _ rfl, h.2.1, fun tv M ⟨hf, ht⟩ x hx => ?_⟩
  have hargs : (Ty.tuple [v.event, v.event]).isStructureFree T = true := deadline.then_.args_isStructureFree
  have htc : Smt.Rel (T := T) M L st.tab v.event (Ty.up _ v.event_isStructureFree tv) (Code.ofSorted v.event tr he) :=
    (rel_ofSorted _).2 ⟨htr.le hX, by rw [← den_le (hm.le.trans hX') M (htr.le hX).1]; exact ht⟩
  have hxc : Smt.Rel (T := T) M L st.tab v.event (Ty.up _ v.event_isStructureFree x) (Code.ofSorted v.event ev he) :=
    (rel_ofSorted _).2 ⟨hev, by rw [← den_le (hm.le.trans hX') M hev.1]; exact hx⟩
  obtain ⟨e1, e2⟩ := h.2.2 M hf _ (rels2 v.event_isStructureFree v.event_isStructureFree hargs htc hxc)
  refine ⟨e1, fun hc => ?_⟩
  have hr := e2 hc
  have e0 : deadline.then_.eval = Ty.up _ deadline.then_.ht deadline.then_.fn := by unfold Fun.fn; rw [Ty.up_down]
  erw [e0, Ty.up_fn _ Ty.bool _ hargs rfl] at hr
  have hb := (rel_bool _ _).1 hr
  simp only [TermTable.Holds]
  erw [hb.2]
  exact toBool_up_bool _ rfl

/-- The events of slots `S`: valid, and where `G` holds, the condition is exact for `F` at each event the slots hold and,
where it holds, the result is whether `p` holds of one. -/
theorem slotHitsT_made {I : Type} {G : I → TermTable → SolverModel → Prop} {p : I → v.event.den0 T → Bool}
    {F : I → v.event.den0 T → Prop} {X0 : TermTable}
    {pred : Tm (L.sort v.event) → B (Tm .bool × Tm .bool)} (hp : PredSpec G p F X0 pred) :
    (S : List (Slot [L.sort v.event])) → {st : Interning} → X0.Le st.tab → SlotsValid st.tab S →
    Made st (slotHitsT pred S st) fun X r => r.1.Valid X ∧ r.2.Valid X ∧ ∀ i M, G i X M → ∀ evs, EventsRel X M L S evs →
      (X.Holds M r.2 ↔ ∀ ev ∈ evs, F i ev) ∧ (X.Holds M r.2 → (X.Holds M r.1 ↔ ∃ ev ∈ evs, p i ev = true))
  | [], st, _, _ => by
    simp only [slotHitsT]
    refine Made.bind' (B.lit_made false) fun f st1 h1 hf => Made.bind' tt_made fun t _ h2 ht =>
      Made.pure' fun X hX => ⟨(hf X (h2.trans hX)).1, (ht X hX).1, fun _ M _ evs ⟨sv, hS, he⟩ => ?_⟩
    cases sv with
    | cons _ _ => exact hS.elim
    | nil =>
      have : evs = [] := by
        cases evs with
        | nil => rfl
        | cons _ _ => simp [Holds2, occupied, Forall2] at he
      subst this
      simp [TermTable.Holds, (ht X hX).2 M, (hf X (h2.trans hX)).2 M, Val.toBool]
  | (f, a, ()) :: S, st, h0, hS => by
    obtain ⟨⟨hfv, hav, -⟩, hSv⟩ := slotsValid_cons.1 hS
    simp only [slotHitsT]
    refine Made.bind' (hp h0 hav) fun tc st1 h1 htc => ?_
    obtain ⟨t, c⟩ := tc
    have htc1 := htc _ (Le.refl _)
    refine Made.bind' (slotHitsT_made hp S (h0.trans h1) (hSv.le h1)) fun hk st2 h2 hhk => ?_
    obtain ⟨h, k⟩ := hk
    have hhk2 := hhk _ (Le.refl _)
    refine Made.bind' (B.andT_holds (hfv.le (h1.trans h2)) (htc1.1.le h2)) fun ft st3 h3 hft => ?_
    refine Made.bind' (B.or_holds (hft _ (Le.refl _)).1 (hhk2.1.le h3)) fun o1 st4 h4 ho1 => ?_
    refine Made.bind' (B.not_holds (hfv.le (h1.trans (h2.trans (h3.trans h4))))) fun nf st5 h5 hnf => ?_
    refine Made.bind' (B.or_holds (hnf _ (Le.refl _)).1 (htc1.2.1.le (h2.trans (h3.trans (h4.trans h5)))))
      fun o2 st6 h6 ho2 => ?_
    refine Made.bind' (B.andT_holds (ho2 _ (Le.refl _)).1 (hhk2.2.1.le (h3.trans (h4.trans (h5.trans h6)))))
      fun o3 st7 h7 ho3 => Made.pure' fun X hX => ?_
    have x6 : st6.tab.Le X := h7.trans hX
    have x5 : st5.tab.Le X := h6.trans x6
    have x4 : st4.tab.Le X := h5.trans x5
    have x3 : st3.tab.Le X := h4.trans x4
    have x2 : st2.tab.Le X := h3.trans x3
    have x1 : st1.tab.Le X := h2.trans x2
    refine ⟨(ho1 X x4).1, (ho3 X hX).1, fun i M hG evs ⟨sv, hsv, he⟩ => ?_⟩
    obtain ⟨⟨b, vs⟩, sv, rfl⟩ : ∃ q sv', sv = q :: sv' := by
      cases sv with
      | nil => exact hsv.elim
      | cons q sv' => exact ⟨q, sv', rfl⟩
    obtain ⟨hf, hx, hS'⟩ := hsv
    have hfb : X.Holds M f ↔ b = true := by simp [TermTable.Holds, hf, Val.toBool]
    have ehc : X.Holds M o3 ↔ (¬ X.Holds M f ∨ X.Holds M c) ∧ X.Holds M k := by
      rw [(ho3 X hX).2 M, (ho2 X x6).2 M, (hnf X x5).2 M]
    have ehh : X.Holds M o1 ↔ (X.Holds M f ∧ X.Holds M t) ∨ X.Holds M h := by
      rw [(ho1 X x4).2 M, (hft X x3).2 M]
    rw [ehc, ehh, hfb]
    cases b with
    | false =>
      have ih := (hhk X x2).2.2 i M hG evs ⟨sv, hS', by simpa [Holds2, occupied] using he⟩
      simpa using ih
    | true =>
      simp only [Holds2, occupied, ite_true, List.filterMap_cons] at he
      match evs, he with
      | ev :: evs', ⟨⟨z, hz, hr⟩, he'⟩ =>
        have ih := (hhk X x2).2.2 i M hG evs' ⟨sv, hS', he'⟩
        simp only [SlotItems.dens] at hx
        subst hx
        simp only [List.cons.injEq, and_true] at hz
        subst hz
        have e1 := (htc X x1).2.2 i M hG ev hr
        simp only [not_true_eq_false, false_or, true_and, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
        rw [e1.1, ih.1]
        refine ⟨Iff.rfl, fun ⟨hc, hk⟩ => ?_⟩
        rw [e1.2 ((e1.1).2 hc), ih.2 ((ih.1).2 hk)]

theorem events_nil {lf : LayoutFacts v} [Runnable v] {X : TermTable} {M : SolverModel}
    {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) (h : ∀ fo, out.finish? = some fo → ¬ out.Reached X M) :
    (step v s x).events = [] := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨fo, hfo, hre⟩ := (rel_end hx hrel hno).2 (.inl hne)
  exact h fo hfo hre

/-- A step's events: valid, and where `G` holds and the step does not fault, the condition is exact for `F` at each
event the step emits and, where it holds, the result is whether `p` holds of one. -/
theorem kindHitsT_made {lf : LayoutFacts v} [Runnable v] {I : Type} {G : I → TermTable → SolverModel → Prop}
    {p : I → v.event.den0 T → Bool} {F : I → v.event.den0 T → Prop} {X0 : TermTable} {pred : Tm (L.sort v.event) → B (Tm .bool × Tm .bool)}
    (hp : PredSpec G p F X0 pred) (hc : v.caller.isStructureFree T = true) {inp : SymInput L v lf n}
    {out : StepOut L v lf inp.stepKind} {st : Interning} (h0 : X0.Le st.tab) (ho : out.Valid st.tab) :
    Made st (kindHitsT pred out st) fun X r => r.1.Valid X ∧ r.2.Valid X ∧ ∀ i M, G i X M → ∀ s x,
      inp.decode M L hc = some x → out.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
      (X.Holds M r.2 ↔ ∀ ev ∈ (step v s x).events, F i ev) ∧
      (X.Holds M r.2 → (X.Holds M r.1 ↔ ∃ ev ∈ (step v s x).events, p i ev = true)) := by
  rcases hfo : out.finish? with _ | fo
  · simp only [kindHitsT, hfo]
    refine Made.bind' (B.lit_made false) fun f st1 h1 hf => Made.bind' tt_made fun t _ h2 ht =>
      Made.pure' fun X hX => ⟨(hf X (h2.trans hX)).1, (ht X hX).1, fun _ M _ s x hx hrel hno => ?_⟩
    have hnil := events_nil hx hrel hno fun fo' hfo' => by rw [hfo] at hfo'; cases hfo'
    rw [hnil]
    simp [TermTable.Holds, (ht X hX).2 M, (hf X (h2.trans hX)).2 M, Val.toBool]
  · simp only [kindHitsT, hfo]
    have hfv : fo.Valid st.tab := StepOut.finish?_valid ho hfo
    refine Made.bind' (slotHitsT_made hp fo.events h0 hfv.2.2.1) fun hc1 st1 h1 hh1 => ?_
    obtain ⟨h, c⟩ := hc1
    refine Made.bind' (StepOut.reached_made (ho.le h1)) fun r st2 h2 hr => ?_
    have hh2 := hh1 _ h2
    refine Made.bind' (B.andT_holds (hr _ (Le.refl _)).1 (hh2.1.le (Le.refl _))) fun a st3 h3 ha => ?_
    refine Made.bind' (B.not_holds ((hr _ h3).1)) fun nr st4 h4 hnr => ?_
    refine Made.bind' (B.or_holds (hnr _ (Le.refl _)).1 (hh2.2.1.le (h3.trans h4))) fun b st5 h5 hb =>
      Made.pure' fun X hX => ?_
    have x4 : st4.tab.Le X := h5.trans hX
    have x3 : st3.tab.Le X := h4.trans x4
    have x2 : st2.tab.Le X := h3.trans x3
    refine ⟨(ha X x3).1, (hb X hX).1, fun i M hG s x hx hrel hno => ?_⟩
    rw [(hb X hX).2 M, (hnr X x4).2 M, (hr X x2).2 M, (ha X x3).2 M, (hr X x2).2 M]
    by_cases hre : out.Reached X M
    · obtain ⟨s0, a, hae, -, hf⟩ := (rel_end hx hrel hno).1 fo hfo hre
      obtain ⟨evs, hevs, hE⟩ := finished_events hf hno
      rw [hevs, hae, List.nil_append]
      have e := (hh1 X (h2.trans x2)).2.2 i M hG evs hE
      simpa [hre] using e
    · have hnil := events_nil hx hrel hno fun fo' hfo' => by rw [hfo] at hfo'; cases hfo'; exact hre
      rw [hnil]
      simp [hre]
end



section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

def deadlineT (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    (fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))) (data : Tm (L.sort v.data))
    (tr : Tm (L.sort v.event)) : B (Tm .bool × Tm .int × Tm .bool) := do
  let (o, c) ← fd.callOpen (Code.ofSorted v.data data tys.data, Code.ofSorted v.event tr tys.event, ())
  let (has, dl) ← B.caseK (s := .int) O.d 0 0 (O.view o)
  pure (has, dl, c)

variable {L} in
def acceptedT {lf : LayoutFacts v} {k : StepKind} (out : StepOut L v lf k) : B (Tm .bool) :=
  match out.finish? with
  | some fo => do B.andT (← out.reached) (← fo.ok)
  | none => ff

def SymInput.nowAfter {L : Layout} {lf : LayoutFacts v} {n : Nat} (S : SymState L v) : SymInput L v lf n → B (Tm .int)
  | .clock advance => do B.add S.now (← B.var _ advance)
  | _ => pure S.now

section
variable (fa : HandlerDef L [v.event] Ty.bool) (fq : HandlerDef L [v.event, v.event] Ty.bool)
  (fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))) (within : Int)

def lateOpenAt {lf : LayoutFacts v} (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {k : StepKind}
    (out : StepOut L v lf k) (data : Tm (L.sort v.data)) (now : Tm .int) (ev : Tm (L.sort v.event)) :
    B (Tm .bool × Tm .bool) := do
  let (o, co) ← predT tys.event fa ev
  let (an, can) ← kindHitsT (pred2T tys.event fq ev) out
  let (has, dl, cd) ← deadlineT L tys O fd data ev
  let late ← B.not (← B.andT has (← B.le dl (← B.add now (← B.int within))))
  pure (← B.andT o (← B.andT (← B.not an) late), ← B.andT co (← B.andT can cd))

/-- Whether a clock step moves time from `now` to `now'` past the due time `d` the flag `has` says there is. -/
def pastT {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) (has : Tm .bool) (d now now' : Tm .int) :
    B (Tm .bool) :=
  match inp with
  | .clock _ => do B.andT has (← B.andT (← B.lt d now') (← B.not (← B.eq now' now)))
  | _ => ff

def deadlineGoalT (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {lf : LayoutFacts v} {n : Nat}
    (S : SymState L v) (inp : SymInput L v lf n) (out : StepOut L v lf inp.stepKind)
    (tr : Tm (L.sort v.event)) : B (Tm .bool × Tm .bool × Tm .bool) :=
  match out.finish? with
  | none => do pure (← ff, ← ff, ← tt)
  | some fo => do
    let data' := fo.settle.terms.done.data
    let now' ← inp.nowAfter S
    let acc ← acceptedT out
    let (opens, co) ← kindHitsT (lateOpenAt L fa fq fd within tys O out data' now') out
    let (has, d, c1) ← deadlineT L tys O fd S.data tr
    let (an, can) ← kindHitsT (pred2T tys.event fq tr) out
    let (has', d', c2) ← deadlineT L tys O fd data' tr
    let moved ← B.andT has (← B.andT (← B.not an) (← B.not (← B.andT has' (← B.le d' d))))
    let past ← pastT L inp has d S.now now'
    pure (← B.andT acc opens, ← B.andT acc (← B.or moved past), ← B.andT co (← B.andT c1 (← B.andT can c2)))

end

end

section
variable {L : Layout} {v : ServiceV T} {n : Nat}
open TermTable

def ClockFits (L : Layout) (s : State v) : Input v → Prop
  | .clock _ => timersFit L.count s.data s.machines
  | _ => True

/-- The time the step of `x` from `now` ends at: a clock input's advance moves it. -/
def _root_.Tazuna.Ir.Input.nowAfter (now : Int) : Input v → Int
  | .clock advance => now + advance
  | _ => now

/-- What `deadline` needs to fit at the step of `x` from `s` once it is accepted, with `tr` the waiting trigger: its
functions at the step's events and at the trigger. -/
def DeadlineAppFits [Runnable v] (L : Layout) (deadline : DeadlineV T Nat v.data v.event) (s : State v) (x : Input v)
    (tr : v.event.den0 T) : Prop :=
  (∀ ev ∈ (step v s x).events, deadline.after.appFits L.count (ev, ()) ∧
    (∀ ev' ∈ (step v s x).events, deadline.then_.appFits L.count (ev, ev', ())) ∧
    deadline.at_.appFits L.count ((step v s x).state.data, ev, ())) ∧
  deadline.at_.appFits L.count (s.data, tr, ()) ∧
  (∀ ev ∈ (step v s x).events, deadline.then_.appFits L.count (tr, ev, ())) ∧
  deadline.at_.appFits L.count ((step v s x).state.data, tr, ())

def DeadlineFits [Runnable v] (L : Layout) (deadline : DeadlineV T Nat v.data v.event) (s : State v) (x : Input v)
    (tr : v.event.den0 T) : Prop :=
  (deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧ (deadline.at_.fits L.count).1 ∧
    ((step v s x).outcome = .accepted → DeadlineAppFits L deadline s x tr)

theorem kindTimelyT_made {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true) {X0 : TermTable}
    {mes : PerMachine (MachineEnv L) v.machines} (hmes : ∀ p ∈ mes.toSigma, p.2.Ok X0) {S : SymState L v}
    (inp : SymInput L v lf n) {st : Interning} (h0 : X0.Le st.tab) (hS : S.Valid st.tab) :
    Made st (kindTimelyT L mes S inp st) fun X t => t.Valid X ∧ ∀ M s x, StateRel X M L lf S s →
      inp.decode M L hc = some x → (X.Holds M t ↔ ClockFits L s x ∧ Step.timelyAt s x = true) := by
  have hothers : Made st (tt st) fun X t => t.Valid X ∧ ∀ M s (x : Input v), (∀ k, x ≠ .clock k) →
      (X.Holds M t ↔ ClockFits L s x ∧ Step.timelyAt s x = true) :=
    tt_made.mono fun X t _ ht => ⟨ht.1, fun M s x hk => by
      refine iff_of_true (by simp [TermTable.Holds, ht.2 M, Val.toBool]) ?_
      cases x with
      | clock k => exact absurd rfl (hk k)
      | _ => exact ⟨trivial, rfl⟩⟩
  cases inp with
  | clock a =>
    simp only [kindTimelyT]
    refine Made.bind' (timersAll_made v.machines mes hmes S.machines h0 hS.2.2.2.2.2 hS.1) fun r0 st1 h1 hr0 => ?_
    obtain ⟨tmss, ct⟩ := r0
    have hr01 := hr0 _ (Le.refl _)
    refine Made.bind' (B.var_made _ a) fun w st2 h2 hw => ?_
    refine Made.bind' (B.add_made (hS.2.1.le (h1.trans h2)) (hw _ (Le.refl _)).1) fun time st3 h3 htime => ?_
    refine Made.bind' (lateAll_made v.machines mes S.machines tmss (fun p hp => ⟨(hr01.1 p hp).1.le (h2.trans h3),
      fun q hq => ((hr01.1 p hp).2 q hq).le (h2.trans h3)⟩) (htime _ (Le.refl _)).1) fun ls st4 h4 hls => ?_
    refine Made.bind' (timelyT_made (v := v) (hS.2.1.le (h1.trans (h2.trans (h3.trans h4)))) ((htime _ h4).1)
      (hls _ (Le.refl _)).1) fun tl st5 h5 htl => ?_
    have m := B.andT_holds (hr01.2.1.le (h2.trans (h3.trans (h4.trans h5)))) (htl _ (Le.refl _)).1
    refine m.mono fun X t hX ht => ⟨ht.1, fun M s x hR hx => ?_⟩
    have x5 : st5.tab.Le X := m.le.trans hX
    have x4 : st4.tab.Le X := h5.trans x5
    have x3 : st3.tab.Le X := h4.trans x4
    obtain ⟨k, rfl, hk⟩ := decode_clock hx
    have E := (hr0 X (h2.trans (h3.trans x3))).2.2 M s.data s.machines hR.data hR.machines
    rw [ht.2 M, E.1]
    refine and_congr_right fun htf => ?_
    have htT : X.den M time.id = .int (s.now + k) := by
      rw [(htime X x3).2 M, (hw X (h3.trans x3)).2 M, hR.now, hk]; rfl
    obtain ⟨os, hF, hP⟩ := (hls X x4).2 M s.data (s.now + k) s.machines htT hR.machines (E.2 (E.1.2 htf))
    exact (htl X x5).2 M s (s.now + k) os hR.now htT hF hP
  | timer j key =>
    exact hothers.mono fun X t _ h => ⟨h.1, fun M s x _ hx => by
      obtain ⟨_, rfl, -⟩ := decode_timer hx; exact h.2 M s _ fun _ => nofun⟩
  | command i a b =>
    exact hothers.mono fun X t _ h => ⟨h.1, fun M s x _ hx => by
      obtain ⟨_, _, rfl, -⟩ := decode_command hx; exact h.2 M s _ fun _ => nofun⟩
  | query i a b =>
    exact hothers.mono fun X t _ h => ⟨h.1, fun M s x _ hx => by
      obtain ⟨_, _, rfl, -⟩ := decode_query hx; exact h.2 M s _ fun _ => nofun⟩
  | event i a =>
    exact hothers.mono fun X t _ h => ⟨h.1, fun M s x _ hx => by
      obtain ⟨_, rfl, -⟩ := decode_event hx; exact h.2 M s _ fun _ => nofun⟩
  | response k j to w =>
    exact hothers.mono fun X t _ h => ⟨h.1, fun M s x _ hx => by
      obtain ⟨-, _, _, rfl, -⟩ := decode_response hx; exact h.2 M s _ fun _ => nofun⟩

theorem optionInt_view {M : SolverModel} {dopt n1 : Nat} (h1 : L.find? (Ty.option (.point .ms)) = some (dopt, n1))
    (hd : (Ty.option (.point .ms)).isStructureFree T = true) (o : (Ty.option (.point .ms)).den0 T) {w : Val}
    (ho : RelV (T := T) L _ (Ty.up _ hd o) w) :
    w.is dopt 0 = (Step.optionInt o).isSome ∧ ∀ dl, Step.optionInt o = some dl → M.sel dopt 0 0 w = .int dl := by
  have h1t : (Ty.tuple [.point .ms]).isStructureFree T = true := by simp
  obtain ⟨d', n', hf', hra⟩ := (RelWith_adt L).1 ho
  obtain rfl := find_det hf' h1
  erw [Ty.up_adt, Adt.toAlts_ofAlts] at hra
  match o with
  | .inl (dl, ()) =>
    erw [Ty.upAlts_inl ⟨"Some", [⟨none, .point .ms⟩]⟩ [⟨"None", []⟩] _ h1t] at hra
    obtain ⟨vals, hv, hvals⟩ := hra
    erw [Ty.up_tuple _ _ _ rfl rfl] at hvals
    obtain ⟨v0, _, rfl, hv0, rfl⟩ := hvals
    have hv0 : v0 = .int dl := (RelWith_point (D := Dsl.val T) (u := .ms) L).1 hv0
    subst hv0
    refine ⟨by simp [Val.is, hv, Step.optionInt]; rfl, fun dl' h => ?_⟩
    simp only [Step.optionInt] at h
    cases h
    simp [SolverModel.sel, hv]
  | .inr (.inl ()) =>
    erw [Ty.upAlts_inr ⟨"Some", [⟨none, .point .ms⟩]⟩ [⟨"None", []⟩] _ (by simp),
      Ty.upAlts_inl ⟨"None", []⟩ [] _ rfl] at hra
    obtain ⟨vals, hv, -⟩ := hra
    exact ⟨by simp [Val.is, hv, Step.optionInt], fun _ h => nomatch h⟩
  | .inr (.inr x) => nomatch x

/-- The due time `deadline` gives for the data `data` and the trigger `tr`: valid, and where its function's closure
fits, the condition is exact for its application's fitting and, where it holds, the flag is whether it gives a time
and the time is it. -/
theorem deadlineT_made (deadline : DeadlineV T Nat v.data v.event) (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    {X0 : TermTable} {fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))} (hd : fd.Ok X0 deadline.at_.toClosure)
    {data : Tm (L.sort v.data)} {tr : Tm (L.sort v.event)} {st : Interning} (h0 : X0.Le st.tab)
    (hdv : data.Valid st.tab) (htv : tr.Valid st.tab) :
    Made st (deadlineT L tys O fd data tr st) fun X r => r.1.Valid X ∧ r.2.1.Valid X ∧ r.2.2.Valid X ∧
      ∀ M, X0.Holds M fd.fits → ∀ dat ev, RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) →
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (X.den M tr.id) →
        (X.Holds M r.2.2 ↔ deadline.at_.appFits L.count (dat, ev, ())) ∧
        (X.Holds M r.2.2 → (X.Holds M r.1 ↔ (deadline.dueTime dat ev).isSome) ∧
          ∀ dl, deadline.dueTime dat ev = some dl → X.den M r.2.1.id = .int dl) := by
  unfold deadlineT
  have hm := HandlerDef.callOpen_exact hd h0 (cs := (Code.ofSorted v.data data tys.data, Code.ofSorted v.event tr tys.event, ()))
    ⟨Code.Valid.ofSorted _ hdv, Code.Valid.ofSorted _ htv, trivial⟩
  refine Made.bind' hm fun oc st1 h1 hoc => ?_
  obtain ⟨o, c⟩ := oc
  have ho1 := hoc _ (Le.refl _)
  have hov := ho1.1.sorted (Code.sorted?_eq (h := rfl))
  refine Made.bind' (B.caseK_made (s := .int) (k := 0) (j := 0) (O.view o) (found_view_valid O hov))
    fun gd st2 h2 hgd => Made.pure' fun X hX => ?_
  obtain ⟨g, dl⟩ := gd
  have hg := hgd X hX
  have x1 : st1.tab.Le X := h2.trans hX
  refine ⟨hg.1.1, hg.1.2, ho1.2.1.le x1, fun M hf dat ev hdat hev => ?_⟩
  have hargs : (Ty.tuple [v.data, v.event]).isStructureFree T = true := deadline.at_.args_isStructureFree
  have lX : st.tab.Le X := h1.trans x1
  have hdc : Smt.Rel (T := T) M L st.tab v.data (Ty.up _ v.data_isStructureFree dat) (Code.ofSorted v.data data tys.data) :=
    (rel_ofSorted _).2 ⟨hdv, by rw [← den_le lX M hdv.1]; exact hdat⟩
  have hec : Smt.Rel (T := T) M L st.tab v.event (Ty.up _ v.event_isStructureFree ev) (Code.ofSorted v.event tr tys.event) :=
    (rel_ofSorted _).2 ⟨htv, by rw [← den_le lX M htv.1]; exact hev⟩
  obtain ⟨e1, e2⟩ := (hoc X x1).2.2 M hf _ (rels2 v.data_isStructureFree v.event_isStructureFree hargs hdc hec)
  refine ⟨e1, fun hc => ?_⟩
  have hod : (Ty.option (.point .ms)).isStructureFree T = true := by simp [Ty.option]
  have hr := e2 hc
  have e0 : deadline.at_.eval = Ty.up _ deadline.at_.ht deadline.at_.fn := by unfold Fun.fn; rw [Ty.up_down]
  erw [e0, Ty.up_fn _ (Ty.option (.point .ms)) _ hargs hod] at hr
  have hot := ((rel_sorted (h := rfl) _).1 hr).2
  have hvo : X.den M (O.view o).id = X.den M (Code.sorted (Ty.option (.point .ms)) o rfl).id := rfl
  obtain ⟨his, hsel⟩ := optionInt_view (M := M) O.h hod _ hot
  have hK := hg.2 M
  have hgH : X.Holds M g ↔ (deadline.dueTime dat ev).isSome := by
    simp only [TermTable.Holds, hK.1, hvo, his, Val.toBool, DeadlineV.dueTime]
  refine ⟨hgH, fun d hdl => ?_⟩
  have hgT : X.den M g.id = .bool true := by rw [hK.1, hvo, his]; simp [DeadlineV.dueTime] at hdl; simp [hdl]
  rw [hK.2 hgT, hvo]
  exact hsel d hdl

theorem acceptedT_made {lf : LayoutFacts v} {k : StepKind} {out : StepOut L v lf k} {st : Interning}
    (ho : out.Valid st.tab) :
    Made st (acceptedT out st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ ∃ fo, out.finish? = some fo ∧
      out.Reached X M ∧ ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧
      (∀ p ∈ fo.invariants, X.Holds M p.2) ∧ ∀ cs ∈ fo.checks.toList, instBroken X M cs = []) := by
  rcases hfo : out.finish? with _ | fo
  · simp only [acceptedT, hfo]
    exact (B.lit_made false).mono fun X r _ h => ⟨h.1, fun M => by simp [TermTable.Holds, h.2 M, Val.toBool]⟩
  · simp only [acceptedT, hfo]
    have hfv : fo.Valid st.tab := StepOut.finish?_valid ho hfo
    refine Made.bind' (StepOut.reached_made ho) fun r st1 h1 hr => ?_
    refine Made.bind' (FinishOut.ok_made (hfv.le h1)) fun c st2 h2 hc => ?_
    refine (B.andT_holds ((hr _ h2).1) (hc _ (Le.refl _)).1).mono fun X a hX ha => ⟨ha.1, fun M => ?_⟩
    have x2 : st2.tab.Le X := (B.andT_holds ((hr _ h2).1) (hc _ (Le.refl _)).1).le.trans hX
    rw [ha.2 M, (hr X (h2.trans x2)).2 M, (hc X x2).2 M]
    simp

theorem SymInput.nowAfter_made {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true) {S : SymState L v}
    (inp : SymInput L v lf n) {st : Interning} (hS : S.now.Valid st.tab) :
    Made st (inp.nowAfter S st) fun X t => t.Valid X ∧ ∀ M (now : Int) x, X.den M S.now.id = .int now →
      inp.decode M L hc = some x → X.den M t.id = .int (x.nowAfter now) := by
  cases inp with
  | clock a =>
    simp only [SymInput.nowAfter]
    refine Made.bind' (B.var_made _ a) fun w st1 h1 hw => ?_
    refine (B.add_made (hS.le h1) (hw _ (Le.refl _)).1).mono fun X t hX ht => ⟨ht.1, fun M now x hn hx => ?_⟩
    obtain ⟨k, rfl, hk⟩ := decode_clock hx
    rw [ht.2 M, hn, (hw X ((B.add_made (hS.le h1) (hw _ (Le.refl _)).1).le.trans hX)).2 M, hk]
    rfl
  | timer j key =>
    exact Made.pure' fun X hX => ⟨hS.le hX, fun M now x hn hx => by obtain ⟨_, rfl, -⟩ := decode_timer hx; exact hn⟩
  | command i a b =>
    exact Made.pure' fun X hX => ⟨hS.le hX, fun M now x hn hx => by obtain ⟨_, _, rfl, -⟩ := decode_command hx; exact hn⟩
  | query i a b =>
    exact Made.pure' fun X hX => ⟨hS.le hX, fun M now x hn hx => by obtain ⟨_, _, rfl, -⟩ := decode_query hx; exact hn⟩
  | event i a =>
    exact Made.pure' fun X hX => ⟨hS.le hX, fun M now x hn hx => by obtain ⟨_, rfl, -⟩ := decode_event hx; exact hn⟩
  | response k j to w =>
    exact Made.pure' fun X hX => ⟨hS.le hX, fun M now x hn hx => by
      obtain ⟨-, _, _, rfl, -⟩ := decode_response hx; exact hn⟩

theorem rel_leaf {lf : LayoutFacts v} {X : TermTable} {M : SolverModel} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {s : State v} {x : Input v} {r : Stepped v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x r) :
    (r.state.data = s.data ∧ r.state.now = s.now ∧ r.outcome ≠ .accepted) ∨
    ∃ fo, out.finish? = some fo ∧ out.Reached X M ∧ ∃ s0 a, s0.data = s.data ∧ s0.now = s.now ∧
      a.state.now = x.nowAfter s.now ∧ Finished X M L lf fo s0 a r := by
  cases inp with
  | command i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      simp only [StepOut.Rel, CommandOut.Rel] at hrel
      split at hrel
      · rename_i hcall
        split at hrel
        · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
        · rename_i hr
          split at hrel
          · rename_i hok
            split at hrel
            · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
            · rename_i he
              exact .inr ⟨_, rfl, ⟨hcall, (brokenIn_nil X M _).1 hr, hok, (brokenIn_nil X M _).1 he⟩, _, _, rfl, rfl,
                rfl, hrel⟩
          · obtain ⟨h, j, hj, -⟩ := hrel; exact .inl ⟨by rw [h], by rw [h], by rw [hj]; nofun⟩
      · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
  | query i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_query hx
    cases out with
    | query o =>
      obtain ⟨h, hq⟩ := hrel
      exact .inl ⟨by rw [h], by rw [h], fun hacc => by rw [hacc] at hq; exact hq.elim⟩
  | response k j to w =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
    cases out with
    | response o =>
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      split at hrel
      · rename_i hr; exact .inr ⟨_, rfl, hr, _, _, rfl, rfl, rfl, hrel⟩
      · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
  | event i w =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    cases out with
    | event o => exact .inr ⟨_, rfl, trivial, _, _, rfl, rfl, rfl, hrel.2⟩
  | clock w =>
    obtain ⟨k, rfl, -⟩ := decode_clock hx
    cases out with
    | clock o =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd; exact .inr ⟨_, rfl, ⟨hti, hfd⟩, _, _, rfl, rfl, rfl, hrel⟩
        · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
      · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
  | timer j key =>
    obtain ⟨_, rfl, -⟩ := decode_timer hx
    cases out with
    | clock o =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd; exact .inr ⟨_, rfl, ⟨hti, hfd⟩, _, _, rfl, rfl, rfl, hrel⟩
        · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
      · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩

theorem accepted_end {lf : LayoutFacts v} [Runnable v] {X : TermTable} {M : SolverModel}
    {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    (hacc : (step v s x).outcome = .accepted) :
    ∃ fo, out.finish? = some fo ∧ (out.Reached X M ∧ ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧
      (∀ p ∈ fo.invariants, X.Holds M p.2) ∧ ∀ cs ∈ fo.checks.toList, instBroken X M cs = []) ∧
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (step v s x).state.data)
        (X.den M fo.settle.terms.done.data.id) ∧
      (step v s x).state.now = x.nowAfter s.now ∧ instFitsAt L.count v.machines (step v s x).state.data := by
  rcases rel_leaf hx hrel with ⟨-, -, hn⟩ | ⟨fo, hfo, hre, s0, a, -, -, hnow, hF, hm⟩
  · exact absurd hacc hn
  generalize step v s x = r at hacc hm ⊢
  split at hm
  · subst hm; cases hacc
  · rename_i hfa
    split at hm
    · subst hm; cases hacc
    · rename_i hb
      obtain ⟨e, he⟩ := hm
      obtain ⟨hb1, hb2⟩ := List.append_eq_nil_iff.1 hb
      rw [List.map_eq_nil_iff] at hb1
      refine ⟨fo, hfo, ⟨hre, ?_, (brokenIn_nil X M _).1 hb1, (checksBroken_nil _ _).1 hb2⟩,
        by rw [he.result]; exact he.data, by rw [he.result]; exact hnow, by rw [he.result]; exact he.fits⟩
      intro h
      have := hF
      rw [hfa] at this
      simp only [Option.isSome_none, Bool.or_eq_false_iff] at this
      rcases h with h | h
      · exact absurd h (by simp [TermTable.Holds, this.1])
      · exact absurd h (by simp [TermTable.Holds, this.2])

theorem rel_quiet {lf : LayoutFacts v} [Runnable v] {X : TermTable} {M : SolverModel}
    {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    (hna : (step v s x).outcome ≠ .accepted) :
    (step v s x).state.data = s.data ∧ (step v s x).state.now = s.now := by
  generalize step v s x = r at hrel hna
  rcases rel_leaf hx hrel with ⟨h1, h2, -⟩ | ⟨fo, -, -, s0, a, h1, h2, -, ⟨-, hm⟩⟩
  · exact ⟨h1, h2⟩
  split at hm
  · subst hm; exact ⟨h1, h2⟩
  · split at hm
    · subst hm; exact ⟨h1, h2⟩
    · obtain ⟨e, he⟩ := hm; rw [he.result] at hna; exact absurd rfl hna

theorem accepted_of_holds {lf : LayoutFacts v} [Runnable v] {X : TermTable} {M : SolverModel}
    {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hrel : out.Rel X M L lf s x (step v s x))
    (h : ∃ fo, out.finish? = some fo ∧ out.Reached X M ∧ ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧
      (∀ p ∈ fo.invariants, X.Holds M p.2) ∧ ∀ cs ∈ fo.checks.toList, instBroken X M cs = [])
    (hx : inp.decode M L hc = some x) : (step v s x).outcome = .accepted := by
  obtain ⟨fo, hfo, hre, hok, hinv, hck⟩ := h
  obtain ⟨s0, a, -, -, hF, hm⟩ := rel_finished hx hrel hfo hre
  generalize step v s x = r at hm ⊢
  have hfa : fo.settle.fault? X M = none := by
    cases h' : fo.settle.fault? X M with
    | none => rfl
    | some f =>
      rw [h'] at hF
      exfalso; apply hok
      simp only [TermTable.Holds]
      cases h1 : (X.den M fo.settle.terms.fault.id).toBool <;> cases h2 : (X.den M fo.settle.over.id).toBool <;>
        simp_all
  rw [hfa] at hm
  simp only at hm
  rw [(brokenIn_nil X M _).2 hinv, (checksBroken_nil _ _).2 hck] at hm
  obtain ⟨e, he⟩ := hm
  rw [he.result]
  rfl

end

section
variable {L : Layout} {v : ServiceV T} {n : Nat}
open TermTable

/-- The flag of a step's late-opened triggers, read at each of the step's events: where the deadline's functions'
closures fit and the step of `x` from `s` is the step the terms relate to, with `data` and `now` its end's data and
time, the condition is exact for the deadline's functions fitting at the event and, where it holds, the flag is
whether the event opens the deadline late. -/
theorem lateOpenAt_spec [Runnable v] {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)
    (deadline : DeadlineV T Nat v.data v.event) (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {X0 : TermTable}
    {fa : HandlerDef L [v.event] Ty.bool} {fq : HandlerDef L [v.event, v.event] Ty.bool}
    {fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))} (hfa : fa.Ok X0 deadline.after.toClosure)
    (hfq : fq.Ok X0 deadline.then_.toClosure) (hfd : fd.Ok X0 deadline.at_.toClosure) {inp : SymInput L v lf n}
    {out : StepOut L v lf inp.stepKind} {data : Tm (L.sort v.data)} {now : Tm .int} (ho : out.Valid X0)
    (hdv : data.Valid X0) (hnv : now.Valid X0) :
    PredSpec (L := L) (I := State v × Input v)
      (fun i X M => X0.Holds M fa.fits ∧ X0.Holds M fq.fits ∧ X0.Holds M fd.fits ∧ inp.decode M L hc = some i.2 ∧
        out.Rel X M L lf i.1 i.2 (step v i.1 i.2) ∧ (∀ f, (step v i.1 i.2).outcome ≠ .halted (.fault f)) ∧
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (step v i.1 i.2).state.data) (X.den M data.id) ∧
        X.den M now.id = .int (step v i.1 i.2).state.now)
      (fun i ev => deadline.opens ev && !deadline.meets ev (step v i.1 i.2).moment &&
        !(match deadline.dueTime (step v i.1 i.2).state.data ev with
          | some dl => decide (dl ≤ (step v i.1 i.2).state.now + (deadline.within : Int))
          | none => false))
      (fun i ev => deadline.after.appFits L.count (ev, ()) ∧
        (∀ ev' ∈ (step v i.1 i.2).events, deadline.then_.appFits L.count (ev, ev', ())) ∧
        deadline.at_.appFits L.count ((step v i.1 i.2).state.data, ev, ()))
      X0 (lateOpenAt L fa fq fd (deadline.within : Int) tys O out data now) := by
  intro st ev h0 hev
  unfold lateOpenAt
  refine Made.bind' (predT_spec deadline hfa tys.event h0 hev) fun oc st1 h1 hoc => ?_
  obtain ⟨o, co⟩ := oc
  have l01 := h0.trans h1
  refine Made.bind' (kindHitsT_made (pred2T_spec deadline (hfq.le l01) tys.event (hev.le h1)) hc (Le.refl _)
    (ho.le l01)) fun ac st2 h2 hac => ?_
  obtain ⟨an, can⟩ := ac
  have l02 := l01.trans h2
  refine Made.bind' (deadlineT_made deadline tys O (hfd.le l02) (Le.refl _) (hdv.le l02) (hev.le (h1.trans h2)))
    fun hd st3 h3 hhd => ?_
  obtain ⟨has, dl, cd⟩ := hd
  have hd3 := hhd _ (Le.refl _)
  refine Made.bind' (B.int_made (deadline.within : Int)) fun w st4 h4 hw => ?_
  refine Made.bind' (B.add_made (hnv.le (l02.trans (h3.trans h4))) (hw _ (Le.refl _)).1) fun t st5 h5 ht => ?_
  refine Made.bind' (B.le_made (hd3.2.1.le (h4.trans h5)) (ht _ (Le.refl _)).1) fun le st6 h6 hle => ?_
  refine Made.bind' (B.andT_holds (hd3.1.le (h4.trans (h5.trans h6))) (hle _ (Le.refl _)).1) fun a1 st7 h7 ha1 => ?_
  refine Made.bind' (B.not_holds (ha1 _ (Le.refl _)).1) fun late st8 h8 hlate => ?_
  have l28 : st2.tab.Le st8.tab := h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))
  refine Made.bind' (B.not_holds ((hac _ (Le.refl _)).1.le l28)) fun na st9 h9 hna => ?_
  refine Made.bind' (B.andT_holds (hna _ (Le.refl _)).1 ((hlate _ (Le.refl _)).1.le h9)) fun a2 st10 h10 ha2 => ?_
  have l1_10 : st1.tab.Le st10.tab := h2.trans (l28.trans (h9.trans h10))
  refine Made.bind' (B.andT_holds ((hoc _ (Le.refl _)).1.le l1_10) (ha2 _ (Le.refl _)).1) fun r1 st11 h11 hr1 => ?_
  have l3_11 : st3.tab.Le st11.tab := h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans h11))))))
  refine Made.bind' (B.andT_holds ((hac _ (Le.refl _)).2.1.le (h3.trans l3_11)) (hd3.2.2.1.le l3_11))
    fun a3 st12 h12 ha3 => ?_
  refine Made.bind' (B.andT_holds ((hoc _ (Le.refl _)).2.1.le (l1_10.trans (h11.trans h12))) (ha3 _ (Le.refl _)).1)
    fun r2 st13 h13 hr2 => Made.pure' fun X hX => ?_
  have x12 : st12.tab.Le X := h13.trans hX
  have x11 : st11.tab.Le X := h12.trans x12
  have x10 : st10.tab.Le X := h11.trans x11
  have x9 : st9.tab.Le X := h10.trans x10
  have x8 : st8.tab.Le X := h9.trans x9
  have x7 : st7.tab.Le X := h8.trans x8
  have x6 : st6.tab.Le X := h7.trans x7
  have x5 : st5.tab.Le X := h6.trans x6
  have x4 : st4.tab.Le X := h5.trans x5
  have x3 : st3.tab.Le X := h4.trans x4
  have x2 : st2.tab.Le X := h3.trans x3
  have x1 : st1.tab.Le X := h2.trans x2
  refine ⟨(hr1 X x11).1, (hr2 X hX).1, fun ⟨s, x⟩ M ⟨hca, hcq, hcd, hx, hrel, hno, hdat, hnow⟩ y hy => ?_⟩
  have E1 := (hoc X x1).2.2 () M hca y hy
  have E2 := (hac X x2).2.2 y M ⟨(Holds.le l01 hfq.1.2.1.1).2 hcq, hy⟩ s x hx hrel hno
  have E3 := (hhd X x3).2.2.2 M ((Holds.le l02 hfd.1.2.1.1).2 hcd) _ y hdat hy
  have ehr2 : X.Holds M r2 ↔ X.Holds M co ∧ X.Holds M can ∧ X.Holds M cd := by
    rw [(hr2 X hX).2 M, (ha3 X x12).2 M]
  rw [ehr2, E1.1, E2.1, E3.1]
  refine ⟨Iff.rfl, fun ⟨hco, hcan, hcd'⟩ => ?_⟩
  have ehr1 : X.Holds M r1 ↔ X.Holds M o ∧ ¬ X.Holds M an ∧ ¬ (X.Holds M has ∧ X.Holds M le) := by
    rw [(hr1 X x11).2 M, (ha2 X x10).2 M, (hna X x9).2 M, (hlate X x8).2 M, (ha1 X x7).2 M]
  have hmeets : X.Holds M an ↔ deadline.meets y (step v s x).moment = true := by
    rw [(E2.2 ((E2.1).2 hcan))]
    simp [DeadlineV.meets, Stepped.moment, List.any_eq_true]
  have htD : X.den M t.id = .int ((step v s x).state.now + (deadline.within : Int)) := by
    rw [(ht X x5).2 M, hnow, (hw X (h5.trans x5)).2 M]; rfl
  rw [ehr1, (E1.2 ((E1.1).2 hco)), hmeets]
  have E3' := E3.2 ((E3.1).2 hcd')
  simp only [DeadlineV.opens, Bool.and_eq_true, Bool.not_eq_true']
  cases hdue : deadline.dueTime (step v s x).state.data y with
  | none =>
    have hnh : ¬ X.Holds M has := fun h => by simpa [hdue] using E3'.1.1 h
    simp [hnh]
  | some d =>
    have hh : X.Holds M has := E3'.1.2 (by simp [hdue])
    have hle' : X.Holds M le ↔ d ≤ (step v s x).state.now + (deadline.within : Int) := by
      simp [TermTable.Holds, (hle X x6).2 M, E3'.2 d hdue, htD, Val.toInt, Val.toBool]
    simp [hh, hle', and_assoc]

end

section
variable {L : Layout} {v : ServiceV T} {n : Nat}
open TermTable

theorem pastT_made {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true) (inp : SymInput L v lf n)
    {has : Tm .bool} {d now now' : Tm .int} {st : Interning} (hh : has.Valid st.tab) (hd : d.Valid st.tab)
    (hn : now.Valid st.tab) (hn' : now'.Valid st.tab) :
    Made st (pastT L inp has d now now' st) fun X r => r.Valid X ∧ ∀ M (t : Int) x, inp.decode M L hc = some x →
      X.den M now.id = .int t → X.den M now'.id = .int (x.nowAfter t) → (X.Holds M r → X.Holds M has) ∧
      ∀ dv, X.den M d.id = .int dv → X.Holds M has →
        (X.Holds M r ↔ ¬ (x.nowAfter t ≤ dv ∨ x.nowAfter t = t)) := by
  have hothers : Made st (ff st) fun X r => r.Valid X ∧ ∀ M (t : Int) (x : Input v), (∀ k, x ≠ .clock k) →
      (X.Holds M r → X.Holds M has) ∧ ∀ dv : Int, X.Holds M has →
        (X.Holds M r ↔ ¬ (x.nowAfter t ≤ dv ∨ x.nowAfter t = t)) :=
    (B.lit_made false).mono fun X r _ h => ⟨h.1, fun M t x hk => by
      have hf : ¬ X.Holds M r := by simp [TermTable.Holds, h.2 M, Val.toBool]
      refine ⟨fun h' => absurd h' hf, fun dv _ => iff_of_false hf ?_⟩
      cases x with
      | clock k => exact absurd rfl (hk k)
      | _ => simp [Input.nowAfter]⟩
  cases inp with
  | clock a =>
    simp only [pastT]
    refine Made.bind' (B.lt_made hd hn') fun l st1 h1 hl => ?_
    refine Made.bind' (B.eq_made (hn'.le h1) (hn.le h1)) fun e st2 h2 he => ?_
    refine Made.bind' (B.not_holds (he _ (Le.refl _)).1) fun ne st3 h3 hne => ?_
    refine Made.bind' (B.andT_holds ((hl _ (h2.trans h3)).1) (hne _ (Le.refl _)).1) fun a1 st4 h4 ha1 => ?_
    have m := B.andT_holds (hh.le (h1.trans (h2.trans (h3.trans h4)))) (ha1 _ (Le.refl _)).1
    refine m.mono fun X r hX hr => ⟨hr.1, fun M t x hx hnow hnow' => ?_⟩
    have x4 : st4.tab.Le X := m.le.trans hX
    have x3 : st3.tab.Le X := h4.trans x4
    have x2 : st2.tab.Le X := h3.trans x3
    have x1 : st1.tab.Le X := h2.trans x2
    have ehr : X.Holds M r ↔ X.Holds M has ∧ X.Holds M l ∧ ¬ X.Holds M e := by
      rw [hr.2 M, (ha1 X x4).2 M, (hne X x3).2 M]
    refine ⟨fun h => (ehr.1 h).1, fun dv hdv hhas => ?_⟩
    have hlH : X.Holds M l ↔ dv < x.nowAfter t := by
      simp [TermTable.Holds, (hl X x1).2 M, hdv, hnow', Val.toInt, Val.toBool]
    have heH : X.Holds M e ↔ x.nowAfter t = t := by
      simp [TermTable.Holds, (he X x2).2 M, hnow, hnow', Val.toBool, BEq.beq, Val.beq]
    rw [ehr, hlH, heH]
    constructor
    · rintro ⟨-, hlt, hne⟩ (h | h)
      · omega
      · exact hne h
    · intro h
      exact ⟨hhas, by omega, fun h' => h (.inr h')⟩
  | timer j key =>
    exact hothers.mono fun X r _ h => ⟨h.1, fun M t x hx _ _ => by
      have hk : ∀ k, x ≠ .clock k := by obtain ⟨_, rfl, -⟩ := decode_timer hx; intro k h'; cases h'
      exact ⟨(h.2 M t x hk).1, fun dv _ hh => (h.2 M t x hk).2 dv hh⟩⟩
  | command i a b =>
    exact hothers.mono fun X r _ h => ⟨h.1, fun M t x hx _ _ => by
      have hk : ∀ k, x ≠ .clock k := by obtain ⟨_, _, rfl, -⟩ := decode_command hx; intro k h'; cases h'
      exact ⟨(h.2 M t x hk).1, fun dv _ hh => (h.2 M t x hk).2 dv hh⟩⟩
  | query i a b =>
    exact hothers.mono fun X r _ h => ⟨h.1, fun M t x hx _ _ => by
      have hk : ∀ k, x ≠ .clock k := by obtain ⟨_, _, rfl, -⟩ := decode_query hx; intro k h'; cases h'
      exact ⟨(h.2 M t x hk).1, fun dv _ hh => (h.2 M t x hk).2 dv hh⟩⟩
  | event i a =>
    exact hothers.mono fun X r _ h => ⟨h.1, fun M t x hx _ _ => by
      have hk : ∀ k, x ≠ .clock k := by obtain ⟨_, rfl, -⟩ := decode_event hx; intro k h'; cases h'
      exact ⟨(h.2 M t x hk).1, fun dv _ hh => (h.2 M t x hk).2 dv hh⟩⟩
  | response k j to w =>
    exact hothers.mono fun X r _ h => ⟨h.1, fun M t x hx _ _ => by
      have hk : ∀ k, x ≠ .clock k := by obtain ⟨-, _, _, rfl, -⟩ := decode_response hx; intro k h'; cases h'
      exact ⟨(h.2 M t x hk).1, fun dv _ hh => (h.2 M t x hk).2 dv hh⟩⟩

/-- A step's deadline goals: valid, and where the deadline's functions' closures fit and the step of `x` from `s` the
terms relate to is accepted, with `tv` the trigger `tr` relates to, the condition is exact for the deadline's
functions fitting at the step and, where it holds, the first goal holds exactly where the step opens the deadline
late and the second exactly where it moves the trigger's due time later or passes it. -/
theorem deadlineGoalT_made [Runnable v] {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)
    (deadline : DeadlineV T Nat v.data v.event) (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {X0 : TermTable}
    {fa : HandlerDef L [v.event] Ty.bool} {fq : HandlerDef L [v.event, v.event] Ty.bool}
    {fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))} (hfa : fa.Ok X0 deadline.after.toClosure)
    (hfq : fq.Ok X0 deadline.then_.toClosure) (hfd : fd.Ok X0 deadline.at_.toClosure) {S : SymState L v}
    {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {tr : Tm (L.sort v.event)} {st : Interning}
    (h0 : X0.Le st.tab) (hS : S.Valid st.tab) (ho : out.Valid st.tab) (htr : tr.Valid st.tab) :
    Made st (deadlineGoalT L fa fq fd (deadline.within : Int) tys O S inp out tr st) fun X r =>
      r.1.Valid X ∧ r.2.1.Valid X ∧ r.2.2.Valid X ∧
      (∀ M s x, inp.decode M L hc = some x → out.Rel X M L lf s x (step v s x) → X.Holds M r.1 ∨ X.Holds M r.2.1 →
        (step v s x).outcome = .accepted) ∧ ∀ M, X0.Holds M fa.fits → X0.Holds M fq.fits →
        X0.Holds M fd.fits → ∀ s x tv, StateRel X M L lf S s → inp.decode M L hc = some x →
        out.Rel X M L lf s x (step v s x) → (step v s x).outcome = .accepted →
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tv) (X.den M tr.id) →
        (X.Holds M r.2.2 ↔ DeadlineAppFits L deadline s x tv) ∧
        (X.Holds M r.2.2 → (X.Holds M r.1 ↔ deadline.broken s x tv .opensLate = true) ∧
          (X.Holds M r.2.1 ↔ deadline.broken s x tv .movesLater = true ∨ deadline.broken s x tv .passes = true)) := by
  rcases hfo : out.finish? with _ | fo
  · simp only [deadlineGoalT, hfo]
    refine Made.bind' (B.lit_made false) fun f1 st1 h1 hf1 => Made.bind' (B.lit_made false) fun f2 st2 h2 hf2 =>
      Made.bind' tt_made fun t _ h3 ht => Made.pure' fun X hX =>
        ⟨(hf1 X (h2.trans (h3.trans hX))).1, (hf2 X (h3.trans hX)).1, (ht X hX).1, fun M s x _ _ h => ?_,
          fun M _ _ _ s x tv _ hx hrel hacc _ => ?_⟩
    · exfalso
      rcases h with h | h
      · simp [TermTable.Holds, (hf1 X (h2.trans (h3.trans hX))).2 M, Val.toBool] at h
      · simp [TermTable.Holds, (hf2 X (h3.trans hX)).2 M, Val.toBool] at h
    obtain ⟨fo', hfo', -⟩ := accepted_end hx hrel hacc
    rw [hfo] at hfo'; cases hfo'
  · simp only [deadlineGoalT, hfo]
    have hfv : fo.Valid st.tab := StepOut.finish?_valid ho hfo
    refine Made.bind' (SymInput.nowAfter_made hc inp hS.2.1) fun nw st1 h1 hnw => ?_
    have hnw1 := hnw _ (Le.refl _)
    refine Made.bind' (acceptedT_made (ho.le h1)) fun acc st2 h2 hacc => ?_
    have l02 := h0.trans (h1.trans h2)
    refine Made.bind' (kindHitsT_made (lateOpenAt_spec hc deadline tys O (hfa.le l02) (hfq.le l02) (hfd.le l02)
      (ho.le (h1.trans h2)) (hfv.1.2.2.2.1.1.le (h1.trans h2)) (hnw1.1.le h2)) hc (Le.refl _) (ho.le (h1.trans h2)))
      fun oc st3 h3 hoc => ?_
    obtain ⟨opens, co⟩ := oc
    have l03 := l02.trans h3
    have l3 : st.tab.Le st3.tab := h1.trans (h2.trans h3)
    refine Made.bind' (deadlineT_made deadline tys O (hfd.le l03) (Le.refl _) (hS.1.le l3) (htr.le l3))
      fun r1 st4 h4 hr1 => ?_
    obtain ⟨has, d, c1⟩ := r1
    have l04 := l03.trans h4
    refine Made.bind' (kindHitsT_made (pred2T_spec deadline (hfq.le l04) tys.event (htr.le (l3.trans h4))) hc
      (Le.refl _) (ho.le (l3.trans h4))) fun ac st5 h5 hac => ?_
    obtain ⟨an, can⟩ := ac
    have l05 := l04.trans h5
    have l5 : st.tab.Le st5.tab := l3.trans (h4.trans h5)
    refine Made.bind' (deadlineT_made deadline tys O (hfd.le l05) (Le.refl _) (hfv.1.2.2.2.1.1.le l5) (htr.le l5))
      fun r2 st6 h6 hr2 => ?_
    obtain ⟨has', d', c2⟩ := r2
    have hr16 := hr1 _ (h5.trans h6)
    have hr26 := hr2 _ (Le.refl _)
    refine Made.bind' (B.not_holds ((hac _ h6).1)) fun n1 st7 h7 hn1 => ?_
    refine Made.bind' (B.le_made (hr26.2.1.le h7) (hr16.2.1.le h7)) fun le st8 h8 hle => ?_
    refine Made.bind' (B.andT_holds (hr26.1.le (h7.trans h8)) (hle _ (Le.refl _)).1) fun a1 st9 h9 ha1 => ?_
    refine Made.bind' (B.not_holds (ha1 _ (Le.refl _)).1) fun n2 st10 h10 hn2 => ?_
    refine Made.bind' (B.andT_holds ((hn1 _ (h8.trans (h9.trans h10))).1) (hn2 _ (Le.refl _)).1)
      fun a2 st11 h11 ha2 => ?_
    have l6_11 : st6.tab.Le st11.tab := h7.trans (h8.trans (h9.trans (h10.trans h11)))
    refine Made.bind' (B.andT_holds (hr16.1.le l6_11) (ha2 _ (Le.refl _)).1) fun mv st12 h12 hmv => ?_
    have l1_12 : st1.tab.Le st12.tab := h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (l6_11.trans h12)))))
    refine Made.bind' (pastT_made hc inp (hr16.1.le (l6_11.trans h12)) (hr16.2.1.le (l6_11.trans h12))
      (hS.2.1.le (h1.trans l1_12)) (hnw1.1.le l1_12)) fun ps st13 h13 hps => ?_
    have l2_13 : st2.tab.Le st13.tab := h3.trans (h4.trans (h5.trans (h6.trans (l6_11.trans (h12.trans h13)))))
    refine Made.bind' (B.andT_holds ((hacc _ (Le.refl _)).1.le l2_13) ((hoc _ (Le.refl _)).1.le
      (h4.trans (h5.trans (h6.trans (l6_11.trans (h12.trans h13))))))) fun g1 st14 h14 hg1 => ?_
    refine Made.bind' (B.or_holds ((hmv _ (Le.refl _)).1.le (h13.trans h14)) ((hps _ (Le.refl _)).1.le h14))
      fun o st15 h15 ho' => ?_
    refine Made.bind' (B.andT_holds ((hacc _ (Le.refl _)).1.le (l2_13.trans (h14.trans h15))) (ho' _ (Le.refl _)).1)
      fun g2 st16 h16 hg2 => ?_
    have l6_16 : st6.tab.Le st16.tab := l6_11.trans (h12.trans (h13.trans (h14.trans (h15.trans h16))))
    refine Made.bind' (B.andT_holds ((hac _ (Le.refl _)).2.1.le (h6.trans l6_16)) (hr26.2.2.1.le l6_16))
      fun a3 st17 h17 ha3 => ?_
    refine Made.bind' (B.andT_holds ((hr1 _ (Le.refl _)).2.2.1.le (h5.trans (h6.trans (l6_16.trans h17))))
      (ha3 _ (Le.refl _)).1) fun a4 st18 h18 ha4 => ?_
    refine Made.bind' (B.andT_holds ((hoc _ (Le.refl _)).2.1.le
      (h4.trans (h5.trans (h6.trans (l6_16.trans (h17.trans h18)))))) (ha4 _ (Le.refl _)).1)
      fun g3 st19 h19 hg3 => Made.pure' fun X hX => ?_
    have x18 : st18.tab.Le X := h19.trans hX
    have x17 : st17.tab.Le X := h18.trans x18
    have x16 : st16.tab.Le X := h17.trans x17
    have x15 : st15.tab.Le X := h16.trans x16
    have x14 : st14.tab.Le X := h15.trans x15
    have x13 : st13.tab.Le X := h14.trans x14
    have x12 : st12.tab.Le X := h13.trans x13
    have x11 : st11.tab.Le X := h12.trans x12
    have x10 : st10.tab.Le X := h11.trans x11
    have x9 : st9.tab.Le X := h10.trans x10
    have x8 : st8.tab.Le X := h9.trans x9
    have x7 : st7.tab.Le X := h8.trans x8
    have x6 : st6.tab.Le X := h7.trans x7
    have x5 : st5.tab.Le X := h6.trans x6
    have x4 : st4.tab.Le X := h5.trans x5
    have x3 : st3.tab.Le X := h4.trans x4
    have x2 : st2.tab.Le X := h3.trans x3
    have x1 : st1.tab.Le X := h2.trans x2
    refine ⟨(hg1 X x14).1, (hg2 X x16).1, (hg3 X hX).1, fun M s x hx hrel h => ?_,
      fun M hca hcq hcd s x tv hR hx hrel hac' htv => ?_⟩
    · have ha : X.Holds M acc := by
        rcases h with h | h
        · exact (((hg1 X x14).2 M).1 h).1
        · exact (((hg2 X x16).2 M).1 h).1
      exact accepted_of_holds hrel (((hacc X x2).2 M).1 ha) hx
    obtain ⟨fo', hfo', hacm, hdat', hnow', -⟩ := accepted_end hx hrel hac'
    rw [hfo] at hfo'; cases hfo'
    have hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f) := fun f h => by rw [hac'] at h; cases h
    have hnwX : X.den M nw.id = .int (x.nowAfter s.now) := (hnw X x1).2 M s.now x hR.now hx
    have haccH : X.Holds M acc := ((hacc X x2).2 M).2 ⟨fo, hfo, hacm⟩
    have hlift : ∀ {Y : TermTable} {c : Tm .bool}, X0.Le Y → c.Valid X0 → X0.Holds M c → Y.Holds M c :=
      fun hY hv h => (Holds.le hY hv.1).2 h
    have EO := (hoc X x3).2.2 (s, x) M ⟨hlift l02 hfa.1.2.1 hca, hlift l02 hfq.1.2.1 hcq, hlift l02 hfd.1.2.1 hcd,
      hx, hrel, hno, hdat', by rw [hnwX, hnow']⟩ s x hx hrel hno
    have E1 := (hr1 X x4).2.2.2 M (hlift l03 hfd.1.2.1 hcd) s.data tv hR.data htv
    have E2 := (hac X x5).2.2 tv M ⟨hlift l04 hfq.1.2.1 hcq, htv⟩ s x hx hrel hno
    have E3 := (hr2 X x6).2.2.2 M (hlift l05 hfd.1.2.1 hcd) _ tv hdat' htv
    have ehc : X.Holds M g3 ↔ X.Holds M co ∧ X.Holds M c1 ∧ X.Holds M can ∧ X.Holds M c2 := by
      rw [(hg3 X hX).2 M, (ha4 X x18).2 M, (ha3 X x17).2 M]
    rw [ehc, EO.1, E1.1, E2.1, E3.1]
    refine ⟨Iff.rfl, fun ⟨hco, hc1, hcan, hc2⟩ => ⟨?_, ?_⟩⟩
    · rw [(hg1 X x14).2 M, EO.2 ((EO.1).2 hco)]
      simp only [haccH, true_and, DeadlineV.broken, List.any_eq_true]
      refine exists_congr fun ev => and_congr_right fun _ => ?_
      cases deadline.dueTime (step v s x).state.data ev <;> simp [Int.not_le]
    · have E1' := E1.2 ((E1.1).2 hc1)
      have E3' := E3.2 ((E3.1).2 hc2)
      have hmeets : X.Holds M an ↔ deadline.meets tv (step v s x).moment = true := by
        rw [(E2.2 ((E2.1).2 hcan))]
        simp [DeadlineV.meets, Stepped.moment, List.any_eq_true]
      have EP := (hps X x13).2 M s.now x hx hR.now hnwX
      rw [(hg2 X x16).2 M, (ho' X x15).2 M, (hmv X x12).2 M, (ha2 X x11).2 M, (hn1 X x7).2 M, (hn2 X x10).2 M,
        (ha1 X x9).2 M, hmeets]
      simp only [haccH, true_and, DeadlineV.broken]
      cases hdue : deadline.dueTime s.data tv with
      | none =>
        have hnh : ¬ X.Holds M has := fun h => by simpa [hdue] using E1'.1.1 h
        simp only [hnh, false_and, false_or, Bool.false_eq_true, or_false]
        exact iff_false_intro fun h => hnh (EP.1 h)
      | some dv =>
        have hh : X.Holds M has := E1'.1.2 (by simp [hdue])
        have hdD := E1'.2 dv hdue
        rw [EP.2 dv hdD hh, ← hnow']
        simp only [hh, true_and, Bool.not_eq_true', Step.Stays, decide_eq_false_iff_not]
        refine or_congr ?_ Iff.rfl
        cases hdue' : deadline.dueTime (step v s x).state.data tv with
        | none =>
          have hnh' : ¬ X.Holds M has' := fun h => by simpa [hdue'] using E3'.1.1 h
          simp [hnh']
        | some dv' =>
          have hh' : X.Holds M has' := E3'.1.2 (by simp [hdue'])
          have hle' : X.Holds M le ↔ dv' ≤ dv := by
            simp [TermTable.Holds, (hle X x8).2 M, E3'.2 dv' hdue', hdD, Val.toInt, Val.toBool]
          simp [hh', hle', Int.not_le]

end

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}


def trigVar {L : Layout} {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) : Nat :=
  stateWidth v + inp.tys.length

/-- The question with one more variable, of type `ty` and sort `srt`. -/
def TypedScript.addVar (q : TypedScript) (ty : Ty) (srt : SmtSort) : TypedScript :=
  { q with tys := q.tys ++ [ty], vars := q.vars ++ [srt] }

/-- A step's deadline goals, built in a fork of the step's table at the step's state `S` and out `out`: the trigger
variable's well-formedness, the goal that the deadline's functions do not fit there, and the goal that the step breaks
the deadline. -/
def deadlineGoal {lf : LayoutFacts v} {n : Nat} (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (inp : SymInput L v lf n) (S : SymState L v)
    (out : StepOut L v lf inp.stepKind) : B (Tm .bool × Tm .bool × Tm .bool) := do
  let tr : Tm (L.sort v.event) ← B.var _ (trigVar inp)
  let twf ← atomsOf senv.inputs.trigger .wf (pure tr)
  let tm ← kindTimelyT L senv.machines S inp
  let (gOpen, gKeep, c) ← deadlineGoalT L dc.after dc.then_ dc.at_ (deadline.within : Int) senv.tys senv.optMs S inp out tr
  let fits ← instFitsT L senv.tys.data v.machines senv.machines S.data
  let codes ← B.andT dc.after.fits (← B.andT dc.then_.fits dc.at_.fits)
  let fails ← B.andT tm (← B.or (← B.not codes) (← B.andT (← acceptedT out) (← B.not c)))
  let breaks ← B.andT tm (← B.andT codes (← B.andT c (← B.or gOpen (← B.andT fits gKeep))))
  pure (twf, fails, breaks)

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {n : Nat}
open TermTable

/-- What a step's deadline goals built in `X` mean: the trigger's well-formedness check, and for the step of `x` from
`s` the terms relate to, with `tv` the trigger, the first goal holds exactly where the step is timely and the
deadline's functions do not fit, and the second exactly where it is timely, they fit and the step breaks the
deadline. -/
def DeadlineGoalMeans [Runnable v] {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)
    (deadline : DeadlineV T Nat v.data v.event) (inp : SymInput L v lf n) (S : SymState L v)
    (out : StepOut L v lf inp.stepKind) (X : TermTable) (r : Tm .bool × Tm .bool × Tm .bool) : Prop :=
  r.1.Valid X ∧ r.2.1.Valid X ∧ r.2.2.Valid X ∧ WfClaim (L := L) (T := T) v.event (fun M => M.vars (trigVar inp)) X r.1 ∧
  ∀ M s x tv, StateRel X M L lf S s → inp.decode M L hc = some x → out.Rel X M L lf s x (step v s x) →
    RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tv) (M.vars (trigVar inp)) →
    (X.Holds M r.2.1 ↔ (ClockFits L s x ∧ Step.timelyAt s x = true) ∧
      (¬ ((deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧ (deadline.at_.fits L.count).1) ∨
        ((step v s x).outcome = .accepted ∧ ¬ DeadlineAppFits L deadline s x tv))) ∧
    (X.Holds M r.2.2 ↔ (ClockFits L s x ∧ Step.timelyAt s x = true) ∧
      ((deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧ (deadline.at_.fits L.count).1) ∧
      (step v s x).outcome = .accepted ∧ DeadlineAppFits L deadline s x tv ∧
      (deadline.broken s x tv .opensLate = true ∨ (instFitsAt L.count v.machines s.data ∧
        (deadline.broken s x tv .movesLater = true ∨ deadline.broken s x tv .passes = true))))

theorem deadlineGoal_made [Runnable v] {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    {dc : DeadlineCode L senv.tys.data senv.tys.event deadline} (hdc : dc.Ok senv.tab) (inp : SymInput L v lf n)
    {S : SymState L v} {out : StepOut L v lf inp.stepKind} {st : Interning} (h0 : senv.tab.Le st.tab)
    (hS : S.Valid st.tab) (ho : out.Valid st.tab) :
    Made st (deadlineGoal L senv deadline dc inp S out st) (DeadlineGoalMeans hc deadline inp S out) := by
  unfold deadlineGoal
  refine Made.bind' (B.var_made (L.sort v.event) (trigVar inp)) fun tr st1 h1 htr => ?_
  have htr1 := htr _ (Le.refl _)
  refine Made.bind' (atomsOf_made senv.inputs.trigger .wf (pure tr) (wfT_made (L := L) (T := T) v.event
    (w := fun M => M.vars (trigVar inp)) fun st' h' => Made.pure' fun X hX => ⟨htr1.1.le (h'.trans hX),
      fun M => (htr X (h'.trans hX)).2 M⟩)) fun twf st2 h2 htwf => ?_
  have l02 := h0.trans (h1.trans h2)
  refine Made.bind' (kindTimelyT_made hc senv.ok.machines inp l02 (hS.le (h1.trans h2))) fun tm st3 h3 htm => ?_
  have l03 := l02.trans h3
  have l3 : st.tab.Le st3.tab := h1.trans (h2.trans h3)
  refine Made.bind' (deadlineGoalT_made hc deadline senv.tys senv.optMs hdc.1 hdc.2.1 hdc.2.2 l03 (hS.le l3) (ho.le l3)
    (htr1.1.le (h2.trans h3))) fun g st4 h4 hg => ?_
  obtain ⟨gOpen, gKeep, c⟩ := g
  have hg4 := hg _ (Le.refl _)
  have l4 : st.tab.Le st4.tab := l3.trans h4
  refine Made.bind' (instFitsT_made v.data_isStructureFree v.machines senv.machines senv.ok.machines
    (h0.trans l4) (hS.1.le l4)) fun fits st5 h5 hfits => ?_
  have l05 := h0.trans (l4.trans h5)
  refine Made.bind' (B.andT_holds (hdc.2.1.1.2.1.le l05) (hdc.2.2.1.2.1.le l05)) fun a0 st6 h6 ha0 => ?_
  refine Made.bind' (B.andT_holds (hdc.1.1.2.1.le (l05.trans h6)) (ha0 _ (Le.refl _)).1) fun codes st7 h7 hcodes => ?_
  refine Made.bind' (B.not_holds (hcodes _ (Le.refl _)).1) fun nc st8 h8 hnc => ?_
  have l48 : st4.tab.Le st8.tab := h5.trans (h6.trans (h7.trans h8))
  refine Made.bind' (acceptedT_made (ho.le (l4.trans l48))) fun acc st9 h9 hacc => ?_
  refine Made.bind' (B.not_holds (hg4.2.2.1.le (l48.trans h9))) fun ncc st10 h10 hncc => ?_
  refine Made.bind' (B.andT_holds ((hacc _ h10).1) (hncc _ (Le.refl _)).1) fun a1 st11 h11 ha1 => ?_
  refine Made.bind' (B.or_holds ((hnc _ (h9.trans (h10.trans h11))).1) (ha1 _ (Le.refl _)).1) fun o st12 h12 ho' => ?_
  have l3_12 : st3.tab.Le st12.tab := h4.trans (l48.trans (h9.trans (h10.trans (h11.trans h12))))
  refine Made.bind' (B.andT_holds ((htm _ (Le.refl _)).1.le l3_12) (ho' _ (Le.refl _)).1) fun fails st13 h13 hfails => ?_
  have l5_13 : st5.tab.Le st13.tab := h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans h13))))))
  refine Made.bind' (B.andT_holds ((hfits _ (Le.refl _)).1.le l5_13) (hg4.2.1.le (h5.trans l5_13)))
    fun a2 st14 h14 ha2 => ?_
  refine Made.bind' (B.or_holds (hg4.1.le (h5.trans (l5_13.trans h14))) (ha2 _ (Le.refl _)).1) fun o2 st15 h15 ho2 => ?_
  refine Made.bind' (B.andT_holds (hg4.2.2.1.le (h5.trans (l5_13.trans (h14.trans h15)))) (ho2 _ (Le.refl _)).1)
    fun a3 st16 h16 ha3 => ?_
  refine Made.bind' (B.andT_holds ((hcodes _ (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans
    (h14.trans (h15.trans h16))))))))).1) (ha3 _ (Le.refl _)).1) fun a4 st17 h17 ha4 => ?_
  refine Made.bind' (B.andT_holds ((htm _ (Le.refl _)).1.le (l3_12.trans (h13.trans (h14.trans (h15.trans
    (h16.trans h17)))))) (ha4 _ (Le.refl _)).1) fun breaks st18 h18 hbreaks => Made.pure' fun X hX => ?_
  have x17 : st17.tab.Le X := h18.trans hX
  have x16 : st16.tab.Le X := h17.trans x17
  have x15 : st15.tab.Le X := h16.trans x16
  have x14 : st14.tab.Le X := h15.trans x15
  have x13 : st13.tab.Le X := h14.trans x14
  have x12 : st12.tab.Le X := h13.trans x13
  have x11 : st11.tab.Le X := h12.trans x12
  have x10 : st10.tab.Le X := h11.trans x11
  have x9 : st9.tab.Le X := h10.trans x10
  have x8 : st8.tab.Le X := h9.trans x9
  have x7 : st7.tab.Le X := h8.trans x8
  have x6 : st6.tab.Le X := h7.trans x7
  have x5 : st5.tab.Le X := h6.trans x6
  have x4 : st4.tab.Le X := h5.trans x5
  have x3 : st3.tab.Le X := h4.trans x4
  have x2 : st2.tab.Le X := h3.trans x3
  have lX : senv.tab.Le X := h0.trans (h1.trans (h2.trans x2))
  refine ⟨(htwf X x2).1, (hfails X x13).1, (hbreaks X hX).1, htwf X x2, fun M s x tv hR hx hrel htv => ?_⟩
  have hcodesH : X.Holds M codes ↔ (deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧
      (deadline.at_.fits L.count).1 := by
    rw [(hcodes X x7).2 M, (ha0 X x6).2 M, ((hdc.le lX).1.2 M).1, ((hdc.le lX).2.1.2 M).1, ((hdc.le lX).2.2.2 M).1]
  have htmH := (htm X x3).2 M s x hR hx
  have hfitsH := (hfits X x5).2 M s.data hR.data
  have htvX : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tv) (X.den M tr.id) := by
    rw [(htr X (h2.trans x2)).2 M]; exact htv
  have hlow : ∀ {c : Tm .bool}, c.Valid senv.tab → X.Holds M c → senv.tab.Holds M c :=
    fun hv h => (Holds.le lX hv.1).1 h
  have hacc' : X.Holds M acc ↔ (step v s x).outcome = .accepted := by
    refine ⟨fun h => accepted_of_holds hrel (((hacc X x9).2 M).1 h) hx, fun h => ?_⟩
    obtain ⟨fo, hfo, hacm, -⟩ := accepted_end hx hrel h
    exact ((hacc X x9).2 M).2 ⟨fo, hfo, hacm⟩
  have hgacc := (hg X x4).2.2.2.1 M s x hx hrel
  have hfailsH : X.Holds M fails ↔ X.Holds M tm ∧ (¬ X.Holds M codes ∨ (X.Holds M acc ∧ ¬ X.Holds M c)) := by
    rw [(hfails X x13).2 M, (ho' X x12).2 M, (hnc X x8).2 M, (ha1 X x11).2 M, (hncc X x10).2 M]
  have hbreaksH : X.Holds M breaks ↔ X.Holds M tm ∧ X.Holds M codes ∧ X.Holds M c ∧
      (X.Holds M gOpen ∨ (X.Holds M fits ∧ X.Holds M gKeep)) := by
    rw [(hbreaks X hX).2 M, (ha4 X x17).2 M, (ha3 X x16).2 M, (ho2 X x15).2 M, (ha2 X x14).2 M]
  rw [hfailsH, hbreaksH, htmH, hcodesH, hacc', hfitsH]
  by_cases hA : (step v s x).outcome = .accepted
  · by_cases hF : (deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧ (deadline.at_.fits L.count).1
    · have E := (hg X x4).2.2.2.2 M (hlow hdc.1.1.2.1 (((hdc.le lX).1.2 M).1.2 hF.1))
        (hlow hdc.2.1.1.2.1 (((hdc.le lX).2.1.2 M).1.2 hF.2.1)) (hlow hdc.2.2.1.2.1 (((hdc.le lX).2.2.2 M).1.2 hF.2.2))
        s x tv hR hx hrel hA htvX
      rw [E.1]
      refine ⟨by simp [hA, hF], ?_⟩
      constructor
      · rintro ⟨ht, -, hc', hg'⟩
        have E2 := E.2 (E.1.2 hc')
        refine ⟨ht, hF, hA, hc', ?_⟩
        rcases hg' with h | ⟨hf, h⟩
        · exact .inl (E2.1.1 h)
        · exact .inr ⟨hf, E2.2.1 h⟩
      · rintro ⟨ht, -, -, hc', hb⟩
        have E2 := E.2 (E.1.2 hc')
        refine ⟨ht, hF, hc', ?_⟩
        rcases hb with h | ⟨hf, h⟩
        · exact .inl (E2.1.2 h)
        · exact .inr ⟨hf, E2.2.2 h⟩
    · constructor
      · exact ⟨fun ⟨ht, _⟩ => ⟨ht, .inl hF⟩, fun ⟨ht, _⟩ => ⟨ht, .inl hF⟩⟩
      · exact ⟨fun ⟨_, hf, _⟩ => absurd hf hF, fun ⟨_, hf, _⟩ => absurd hf hF⟩
  · constructor
    · simp only [hA, false_and, or_false]
    · refine ⟨fun ⟨_, _, _, h⟩ => absurd (hgacc (h.imp id (·.2))) hA, fun ⟨_, _, hA', _⟩ => absurd hA' hA⟩

end

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

/-- A step's deadline goals, built in a fork of the step's table. -/
def deadlineGoals [Runnable v] {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (deadline : DeadlineV T Nat v.data v.event) (dc : DeadlineCode L senv.tys.data senv.tys.event deadline)
    (inp : SymInput L v lf senv.nT) (a : StepAsk L v lf inp.stepKind) : (Tm .bool × Tm .bool × Tm .bool) × Interning :=
  a.goal (deadlineGoal L senv deadline dc inp a.S a.t.out)

theorem deadlineGoals_made [Runnable v] {lf : LayoutFacts v} (chk : Checked P v) (coded : StateCoded L lf)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    {dc : DeadlineCode L senv.tys.data senv.tys.event deadline} (hdc : dc.Ok senv.tab) (inp : SymInput L v lf senv.nT)
    (a : StepAsk L v lf inp.stepKind) (ha : stepAsk L P v senv chk coded inp = a) :
    a.kind.tab.Le (deadlineGoals L senv deadline dc inp a).2.tab ∧
      DeadlineGoalMeans chk.callerStructureFree deadline inp a.S a.t.out (deadlineGoals L senv deadline dc inp a).2.tab
        (deadlineGoals L senv deadline dc inp a).1 := by
  subst ha
  exact (stepAsk L P v senv chk coded inp).goal_made fun _ h => deadlineGoal_made chk.callerStructureFree senv
    deadline hdc inp ((stepAsk_le L P v senv chk coded inp).trans h)
    ((stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)).vars.1.le h)
    ((stepAsk L P v senv chk coded inp).valid.le h)

/-- The two deadline questions of a step's goals `r` (the trigger's well-formedness, the failing goal, the breaking
goal) built in a fork of the step's table, each after the step's targets' prefix and the well-formedness and with the
trigger's variable, of sort `srt`, added. -/
def StepAsk.deadlineAsks {lf : LayoutFacts v} {k : StepKind} (a : StepAsk L v lf k)
    (r : (Tm .bool × Tm .bool × Tm .bool) × Interning) (hle : a.kind.tab.Le r.2.tab) (h1 : r.1.1.Valid r.2.tab)
    (h2 : r.1.2.1.Valid r.2.tab) (h3 : r.1.2.2.Valid r.2.tab) (srt : SmtSort) : TypedScript × TypedScript :=
  ((a.askWith [r.1.1] (r.1.2.1, r.2) hle fun x hx => by
      rw [List.singleton_append, List.mem_cons, List.mem_singleton] at hx
      rcases hx with h | h <;> rw [h]
      · exact h1
      · exact h2).addVar v.event srt,
    (a.askWith [r.1.1] (r.1.2.2, r.2) hle fun x hx => by
      rw [List.singleton_append, List.mem_cons, List.mem_singleton] at hx
      rcases hx with h | h <;> rw [h]
      · exact h1
      · exact h3).addVar v.event srt)

/-- A step's deadline questions (`StepAsk.deadlineAsks`) about its goals (`deadlineGoals`): whether the deadline's
functions fail to fit, and whether the step breaks the deadline. -/
def deadlineQuestions [Runnable v] {lf : LayoutFacts v} (chk : Checked P v) (coded : StateCoded L lf)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (hdc : dc.Ok senv.tab) (inp : SymInput L v lf senv.nT)
    (a : StepAsk L v lf inp.stepKind) (ha : stepAsk L P v senv chk coded inp = a) : TypedScript × TypedScript :=
  have h := deadlineGoals_made L chk coded senv deadline hdc inp a ha
  a.deadlineAsks L (deadlineGoals L senv deadline dc inp a) h.1 h.2.1 h.2.2.1 h.2.2.2.1 senv.inputs.trigger.sort

/-- The questions built after any copy of the step's ask are those built after the ask itself. -/
theorem deadlineQuestions_ask [Runnable v] {lf : LayoutFacts v} (chk : Checked P v) (coded : StateCoded L lf)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (hdc : dc.Ok senv.tab) (inp : SymInput L v lf senv.nT)
    (a : StepAsk L v lf inp.stepKind) (ha : stepAsk L P v senv chk coded inp = a) :
    deadlineQuestions L chk coded senv deadline dc hdc inp a ha = deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl := by
  subst ha; rfl

/-- Adding the trigger's variable keeps the question's terms. -/
theorem addVar_trees (q : TypedScript) (ty : Ty) (srt : SmtSort) :
    (q.addVar ty srt).context = q.context ∧ (q.addVar ty srt).asserts = q.asserts := ⟨rfl, rfl⟩

end
end Tazuna.Smt
