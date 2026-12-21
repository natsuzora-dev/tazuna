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

/-- What a predicate's call on the event `ev`, read in `X`, means for each `i` where `G i` holds of the table and
model: its condition is exact for `F i` at the event `ev` relates to and, where it holds, its result is `p i`'s there. -/
def PredHolds {I : Type} (G : I → TermTable → SolverModel → Prop) (p : I → v.event.den0 T → Bool)
    (F : I → v.event.den0 T → Prop) (X : TermTable) (ev : Tm (L.sort v.event)) (r : Tm .bool × Tm .bool) : Prop :=
  ∀ i M, G i X M → ∀ x, RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree x) (X.den M ev.id) →
    (X.Holds M r.2 ↔ F i x) ∧ (X.Holds M r.2 → (X.Holds M r.1 ↔ p i x = true))

/-- A predicate's call on the event `ev`, built in `X`: valid there, and meaning `p` and `F` (`PredHolds`). -/
def PredMeans {I : Type} (G : I → TermTable → SolverModel → Prop) (p : I → v.event.den0 T → Bool)
    (F : I → v.event.den0 T → Prop) (X : TermTable) (ev : Tm (L.sort v.event)) (r : Tm .bool × Tm .bool) : Prop :=
  r.1.Valid X ∧ r.2.Valid X ∧ PredHolds G p F X ev r

/-- A predicate builder whose call on every event built after `X0` means `p` and `F` (`PredMeans`). -/
def PredSpec {I : Type} (G : I → TermTable → SolverModel → Prop) (p : I → v.event.den0 T → Bool)
    (F : I → v.event.den0 T → Prop) (X0 : TermTable) (pred : Tm (L.sort v.event) → B (Tm .bool × Tm .bool)) : Prop :=
  ∀ {st : TermTable} {ev : Tm (L.sort v.event)}, X0.Le st → ev.Valid st →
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
  have hxc : Smt.Rel (T := T) M L st v.event (Ty.up _ v.event_isStructureFree x) (Code.ofSorted v.event ev he) :=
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
  have htc : Smt.Rel (T := T) M L st v.event (Ty.up _ v.event_isStructureFree tv) (Code.ofSorted v.event tr he) :=
    (rel_ofSorted _).2 ⟨htr.le hX, by rw [← den_le (hm.le.trans hX') M (htr.le hX).1]; exact ht⟩
  have hxc : Smt.Rel (T := T) M L st v.event (Ty.up _ v.event_isStructureFree x) (Code.ofSorted v.event ev he) :=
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

theorem events_nil {lf : LayoutFacts v} [Runnable v] {X : TermTable} {M : SolverModel}
    {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) (h : ∀ fo, out.finish? = some fo → ¬ out.Reached X M) :
    (step v s x).events = [] := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨fo, hfo, hre⟩ := (rel_end hx hrel hno).2 (.inl hne)
  exact h fo hfo hre

end



section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

def deadlineT (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    (fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))) (data : Tm (L.sort v.data))
    (tr : Tm (L.sort v.event)) : B (Tm .bool × Tm .int × Tm .bool) := do
  let (o, c) ← fd.callOpen (Code.ofSorted v.data data tys.data, Code.ofSorted v.event tr tys.event, ())
  let (has, dl) ← B.caseK (s := .int) O.d 0 0 (O.view o)
  pure (has, dl, c)

def SymInput.nowAfter {L : Layout} {lf : LayoutFacts v} {n : Nat} (S : SymState L v) : SymInput L v lf n → B (Tm .int)
  | .clock advance => do B.add S.now (← B.var _ advance)
  | _ => pure S.now

/-- Whether a clock step moves time from `now` to `now'` past the due time `d` the flag `has` says there is. -/
def pastT {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) (has : Tm .bool) (d now now' : Tm .int) :
    B (Tm .bool) :=
  match inp with
  | .clock _ => do B.andT has (← B.andT (← B.lt d now') (← B.not (← B.eq now' now)))
  | _ => ff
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
    (inp : SymInput L v lf n) {st : TermTable} (h0 : X0.Le st) (hS : S.Valid st) :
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
    have x5 : st5.Le X := m.le.trans hX
    have x4 : st4.Le X := h5.trans x5
    have x3 : st3.Le X := h4.trans x4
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
    {data : Tm (L.sort v.data)} {tr : Tm (L.sort v.event)} {st : TermTable} (h0 : X0.Le st)
    (hdv : data.Valid st) (htv : tr.Valid st) :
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
  have x1 : st1.Le X := h2.trans hX
  refine ⟨hg.1.1, hg.1.2, ho1.2.1.le x1, fun M hf dat ev hdat hev => ?_⟩
  have hargs : (Ty.tuple [v.data, v.event]).isStructureFree T = true := deadline.at_.args_isStructureFree
  have lX : st.Le X := h1.trans x1
  have hdc : Smt.Rel (T := T) M L st v.data (Ty.up _ v.data_isStructureFree dat) (Code.ofSorted v.data data tys.data) :=
    (rel_ofSorted _).2 ⟨hdv, by rw [← den_le lX M hdv.1]; exact hdat⟩
  have hec : Smt.Rel (T := T) M L st v.event (Ty.up _ v.event_isStructureFree ev) (Code.ofSorted v.event tr tys.event) :=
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

theorem SymInput.nowAfter_made {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true) {S : SymState L v}
    (inp : SymInput L v lf n) {st : TermTable} (hS : S.now.Valid st) :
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

theorem pastT_made {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true) (inp : SymInput L v lf n)
    {has : Tm .bool} {d now now' : Tm .int} {st : TermTable} (hh : has.Valid st) (hd : d.Valid st)
    (hn : now.Valid st) (hn' : now'.Valid st) :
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
    have x4 : st4.Le X := m.le.trans hX
    have x3 : st3.Le X := h4.trans x4
    have x2 : st2.Le X := h3.trans x3
    have x1 : st1.Le X := h2.trans x2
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

end

section
variable {L : Layout} {v : ServiceV T}

/-- What a step's events are tested with: the deadline's `then_` after the trigger `tr`, or whether the event opens
the deadline late at the step's end data `data` and time `now`. -/
inductive HitPred (L : Layout) (v : ServiceV T) (t : TermTable) where
  | same (tr : TmIn t (L.sort v.event))
  | lateOpen (data : TmIn t (L.sort v.data)) (now : TmIn t .int)

/-- How deep a predicate's build nests: `lateOpen` tests the step's events with `same` at each event. -/
@[simp] def HitPred.depth {t : TermTable} : HitPred L v t → Nat
  | .same _ => 0
  | .lateOpen .. => 1

variable {deadline : DeadlineV T Nat v.data v.event} (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
  {dc : DeadlineCode L tys.data tys.event deadline} {lf : LayoutFacts v} {k : StepKind} {t0 : TermTable}
  (hdc : dc.Ok t0) (o : StepOutIn L v lf k t0)

/-- The deadline's `then_` at the trigger `tr` and the event `ev`. -/
def samePredT {tp : TermTable} (htp : t0.Le tp) (tr : TmIn tp (L.sort v.event)) {u : TermTable} (hp : tp.Le u)
    (ev : TmIn u (L.sort v.event)) : Grown u fun w => TmIn w .bool × TmIn w .bool :=
  (B.grown (pred2T tys.event dc.then_ tr.tm ev.tm)
    (pred2T_spec deadline (hdc.2.1.le htp) tys.event tr.valid hp ev.valid)).bind fun _ r =>
  .pure (⟨r.val.1.id, (r.holds _ (.refl _)).1⟩, ⟨r.val.2.id, (r.holds _ (.refl _)).2.1⟩)

-- One block, not strata by depth: `lateOpen`'s stratum would need its own `slotHitsT` and `kindHitsT` beside the
-- `same` ones, two builders of one claim, or would take the predicate's builder as a closure.
mutual

/-- What the predicate `p` builds at the event `ev`. -/
def HitPred.build {tp : TermTable} (htp : t0.Le tp) (p : HitPred L v tp) {u : TermTable} (hp : tp.Le u)
    (ev : TmIn u (L.sort v.event)) : Grown u fun w => TmIn w .bool × TmIn w .bool :=
  match p with
  | .same tr => samePredT tys hdc htp tr hp ev
  | .lateOpen data now => lateOpenAt htp data now hp ev
termination_by (p.depth, 1, 0)

/-- Whether the slots `S` hold an event `p` holds of, and whether `p`'s condition holds at each event they hold. -/
def slotHitsT {tp : TermTable} (htp : t0.Le tp) (p : HitPred L v tp) {u : TermTable} (hp : tp.Le u)
    (S : List (Slot [L.sort v.event])) (hS : SlotsValid u S) : Grown u fun w => TmIn w .bool × TmIn w .bool :=
  match S, hS with
  | [], _ => (G.lit false).bind fun _ f => (G.lit true).bind fun h2 c => .pure (f.lift h2, c)
  | (f, x, ()) :: S', hS =>
    have hf := (slotsValid_cons.1 hS).1
    (p.build htp hp ⟨x.id, hf.2.1⟩).bind fun h1 tc =>
    (slotHitsT htp p (hp.trans h1) S' ((slotsValid_cons.1 hS).2.le h1)).bind fun h2 hk =>
    (G.andT ⟨f.id, hf.1.le (h1.trans h2)⟩ (tc.1.lift h2)).bind fun h3 ft =>
    (G.or ft (hk.1.lift h3)).bind fun h4 o1 =>
    (G.not ⟨f.id, hf.1.le (h1.trans (h2.trans (h3.trans h4)))⟩).bind fun h5 nf =>
    (G.or nf (tc.2.lift (h2.trans (h3.trans (h4.trans h5))))).bind fun h6 o2 =>
    (G.andT o2 (hk.2.lift (h3.trans (h4.trans (h5.trans h6))))).bind fun h7 o3 =>
    .pure (o1.lift (h5.trans (h6.trans h7)), o3)
termination_by (p.depth, 2, S.length)

/-- Whether the step got past its admission and emits an event `p` holds of, and whether `p`'s condition holds at
each event it emits. -/
def kindHitsT {tp : TermTable} (htp : t0.Le tp) (p : HitPred L v tp) {u : TermTable} (hp : tp.Le u) :
    Grown u fun w => TmIn w .bool × TmIn w .bool :=
  match h : o.val.finish? with
  | some fo =>
    (slotHitsT htp p hp fo.events ((StepOut.finish?_valid o.valid h).2.2.1.le (htp.trans hp))).bind fun h1 hc =>
    (StepOutIn.reached ⟨o.val, o.valid.le (htp.trans (hp.trans h1))⟩).bind fun h2 r =>
    (G.andT r (hc.1.lift h2)).bind fun h3 a =>
    (G.not (r.lift h3)).bind fun h4 nr =>
    (G.or nr (hc.2.lift (h2.trans (h3.trans h4)))).bind fun h5 b =>
    .pure (a.lift (h4.trans h5), b)
  | none => (G.lit false).bind fun _ f => (G.lit true).bind fun h2 c => .pure (f.lift h2, c)
termination_by (p.depth, 3, 0)

/-- Whether the event `ev` opens the deadline late at the step's end data `data` and time `now`: it opens the
deadline, no event of the step meets it, and its due time is not within the deadline from `now`. -/
def lateOpenAt {tp : TermTable} (htp : t0.Le tp) (data : TmIn tp (L.sort v.data)) (now : TmIn tp .int) {u : TermTable}
    (hp : tp.Le u) (ev : TmIn u (L.sort v.event)) : Grown u fun w => TmIn w .bool × TmIn w .bool :=
  (B.grown (predT tys.event dc.after ev.tm)
    (predT_spec deadline (hdc.1.le (htp.trans hp)) tys.event (.refl _) ev.valid)).bind fun h1 oc =>
  (kindHitsT (htp.trans hp) (.same ev) h1).bind fun h2 ac =>
  (B.grown (deadlineT L tys O dc.at_ data.tm ev.tm)
    (deadlineT_made deadline tys O (hdc.2.2.le (htp.trans (hp.trans (h1.trans h2)))) (.refl _)
      (data.valid.le (hp.trans (h1.trans h2))) (ev.valid.le (h1.trans h2)))).bind fun h3 hd =>
  (G.int (deadline.within : Int)).bind fun h4 w =>
  (G.add (now.lift (hp.trans (h1.trans (h2.trans (h3.trans h4))))) w).bind fun h5 tm =>
  (G.le ⟨hd.val.2.1.id, (hd.holds _ (h4.trans h5)).2.1⟩ tm).bind fun h6 le =>
  (G.andT ⟨hd.val.1.id, (hd.holds _ (h4.trans (h5.trans h6))).1⟩ le).bind fun h7 a1 =>
  (G.not a1).bind fun h8 late =>
  (G.not (ac.1.lift (by le_chain))).bind fun h9 na =>
  (G.andT na (late.lift h9)).bind fun h10 a2 =>
  (G.andT ⟨oc.val.1.id, (oc.holds _ (by le_chain)).1⟩ a2).bind fun h11 r1 =>
  (G.andT (ac.2.lift (by le_chain)) ⟨hd.val.2.2.id, (hd.holds _ (by le_chain)).2.2.1⟩).bind fun h12 a3 =>
  (G.andT ⟨oc.val.2.id, (oc.holds _ (by le_chain)).2.1⟩ a3).bind fun h13 r2 =>
  .pure (r1.lift (h12.trans h13), r2)
termination_by (1, 0, 0)

end

/-- Whether the step is accepted: it got past its admission and its finish is ok. -/
def acceptedT {t : TermTable} (o : StepOutIn L v lf k t) : Grown t (TmIn · .bool) :=
  match h : o.val.finish? with
  | some fo =>
    o.reached.bind fun h1 r =>
    (B.grown fo.ok (FinishOut.ok_made ((StepOut.finish?_valid o.valid h).le h1))).bind fun h2 c =>
    G.andT (r.lift h2) ⟨c.val.id, (c.holds _ (.refl _)).1⟩
  | none => G.lit false

/-- A step's deadline goals: whether it opens the deadline late, whether it moves the trigger `tr`'s due time later
or passes it, and the deadline's functions' fitting conditions at the step. -/
def deadlineGoalT (hc : v.caller.isStructureFree T = true) {n : Nat} (inp : SymInput L v lf n) (S : SymState L v)
    (hS : S.Valid t0) (tr : TmIn t0 (L.sort v.event)) :
    Grown t0 fun w => TmIn w .bool × TmIn w .bool × TmIn w .bool :=
  match h : o.val.finish? with
  | none => (G.lit false).bind fun _ f1 => (G.lit false).bind fun h2 f2 => (G.lit true).bind fun h3 c =>
    .pure (f1.lift (h2.trans h3), f2.lift h3, c)
  | some fo =>
    have hfv := StepOut.finish?_valid o.valid h
    (B.grown (inp.nowAfter S) (SymInput.nowAfter_made hc inp hS.2.1)).bind fun h1 nw =>
    (acceptedT ⟨o.val, o.valid.le h1⟩).bind fun h2 acc =>
    (kindHitsT tys O hdc o h1 (.lateOpen ⟨fo.settle.terms.done.data.id, hfv.1.2.2.2.1.1.le h1⟩
      ⟨nw.val.id, (nw.holds _ (.refl _)).1⟩) h2).bind fun h3 oc =>
    (B.grown (deadlineT L tys O dc.at_ S.data tr.tm)
      (deadlineT_made deadline tys O (hdc.2.2.le (by le_chain)) (.refl _) (hS.1.le (by le_chain))
        (tr.valid.le (by le_chain)))).bind fun h4 r1 =>
    (kindHitsT tys O hdc o (.refl _) (.same tr) (by le_chain)).bind fun h5 ac =>
    (B.grown (deadlineT L tys O dc.at_ fo.settle.terms.done.data tr.tm)
      (deadlineT_made deadline tys O (hdc.2.2.le (by le_chain)) (.refl _) (hfv.1.2.2.2.1.1.le (by le_chain))
        (tr.valid.le (by le_chain)))).bind fun h6 r2 =>
    (G.not (ac.1.lift h6)).bind fun h7 n1 =>
    (G.le ⟨r2.val.2.1.id, (r2.holds _ h7).2.1⟩ ⟨r1.val.2.1.id, (r1.holds _ (by le_chain)).2.1⟩).bind fun h8 le =>
    (G.andT ⟨r2.val.1.id, (r2.holds _ (by le_chain)).1⟩ le).bind fun h9 a1 =>
    (G.not a1).bind fun h10 n2 =>
    (G.andT (n1.lift (by le_chain)) n2).bind fun h11 a2 =>
    (G.andT ⟨r1.val.1.id, (r1.holds _ (by le_chain)).1⟩ a2).bind fun h12 mv =>
    (B.grown (pastT L inp r1.val.1 r1.val.2.1 S.now nw.val)
      (pastT_made hc inp (r1.holds _ (by le_chain)).1 (r1.holds _ (by le_chain)).2.1 (hS.2.1.le (by le_chain))
        (nw.holds _ (by le_chain)).1)).bind fun h13 ps =>
    (G.andT (acc.lift (by le_chain)) (oc.1.lift (by le_chain))).bind fun h14 g1 =>
    (G.or (mv.lift (by le_chain)) ⟨ps.val.id, (ps.holds _ h14).1⟩).bind fun h15 o2 =>
    (G.andT (acc.lift (by le_chain)) o2).bind fun h16 g2 =>
    (G.andT (ac.2.lift (by le_chain)) ⟨r2.val.2.2.id, (r2.holds _ (by le_chain)).2.2.1⟩).bind fun h17 a3 =>
    (G.andT ⟨r1.val.2.2.id, (r1.holds _ (by le_chain)).2.2.1⟩ a3).bind fun h18 a4 =>
    (G.andT (oc.2.lift (by le_chain)) a4).bind fun h19 g3 =>
    .pure (g1.lift (by le_chain), g2.lift (by le_chain), g3)

end

section
variable {L : Layout} {v : ServiceV T} {n : Nat}
  {deadline : DeadlineV T Nat v.data v.event} (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
  {dc : DeadlineCode L tys.data tys.event deadline} {lf : LayoutFacts v} {t0 : TermTable} (hdc : dc.Ok t0)
open TermTable

/-- What `p` builds at each event built after its table means `pf` and `F` where `G` holds (`PredHolds`). -/
def HitSpec {k : StepKind} (o : StepOutIn L v lf k t0) {tp : TermTable} (htp : t0.Le tp) (p : HitPred L v tp)
    {I : Type} (G : I → TermTable → SolverModel → Prop) (pf : I → v.event.den0 T → Bool)
    (F : I → v.event.den0 T → Prop) : Prop :=
  ∀ {u : TermTable} (hp : tp.Le u) (ev : TmIn u (L.sort v.event)),
    (p.build tys O hdc o htp hp ev).Keeps fun X r => PredHolds G pf F X ev.tm (r.1.tm, r.2.tm)

theorem samePredT_spec {k : StepKind} (o : StepOutIn L v lf k t0) {tp : TermTable} (htp : t0.Le tp)
    (tr : TmIn tp (L.sort v.event)) :
    HitSpec tys O hdc o htp (.same tr) (fun tv X M => tp.Holds M dc.then_.fits ∧
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tv) (X.den M tr.id))
      (fun tv x => Ty.toBool (deadline.then_.fn (tv, x, ()))) (fun tv x => deadline.then_.appFits L.count (tv, x, ())) := by
  intro u hp ev
  rw [HitPred.build]
  unfold samePredT
  exact Grown.Keeps.bind (B.grown_keeps _ _) fun _ r hr X hX => (hr X hX).2.2

/-- The slots `S`: where `G` holds, the condition is exact for `F` at each event the slots hold and, where it holds,
the result is whether `pf` holds of one. -/
theorem slotHitsT_keeps {k : StepKind} (o : StepOutIn L v lf k t0) {tp : TermTable} (htp : t0.Le tp)
    (p : HitPred L v tp) {I : Type} {Gp : I → TermTable → SolverModel → Prop} {pf : I → v.event.den0 T → Bool}
    {F : I → v.event.den0 T → Prop} (hpd : HitSpec tys O hdc o htp p Gp pf F) :
    {u : TermTable} → (hp : tp.Le u) → (S : List (Slot [L.sort v.event])) → (hS : SlotsValid u S) →
    (slotHitsT tys O hdc o htp p hp S hS).Keeps fun X r => ∀ i M, Gp i X M → ∀ evs, EventsRel X M L S evs →
      (X.Holds M r.2.tm ↔ ∀ ev ∈ evs, F i ev) ∧ (X.Holds M r.2.tm → (X.Holds M r.1.tm ↔ ∃ ev ∈ evs, pf i ev = true))
  | _, hp, [], hS => by
    unfold slotHitsT
    refine Grown.Keeps.bind (G.lit_holds false) fun h1 f hf => ?_
    refine Grown.Keeps.bind (G.lit_holds true) fun h2 c hc X hX i M _ evs ⟨sv, hsv, he⟩ => ?_
    dsimp only [Grown.pure, TmIn.lift_tm]
    cases sv with
    | cons _ _ => exact hsv.elim
    | nil =>
      have : evs = [] := by
        cases evs with
        | nil => rfl
        | cons _ _ => simp [Holds2, occupied, Forall2] at he
      subst this
      simp [hc X hX M, hf X (h2.trans hX) M]
  | _, hp, (f, a, ()) :: S, hS => by
    unfold slotHitsT
    refine Grown.Keeps.bind (hpd hp _) fun h1 tc htc => ?_
    refine Grown.Keeps.bind (slotHitsT_keeps o htp p hpd _ S _) fun h2 hk hhk => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h3 ft hft => ?_
    refine Grown.Keeps.bind (G.or_holds _ _) fun h4 o1 ho1 => ?_
    refine Grown.Keeps.bind (G.not_holds _) fun h5 nf hnf => ?_
    refine Grown.Keeps.bind (G.or_holds _ _) fun h6 o2 ho2 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h7 o3 ho3 X hX i M hG evs ⟨sv, hsv, he⟩ => ?_
    dsimp only [Grown.pure, TmIn.lift_tm]
    have x6 := h7.trans hX
    have x5 := h6.trans x6
    have x4 := h5.trans x5
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    have x1 := h2.trans x2
    obtain ⟨⟨b, vs⟩, sv, rfl⟩ : ∃ q sv', sv = q :: sv' := by
      cases sv with
      | nil => exact hsv.elim
      | cons q sv' => exact ⟨q, sv', rfl⟩
    obtain ⟨hf, hx, hS'⟩ := hsv
    have hfb : X.Holds M f ↔ b = true := by simp [TermTable.Holds, hf, Val.toBool]
    have ehc : X.Holds M o3.tm ↔ (¬ X.Holds M f ∨ X.Holds M tc.2.tm) ∧ X.Holds M hk.2.tm := by
      simp only [ho3 X hX M, ho2 X x6 M, hnf X x5 M, TmIn.tm_mk, TmIn.lift_tm]
    have ehh : X.Holds M o1.tm ↔ (X.Holds M f ∧ X.Holds M tc.1.tm) ∨ X.Holds M hk.1.tm := by
      simp only [ho1 X x4 M, hft X x3 M, TmIn.tm_mk, TmIn.lift_tm]
    rw [ehc, ehh, hfb]
    cases b with
    | false =>
      have ih := hhk X x2 i M hG evs ⟨sv, hS', by simpa [Holds2, occupied] using he⟩
      simpa using ih
    | true =>
      simp only [Holds2, occupied, ite_true, List.filterMap_cons] at he
      match evs, he with
      | ev :: evs', ⟨⟨z, hz, hr⟩, he'⟩ =>
        have ih := hhk X x2 i M hG evs' ⟨sv, hS', he'⟩
        simp only [SlotItems.dens] at hx
        subst hx
        simp only [List.cons.injEq, and_true] at hz
        subst hz
        have e1 := htc X x1 i M hG ev hr
        simp only [not_true_eq_false, false_or, true_and, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
        rw [e1.1, ih.1]
        refine ⟨Iff.rfl, fun ⟨hc, hk⟩ => ?_⟩
        rw [e1.2 ((e1.1).2 hc), ih.2 ((ih.1).2 hk)]

/-- A step's events: where `G` holds and the step does not fault, the condition is exact for `F` at each event the
step emits and, where it holds, the result is whether `pf` holds of one. -/
theorem kindHitsT_keeps [Runnable v] {inp : SymInput L v lf n} (o : StepOutIn L v lf inp.stepKind t0)
    (hc : v.caller.isStructureFree T = true) {tp : TermTable} (htp : t0.Le tp) (p : HitPred L v tp) {I : Type}
    {Gp : I → TermTable → SolverModel → Prop} {pf : I → v.event.den0 T → Bool} {F : I → v.event.den0 T → Prop}
    (hpd : HitSpec tys O hdc o htp p Gp pf F) {u : TermTable} (hp : tp.Le u) :
    (kindHitsT tys O hdc o htp p hp).Keeps fun X r => ∀ i M, Gp i X M → ∀ s x,
      inp.decode M L hc = some x → o.val.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
      (X.Holds M r.2.tm ↔ ∀ ev ∈ (step v s x).events, F i ev) ∧
      (X.Holds M r.2.tm → (X.Holds M r.1.tm ↔ ∃ ev ∈ (step v s x).events, pf i ev = true)) := by
  rw [kindHitsT]
  split
  · rename_i fo hfo
    refine Grown.Keeps.bind (slotHitsT_keeps tys O hdc o htp p hpd _ _ _) fun h1 hcs hhc => ?_
    refine Grown.Keeps.bind (StepOutIn.reached_keeps _) fun h2 r hr => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h3 a ha => ?_
    refine Grown.Keeps.bind (G.not_holds _) fun h4 nr hnr => ?_
    refine Grown.Keeps.bind (G.or_holds _ _) fun h5 b hb X hX i M hG s x hx hrel hno => ?_
    dsimp only [Grown.pure, TmIn.lift_tm]
    have x4 := h5.trans hX
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    simp only [hb X hX M, hnr X x4 M, ha X x3 M, TmIn.lift_tm, hr X x2 M]
    by_cases hre : o.val.Reached X M
    · obtain ⟨s0, a, hae, -, hf⟩ := (rel_end hx hrel hno).1 fo hfo hre
      obtain ⟨evs, hevs, hE⟩ := finished_events hf hno
      rw [hevs, hae, List.nil_append]
      have e := hhc X (h2.trans x2) i M hG evs hE
      simpa [hre] using e
    · have hnil := events_nil hx hrel hno fun fo' hfo' => by rw [hfo] at hfo'; cases hfo'; exact hre
      rw [hnil]
      simp [hre]
  · rename_i hfo
    refine Grown.Keeps.bind (G.lit_holds false) fun h1 f hf => ?_
    refine Grown.Keeps.bind (G.lit_holds true) fun h2 c hc' X hX i M _ s x hx hrel hno => ?_
    dsimp only [Grown.pure, TmIn.lift_tm]
    have hnil := events_nil hx hrel hno fun fo' hfo' => by rw [hfo] at hfo'; cases hfo'
    rw [hnil]
    simp [hc' X hX M, hf X (h2.trans hX) M]

/-- Whether the step's events open the deadline late: where the deadline's functions' closures fit and the step of
`x` from `s` is the step the terms relate to, with `data` and `now` its end's data and time, the condition is exact
for the deadline's functions fitting at the event and, where it holds, the flag is whether the event opens the
deadline late. -/
theorem lateOpenAt_spec [Runnable v] {inp : SymInput L v lf n} (o : StepOutIn L v lf inp.stepKind t0)
    (hc : v.caller.isStructureFree T = true) {tp : TermTable} (htp : t0.Le tp) (data : TmIn tp (L.sort v.data))
    (now : TmIn tp .int) :
    HitSpec tys O hdc o htp (.lateOpen data now) (I := State v × Input v)
      (fun i X M => tp.Holds M dc.after.fits ∧ tp.Holds M dc.then_.fits ∧ tp.Holds M dc.at_.fits ∧
        inp.decode M L hc = some i.2 ∧ o.val.Rel X M L lf i.1 i.2 (step v i.1 i.2) ∧
        (∀ f, (step v i.1 i.2).outcome ≠ .halted (.fault f)) ∧
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (step v i.1 i.2).state.data) (X.den M data.id) ∧
        X.den M now.id = .int (step v i.1 i.2).state.now)
      (fun i ev => deadline.opens ev && !deadline.meets ev (step v i.1 i.2).moment &&
        !(match deadline.dueTime (step v i.1 i.2).state.data ev with
          | some dl => decide (dl ≤ (step v i.1 i.2).state.now + (deadline.within : Int))
          | none => false))
      (fun i ev => deadline.after.appFits L.count (ev, ()) ∧
        (∀ ev' ∈ (step v i.1 i.2).events, deadline.then_.appFits L.count (ev, ev', ())) ∧
        deadline.at_.appFits L.count ((step v i.1 i.2).state.data, ev, ())) := by
  intro u hp ev
  rw [HitPred.build]
  unfold lateOpenAt
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 oc hoc => ?_
  refine Grown.Keeps.bind (kindHitsT_keeps tys O hdc o hc (htp.trans hp) (.same ev)
    (samePredT_spec tys O hdc o (htp.trans hp) ev) h1) fun h2 ac hac => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h3 hd hhd => ?_
  refine Grown.Keeps.bind (G.int_keeps _) fun h4 w hw => ?_
  refine Grown.Keeps.bind (G.add_keeps _ _) fun h5 tm htm => ?_
  refine Grown.Keeps.bind (G.le_keeps _ _) fun h6 le hle => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h7 a1 ha1 => ?_
  refine Grown.Keeps.bind (G.not_holds _) fun h8 late hlate => ?_
  refine Grown.Keeps.bind (G.not_holds _) fun h9 na hna => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h10 a2 ha2 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h11 r1 hr1 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h12 a3 ha3 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h13 r2 hr2 X hX => ?_
  dsimp only [Grown.pure, TmIn.lift_tm]
  have x12 := h13.trans hX
  have x11 := h12.trans x12
  have x10 := h11.trans x11
  have x9 := h10.trans x10
  have x8 := h9.trans x9
  have x7 := h8.trans x8
  have x6 := h7.trans x7
  have x5 := h6.trans x6
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  have x1 := h2.trans x2
  rintro ⟨s, x⟩ M ⟨hca, hcq, hcd, hx, hrel, hno, hdat, hnow⟩ y hy
  have hca' := (Holds.le hp (hdc.1.le htp).1.2.1.1).2 hca
  have hcq' := (Holds.le hp (hdc.2.1.le htp).1.2.1.1).2 hcq
  have hcd' := (Holds.le (hp.trans (h1.trans h2)) (hdc.2.2.le htp).1.2.1.1).2 hcd
  have E1 := (hoc X x1).2.2 () M hca' y hy
  have E2 := hac X x2 y M ⟨hcq', hy⟩ s x hx hrel hno
  have E3 := (hhd X x3).2.2.2 M hcd' _ y hdat hy
  have ehr2 : X.Holds M r2.tm ↔ X.Holds M oc.val.2 ∧ X.Holds M ac.2.tm ∧ X.Holds M hd.val.2.2 := by
    simp only [hr2 X hX M, ha3 X x12 M, TmIn.tm_mk, TmIn.lift_tm]
  rw [ehr2, E1.1, E2.1, E3.1]
  refine ⟨Iff.rfl, fun ⟨hco, hcan, hcd''⟩ => ?_⟩
  have ehr1 : X.Holds M r1.tm ↔ X.Holds M oc.val.1 ∧ ¬ X.Holds M ac.1.tm ∧
      ¬ (X.Holds M hd.val.1 ∧ X.Holds M le.tm) := by
    simp only [hr1 X x11 M, ha2 X x10 M, hna X x9 M, hlate X x8 M, ha1 X x7 M, TmIn.tm_mk, TmIn.lift_tm]
  have hmeets : X.Holds M ac.1.tm ↔ deadline.meets y (step v s x).moment = true := by
    rw [(E2.2 ((E2.1).2 hcan))]
    simp [DeadlineV.meets, Stepped.moment, List.any_eq_true]
  have htD : X.den M tm.id = .int ((step v s x).state.now + (deadline.within : Int)) := by
    rw [htm X x5 M, TmIn.lift_id, hnow, hw X (h5.trans x5) M]; rfl
  rw [ehr1, (E1.2 ((E1.1).2 hco)), hmeets]
  have E3' := E3.2 ((E3.1).2 hcd'')
  simp only [DeadlineV.opens, Bool.and_eq_true, Bool.not_eq_true']
  cases hdue : deadline.dueTime (step v s x).state.data y with
  | none =>
    have hnh : ¬ X.Holds M hd.val.1 := fun h => by simpa [hdue] using E3'.1.1 h
    simp [hnh]
  | some d =>
    have hh : X.Holds M hd.val.1 := E3'.1.2 (by simp [hdue])
    have hle' : X.Holds M le.tm ↔ d ≤ (step v s x).state.now + (deadline.within : Int) := by
      simp [TermTable.Holds, TmIn.tm, hle X x6 M, E3'.2 d hdue, htD, Val.toInt, Val.toBool]
    simp [hh, hle', and_assoc]

theorem acceptedT_keeps {k : StepKind} {t : TermTable} (o : StepOutIn L v lf k t) :
    (acceptedT o).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∃ fo, o.val.finish? = some fo ∧
      o.val.Reached X M ∧ ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧
      (∀ p ∈ fo.invariants, X.Holds M p.2) ∧ ∀ cs ∈ fo.checks.toList, instBroken X M cs = []) := by
  unfold acceptedT
  split
  · rename_i fo hfo
    refine Grown.Keeps.bind (StepOutIn.reached_keeps _) fun h1 r hr => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 c hc => ?_
    refine (G.andT_holds _ _).mono fun X hX ha M => ?_
    have x2 := (G.andT _ _).le.trans hX
    rw [ha M, TmIn.lift_tm, TmIn.tm_mk, hr X (h2.trans x2) M, (hc X x2).2 M]
    simp [hfo]
  · rename_i hfo
    intro X hX M
    rw [G.lit_holds false X hX M]
    simp [hfo]

/-- A step's deadline goals: where the deadline's functions' closures fit and the step of `x` from `s` the terms
relate to is accepted, with `tv` the trigger `tr` relates to, the condition is exact for the deadline's functions
fitting at the step and, where it holds, the first goal holds exactly where the step opens the deadline late and the
second exactly where it moves the trigger's due time later or passes it. -/
theorem deadlineGoalT_keeps [Runnable v] (hc : v.caller.isStructureFree T = true) (inp : SymInput L v lf n)
    (o : StepOutIn L v lf inp.stepKind t0) {S : SymState L v} (hS : S.Valid t0) (tr : TmIn t0 (L.sort v.event)) :
    (deadlineGoalT tys O hdc o hc inp S hS tr).Keeps fun X r =>
      (∀ M s x, inp.decode M L hc = some x → o.val.Rel X M L lf s x (step v s x) →
        X.Holds M r.1.tm ∨ X.Holds M r.2.1.tm → (step v s x).outcome = .accepted) ∧
      ∀ M, t0.Holds M dc.after.fits → t0.Holds M dc.then_.fits → t0.Holds M dc.at_.fits →
        ∀ s x tv, StateRel X M L lf S s → inp.decode M L hc = some x →
        o.val.Rel X M L lf s x (step v s x) → (step v s x).outcome = .accepted →
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tv) (X.den M tr.id) →
        (X.Holds M r.2.2.tm ↔ DeadlineAppFits L deadline s x tv) ∧
        (X.Holds M r.2.2.tm → (X.Holds M r.1.tm ↔ deadline.broken s x tv .opensLate = true) ∧
          (X.Holds M r.2.1.tm ↔ deadline.broken s x tv .movesLater = true ∨
            deadline.broken s x tv .passes = true)) := by
  unfold deadlineGoalT
  split
  · rename_i hfo
    refine Grown.Keeps.bind (G.lit_holds false) fun h1 f1 hf1 => ?_
    refine Grown.Keeps.bind (G.lit_holds false) fun h2 f2 hf2 => ?_
    refine Grown.Keeps.bind (G.lit_holds true) fun h3 c hc' X hX => ?_
    dsimp only [Grown.pure, TmIn.lift_tm]
    refine ⟨fun M s x _ _ h => ?_, fun M _ _ _ s x tv _ hx hrel hacc _ => ?_⟩
    · exfalso
      rcases h with h | h
      · simpa using (hf1 X (h2.trans (h3.trans hX)) M).1 h
      · simpa using (hf2 X (h3.trans hX) M).1 h
    obtain ⟨fo', hfo', -⟩ := accepted_end hx hrel hacc
    rw [hfo] at hfo'; cases hfo'
  · rename_i fo hfo
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 nw hnw => ?_
    refine Grown.Keeps.bind (acceptedT_keeps _) fun h2 acc hacc => ?_
    refine Grown.Keeps.bind (kindHitsT_keeps tys O hdc o hc h1 _ (lateOpenAt_spec tys O hdc o hc h1 _ _) h2)
      fun h3 oc hoc => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h4 r1 hr1 => ?_
    refine Grown.Keeps.bind (kindHitsT_keeps tys O hdc o hc (.refl _) _ (samePredT_spec tys O hdc o (.refl _) tr) _)
      fun h5 ac hac => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h6 r2 hr2 => ?_
    refine Grown.Keeps.bind (G.not_holds _) fun h7 n1 hn1 => ?_
    refine Grown.Keeps.bind (G.le_keeps _ _) fun h8 le hle => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h9 a1 ha1 => ?_
    refine Grown.Keeps.bind (G.not_holds _) fun h10 n2 hn2 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h11 a2 ha2 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h12 mv hmv => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h13 ps hps => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h14 g1 hg1 => ?_
    refine Grown.Keeps.bind (G.or_holds _ _) fun h15 o' ho' => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h16 g2 hg2 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h17 a3 ha3 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h18 a4 ha4 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h19 g3 hg3 X hX => ?_
    dsimp only [Grown.pure, TmIn.lift_tm]
    have x18 := h19.trans hX
    have x17 := h18.trans x18
    have x16 := h17.trans x17
    have x15 := h16.trans x16
    have x14 := h15.trans x15
    have x13 := h14.trans x14
    have x12 := h13.trans x13
    have x11 := h12.trans x12
    have x10 := h11.trans x11
    have x9 := h10.trans x10
    have x8 := h9.trans x9
    have x7 := h8.trans x8
    have x6 := h7.trans x7
    have x5 := h6.trans x6
    have x4 := h5.trans x5
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    have x1 := h2.trans x2
    have hacc' : ∀ M, X.Holds M acc.tm ↔ ∃ fo, o.val.finish? = some fo ∧ (o.val.Reached X M ∧
        ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧ (∀ p ∈ fo.invariants, X.Holds M p.2) ∧
        ∀ cs ∈ fo.checks.toList, instBroken X M cs = []) := fun M => hacc X x2 M
    have hg1' : ∀ M, X.Holds M g1.tm ↔ X.Holds M acc.tm ∧ X.Holds M oc.1.tm := fun M => by
      simp only [hg1 X x14 M, TmIn.lift_tm]
    have hg2' : ∀ M, X.Holds M g2.tm ↔ X.Holds M acc.tm ∧ (X.Holds M mv.tm ∨ X.Holds M ps.val) := fun M => by
      simp only [hg2 X x16 M, ho' X x15 M, TmIn.lift_tm, TmIn.tm_mk]
    refine ⟨fun M s x hx hrel h => ?_, fun M hca hcq hcd s x tv hR hx hrel hac' htv => ?_⟩
    · have ha : X.Holds M acc.tm := by
        rcases h with h | h
        · exact ((hg1' M).1 h).1
        · exact ((hg2' M).1 h).1
      exact accepted_of_holds hrel ((hacc' M).1 ha) hx
    obtain ⟨fo', hfo', hacm, hdat', hnow', -⟩ := accepted_end hx hrel hac'
    rw [hfo] at hfo'; cases hfo'
    have hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f) := fun f h => by rw [hac'] at h; cases h
    have hnwX : X.den M nw.val.id = .int (x.nowAfter s.now) := (hnw X x1).2 M s.now x hR.now hx
    have haccH : X.Holds M acc.tm := (hacc' M).2 ⟨fo, hfo, hacm⟩
    have hlift : ∀ {Y : TermTable} {c : Tm .bool}, t0.Le Y → c.Valid t0 → t0.Holds M c → Y.Holds M c :=
      fun hY hv h => (Holds.le hY hv.1).2 h
    have EO := hoc X x3 (s, x) M ⟨hlift h1 hdc.1.1.2.1 hca, hlift h1 hdc.2.1.1.2.1 hcq, hlift h1 hdc.2.2.1.2.1 hcd,
      hx, hrel, hno, hdat', by rw [hnwX, hnow']⟩ s x hx hrel hno
    have E1 := (hr1 X x4).2.2.2 M (hlift (h1.trans (h2.trans h3)) hdc.2.2.1.2.1 hcd) s.data tv hR.data htv
    have E2 := hac X x5 tv M ⟨hcq, htv⟩ s x hx hrel hno
    have E3 := (hr2 X x6).2.2.2 M (hlift (h1.trans (h2.trans (h3.trans (h4.trans h5)))) hdc.2.2.1.2.1 hcd) _ tv hdat' htv
    have ehc : X.Holds M g3.tm ↔ X.Holds M oc.2.tm ∧ X.Holds M r1.val.2.2 ∧ X.Holds M ac.2.tm ∧
        X.Holds M r2.val.2.2 := by
      simp only [hg3 X hX M, ha4 X x18 M, ha3 X x17 M, TmIn.lift_tm, TmIn.tm_mk]
    rw [ehc, EO.1, E1.1, E2.1, E3.1]
    refine ⟨Iff.rfl, fun ⟨hco, hc1, hcan, hc2⟩ => ⟨?_, ?_⟩⟩
    · rw [hg1' M, EO.2 ((EO.1).2 hco)]
      simp only [haccH, true_and, DeadlineV.broken, List.any_eq_true]
      refine exists_congr fun ev => and_congr_right fun _ => ?_
      cases deadline.dueTime (step v s x).state.data ev <;> simp [Int.not_le]
    · have E1' := E1.2 ((E1.1).2 hc1)
      have E3' := E3.2 ((E3.1).2 hc2)
      have hmeets : X.Holds M ac.1.tm ↔ deadline.meets tv (step v s x).moment = true := by
        rw [(E2.2 ((E2.1).2 hcan))]
        simp [DeadlineV.meets, Stepped.moment, List.any_eq_true]
      have EP := (hps X x13).2 M s.now x hx hR.now hnwX
      have hmvH : X.Holds M mv.tm ↔ X.Holds M r1.val.1 ∧ ¬ X.Holds M ac.1.tm ∧
          ¬ (X.Holds M r2.val.1 ∧ X.Holds M le.tm) := by
        simp only [hmv X x12 M, ha2 X x11 M, hn1 X x7 M, hn2 X x10 M, ha1 X x9 M, TmIn.lift_tm, TmIn.tm_mk]
      rw [hg2' M, hmvH, hmeets]
      simp only [haccH, true_and, DeadlineV.broken]
      cases hdue : deadline.dueTime s.data tv with
      | none =>
        have hnh : ¬ X.Holds M r1.val.1 := fun h => by simpa [hdue] using E1'.1.1 h
        simp only [hnh, false_and, false_or, Bool.false_eq_true, or_false]
        exact iff_false_intro fun h => hnh (EP.1 h)
      | some dv =>
        have hh : X.Holds M r1.val.1 := E1'.1.2 (by simp [hdue])
        have hdD := E1'.2 dv hdue
        rw [EP.2 dv hdD hh, ← hnow']
        simp only [hh, true_and, Bool.not_eq_true', Step.Stays, decide_eq_false_iff_not]
        refine or_congr ?_ Iff.rfl
        cases hdue' : deadline.dueTime (step v s x).state.data tv with
        | none =>
          have hnh' : ¬ X.Holds M r2.val.1 := fun h => by simpa [hdue'] using E3'.1.1 h
          simp [hnh']
        | some dv' =>
          have hh' : X.Holds M r2.val.1 := E3'.1.2 (by simp [hdue'])
          have hle' : X.Holds M le.tm ↔ dv' ≤ dv := by
            simp [TermTable.Holds, TmIn.tm, hle X x8 M, E3'.2 dv' hdue', hdD, Val.toInt, Val.toBool]
          simp [hh', hle', Int.not_le]

end

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}


def trigVar {L : Layout} {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) : Nat :=
  stateWidth v + inp.tys.length

/-- The question with one more variable, of type `ty` and sort `srt`. -/
def TypedScript.addVar (q : TypedScript) (ty : Ty) (srt : SmtSort) : TypedScript :=
  { q with tys := q.tys ++ [ty], vars := q.vars ++ [srt] }

/-- A step's deadline goals at the step's state `S` and out `out`: the trigger variable's well-formedness, the goal
that the deadline's functions do not fit there, and the goal that the step breaks the deadline. -/
def deadlineGoal [Runnable v] {lf : LayoutFacts v} {n : Nat} (hc : v.caller.isStructureFree T = true)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (hdc : dc.Ok senv.tab) (inp : SymInput L v lf n)
    {t : TermTable} (h0 : senv.tab.Le t) (S : SymState L v) (hS : S.Valid t) (out : StepOut L v lf inp.stepKind)
    (ho : out.Valid t) : Grown t fun u => TmIn u .bool × TmIn u .bool × TmIn u .bool :=
  (G.var (L.sort v.event) (trigVar inp)).bindSat
    (P := fun {u} (c : TmIn u _) => ∀ X, u.Le X → ∀ M, X.den M c.id = M.vars (trigVar inp)) (G.var_keeps _ _)
    fun h1 tr htr =>
  (B.grown (atomsOf senv.inputs.trigger .wf (pure tr.tm)) (atomsOf_made senv.inputs.trigger .wf (pure tr.tm)
    (wfT_made (L := L) (T := T) v.event (w := fun M => M.vars (trigVar inp)) fun _ h' =>
      Made.pure' fun X hX => ⟨tr.valid.le (h'.trans hX), htr X (h'.trans hX)⟩))).bind fun h2 twf =>
  have l2 := h1.trans h2
  (B.grown (kindTimelyT L senv.machines S inp) (kindTimelyT_made hc senv.ok.machines inp (h0.trans l2) (hS.le l2))).bind
    fun h3 tm =>
  have l3 := l2.trans h3
  (deadlineGoalT senv.tys senv.optMs (hdc.le (h0.trans l3)) ⟨out, ho.le l3⟩ hc inp S (hS.le l3)
    (tr.lift (h2.trans h3))).bind fun h4 g =>
  have l4 := l3.trans h4
  (B.grown (instFitsT L senv.tys.data v.machines senv.machines S.data)
    (instFitsT_made v.data_isStructureFree v.machines senv.machines senv.ok.machines (h0.trans l4) (hS.1.le l4))).bind
    fun h5 fits =>
  have l5 := h0.trans (l4.trans h5)
  (G.andT ⟨dc.then_.fits.id, hdc.2.1.1.2.1.le l5⟩ ⟨dc.at_.fits.id, hdc.2.2.1.2.1.le l5⟩).bind fun h6 a0 =>
  (G.andT ⟨dc.after.fits.id, hdc.1.1.2.1.le (l5.trans h6)⟩ a0).bind fun h7 codes =>
  (G.not codes).bind fun h8 nc =>
  have l48 := h5.trans (h6.trans (h7.trans h8))
  (acceptedT ⟨out, ho.le (l4.trans l48)⟩).bind fun h9 acc =>
  (G.not (g.2.2.lift (l48.trans h9))).bind fun h10 ncc =>
  (G.andT (acc.lift h10) ncc).bind fun h11 a1 =>
  (G.or (nc.lift (h9.trans (h10.trans h11))) a1).bind fun h12 o =>
  have l3_12 := h4.trans (l48.trans (h9.trans (h10.trans (h11.trans h12))))
  (G.andT ⟨tm.val.id, (tm.holds _ l3_12).1⟩ o).bind fun h13 fails =>
  have l5_13 := h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans h13))))))
  (G.andT ⟨fits.val.id, (fits.holds _ l5_13).1⟩ (g.2.1.lift (h5.trans l5_13))).bind fun h14 a2 =>
  (G.or (g.1.lift (h5.trans (l5_13.trans h14))) a2).bind fun h15 o2 =>
  (G.andT (g.2.2.lift (h5.trans (l5_13.trans (h14.trans h15)))) o2).bind fun h16 a3 =>
  (G.andT (codes.lift (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans h16)))))))))
    a3).bind fun h17 a4 =>
  (G.andT ⟨tm.val.id, (tm.holds _ (l3_12.trans (h13.trans (h14.trans (h15.trans (h16.trans h17)))))).1⟩ a4).bind
    fun h18 breaks =>
  .pure (⟨twf.val.id, (twf.holds _ (h3.trans (h4.trans (l48.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans
    (h14.trans (h15.trans (h16.trans (h17.trans h18))))))))))))).1⟩,
    fails.lift (h14.trans (h15.trans (h16.trans (h17.trans h18)))), breaks)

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
  WfClaim (L := L) (T := T) v.event (fun M => M.vars (trigVar inp)) X r.1 ∧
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

theorem deadlineGoal_keeps [Runnable v] {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    {dc : DeadlineCode L senv.tys.data senv.tys.event deadline} (hdc : dc.Ok senv.tab) (inp : SymInput L v lf n)
    {S : SymState L v} {out : StepOut L v lf inp.stepKind} {st : TermTable} (h0 : senv.tab.Le st)
    (hS : S.Valid st) (ho : out.Valid st) :
    (deadlineGoal L hc senv deadline dc hdc inp h0 S hS out ho).Keeps fun X r =>
      DeadlineGoalMeans hc deadline inp S out X (r.1.tm, r.2.1.tm, r.2.2.tm) := by
  unfold deadlineGoal
  refine Grown.Keeps.bindSat fun h1 tr htr => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 twf htwf => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t3} h3 tm htm => ?_
  refine Grown.Keeps.bind (deadlineGoalT_keeps _ _ _ hc inp _ _ _) fun h4 g hg => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h5 fits hfits => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h6 a0 ha0 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h7 codes hcodes => ?_
  refine Grown.Keeps.bind (G.not_holds _) fun h8 nc hnc => ?_
  refine Grown.Keeps.bind (acceptedT_keeps _) fun h9 acc hacc => ?_
  refine Grown.Keeps.bind (G.not_holds _) fun h10 ncc hncc => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h11 a1 ha1 => ?_
  refine Grown.Keeps.bind (G.or_holds _ _) fun h12 o ho' => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h13 fails hfails => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h14 a2 ha2 => ?_
  refine Grown.Keeps.bind (G.or_holds _ _) fun h15 o2 ho2 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h16 a3 ha3 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h17 a4 ha4 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h18 breaks hbreaks => ?_
  intro X hX
  have x17 := h18.trans hX
  have x16 := h17.trans x17
  have x15 := h16.trans x16
  have x14 := h15.trans x15
  have x13 := h14.trans x14
  have x12 := h13.trans x13
  have x11 := h12.trans x12
  have x10 := h11.trans x11
  have x9 := h10.trans x10
  have x8 := h9.trans x9
  have x7 := h8.trans x8
  have x6 := h7.trans x7
  have x5 := h6.trans x6
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  have lX : senv.tab.Le X := h0.trans (h1.trans (h2.trans x2))
  have hg4 := hg X x4
  have htr' : ∀ M, X.den M tr.id = M.vars (trigVar inp) := htr X (h2.trans x2)
  refine ⟨htwf X x2, fun M s x tv hR hx hrel htv => ?_⟩
  have hcodesH : X.Holds M codes.tm ↔ (deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧
      (deadline.at_.fits L.count).1 := by
    rw [hcodes X x7 M, ha0 X x6 M]
    simp only [TmIn.tm_mk]
    rw [((hdc.le lX).1.2 M).1, ((hdc.le lX).2.1.2 M).1, ((hdc.le lX).2.2.2 M).1]
  have htmH := (htm X x3).2 M s x hR hx
  have hfitsH := (hfits X x5).2 M s.data hR.data
  have htvX : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tv) (X.den M tr.id) := by
    rw [htr' M]; exact htv
  have hlow : ∀ {c : Tm .bool}, c.Valid senv.tab → X.Holds M c → t3.Holds M c :=
    fun hv h => (Holds.le x3 (hv.le (h0.trans (h1.trans (h2.trans h3)))).1).1 h
  have hacc' : X.Holds M acc.tm ↔ (step v s x).outcome = .accepted := by
    refine ⟨fun h => accepted_of_holds hrel ((hacc X x9 M).1 h) hx, fun h => ?_⟩
    obtain ⟨fo, hfo, hacm, -⟩ := accepted_end hx hrel h
    exact (hacc X x9 M).2 ⟨fo, hfo, hacm⟩
  have hgacc := hg4.1 M s x hx hrel
  have hfailsH : X.Holds M fails.tm ↔ X.Holds M tm.val ∧
      (¬ X.Holds M codes.tm ∨ (X.Holds M acc.tm ∧ ¬ X.Holds M g.2.2.tm)) := by
    simp only [hfails X x13 M, ho' X x12 M, TmIn.lift_tm, hnc X x8 M, ha1 X x11 M, hncc X x10 M, TmIn.tm_mk]
  have hbreaksH : X.Holds M breaks.tm ↔ X.Holds M tm.val ∧ X.Holds M codes.tm ∧ X.Holds M g.2.2.tm ∧
      (X.Holds M g.1.tm ∨ (X.Holds M fits.val ∧ X.Holds M g.2.1.tm)) := by
    simp only [hbreaks X hX M, ha4 X x17 M, TmIn.lift_tm, ha3 X x16 M, ho2 X x15 M, ha2 X x14 M, TmIn.tm_mk]
  dsimp only [Grown.pure, TmIn.lift_tm]
  rw [hfailsH, hbreaksH, htmH, hcodesH, hacc', hfitsH]
  by_cases hA : (step v s x).outcome = .accepted
  · by_cases hF : (deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧ (deadline.at_.fits L.count).1
    · have E := hg4.2 M (hlow hdc.1.1.2.1 (((hdc.le lX).1.2 M).1.2 hF.1))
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
-- Irreducible, as is `Dead.showsHits`: types name it.
@[irreducible] def deadlineGoals [Runnable v] {lf : LayoutFacts v} (chk : Checked P v) (coded : StateCoded L lf)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (hdc : dc.Ok senv.tab) (inp : SymInput L v lf senv.nT)
    (a : StepAsk L v lf inp.stepKind) (ha : stepAsk L P v senv chk coded inp = a) :
    Grown a.kind.tab fun u => TmIn u .bool × TmIn u .bool × TmIn u .bool :=
  (deadlineGoal L chk.callerStructureFree senv deadline dc hdc inp (t := a.kind.tab.fork)
    (by subst ha; exact (stepAsk_le L P v senv chk coded inp).trans (TermTable.le_fork _)) a.S.val
    (a.S.valid.le (TermTable.le_fork _)) a.t.val.out (a.t.valid.1.le (TermTable.le_fork _))).weaken
    (TermTable.le_fork _)

theorem deadlineGoals_keeps [Runnable v] {lf : LayoutFacts v} (chk : Checked P v) (coded : StateCoded L lf)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (hdc : dc.Ok senv.tab) (inp : SymInput L v lf senv.nT)
    (a : StepAsk L v lf inp.stepKind) (ha : stepAsk L P v senv chk coded inp = a) :
    (deadlineGoals L chk coded senv deadline dc hdc inp a ha).Keeps fun X r =>
      DeadlineGoalMeans chk.callerStructureFree deadline inp a.S.val a.t.val.out X (r.1.tm, r.2.1.tm, r.2.2.tm) := by
  unfold deadlineGoals
  exact (deadlineGoal_keeps chk.callerStructureFree senv deadline hdc inp _ _ _).weaken _

/-- A step's two deadline questions about its goals (`deadlineGoals`): whether the deadline's functions fail to fit,
and whether the step breaks the deadline; each after the step's targets' prefix and the trigger's well-formedness,
with the trigger's variable added. -/
def deadlineQuestions [Runnable v] {lf : LayoutFacts v} (chk : Checked P v) (coded : StateCoded L lf)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (hdc : dc.Ok senv.tab) (inp : SymInput L v lf senv.nT)
    (a : StepAsk L v lf inp.stepKind) (ha : stepAsk L P v senv chk coded inp = a) : TypedScript × TypedScript :=
  have E := deadlineGoals L chk coded senv deadline dc hdc inp a ha
  ((a.askWith [E.val.1.tm] ⟨E.tab, E.le, E.val.2.1⟩ fun _ hx =>
      List.mem_singleton.1 hx ▸ E.val.1.valid).addVar v.event senv.inputs.trigger.sort,
    (a.askWith [E.val.1.tm] ⟨E.tab, E.le, E.val.2.2⟩ fun _ hx =>
      List.mem_singleton.1 hx ▸ E.val.1.valid).addVar v.event senv.inputs.trigger.sort)

/-- The questions built after any copy of the step's ask are those built after the ask itself. -/
theorem deadlineQuestions_ask [Runnable v] {lf : LayoutFacts v} (chk : Checked P v) (coded : StateCoded L lf)
    (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (hdc : dc.Ok senv.tab) (inp : SymInput L v lf senv.nT)
    (a : StepAsk L v lf inp.stepKind) (ha : stepAsk L P v senv chk coded inp = a) :
    deadlineQuestions L chk coded senv deadline dc hdc inp a ha = deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl := by
  subst ha; rfl

end
end Tazuna.Smt
