import Tazuna.Smt.DeadlineStep
import Tazuna.Smt.DecodeTotal
import Tazuna.Smt.Safe

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

variable {tb : DeclaredName → Bool}

section
variable {L : Layout T} {M : SolverModel} {v : ServiceV T} 

theorem clockFits_of [Runnable v] {s : State v} {x : Input v} (hst : stepFits L.count L.written s x)
    (hacc : (step v s x).outcome = .accepted) : ClockFits L s x := by
  cases x with
  | clock advance => exact hst.1.1
  | _ => trivial

/-- A step's deadline obligation: with the deadline's functions coded at the service's table, the question whether the
step breaks the deadline has no model. -/
def DeadlineObligation {lf : LayoutFacts v} (L : Layout T) [Runnable v]
    (chk : Checked v)
    (senv : ServiceEnv L v lf) (coded : StateCoded L lf) (deadline : DeadlineV T Nat v.data v.event)
    (inp : SymInput lf senv.nT) : Prop :=
  ∃ dc : DeadlineCode L deadline, ∃ hdc : dc.Ok senv.tab,
    Unsat L lf.table (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target

/-- The question whether the deadline's functions fail to fit at the step has no model. -/
def DeadlineBoundUnsat {lf : LayoutFacts v} (L : Layout T) [Runnable v]
    (chk : Checked v)
    (senv : ServiceEnv L v lf) (coded : StateCoded L lf) (deadline : DeadlineV T Nat v.data v.event)
    (inp : SymInput lf senv.nT) : Prop :=
  ∃ dc : DeadlineCode L deadline, ∃ hdc : dc.Ok senv.tab,
    Unsat L lf.table (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).bound

theorem layoutSorted_prefix {lf : LayoutFacts v} {tys more : List Ty} {vs : List SmtSort} (hv : (tys ++ more).mapM L.sort? = some vs)
    (h : LayoutSorted L lf.table (tys ++ more) M) : LayoutSorted L lf.table tys M :=
  layoutSorted_of (fun dts hd => (h dts vs hd hv).2) fun n t ht dts σ hd hs =>
    (h dts vs hd hv).1 n σ (by
      rw [mapM_getElem? hv n, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ht).1, ht]; exact hs)

theorem deadlineFits_front [Runnable v] {deadline : DeadlineV T Nat v.data v.event} {s : State v} {x : Input v} {tr : v.event.den0 T} :
    DeadlineFits L deadline (s.front x) x tr ↔ DeadlineFits L deadline s x tr := by
  obtain ⟨ho, hev, -, -⟩ := Step.step_front s x
  obtain ⟨hdata, -⟩ := Step.step_front_state s x
  obtain ⟨hr, -⟩ := Step.front_fields s x
  simp only [DeadlineFits, DeadlineAppFits, ho, hev, hdata, hr]

theorem keeps_front [Runnable v] {deadline : DeadlineV T Nat v.data v.event} {F : v.data.den0 T → Prop} {G : v.event.den0 T → Prop}
    {s : State v} {x : Input v} : deadline.Keeps F G (s.front x) x ↔ deadline.Keeps F G s x := by
  obtain ⟨-, hev, -, -⟩ := Step.step_front s x
  obtain ⟨hdata, hnow⟩ := Step.step_front_state s x
  obtain ⟨hr, -, hn, -, -⟩ := Step.front_fields s x
  have hb : ∀ tr, deadline.breaks (s.front x) x tr = deadline.breaks s x tr := fun tr => by
    have : deadline.broken (s.front x) x tr = deadline.broken s x tr := funext fun p => by
      cases p <;> simp only [DeadlineV.broken, Stepped.moment, hev, hdata, hnow, hr, hn]
    simp only [DeadlineV.breaks, this]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [hev] at h1; simp only [hb, hr] at h2; rw [hr, hev, hdata] at h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rw [← hev] at h1; simp only [← hb, ← hr] at h2; rw [← hr, ← hev, ← hdata] at h3
    exact ⟨h1, h2, h3⟩

/-- The deadline's functions stay within the bounds at the step, for every trigger the scope holds. -/
def DeadlineStepFits [Runnable v] (L : Layout T) (deadline : DeadlineV T Nat v.data v.event) (s : State v) (x : Input v) : Prop :=
  ∀ tr, (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome → DeadlineFits L deadline s x tr

abbrev KeepsDeadline [Runnable v] (L : Layout T) (deadline : DeadlineV T Nat v.data v.event) (s : State v) (x : Input v) : Prop :=
  deadline.Keeps (instFitsAt L.count v.machines) (fun tr => (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome) s x

/-- What a step of a run stays within for a deadline's claim to speak of it: `b` and `d` say that prove showed the
step and the deadline's functions to stay within the bounds. -/
def DeadlineScope [Runnable v] (L : Layout T) (hc : v.caller.isStructureFree T = true)
    (deadline : DeadlineV T Nat v.data v.event) (b d : Prop) (s : State v) (x : Input v) : Prop :=
  Within L.count L.written s ∧ L.written.input x = true ∧
    ((inputVals L hc x).isSome ∨ step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩) ∧
    (StepFits L v s x ∨ b) ∧ (DeadlineStepFits L deadline s x ∨ d)

theorem keeps_quiet [Runnable v] {deadline : DeadlineV T Nat v.data v.event} {s : State v} {x : Input v}
    (hna : (step v s x).outcome ≠ .accepted) (hdata : (step v s x).state.data = s.data) (hnow : (step v s x).state.now = s.now) :
    KeepsDeadline L deadline s x := by
  have hq := (Step.step_quiet hna).1
  refine ⟨fun ev hev => (by rw [hq] at hev; cases hev), fun tr _ => by
    rw [deadline.breaks_quiet tr hq hdata hnow]; simp, fun h => ?_⟩
  rw [hdata]
  rcases h with h | h
  · exact h
  · exact absurd hq h

theorem keeps_idle [Runnable v] {deadline : DeadlineV T Nat v.data v.event} {s : State v} {x : Input v} (hst : (step v s x).state = s)
    (halt : (∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩) : KeepsDeadline L deadline s x := by
  refine keeps_quiet ?_ (by rw [hst]) (by rw [hst])
  rcases halt with ⟨i, c, y, rfl⟩ | ⟨w, h⟩
  · obtain ⟨hl, -, hs⟩ := Step.query_done s i c y
    rw [hs]; exact nofun
  · rw [h]; simp

end

section
variable {L : Layout T} {M : SolverModel} {v : ServiceV T} 

/-- A step's deadline questions are asked in the table of the step's deadline goals, after the step's targets' prefix
and the trigger's well-formedness, each about one of its goals, over the step's variables and the trigger's. -/
theorem deadlineQuestions_asked {lf : LayoutFacts v} [Runnable v] {chk : Checked v} {coded : StateCoded L lf}
    {senv : ServiceEnv L v lf} {deadline : DeadlineV T Nat v.data v.event}
    {dc : DeadlineCode L deadline} {hdc : dc.Ok senv.tab} {inp : SymInput lf senv.nT}
    {a : StepAsk L v lf inp.kind} (ha : stepAsk L v senv chk coded inp = a) :
    (∀ q ∈ [(deadlineQuestions L chk coded senv deadline dc hdc inp a ha).bound, (deadlineQuestions L chk coded senv deadline dc hdc inp a ha).target],
      q.asked.tab = (deadlineGoals L chk coded senv deadline dc hdc inp a ha).tab ∧ q.asked.val.context = a.kind.targetsContext ++ [(deadlineGoals L chk coded senv deadline dc hdc inp a ha).val.trigger.tm] ∧
      q.datatypes = a.datatypes ∧ q.tys = a.tys ++ [v.event] ∧ q.vars = a.vars ++ [senv.inputs.trigger.sort]) ∧
    (deadlineQuestions L chk coded senv deadline dc hdc inp a ha).bound.asked.val.asserts = [(deadlineGoals L chk coded senv deadline dc hdc inp a ha).val.bound.tm] ∧ (deadlineQuestions L chk coded senv deadline dc hdc inp a ha).target.asked.val.asserts = [(deadlineGoals L chk coded senv deadline dc hdc inp a ha).val.target.tm] := by
  subst ha
  unfold deadlineQuestions
  simp [TypedScript.addVar, QuestionEnv.askWith]

/-- Where a step's deadline question fails at the model, with the step's context, side conditions, invariants and
condition holding and the trigger decoding, the question's goal fails. -/
theorem deadline_own {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (senv : ServiceEnv L v lf)
    {coded : StateCoded L lf} {deadline : DeadlineV T Nat v.data v.event}
    {dc : DeadlineCode L deadline} {hdc : dc.Ok senv.tab} {inp : SymInput lf senv.nT}
    {a : StepAsk L v lf inp.kind} (ha : stepAsk L v senv chk coded inp = a)
    {s : State v} (hS : a.S.val.decode a.kind.tab M L lf = some s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.val.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hside : a.kind.tab.Holds M a.kind.val.side) (hheld : a.kind.tab.Holds M a.kind.val.held)
    (hcond : a.kind.tab.Holds M a.t.val.cond) {tr : v.event.den0 T}
    (htr : decodeV (T := T) L v.event (M.vars (trigVar inp)) = some (Ty.up _ v.event_isStructureFree tr))
    {j : Bool} (hun : (if j then (deadlineQuestions L chk coded senv deadline dc hdc inp a ha).target else (deadlineQuestions L chk coded senv deadline dc hdc inp a ha).bound).Refuted M) :
    ¬ (deadlineGoals L chk coded senv deadline dc hdc inp a ha).tab.Holds M (if j then (deadlineGoals L chk coded senv deadline dc hdc inp a ha).val.target.tm else (deadlineGoals L chk coded senv deadline dc hdc inp a ha).val.bound.tm) := by
  let E := deadlineGoals L chk coded senv deadline dc hdc inp a ha
  have hG := And.intro E.le (deadlineGoals_keeps L chk coded senv deadline dc hdc inp a ha _ (TermTable.Le.refl _))
  obtain ⟨hall, h1, h2⟩ := deadlineQuestions_asked (hdc := hdc) ha
  have hT := stepAsk_targetsContext ha (stepAsk_context chk senv ha hS hsupp hkeys hx hcase hsb hxb) hside hheld hcond
  have htwf : (deadlineGoals L chk coded senv deadline dc hdc inp a ha).tab.Holds M (deadlineGoals L chk coded senv deadline dc hdc inp a ha).val.trigger.tm :=
    (hG.2.1 M (decode_sorted _ _ _ htr)).2 (by simp [htr])
  have key : ∀ q ∈ [(deadlineQuestions L chk coded senv deadline dc hdc inp a ha).bound, (deadlineQuestions L chk coded senv deadline dc hdc inp a ha).target], ∀ g : Tm .bool, q.asked.val.asserts = [g] → q.Refuted M →
      ¬ (deadlineGoals L chk coded senv deadline dc hdc inp a ha).tab.Holds M g := by
    intro q hq g hqa hun hg
    obtain ⟨htab, hctxq, -⟩ := hall q hq
    obtain ⟨c, hc', hna⟩ := TypedScript.own (q := q) (fun c hc' => by
      rw [hctxq, List.mem_append] at hc'
      rw [htab]
      rcases hc' with hc' | hc'
      · exact (TermTable.Holds.le hG.1 (a.kind.valid_targetsContext hc').1).2 (hT c hc')
      · rw [List.mem_singleton.1 hc']; exact htwf) hun
    rw [hqa, List.mem_singleton] at hc'
    subst hc'
    rw [htab] at hna
    exact hna hg
  cases j
  · exact key _ (by simp) _ h1 (by simpa using hun)
  · exact key _ (by simp) _ h2 (by simpa using hun)

/-- A step whose deadline questions fail at the model, from a state that decodes and keeps the step's
assumptions, with the deadline's functions fitting there or the question whether they fail failing too, breaks the
deadline for the trigger only at waiting parts and only where the machines' instances do not fit. -/
theorem step_keeps {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (senv : ServiceEnv L v lf)
    {coded : StateCoded L lf} {deadline : DeadlineV T Nat v.data v.event}
    {dc : DeadlineCode L deadline} (hdc : dc.Ok senv.tab) {inp : SymInput lf senv.nT}
    {a : StepAsk L v lf inp.kind} (ha : stepAsk L v senv chk coded inp = a)
    (hunT : (deadlineQuestions L chk coded senv deadline dc hdc inp a ha).target.Refuted M)
    {s : State v} (hS : a.S.val.decode a.kind.tab M L lf = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s) (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.val.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hb : a.bound.Refuted M ∨ StepFits L v s x) (htime : Step.timelyAt s x = true)
    {tr : v.event.den0 T} (htr : decodeV (T := T) L v.event (M.vars (trigVar inp)) = some (Ty.up _ v.event_isStructureFree tr))
    (hunB : (∃ dc' : DeadlineCode L deadline, ∃ hdc' : dc'.Ok senv.tab,
        (deadlineQuestions L chk coded senv deadline dc' hdc' inp a ha).bound.Refuted M) ∨
      DeadlineFits L deadline s x tr) :
    ∀ p ∈ deadline.breaks s x tr, p.waiting = true ∧ ¬ instFitsAt L.count v.machines s.data := by
  obtain ⟨hside, hheldH, hcond, -⟩ := stepAsk_step chk senv ha hS hsupp hkeys hheld hx hcase hsb hxb hb
  let E := deadlineGoals L chk coded senv deadline dc hdc inp a ha
  have hG := And.intro E.le (deadlineGoals_keeps L chk coded senv deadline dc hdc inp a ha _ (TermTable.Le.refl _))
  have hrel := stepAsk_rel_at chk senv ha hS hsupp hkeys hheld hx hcase hsb hxb hb hG.1
  have K0 : StepMeans a.kind.tab a.S.val inp a.t.val := by
    subst ha
    exact (stepAsk_means L v senv chk coded inp (TermTable.Le.refl _)).step
  have hR0 := decode_state hS
  have hR := StateRel.le hG.1 a.S.valid hR0
  have hst : stepFits L.count L.written s x := by
    obtain ⟨hcodes, hsites⟩ := stepAsk_side ha hside
    exact ((K0 M).2.2 s x hc hR0 hx hcodes hsites hcase).1.1 hcond
  have htv : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr) (M.vars (trigVar inp)) :=
    decode_rel _ _ _ htr
  have E := hG.2.2 M s x tr hR hx hrel htv
  have own := fun j => deadline_own (j := j) (hdc := hdc) chk senv ha hS hsupp hkeys hx hcase hsb hxb hside hheldH hcond htr
  have ownB : ∀ (dc' : DeadlineCode L deadline) (hdc' : dc'.Ok senv.tab),
      ((deadlineQuestions L chk coded senv deadline dc' hdc' inp a ha).bound.Refuted M) →
      ¬ ((ClockFits L s x ∧ Step.timelyAt s x = true) ∧
        (¬ ((deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧ (deadline.at_.fits L.count).1) ∨
          ((step v s x).outcome = .accepted ∧ ¬ DeadlineAppFits L deadline s x tr))) := by
    intro dc' hdc' hun
    let E' := deadlineGoals L chk coded senv deadline dc' hdc' inp a ha
    have hG' := And.intro E'.le (deadlineGoals_keeps L chk coded senv deadline dc' hdc' inp a ha _ (TermTable.Le.refl _))
    have hn := deadline_own (j := false) (hdc := hdc') chk senv ha hS hsupp hkeys hx hcase hsb hxb hside hheldH hcond
      htr (by simpa using hun)
    simp only [Bool.false_eq_true, ite_false] at hn
    rwa [(hG'.2.2 M s x tr (StateRel.le hG'.1 a.S.valid hR0) hx
      (stepAsk_rel_at chk senv ha hS hsupp hkeys hheld hx hcase hsb hxb hb hG'.1) htv).1] at hn
  have hgT := own true hunT
  simp only [ite_true] at hgT
  rw [E.2] at hgT
  by_cases hacc : (step v s x).outcome = .accepted
  · have htm : ClockFits L s x ∧ Step.timelyAt s x = true := ⟨clockFits_of hst hacc, htime⟩
    have hF : (deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧ (deadline.at_.fits L.count).1 := by
      rcases hunB with ⟨dc', hdc', hunB⟩ | ⟨h1, h2, h3, -⟩
      · have hn := ownB dc' hdc' hunB
        exact Classical.byContradiction fun h => hn ⟨htm, .inl h⟩
      · exact ⟨h1, h2, h3⟩
    have hA : DeadlineAppFits L deadline s x tr := by
      rcases hunB with ⟨dc', hdc', hunB⟩ | ⟨-, -, -, hf⟩
      · have hn := ownB dc' hdc' hunB
        exact Classical.byContradiction fun h => hn ⟨htm, .inr ⟨hacc, h⟩⟩
      · exact hf hacc
    have hnG := fun h => hgT ⟨htm, hF, hacc, hA, h⟩
    intro p hp
    simp only [DeadlineV.breaks, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨hp, hb⟩ := hp
    rcases hp with rfl | rfl | rfl
    · exact absurd (.inl hb) hnG
    · exact ⟨rfl, fun hfit => hnG (.inr ⟨hfit, .inl hb⟩)⟩
    · exact ⟨rfl, fun hfit => hnG (.inr ⟨hfit, .inr hb⟩)⟩
  · obtain ⟨hdata, hnow⟩ := rel_quiet hx hrel hacc
    rw [deadline.breaks_quiet tr (Step.step_quiet hacc).1 hdata hnow]
    simp

end

section
variable {L : Layout T} {M : SolverModel} {v : ServiceV T} 

theorem deadlineQuestions_facts {lf : LayoutFacts v} [Runnable v] {chk : Checked v} {coded : StateCoded L lf}
    {senv : ServiceEnv L v lf} {deadline : DeadlineV T Nat v.data v.event}
    {dc : DeadlineCode L deadline} {hdc : dc.Ok senv.tab} {inp : SymInput lf senv.nT} :
    ∀ q ∈ [(deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).bound,
        (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target],
      q.tys = stateTys v ++ inp.tys ++ [v.event] ∧ L.datatypes? lf.table = some q.datatypes ∧
      q.tys.mapM L.sort? = some q.vars := by
  intro q hq
  obtain ⟨-, -, hd, ht, hv⟩ := (deadlineQuestions_asked (hdc := hdc) rfl).1 q hq
  obtain ⟨fd, ft, fv⟩ := stepAsk_fields L v senv chk coded inp
  refine ⟨by rw [ht, ft], by rw [hd, fd]; exact senv.hdatatypes, ?_⟩
  rw [ht, hv, ft, fv, List.mapM_append, List.mapM_append, stateSorts_eq, SymInput.tys, StepKind.sorts_eq senv.inputs]
  simp only [List.mapM_cons, List.mapM_nil, senv.inputs.trigger.sort_eq]
  rfl

theorem deadline_sorts {lf : LayoutFacts v} [Runnable v] (hL : SortedLayout L lf.table) {chk : Checked v}
    {coded : StateCoded L lf} {senv : ServiceEnv L v lf} {deadline : DeadlineV T Nat v.data v.event}
    {dc : DeadlineCode L deadline} {hdc : dc.Ok senv.tab} {inp : SymInput lf senv.nT}
    (hc : v.caller.isStructureFree T = true) :
    ∀ q ∈ [(deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).bound,
        (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target], SortsInhabited L lf.table q.tys := by
  intro q hq'
  obtain ⟨htys, hdts, hvars⟩ := deadlineQuestions_facts q hq'
  refine sorts_inhabited hL hdts hvars fun t ht => .inl ?_
  rw [htys] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (ht | ht) | rfl
  · exact stateTys_isStructureFree lf t ht
  · exact lf.isStructureFree_push (inp.kind.tys_within t ht) (inp.kind.tys_isStructureFree hc t ht)
  · exact lf.isStructureFree_push lf.tys.event v.event_isStructureFree

theorem state_keeps_fixed {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (senv : ServiceEnv L v lf)
    {coded : StateCoded L lf} {deadline : DeadlineV T Nat v.data v.event} {s : State v} {x : Input v}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Of lf s x →
      DeadlineObligation L chk senv coded deadline inp)
    (hfix : s.front x = s) (hk : Step.Kept s) (hW : Within L.count L.written s) (hxb : L.written.input x = true)
    (hx : (inputVals L chk.callerStructureFree x).isSome ∨
      step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩)
    (hfit : StepFits L v s x ∨ ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v),
      inp.kind.Of lf s x → BoundObligation L v chk senv coded False inp)
    (hrf : (∀ tr, (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome → DeadlineFits L deadline s x tr) ∨
      ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Of lf s x →
        DeadlineBoundUnsat L chk senv coded deadline inp) :
    deadline.Keeps (instFitsAt L.count v.machines) (fun tr => (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome)
      s x := by
  have hevE : v.event.embeddable T = true := (stateTysOk_iff.1 chk.stateTysOk).2.2.2.1.1
  by_cases htime : Step.timelyAt s x = true
  case neg =>
    obtain ⟨why, hw⟩ := Step.step_untimely (Bool.eq_false_iff.2 htime)
    exact keeps_quiet (by rw [hw]; simp) (by rw [hw]) (by rw [hw])
  by_cases hxs : (inputVals L chk.callerStructureFree x).isSome
  case neg =>
    have hu := hx.resolve_left hxs
    exact keeps_quiet (by rw [hu]; simp) (by rw [hu]) (by rw [hu])
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hxs
  have bnd : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Of lf s x →
      ∀ (M : SolverModel) (more : List Ty) (vs : List SmtSort),
      (stateTys v ++ inp.tys ++ more).mapM L.sort? = some vs →
      (∀ j (h : j < (stateTys v ++ inp.tys ++ more).length),
        Sorted L lf.table (stateTys v ++ inp.tys ++ more)[j] (M.vars j)) →
      LayoutSorted L lf.table (stateTys v ++ inp.tys ++ more) M →
      (stepAsk L v senv chk coded inp).bound.Refuted M ∨ StepFits L v s x := by
    intro inp hmem hcv M more vs hvs hM hsel
    rcases hfit with hfit | hbu
    · exact .inr hfit
    · have hu := (hbu inp hmem hcv).resolve_right id
      obtain ⟨fd, ft, fv⟩ := stepAsk_fields L v senv chk coded inp
      have hbt : (stepAsk L v senv chk coded inp).bound.tys = stateTys v ++ inp.tys := ft
      have hbd : L.datatypes? lf.table = some (stepAsk L v senv chk coded inp).bound.datatypes := by
        show _ = some (stepAsk L v senv chk coded inp).datatypes
        rw [fd]; exact senv.hdatatypes
      have hbv : (stepAsk L v senv chk coded inp).bound.tys.mapM L.sort? =
          some (stepAsk L v senv chk coded inp).bound.vars := by
        show _ = some (stepAsk L v senv chk coded inp).vars
        rw [hbt, fv, List.mapM_append, stateSorts_eq, SymInput.tys, StepKind.sorts_eq senv.inputs]; rfl
      refine .inl (hu.refutes_at hbt hbd hbv M
        (fun n h => varSorted_of_sorted (by
          have := hM n (by simp at h ⊢; omega)
          rwa [List.getElem_append_left (by simpa using h)] at this))
        (layoutSorted_prefix hvs hsel))
  have trig : ∀ (tr : v.event.den0 T) (tw : Val), embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr) = some tw →
      ∀ p ∈ deadline.breaks s x tr, p.waiting = true ∧ ¬ instFitsAt L.count v.machines s.data := by
    intro tr tw htw
    rcases covered_front_with chk senv (coded := coded) hk hW x hivs [v.event] [tw] ⟨sorted_of_embed htw, trivial⟩
        ⟨embedV_inTypeSort htw, trivial⟩ (by simp [v.event_isStructureFree]) (by simp [lf.tys.event]) with
      ⟨inp, hmem, hcv, hcw⟩ | ⟨-, -, hst, halt⟩
    · rw [hfix] at hcv hcw
      obtain ⟨hc, M, hM, hsel, hS, hxd, hcase, hext⟩ := hcw
      obtain ⟨dc, hdc, hu⟩ := hl inp hmem hcv
      obtain ⟨ht, hd, hv⟩ := deadlineQuestions_facts (hdc := hdc) _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hun := hu.refutes_at ht hd hv M (fun n h => varSorted_of_sorted (hM n h)) hsel
      have hvar : M.vars (trigVar inp) = tw := by simpa [trigVar] using hext 0 (by simp)
      have hunB : (∃ dc' : DeadlineCode L deadline, ∃ hdc' : dc'.Ok senv.tab,
          (deadlineQuestions L chk coded senv deadline dc' hdc' inp _ rfl).bound.Refuted M) ∨
          DeadlineFits L deadline s x tr := by
        rcases hrf with hf | hbu
        · exact .inr (hf tr (by rw [htw]; rfl))
        · obtain ⟨dc', hdc', hu'⟩ := hbu inp hmem hcv
          obtain ⟨hbt, hbd, hbv⟩ := deadlineQuestions_facts (hdc := hdc') _ List.mem_cons_self
          exact .inl ⟨dc', hdc', hu'.refutes_at hbt hbd hbv M (fun n h => varSorted_of_sorted (hM n h)) hsel⟩
      obtain ⟨fd, ft, fv⟩ := stepAsk_fields L v senv chk coded inp
      exact step_keeps chk senv hdc rfl hun hS hk.below hk.keys hk.held hxd hcase hW.written hxb
        (bnd inp hmem hcv M [v.event] _ (by rw [← ht]; exact hv) hM hsel) htime
        (by rw [hvar]; exact decode_embed _ _ _ htw) hunB
    · have hna : (step v s x).outcome ≠ .accepted := by
        rcases halt with ⟨i, c, y, rfl⟩ | ⟨w, h⟩
        · exact by obtain ⟨hl, -, hs⟩ := Step.query_done s i c y; rw [hs]; exact nofun
        · rw [h]; simp
      rw [deadline.breaks_quiet tr (Step.step_quiet hna).1 (by rw [hst]) (by rw [hst])]
      simp
  rcases covered_front chk senv (coded := coded) hk hW x hivs with ⟨inp, hmem, hcv, hcw⟩ | ⟨-, -, hst, halt⟩
  · rw [hfix] at hcv hcw
    obtain ⟨hc, M, hM, hsel, hS, hxd, hcase, -⟩ := hcw
    simp only [List.append_nil] at hM hsel
    have hb : (stepAsk L v senv chk coded inp).bound.Refuted M ∨ StepFits L v s x := by
      obtain ⟨vs, hvs⟩ : ∃ vs, (stateTys v ++ inp.tys ++ []).mapM L.sort? = some vs :=
        ⟨_, by rw [List.append_nil, List.mapM_append, stateSorts_eq lf coded, SymInput.tys, StepKind.sorts_eq senv.inputs]; rfl⟩
      exact bnd inp hmem hcv M [] vs hvs (by simpa using hM) (by simpa using hsel)
    obtain ⟨-, -, -, hrel⟩ := stepAsk_step chk senv rfl hS hk.below hk.keys hk.held hxd hcase hW.written hxb hb
    by_cases hacc : (step v s x).outcome = .accepted
    · have hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f) := fun f h => by rw [hacc] at h; cases h
      obtain ⟨fo, hfo, ⟨hre0, -⟩, -, -, hfitpost⟩ := accepted_end hxd hrel hacc
      obtain ⟨_, _, hre, -, hF⟩ := (rel_end hxd hrel hno).1 fo hfo hre0
      have hevs : ∀ ev ∈ (step v s x).events, (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev)).isSome := by
        obtain ⟨evs, hevs, sv, hSd, h2⟩ := finished_events hF hno
        rw [hevs, hre, List.nil_append]
        intro ev hev
        obtain ⟨_, -, z, rfl, hz⟩ := forall2_mem_left h2 _ (List.mem_map_of_mem hev)
        exact embed_of_relV _ hevE _ _ hz
      refine ⟨hevs, fun tr hG => ?_, fun _ => hfitpost⟩
      obtain ⟨tw, htw⟩ := Option.isSome_iff_exists.1 hG
      exact trig tr tw htw
    · obtain ⟨hdata, hnow⟩ := rel_quiet hxd hrel hacc
      exact keeps_quiet hacc hdata hnow
  · exact keeps_idle hst halt

theorem state_keeps {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (senv : ServiceEnv L v lf)
    {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event}
    {s : State v} {x : Input v}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Of lf (s.front x) x →
      DeadlineObligation L chk senv coded deadline inp)
    (hk : Step.Kept s) (hW : Within L.count L.written s) (hxb : L.written.input x = true)
    (hx : (inputVals L chk.callerStructureFree x).isSome ∨
      step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩)
    (hfit : StepFits L v s x ∨ ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v),
      inp.kind.Of lf (s.front x) x → BoundObligation L v chk senv coded False inp)
    (hrf : (∀ tr, (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome → DeadlineFits L deadline s x tr) ∨
      ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Of lf (s.front x) x →
        DeadlineBoundUnsat L chk senv coded deadline inp) :
    deadline.Keeps (instFitsAt L.count v.machines) (fun tr => (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome)
      s x := by
  refine keeps_front.1 (state_keeps_fixed chk senv hl (Step.front_front s x)
    (hk.front x) (within_front hW x) hxb (hx.imp_right fun h => Step.step_notEnabled (by
      rw [(Step.step_front s x).1, h])) (hfit.imp_left stepFits_front.2)
    (hrf.imp_left fun h tr htr => deadlineFits_front.2 (h tr htr)))

/-- What the kind's question whether the deadline breaks, where unsatisfiable, shows of the steps `A`, each within the
bounds or of a kind whose bound questions are unsatisfiable. -/
theorem keeps_of_questions {lf : LayoutFacts v} [Runnable v] {chk : Checked v} {senv : ServiceEnv L v lf} {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event} {inp : SymInput lf senv.nT} (hm : inp ∈ proveInputs v lf senv.nT (stateWidth v))
    (hl : DeadlineObligation L chk senv coded deadline inp) {A : State v → Input v → Prop}
    (hA : ∀ s x, A s x → (StepFits L v s x ∨ BoundObligation L v chk senv coded False inp) ∧
      (DeadlineStepFits L deadline s x ∨ DeadlineBoundUnsat L chk senv coded deadline inp)) :
    inp.kind.Safe L lf chk.callerStructureFree A (KeepsDeadline L deadline) := by
  intro s x h hof ha
  have only {P : SymInput lf senv.nT → Prop} (hP : P inp) : ∀ inp' ∈ proveInputs v lf senv.nT (stateWidth v), inp'.kind.Of lf (s.front x) x → P inp' :=
    fun _ hm' hof' => proveInputs_unique hm hm' (hof.unique hof') ▸ hP
  obtain ⟨hf, hd⟩ := hA s x ha
  exact state_keeps chk senv (only hl) h.kept h.within h.written (.inl h.fits) (hf.imp_right fun h => only h) (hd.imp_right fun h => only h)

theorem keeps_of_kinds {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (senv : ServiceEnv L v lf) (coded : StateCoded L lf)
    {deadline : DeadlineV T Nat v.data v.event} {A : State v → Input v → Prop} {s : State v} {x : Input v}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Of lf (s.front x) x →
      inp.kind.Safe L lf chk.callerStructureFree A (KeepsDeadline L deadline))
    (h : InScope L chk.callerStructureFree s x ∨ step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩) (hA : A s x) :
    KeepsDeadline L deadline s x := by
  rcases h with h | hu
  · rcases step_covered chk senv coded h with ⟨inp, hm, hof⟩ | ⟨-, hst, halt⟩
    · exact hl inp hm hof s x h hof hA
    · exact keeps_idle hst halt
  · exact keeps_idle (by rw [hu]) (.inr ⟨_, hu⟩)

theorem eachStep_keeps {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (he : v.Equivariant) (senv : ServiceEnv L v lf)
    (coded : StateCoded L lf) {deadline : DeadlineV T Nat v.data v.event} {b d : Prop}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Safe L lf chk.callerStructureFree
      (fun s x => (StepFits L v s x ∨ b) ∧ (DeadlineStepFits L deadline s x ∨ d)) (KeepsDeadline L deadline)) :
    (xs : List (Input v)) → (s : State v) → Step.Kept s → Step.ValidRun s xs →
    Step.EachStep (DeadlineScope L chk.callerStructureFree deadline b d) s xs → Step.EachStep (KeepsDeadline L deadline) s xs
  | [], _, _, _, _ => trivial
  | _ :: xs, _, hk, ⟨hx, hxs⟩, ⟨⟨hW, hxb, hin, hA⟩, hsc⟩ =>
    ⟨keeps_of_kinds chk senv coded (fun inp hm _ => hl inp hm) (hin.imp_left fun h => ⟨hk, hW, hxb, h⟩) hA,
      eachStep_keeps chk he senv coded hl xs _ (hk.step he hx) hxs hsc⟩

theorem deadline_scoped {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (he : v.Equivariant) (senv : ServiceEnv L v lf)
    (coded : StateCoded L lf) {deadline : DeadlineV T Nat v.data v.event} {b d : Prop}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Safe L lf chk.callerStructureFree
      (fun s x => (StepFits L v s x ∨ b) ∧ (DeadlineStepFits L deadline s x ∨ d)) (KeepsDeadline L deadline))
    (hinit : Step.invariants (Step.State.init v) = []) (xs : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) xs)
    (hscope : Step.EachStep (DeadlineScope L chk.callerStructureFree deadline b d) (Step.State.init v) xs) :
    ¬ deadline.Violated ((run v (Step.State.init v) xs).2.map Stepped.moment) :=
  not_violated deadline _ _ xs _ (eachStep_keeps chk he senv coded hl xs _ (.init chk he hinit) hvalid hscope)

theorem scope_of_bounds {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (he : v.Equivariant) (senv : ServiceEnv L v lf)
    (coded : StateCoded L lf) {deadline : DeadlineV T Nat v.data v.event} {b d : Prop} (hin : inputsFit L lf = true)
    (hs : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Safe L lf chk.callerStructureFree (fun _ _ => True) (StaysWithin L))
    (hb : b) (hd : d) : (xs : List (Input v)) → (s : State v) → Step.Kept s → Within L.count L.written s → Step.ValidRun s xs →
    (∀ y ∈ xs, L.written.input y = true) → Step.EachStep (DeadlineScope L chk.callerStructureFree deadline b d) s xs
  | [], _, _, _, _, _ => trivial
  | x :: xs, _, hk, hW, ⟨hx, hxs⟩, hib =>
    have hxb := hib x List.mem_cons_self
    ⟨⟨hW, hxb, inputs_fit chk hin hk x hxb, .inr hb, .inr hd⟩,
      scope_of_bounds chk he senv coded hin hs hb hd xs _ (hk.step he hx)
        (run_within chk he senv coded hin hs [x] hk hW ⟨hx, trivial⟩ (by simpa using hxb))
        hxs fun y hy => hib y (List.mem_cons_of_mem _ hy)⟩

end

section
variable {L : Layout T} {M : SolverModel} {v : ServiceV T} 

theorem deadline_decode {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (senv : ServiceEnv L v lf)
    {coded : StateCoded L lf} {inp : SymInput lf senv.nT} (hbase : inp.base = stateWidth v)
    {deadline : DeadlineV T Nat v.data v.event} {dc : DeadlineCode L deadline}
    {hdc : dc.Ok senv.tab}
    (hM : ∀ n (h : n < (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target.tys.length),
      VarSorted L lf.table (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target.tys[n] (M.vars n))
    (hctx : ∀ c ∈ (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target.contextScript.tree.asserts, Holds M c) :
    ∃ s x tr, (stepAsk L v senv chk coded inp).S.val.decode (stepAsk L v senv chk coded inp).kind.tab M L lf = some s ∧
      inp.decode M L chk.callerStructureFree = some x ∧ decodeV (T := T) L v.event (M.vars (trigVar inp)) = some tr := by
  obtain ⟨ht, -, -⟩ := deadlineQuestions_facts (hdc := hdc) _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hall, -, -⟩ := deadlineQuestions_asked (hdc := hdc) (rfl : stepAsk L v senv chk coded inp = _)
  obtain ⟨htab, hq, -⟩ := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let E := deadlineGoals L chk coded senv deadline dc hdc inp _ rfl
  have hG := And.intro E.le (deadlineGoals_keeps L chk coded senv deadline dc hdc inp _ rfl _ (TermTable.Le.refl _))
  -- Rewritten per assertion: in the whole statement, `rw` would try every other table projection against `htab`.
  have hctx' : ∀ c ∈ (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target.asked.val.context,
      (deadlineGoals L chk coded senv deadline dc hdc inp _ rfl).tab.Holds M c := fun c hc => by
    have h := ((deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target.contextScript.holds_iff M).1 hctx c hc
    rwa [htab] at h
  rw [ht] at hM
  have hin := inp.kind.tys_isStructureFree (lf := lf) chk.callerStructureFree
  have hst := sorted_append_left (B := inp.tys ++ [v.event]) (by simpa using hM) (stateTys_isStructureFree lf)
  have hip0 := sorted_append_right (A := stateTys v) (B := inp.tys)
    (fun n h => by
      have h' : n < (stateTys v ++ inp.tys ++ [v.event]).length := by simp at h ⊢; omega
      have := hM n h'
      rwa [List.getElem_append_left h] at this)
    fun t ht => lf.isStructureFree_push (inp.kind.tys_within t ht) (hin t ht)
  have hip : ∀ n (h : n < inp.tys.length), Sorted L T inp.tys[n] (M.vars ((stateTys v).length + n)) := fun n h =>
    (lf.Sorted_push _ (inp.kind.tys_within _ (List.getElem_mem h)) _).1 (hip0 n h)
  have K := stepAsk_means L v senv chk coded inp (TermTable.Le.refl _)
  obtain ⟨wf, iwf, below, _, _, _, _, _, _, hcx, -, -, htot, -, hitot, -⟩ := K.contextMeans
  have hX : ∀ c ∈ (stepAsk L v senv chk coded inp).kind.val.context,
      (stepAsk L v senv chk coded inp).kind.tab.Holds M c := fun c hc =>
    (TermTable.Holds.le hG.1 ((stepAsk L v senv chk coded inp).kind.val.valid_context _ hc).1).1
      (hctx' c (by rw [hq]; exact List.mem_append_left _ (List.mem_append_left _ hc)))
  rw [hcx] at hX
  obtain ⟨s, hs⟩ := vars_decode 0 lf K.vars htot (hX wf (by simp)) (hX below (by simp)) hst
  obtain ⟨x, hx⟩ := hitot M (by rw [SymInput.vars, hbase]; exact forall2_range_vars inp.tys _ hip) (hX iwf (by simp))
  have hev : v.event.isStructureFree lf.table = true :=
    lf.isStructureFree_push lf.tys.event v.event_isStructureFree
  have hsrt : Sorted L T v.event (M.vars (trigVar inp)) := by
    have hlt : trigVar inp < (stateTys v ++ inp.tys ++ [v.event]).length := by simp [trigVar, stateWidth]
    have heq : (stateTys v ++ inp.tys ++ [v.event])[trigVar inp] = v.event := by
      simp [trigVar, stateWidth, List.getElem_append_right]
    have := hM (trigVar inp) hlt
    rw [heq] at this
    exact (lf.Sorted_push _ lf.tys.event _).1 (sorted_of_varSorted hev this)
  have hsome := (hG.2.1 M hsrt).1 (hctx' _ (by rw [hq]; exact List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.1 hsome
  exact ⟨s, x, tr, hs, hx, htr⟩

theorem deadline_cti {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (senv : ServiceEnv L v lf)
    {coded : StateCoded L lf} {deadline : DeadlineV T Nat v.data v.event}
    {dc : DeadlineCode L deadline} {hdc : dc.Ok senv.tab} {inp : SymInput lf senv.nT}
    (hM : ∀ c ∈ (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target.script.tree.asserts, Holds M c)
    {s : State v}
    (hS : (stepAsk L v senv chk coded inp).S.val.decode (stepAsk L v senv chk coded inp).kind.tab M L lf = some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    {tr : v.event.den0 T} (htr : decodeV (T := T) L v.event (M.vars (trigVar inp)) = some (Ty.up _ v.event_isStructureFree tr)) :
    deadline.breaks s x tr ≠ [] := by
  obtain ⟨hall, -, h2⟩ := deadlineQuestions_asked (hdc := hdc) (rfl : stepAsk L v senv chk coded inp = _)
  obtain ⟨htab, hq, -⟩ := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let E := deadlineGoals L chk coded senv deadline dc hdc inp _ rfl
  have hG := And.intro E.le (deadlineGoals_keeps L chk coded senv deadline dc hdc inp _ rfl _ (TermTable.Le.refl _))
  obtain ⟨-, -, hgoal, hrel⟩ := ask_soundOf chk senv rfl (q := (deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target) (by rw [htab]; exact hG.1) ⟨hq, h2⟩
    (((deadlineQuestions L chk coded senv deadline dc hdc inp _ rfl).target.script.holds_iff M).1 hM) hS hx hG.1
  rw [htab] at hgoal
  have hR := StateRel.le hG.1 (stepAsk L v senv chk coded inp).S.valid (decode_state hS)
  have E := hG.2.2 M s x tr hR hx hrel (decode_rel _ _ _ htr)
  obtain ⟨-, -, -, -, hb⟩ := E.2.1 hgoal
  intro hnil
  have hun : ∀ p, deadline.broken s x tr p = false := fun p => by
    simp only [DeadlineV.breaks, List.filter_eq_nil_iff, List.mem_cons, List.not_mem_nil, or_false] at hnil
    cases p <;> simpa using hnil _ (by simp)
  rcases hb with h | ⟨-, h | h⟩ <;> simp [hun] at h

end

end Tazuna.Smt
