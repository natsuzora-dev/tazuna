import Tazuna.Semantics.Step

/-! The state a step reaches before it checks the invariants. A step that breaks an invariant leaves the state it began
with, so a counterexample shows this state as `after`; `step_settled` ties it to `step`. -/

namespace Tazuna.Ir.Step

variable (T : List TypeDecl) {v : ServiceV}

/-- What a step's events and internal steps leave before the invariant check, or none when the step ends before
it: Invalid, rejected, a fault, a query, a refused clock line, a timer not due. -/
def settled (s : State v) : Input v → Option (Acc v)
  | .command i caller input =>
    match execCommand T { state := s } (v.commands.get i) (outside caller) input with
    | .ok (.accepted a) => (settle T v.cascadeNat a).toOption
    | _ => none
  | .query .. => none
  | .answer to ⟨t, value⟩ =>
    match s.pending.find? (·.id == to) with
    | none => none
    | some p => match Ty.same t (answerTy p.request.output p.request.rejection) with
      | none => none
      | some ⟨h⟩ => match broken (p.request.holds (h ▸ value)) with
        | _ :: _ => none
        | [] => (applyEvents T { state := { s with pending := s.pending.filter (·.id != to) } }
            (p.request.onAnswer.fn (h ▸ value, ())) >>= settle T v.cascadeNat).toOption
  | .event i value =>
    (applyEvents T { state := s } [(v.subscribes.get i).wrap.fn (value, ())] >>= settle T v.cascadeNat).toOption
  | .clock time t =>
    match clockRefusal s time with
    | some _ => none
    | none =>
    match fire { s with now := time } t with
    | none => none
    | some (s', effs) => (start { state := s' } effs >>= settle T v.cascadeNat).toOption

end Step

/-- Where a step gets to its invariant check, its outcome names every invariant the state it reached breaks, else
accepted with that state. -/
theorem step_settled (T : List TypeDecl) {v : ServiceV} (s : State v) (x : Input v) {a : Step.Acc v}
    (h : Step.settled T s x = some a) :
    step T v s x = match Step.invariants a.state with
      | b :: bs => ⟨(step T v s x).state, .fault (.invariant (b :: bs)), [], []⟩
      | [] => ⟨a.state, .accepted, a.events, a.out⟩ := by
  have fin : ∀ (s0 : State v) (r : Except Fault (Step.Acc v)) (o : Outcome),
      (r >>= Step.settle T v.cascadeNat).toOption = some a →
      Step.finish T s0 r o = match Step.invariants a.state with
        | b :: bs => ⟨s0, .fault (.invariant (b :: bs)), [], []⟩
        | [] => ⟨a.state, o, a.events, a.out⟩ := by
    intro s0 r o hr
    unfold Step.finish
    cases hs : r >>= Step.settle T v.cascadeNat with
    | error => simp [hs, Except.toOption] at hr
    | ok b =>
      simp only [hs, Except.toOption, Option.some.injEq] at hr
      subst hr
      rfl
  cases x with
  | command i caller input =>
    simp only [Step.settled] at h
    split at h <;> try cases h
    rename_i a0 he
    have := fin { s with fresh := s.fresh + 1 } (.ok a0) .accepted h
    simp only [step, he, this]
    split <;> rfl
  | query => cases h
  | answer to w =>
    obtain ⟨t, value⟩ := w
    simp only [Step.settled] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i hh
        split at h
        · cases h
        · rename_i hb
          simp only [step, hp, hh, hb]
          rw [fin _ _ _ h]
          split <;> rfl
  | event i value =>
    simp only [Step.settled] at h
    simp only [step]
    rw [fin _ _ _ h]
    split <;> rfl
  | clock time t =>
    simp only [Step.settled] at h
    split at h
    · cases h
    · rename_i hcr
      split at h
      · cases h
      · rename_i s' effs hf
        simp only [step, hcr, hf]
        rw [fin _ _ _ h]
        split <;> rfl

/-- A step keeps a state whose invariants hold: a step that faults, or ends before its end, leaves the state it began
with (the fresh counter aside, which no invariant reads), and one that ends commits only a state whose invariants
hold. So every state a run reaches from a state whose invariants hold is one. -/
theorem step_invariants (T : List TypeDecl) {v : ServiceV} (s : State v) (x : Input v) (h : Step.invariants s = []) :
    Step.invariants (step T v s x).state = [] := by
  have fin : ∀ (s0 : State v) (r : Except Fault (Step.Acc v)) (o : Outcome), Step.invariants s0 = [] →
      Step.invariants (Step.finish T s0 r o).state = [] := by
    intro s0 r o h0
    unfold Step.finish
    split
    · exact h0
    · split
      · exact h0
      · assumption
  have hs' : Step.invariants { s with fresh := s.fresh + 1 } = [] := h
  cases x with
  | command i caller input =>
    simp only [step]
    split
    · exact hs'
    · exact hs'
    · exact hs'
    · exact fin _ _ _ hs'
  | query i caller input =>
    simp only [step]
    split <;> exact h
  | answer to w =>
    obtain ⟨t, value⟩ := w
    simp only [step]
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · exact fin _ _ _ h
  | event i value => exact fin _ _ _ h
  | clock time t =>
    simp only [step]
    split
    · exact h
    · split
      · exact h
      · exact fin _ _ _ h

/-- Every state a run reaches from a state whose invariants hold is one whose invariants hold. -/
theorem run_invariants (T : List TypeDecl) {v : ServiceV} : (s : State v) → (is : List (Input v)) →
    Step.invariants s = [] → Step.invariants (run T v s is).1 = []
  | _, [], h => h
  | s, x :: is, h => run_invariants T (step T v s x).state is (step_invariants T s x h)

end Tazuna.Ir
