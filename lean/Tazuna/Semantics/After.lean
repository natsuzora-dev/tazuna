import Tazuna.Semantics.Sites

namespace Tazuna.Ir.Step

variable (T : List TypeDecl) {v : ServiceV}

/-- What a step's events and internal steps leave before the invariant check, or none when the step ends before
it: Invalid, rejected, a fault, a query, a refused clock line, a timer not due. -/
def settled (s : State v) (x : Input v) : Option (Acc v) :=
  (begins T s x).bind fun a => (settle T v.cascadeNat a).toOption

theorem step_of_begins {s : State v} {x : Input v} {a : Acc v} (h : begins T s x = some a) :
    ∃ s0, step T v s x = finish T s0 (.ok a) := by
  simp only [begins] at h
  cases hb : begin T s x with
  | done _ => simp [hb, Begun.acc] at h
  | cascade e =>
    cases e with
    | error f => simp [hb, Begun.acc, Except.toOption] at h
    | ok a' =>
      simp only [hb, Begun.acc, Except.toOption, Option.some.injEq] at h
      subst h
      exact ⟨base s x, by simp only [step, hb, Begun.finish_cascade]⟩

end Step

theorem step_settled (T : List TypeDecl) {v : ServiceV} (s : State v) (x : Input v) {a : Step.Acc v}
    (h : Step.settled T s x = some a) :
    step T v s x = match Step.invariants a.state with
      | b :: bs => ⟨(step T v s x).state, .halted (.fault (.invariant (b :: bs))), [], []⟩
      | [] => ⟨a.state, .accepted, a.events, a.out⟩ := by
  obtain ⟨a0, hb, hs⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s0, hstep⟩ := Step.step_of_begins T hb
  cases hs' : Step.settle T v.cascadeNat a0 with
  | error => simp [hs', Except.toOption] at hs
  | ok b =>
    simp only [hs', Except.toOption, Option.some.injEq] at hs
    subst hs
    rw [hstep]
    unfold Step.finish Step.ended
    simp only [bind, Except.bind, hs']
    cases Step.invariants b.state <;> rfl

theorem step_invariants (T : List TypeDecl) {v : ServiceV} (s : State v) (x : Input v) (h : Step.invariants s = []) :
    Step.invariants (step T v s x).state = [] := by
  refine Step.step_keeps T (fun s => Step.invariants s = []) h h fun s0 r h0 _ => ?_
  unfold Step.finish Step.ended
  split
  · exact h0
  · split
    · exact h0
    · assumption

theorem run_invariants (T : List TypeDecl) {v : ServiceV} : (s : State v) → (is : List (Input v)) →
    Step.invariants s = [] → Step.invariants (run T v s is).1 = []
  | _, [], h => h
  | s, x :: is, h => run_invariants T (step T v s x).state is (step_invariants T s x h)

end Tazuna.Ir
