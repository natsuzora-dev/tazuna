import Next.Prove.Search

/-! **What the answer to a question says**, whatever the search did on the way. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Smt Tazuna.Ask

variable {us : Unknowns} {ps : List (Term us.tys .bool)} {g : Term us.tys .bool}

/-- **A proof**: all that is given and that the goal does not hold, with whatever was picked, and a glance shows
that it cannot all be true, or no model satisfies the script. -/
def Proof (us : Unknowns) (ps : List (Term us.tys .bool)) (g : Term us.tys .bool) : Prop :=
  ∃ said : Said (All (us.question ps g)), said.clash = true ∨ Unsat said.script

/-- Where there is one, the question is true: on every state, of values of the unknowns' types, on which the
premises run to true, so does the goal. -/
theorem Proof.runs_true (hn : us.Named) : Proof us ps g → ∀ e : Env Run us.tys, EnvHas e →
    (∀ p, p ∈ ps → run p e = .b true) → run g e = .b true
  | ⟨_, .inl h⟩ => none_runs_true hn (Said.clash_sound h)
  | ⟨s, .inr h⟩ => unsat_runs_true hn s h

/-- **`proved` is a proof**, where the solver says `unsat` only of a script that no model satisfies. -/
theorem proof_of_proved {limits : Limits} {cost : Cost} {said : Said (All (us.question ps g))}
    (h : (prove limits us ps g said).Gives (.proved, cost)) : Proof us ps g := by
  unfold prove at h
  split at h
  · rename_i hc; exact ⟨said, .inl hc⟩
  obtain ⟨end_, _, h⟩ := Talk.gives_bind h
  revert h
  split
  · exact fun h => by cases h
  · exact fun h => by cases h
  · dsimp only
    split
    · exact fun h => by cases h
    · rintro ⟨yes, hu, h⟩
      cases yes
      · cases h
      · exact ⟨_, .inr (hu rfl)⟩

/-- **`open` is a counterexample**: the goal does not follow from the premises. -/
theorem Breaks.not_true {e : Env Run us.tys} (h : Breaks us ps g e) :
    ¬ ∀ e : Env Run us.tys, EnvHas e → (∀ p, p ∈ ps → run p e = .b true) → run g e = .b true :=
  fun all => by
    have hp := fun p hm => (h.2.1 p hm : (run p e).toBool = true)
    have : run g e = .b true := all e h.1 fun p hm => by
      have := hp p hm
      cases hv : run p e <;> simp_all [Val.toBool]
    have hg := h.2.2
    rw [this] at hg; cases hg

end Tazuna.Prove
