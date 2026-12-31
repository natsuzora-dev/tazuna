import Next.Prove.Search

/-! **What the answer to a question says**, whatever the search did on the way. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Smt Tazuna.Ask

variable {us : Unknowns} {ps : List (Term us.tys .bool)} {g : Term us.tys .bool}

/-- **`proved` is a proof.** Where the solver says `unsat` only of a script that no model satisfies, a
question that ends as `proved` is true: on every state, of values of the unknowns' types, on which the
premises run to true, so does the goal. -/
theorem proved_runs_true (hn : us.Named) {limits : Limits} {cost : Cost}
    (h : (prove limits us ps g).Gives (.proved, cost)) (e : Env Run us.tys) (he : EnvHas e)
    (hp : ∀ p, p ∈ ps → run p e = .b true) : run g e = .b true := by
  obtain ⟨end_, _, h⟩ := Talk.gives_bind h
  revert h
  split
  · exact fun h => by cases h
  · exact fun h => by cases h
  · split
    · exact fun h => by cases h
    · rintro ⟨yes, hu, h⟩
      cases yes
      · cases h
      · exact unsat_runs_true hn (hu rfl) e he hp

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
