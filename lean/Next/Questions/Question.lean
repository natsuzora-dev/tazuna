import Next.Meaning
import Next.Ask.Exists
import Next.Ask.Valid

/-! A question: what is not known, what is given of it, and what should follow. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Ask

/-- The formulas of what is given. The questions about one move are given the same and share them. -/
abbrev Formulas (us : Unknowns) (premises : List (Term us.tys .bool)) : Type :=
  { l : List Smt.Exp // l = premises.map us.formula }

structure Question where
  /-- what happens, and the rule that has to hold after it -/
  move : String
  target : Meaning.Target
  us : Unknowns
  premises : List (Term us.tys .bool)
  goal : Term us.tys .bool
  formulas : Formulas us premises := ⟨_, rfl⟩

/-- **The question is true**: on every state, of values of the unknowns' types, on which all that is given
runs to true, so does the goal. -/
def Question.True (q : Question) : Prop :=
  ∀ e : Env Run q.us.tys, EnvHas e → (∀ p, p ∈ q.premises → run p e = .b true) → run q.goal e = .b true

end Tazuna.Questions
