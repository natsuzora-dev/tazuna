import Next.Ask.Question

/-! A question by name: what is not known, what is given of it, and what should follow. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Ask

structure Question where
  /-- what happens, and the rule that has to hold after it -/
  move : String
  rule : String
  us : Unknowns
  premises : List (Term us.tys .bool)
  goal : Term us.tys .bool

/-- Whether the premises have a state at all. Of premises that have none anything follows. -/
def Question.premisesAlone (q : Question) : Question :=
  { q with rule := "(the premises alone)", goal := .bool false }

end Tazuna.Prove
