import Next.Ask.Valid
import Next.Smt.Script

/-! **From a solver's answer to the spec.** A question asks whether some state makes the premises run
to true and the goal not. Its script is what a solver is given, and its `unsat` is enough: this file
joins the two halves, what a script says of its formulas and what the formulas say of the runs. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-- The formulas that are all true just where the premises are and the goal is not. -/
def Unknowns.question (us : Unknowns) (ps : List (Term us.tys .bool)) (g : Term us.tys .bool) :
    List Exp := us.facts :: ps.map us.formula ++ [Exp.negS (us.formula g)]

/-- The script of the question, with what these picks say. -/
def Unknowns.script (us : Unknowns) (ps : List (Term us.tys .bool)) (g : Term us.tys .bool)
    (picks : List Pick) : List Command := Smt.script (us.question ps g) picks

theorem valid_of_unsat {us : Unknowns} {ps : List (Term us.tys .bool)} {g : Term us.tys .bool}
    {picks : List Pick} (h : Unsat (us.script ps g picks)) : Valid us ps g := fun I ρ hf hp =>
  Classical.byContradiction fun hg => script_sound _ picks h I ρ fun f hm => by
    simp only [Unknowns.question, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | ⟨p, hm, rfl⟩ | rfl
    · exact hf
    · exact hp p hm
    · unfold Holds at hg ⊢; rw [evalE_negS]; simpa using hg

/-- **A solver's `unsat` is a proof.** For any unknowns, any premises and any goal, whatever the
picks: where no model satisfies the script, the goal runs to true on every state, of values of the
unknowns' types, on which the premises do. -/
theorem unsat_runs_true {us : Unknowns} (hn : us.Named) {ps : List (Term us.tys .bool)}
    {g : Term us.tys .bool} {picks : List Pick} (h : Unsat (us.script ps g picks))
    (e : Env Run us.tys) (he : EnvHas e) (hp : ∀ p, p ∈ ps → run p e = .b true) :
    run g e = .b true := runs_true hn (valid_of_unsat h) e he hp

end Tazuna.Ask
