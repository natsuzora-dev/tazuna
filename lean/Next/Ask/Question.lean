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

/-- Where in no reading all of them are true, the goal runs to true on every state, of values of the unknowns'
types, on which the premises do. -/
theorem none_runs_true {us : Unknowns} (hn : us.Named) {ps : List (Term us.tys .bool)} {g : Term us.tys .bool}
    (h : ∀ (I : Interp) (ρ : Asn), ¬ All (us.question ps g) I ρ)
    (e : Env Run us.tys) (he : EnvHas e) (hp : ∀ p, p ∈ ps → run p e = .b true) : run g e = .b true :=
  runs_true hn (fun I ρ hf hp => Classical.byContradiction fun hg => h I ρ fun f hm => by
    simp only [Unknowns.question, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | ⟨p, hm, rfl⟩ | rfl
    · exact hf
    · exact hp p hm
    · unfold Holds at hg ⊢; rw [evalE_negS]; simpa using hg) e he hp

/-- **A solver's `unsat` is a proof**, for any unknowns, any premises and any goal, whatever was picked: where no
model satisfies the script. -/
theorem unsat_runs_true {us : Unknowns} (hn : us.Named) {ps : List (Term us.tys .bool)} {g : Term us.tys .bool}
    (s : Said (All (us.question ps g))) (h : Unsat s.script) (e : Env Run us.tys) (he : EnvHas e)
    (hp : ∀ p, p ∈ ps → run p e = .b true) : run g e = .b true :=
  none_runs_true hn (s.script_sound h) e he hp

end Tazuna.Ask
