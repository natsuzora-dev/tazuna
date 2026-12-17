import Tazuna.Smt.Step
import Tazuna.Smt.Like

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

/-- The two inputs are of one input kind, at the same pending slot, and differ at most in their terms. -/
def SymInput.Same {lf : LayoutFacts v} {n : Nat} : SymInput L v lf n → SymInput L v lf n → Prop
  | .command i .., .command i' .. => i = i'
  | .query i .., .query i' .. => i = i'
  | .event i _, .event i' _ => i = i'
  | .response k j .., .response k' j' .. => k = k' ∧ j = j'
  | .clock _, .clock _ => True
  | .timer j _, .timer j' _ => j = j'
  | _, _ => False

theorem SymInput.same_refl {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) : inp.Same inp := by
  cases inp <;> simp [SymInput.Same]

theorem encodeStepWith_like {lf : LayoutFacts v} (P : List (AnySite T)) (senv : ServiceEnv L P v lf) (parts parts' : StepParts L v lf)
    {S S' : SymState L v} {inp inp' : SymInput L v lf senv.nT} (hs : inp.Same inp') :
    Fwd (fun _ _ => True) (encodeStepWith L P v senv parts S inp) (encodeStepWith L P v senv parts' S' inp') := by
  unfold encodeStepWith
  cases inp <;> cases inp' <;> simp only [SymInput.Same] at hs <;> exact fwd_ok trivial

theorem encodeStep_like {lf : LayoutFacts v} (P : List (AnySite T)) (senv : ServiceEnv L P v lf) {S S' : SymState L v}
    {inp inp' : SymInput L v lf senv.nT} (hs : inp.Same inp') :
    Fwd (fun _ _ => True) (encodeStep L P v senv S inp) (encodeStep L P v senv S' inp') :=
  encodeStepWith_like P senv _ _ hs

end

end Tazuna.Smt
