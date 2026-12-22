import Tazuna.Smt.Step

/-! Inputs that differ only in their terms, whose steps are encoded alike. -/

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

end

end Tazuna.Smt
