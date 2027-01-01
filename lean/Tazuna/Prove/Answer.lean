import Tazuna.Smt.Text

/-! What a solver prints: its verdict, and the values it gives to names. -/

namespace Tazuna.Prove

open Tazuna.Smt

inductive Verdict where
  | sat | unsat | unknown

/-- The verdict, where it printed one and nothing else. -/
def verdict? (printed : String) : Option Verdict :=
  match printed.trimAscii.toString with
  | "sat" => some .sat
  | "unsat" => some .unsat
  | "unknown" => some .unknown
  | _ => none

mutual

def sval? : Text.SExp → Option SVal
  | .txt s => some (.txt s)
  | .word "true" => some (.tf true)
  | .word "false" => some (.tf false)
  | .word w => match Text.nat? w.toList, Text.parts? 'c' w with
      | some n, _ => some (.num n)
      | _, some [_, k] => some (.dat k [])
      | _, _ => none
  | .list [.word "-", .word w] => (Text.nat? w.toList).map fun n => .num (-n)
  | .list (.word c :: xs) => match Text.parts? 'c' c with
      | some [_, k] => (svals? xs).map (.dat k)
      | _ => none
  | .list _ => none

def svals? : List Text.SExp → Option (List SVal)
  | [] => some []
  | x :: xs => do return (← sval? x) :: (← svals? xs)

end

private def expression? (printed : String) : Option Text.SExp :=
  match (Text.tokens (.word []) [] printed.toList).bind (Text.parse [] []) with
  | some [e] => some e
  | _ => none

/-- `((s1 5) (s2 true))`: each part and its value. -/
def values? (printed : String) : Option (List (Nat × SVal)) := do
  let .list xs ← expression? printed | none
  xs.mapM fun
    | .list [.word n, v] => do return (← Text.named? 's' n, ← sval? v)
    | _ => none

/-- `(g1 g4)`: the guesses that cannot all be so. -/
def guesses? (printed : String) : Option (List Nat) := do
  let .list xs ← expression? printed | none
  xs.mapM fun
    | .word n => Text.named? 'g' n
    | _ => none

end Tazuna.Prove
