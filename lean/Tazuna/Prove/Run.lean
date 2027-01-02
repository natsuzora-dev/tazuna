import Tazuna.Prove.Rounds

/-! Talking to a z3 process, given its two ends. Nothing here starts one.

One process answers many questions. Each starts with `(reset)`, so none sees what was said for another, and the one
answer that is believed is to a script that was sent alone. -/

namespace Tazuna.Prove

structure Solver where
  send : String → IO Unit
  line : IO String
  lineEnd : String := "\n"

namespace Solver

/-- No line z3 prints of itself is this one. -/
private def mark : String := "tazuna: answered"

def answer (z : Solver) (lines : String) : IO String := do
  z.send s!"{lines}(echo \"{mark}\")\n"
  let rec go : Nat → String → IO String
    | 0, _ => throw (.userError "z3 printed too much")
    | fuel + 1, acc => do
        let l ← z.line
        if l.isEmpty then throw (.userError s!"z3 stopped: {acc}")
        let l := (l.dropSuffix? z.lineEnd).elim l fun l => l.toString ++ "\n"
        if l == mark ++ "\n" then return acc
        go fuel (acc ++ l)
  go 1000000 ""

def run {α : Type} (z : Solver) (limits : Limits) (t : Talk α) : IO (α × String) := do
  go t ""
where
  go : Talk α → String → IO (α × String)
    | .done a, script => return (a, script)
    | .ask lines k, script => do go (k (← z.answer lines)) script
    | .settle _ t _ k, _ => do
      go (k (verdict? (← z.answer (header limits ++ t)))) t

end Solver

end Tazuna.Prove
