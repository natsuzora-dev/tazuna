import Tazuna.Prove.Search

/-! Talking to a z3 process, given its two ends. Nothing here starts one.

One process answers many questions. Each starts with `(reset)`, so none sees what was said for another,
and the one answer that is believed is to a script that was sent alone. -/

namespace Tazuna.Prove

/-- z3 at work: where to write to it, and a line of what it prints, which ends with `lineEnd`. -/
structure Solver where
  send : String → IO Unit
  line : IO String
  lineEnd : String := "\n"

namespace Solver

/-- z3's own limit counts its work and not its time, and its seeds are fixed, so a question has one
answer on every machine. Values are printed whole, without names for their parts. -/
def header (limits : Limits) : String := s!"\
(reset)
(set-option :rlimit {limits.work})
(set-option :smt.random_seed 0)
(set-option :sat.random_seed 0)
(set-option :pp.max_depth 4294967295)
(set-option :pp.min_alias_size 4294967295)
(set-option :tactic.default_tactic smt)
(set-option :produce-unsat-assumptions true)
"

/-- No line z3 prints of itself is this one. -/
private def mark : String := "tazuna: answered"

/-- Sends these lines and gives all that z3 prints to them, each line with `\n` at its end. -/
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

/-- What the talk ends with, and the script that was asked alone, where one was. -/
def run {α : Type} (z : Solver) (limits : Limits) (t : Talk α) : IO (α × String) := do
  z.send (header limits)
  go t ""
where
  go : Talk α → String → IO (α × String)
    | .done a, script => return (a, script)
    | .ask lines k, script => do go (k (← z.answer lines)) script
    | .settle _ t _ k, _ => do
      let says := verdict? (← z.answer (header limits ++ t))
      z.send (header limits)
      go (k says) t

end Solver

end Tazuna.Prove
