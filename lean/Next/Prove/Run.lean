import Next.Prove.Talk

/-! Talking to a z3 process, given its two ends. Nothing here starts one.

One process answers many questions. Each starts with `(reset)`, so none sees what was said for another,
and the one answer that is believed is to a script that was sent alone. -/

namespace Tazuna.Prove

/-- z3 at work: where to write to it, and a line of what it prints. -/
structure Solver where
  send : String → IO Unit
  line : IO String

namespace Solver

/-- z3's own limit counts its work and not its time, and its seeds are fixed, so a question has one
answer on every machine. Values are printed whole, without names for their parts. -/
def header : String := "\
(reset)
(set-option :rlimit 10000000)
(set-option :smt.random_seed 0)
(set-option :sat.random_seed 0)
(set-option :pp.max_depth 4294967295)
(set-option :pp.min_alias_size 4294967295)
(set-option :tactic.default_tactic smt)
(set-option :produce-unsat-assumptions true)
"

/-- No line z3 prints of itself is this one. -/
private def mark : String := "tazuna: answered"

/-- Sends these lines and gives all that z3 prints to them. -/
def answer (z : Solver) (lines : String) : IO String := do
  z.send s!"{lines}(echo \"{mark}\")\n"
  let rec go : Nat → String → IO String
    | 0, _ => throw (.userError "z3 printed too much")
    | fuel + 1, acc => do
        let l ← z.line
        if l.isEmpty then throw (.userError s!"z3 stopped: {acc}")
        if l.trimAscii.toString == mark then return acc
        go fuel (acc ++ l)
  go 1000000 ""

private def run' {α : Type} (z : Solver) : Talk α → IO α
  | .done a => return a
  | .ask lines k => do run' z (k (← z.answer lines))
  | .settle _ t _ k => do run' z (k ((← z.answer (header ++ t)) == "unsat\n"))

def run {α : Type} (z : Solver) (t : Talk α) : IO α := do
  z.send header
  z.run' t

end Solver

end Tazuna.Prove
