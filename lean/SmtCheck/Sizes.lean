import SmtCheck.Fixtures

/-! `smt-check --sizes`: the size of each step script as the solver reads it, against a budget. -/

open Tazuna Tazuna.Ir Tazuna.Smt

/-- A chain of `depth` levels where each level builds the same shared term twice as two objects, each over both
copies of the level below: what an encoder does when it shares a term at each use instead of where it is built.
Comparing the two copies as trees takes time exponential in depth. Its script has one definition per level, and it
holds a string and declares the id datatype, so the solver's abstract variant codes its strings (`Script.absWith`). -/
def reshared (depth : Nat) : Script :=
  let level (p : TTerm .bool × TTerm .bool) : TTerm .bool × TTerm .bool :=
    ((TTerm.and p.1 p.2).share, (TTerm.and p.2 p.1).share)
  let base := TTerm.eq (s := .str) (.var 0) (.str (str! "a"))
  let (a, b) := (List.range depth).foldl (fun p _ => level p) (base, base)
  { datatypes := [⟨[[.int, .int], [.str]]⟩], vars := [.str], asserts := [.and a b] }

/-! The unrolled run of the example service `sum` (Semantics/StepExamples). -/

/-- The unrolled run of `d` inputs with the goal its steps give as its last assertion. -/
def unroll (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v)) (d : Nat)
    (goal : List (UnrollStep L v senv.nT) → Except EncodeGap (TTerm .bool)) : Except EncodeGap TypedScript := do
  let B ← unrollBase L T P v senv (List.replicate d none)
  pure (B.withGoal (← goal B.steps))

/-- A script's size as the solver reads it: the number of applications in its declarations, definitions of shared
terms and assertions, without the fixed lines that ask for the answer, its reason and the values. -/
def nodes (s : Script) : Except String Nat := do
  let some p := s.written [] | throw "no text"
  pure <| (p.parts.head ++ p.parts.body).foldl (fun n c => if c == '(' then n + 1 else n) 0

/-- The unrolled run of `sum` at depth `d` with no goal: each state is one shared term, which keeps it linear in `d`. -/
def unrolledSum (d : Nat) : Except String Script := do
  let v := StepExamples.svc
  let L := svcLayout v 3
  let senv ← (ServiceEnv.of L v (← termTysOf v).down (shapes v)).mapError fun r => s!"no step environment: {repr r}"
  let u ← (unroll L prelude (reachSites v) v senv d fun _ => pure tt).mapError fun r => s!"no unrolling: {repr r}"
  pure u.script

/-- The step scripts whose sizes are measured, each as a function of the slots (or the bound, or the levels). A whole
step's row is the bound question `prove` asks for its input kind; an encoder's row is that encoder's assertions over
the state. -/
def sizeRows : List (String × (Nat → Except String Script)) :=
  let twice (L : Layout) : Except EncodeGap (TTerm (L.sort (.dsl .effect [dispSvc.event]))) := ownT L twiceKey (.int 3) [.int 5]
  let queue := [twice, fun L => ownT L nextKey (.int 3) []]
  [("event", writeScript),
   ("event list", eventsScript),
   ("command", twiceScriptOf),
   ("answer", answerMScriptOf),
   ("clock", clockFireScript),
   ("own command step", internalScriptOf),
   ("own effect step (2 kinds)", fun k => dispScriptOf k twice),
   ("cascade of 2", fun k => cascadeTermsOf k 2 queue),
   ("cascade at 3 slots (bound, not slots)", fun k => cascadeTermsOf 3 k queue),
   ("event with a cascade of 1", cascEventTermsOf 1),
   ("event with a cascade at 3 slots (bound, not slots)", fun k => cascEventTermsOf k 3),
   ("clock whose timers queue own commands (bound 2)", tickClockTermsOf 2),
   ("commute question (insert, capped insert)", fun k => commuteTarget k 0 2),
   ("commute question (insert, insert) sending requests", reqTarget),
   ("re-shared chain (levels, not slots)", fun k => pure (reshared k)),
   ("unrolled run of sum (depth, not slots)", unrolledSum)]

/-- Prints the step scripts' sizes at 2, 4, 8 and 16, one row each. With a budget file, whose rows have the same form,
a size above its budget, a row without a budget or a budget without a row fails: the size of what the solver reads is
part of what a change must explain. A row stops at its first size over budget, since a term that is no longer shared
can grow exponentially and the larger scripts would not finish. -/
def sizes (budget : Option System.FilePath) : IO UInt32 := do
  let budgets ← match budget with
    | none => pure []
    | some path => pure <| ((← IO.FS.lines path).toList.filter (· != "")).map fun l =>
      match l.splitOn ": " with
      | [name, ns] => (name, ns.splitOn "/" |>.map String.toNat?)
      | _ => (l, [])
  let mut ok := true
  for (name, f) in sizeRows do
    let bs := budgets.lookup name
    if budget.isSome && bs.isNone then IO.println s!"smt-check: {name} has no budget"; ok := false
    let mut cells := #[]
    for (k, i) in [2, 4, 8, 16].zipIdx do
      match f k >>= nodes, (bs.bind (·[i]?)).join with
      | .error m, _ => cells := cells.push s!"({m})"; ok := false
      | .ok n, b =>
        cells := cells.push (toString n)
        if let some b := b then
          if n > b then IO.println s!"smt-check: {name} at {k} has {n} nodes, over its budget of {b}"; ok := false; break
        else if bs.isSome then IO.println s!"smt-check: {name} at {k} has no budget"; ok := false
    IO.println s!"{name}: {"/".intercalate cells.toList}"
  for (name, _) in budgets do
    unless sizeRows.any (·.1 == name) do IO.println s!"smt-check: the budget of {name} measures no row"; ok := false
  return if ok then 0 else 1
