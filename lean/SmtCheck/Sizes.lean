import SmtCheck.Fixtures

open Tazuna Tazuna.Ir Tazuna.Smt

def reshared (depth : Nat) : Script :=
  let level (p : Term .bool × Term .bool) : Term .bool × Term .bool :=
    ((Term.and p.1 p.2).share, (Term.and p.2 p.1).share)
  let base := Term.eq (s := .str) (.var 0) (.str (str! "a"))
  let (a, b) := (List.range depth).foldl (fun p _ => level p) (base, base)
  { datatypes := [⟨[[.int, .int], [.str]]⟩], vars := [.str], asserts := [.and a b] }

def unroll (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v)) (d : Nat)
    (goal : List (UnrollStep L v senv.nT) → Except EncodeGap (Term .bool)) : Except EncodeGap TypedScript := do
  let B ← unrollBase L T P v senv (List.replicate d none)
  pure (B.withGoal (← goal B.steps))

def nodes (s : Script) : Except String Nat := do
  let p := s.written []
  pure <| (p.parts.head ++ p.parts.body).foldl (fun n c => if c == '(' then n + 1 else n) 0

def unrolledSum (d : Nat) : Except String Script := do
  let v := StepExamples.svc
  let L := svcLayout v 3
  let senv ← (ServiceEnv.of L v (← termTysOf v).down (shapes v)).mapError fun r => s!"no step environment: {repr r}"
  let u ← (unroll L prelude (reachSites v) v senv d fun _ => pure tt).mapError fun r => s!"no unrolling: {repr r}"
  pure u.script

def sizeRows : List (String × (Nat → Except String Script)) :=
  let twice (L : Layout) : Except EncodeGap (Term (L.sort (.dsl .effect [dispSvc.event]))) := ownT L twiceKey (.int 3) [⟨.int, .int 5⟩]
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
