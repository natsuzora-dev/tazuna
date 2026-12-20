import SmtCheck.Fixtures
import SmtCheck.Trees

open Tazuna Tazuna.Ir Tazuna.Smt

/-- Levels each built of two equal terms made apart, which the table holds as one node: the assertion and the chain's
base. -/
def reshared (depth : Nat) : Except String (AnyScript × Tm .bool) :=
  let build : B (Tm .bool × Tm .bool) := do
    let base ← B.eq (← B.var .str 0) (← B.str (str! "a"))
    let (a, b) ← (List.range depth).foldlM (fun (p : Tm .bool × Tm .bool) _ => do
      pure (← B.and p.1 p.2, ← B.and p.2 p.1)) (base, base)
    pure (← B.and a b, base)
  let ((r, base), tab) := build TermTable.empty
  return (← Script.ofNodes [⟨[[.int, .int], [.str]]⟩] [.str] false [] tab [r], base)

/-- The run of `d` steps as search builds its depths (`depthChain`): each step added in a fork of the shorter run's
table, its goal true. -/
def unroll {T : TypeTable} (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v}
    (senv : ServiceEnv L P v lf) (d : Nat) : Except String AnyScript :=
  let (U, tab) := (List.range d).foldl (fun (U, tab) _ =>
    let r := extendBase L P v senv U [none] ((TermTable.fork tab))
    (r.1, r.2)) (initBase L P v senv, senv.tab)
  let (t, st) := B.lit true ((TermTable.fork tab))
  Script.ofNodes U.datatypes U.vars false (List.range U.tys.length) st (U.asserts ++ [t])

def nodes (s : AnyScript) : Except String Nat := do
  let p := s.2.written []
  pure <| (p.parts.head ++ p.parts.body).foldl (fun n c => if c == '(' then n + 1 else n) 0

def unrolledSum (d : Nat) : Except String AnyScript := do
  let v := StepExamples.svc
  let lf ← lfOf v
  let L := svcLayout lf 3
  let senv ← (ServiceEnv.of L (reachSites v) v (← termTysOf v).down lf).mapError fun r => s!"no step environment: {repr r}"
  unroll L (reachSites v) v senv d

def sizeRows : List (String × (Nat → Except String AnyScript)) :=
  let twice (L : Layout) : EncM (Tm (L.sort (.dsl .request [dispSvc.event]))) := do
    ownT L T twiceKey (← B.int 3) [⟨.int, ← B.int 5⟩]
  let queue := [twice, fun L => do ownT L T nextKey (← B.int 3) []]
  [("event", writeScript),
   ("event list", eventsScript),
   ("command", twiceScriptOf),
   ("response", responseMScriptOf),
   ("clock", clockFireScript),
   ("own command step", internalScriptOf),
   ("own request step (2 kinds)", fun k => dispScriptOf k twice),
   ("cascade of 2", fun k => cascadeTermsOf k 2 queue),
   ("cascade at 3 slots (bound, not slots)", fun k => cascadeTermsOf 3 k queue),
   ("event with a cascade of 1", cascEventTermsOf 1),
   ("event with a cascade at 3 slots (bound, not slots)", fun k => cascEventTermsOf k 3),
   ("clock whose timers queue own commands (bound 2)", tickClockTermsOf 2),
   ("re-shared chain (levels, not slots)", fun k => Prod.fst <$> reshared k),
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
