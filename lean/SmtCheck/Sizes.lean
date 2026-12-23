import SmtCheck.Fixtures
import SmtCheck.Trees

open Tazuna Tazuna.Ir Tazuna.Smt

/-- Levels each built of two equal terms made apart, which the table holds as one node: the assertion and the chain's
base. -/
def reshared (depth : Nat) : Except String (AnyScript × Tm .bool) :=
  let rec levels : Nat → {t : TermTable} → TmIn t .bool → TmIn t .bool → Build t (TmIn · .bool)
    | 0, _, a, b => G.and a b
    | n + 1, _, a, b => (G.and a b).bind fun h x => (G.and (b.lift h) (a.lift h)).bind fun h' y => levels n (x.lift h') y
  let built := (G.var .str 0).bind (t := TermTable.empty) fun _ x => (G.str (str! "a")).bind fun h a =>
    (G.eq (x.lift h) a).bind fun _ base => (levels depth base base).bind fun h r => .pure (r.tm, (base.lift h).tm)
  let (r, base) := built.val
  return (← Script.ofNodes [⟨[[.int, .int], [.str]]⟩] [.str] false [] built.tab [r], base)

/-- Search's run of `d` steps (`depthChain`), its goal true. -/
def unroll (f : Fixture) (L : Layout) (senv : ServiceEnv L f.T.sites f.v f.lf) (d : Nat) : Except String AnyScript :=
  have : Runnable f.v := f.c.runnable f.hv
  let p := depthChain L f.T.sites f.v senv d
  let U := p.val.val
  let goal := G.lit true (t := p.tab.fork)
  Script.ofNodes U.datatypes U.vars false (List.range U.tys.length) goal.tab (U.asserts ++ [goal.val.tm])

def nodes (s : AnyScript) : Except String Nat := do
  let p := s.2.written []
  pure <| (p.parts.head ++ p.parts.body).foldl (fun n c => if c == '(' then n + 1 else n) 0

def unrolledSum (s : Steps) (d : Nat) : Except String AnyScript := do
  let f ← s.service "sum"
  let L := svcLayout f.lf 3
  unroll f L (← f.senv L) d

def sizeRows (s : Steps) : List (String × (Nat → Except String AnyScript)) :=
  let queue := ["put_dispatch", "next"]
  [("event", writeScript s),
   ("event list", eventsScript s),
   ("command", twiceScriptOf s),
   ("response", responseMScriptOf s),
   ("clock", clockFireScript s),
   ("own command step", internalScriptOf s),
   ("own request step (2 kinds)", fun k => dispScriptOf s k "put_dispatch"),
   ("cascade of 2", fun k => cascadeTermsOf s k 2 queue),
   ("cascade at 3 slots (bound, not slots)", fun k => cascadeTermsOf s 3 k queue),
   ("event with a cascade of 1", cascEventTermsOf s 1),
   ("event with a cascade at 3 slots (bound, not slots)", fun k => cascEventTermsOf s k 3),
   ("clock whose timers queue own commands (bound 2)", tickClockTerms s),
   ("re-shared chain (levels, not slots)", fun k => Prod.fst <$> reshared k),
   ("unrolled run of sum (depth, not slots)", unrolledSum s)]

def sizes (s : Steps) (budget : Option System.FilePath) : IO UInt32 := do
  let budgets ← match budget with
    | none => pure []
    | some path => pure <| ((← IO.FS.lines path).toList.filter (· != "")).map fun l =>
      match l.splitOn ": " with
      | [name, ns] => (name, ns.splitOn "/" |>.map String.toNat?)
      | _ => (l, [])
  let mut ok := true
  for (name, f) in sizeRows s do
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
    unless (sizeRows s).any (·.1 == name) do IO.println s!"smt-check: the budget of {name} measures no row"; ok := false
  return if ok then 0 else 1
