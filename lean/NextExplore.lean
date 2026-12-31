import Next.Check
import Next.Explore
import Next.Explore.Generate
import Lean.Data.Json.Parser

/-! Runs of the specs of `next/gleam`, each spec with its first model.

    next-explore <programs.jsonl> explore <name>            a line of JSON for each thing that is looked for
    next-explore <programs.jsonl> generate <name>           long runs, the line on what they hold first
    next-explore <programs.jsonl> check [seed=<n>] <part>.. what `explore` finds against what the file foresees
                                                            and what `verify` says of each run,
                                                            for the specs with these parts in their names
    next-explore <programs.jsonl> check-generated           whether each long run passes `verify`

With `quick`, `check` looks in a spec with a mistake for the rules only that have to break by it, and in a right
one less long for a broken rule. The time for each spec goes to the standard error output. `rules=no` looks for no broken rule, as where all are proved. -/

open Tazuna Tazuna.Check Tazuna.Syntax Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Explore

structure Entry where
  name : String
  spec : Spec
  model : Model
  /-- Rules with this mistake in the spec, one of which has to break. -/
  breaks : List String
  /-- those of them that hold all the same -/
  holds : List String
  unshown : List String

def entries (path : String) : IO (List Entry) := do
  ((← IO.FS.readFile path).splitOn "\n").filterMapM fun line => do
    if line.isEmpty then return none
    let j ← IO.ofExcept (Lean.Json.parse line)
    let list (k : String) : List String := match j.getObjValAs? (List String) k with | .ok x => x | _ => []
    let p ← IO.ofExcept (Program.ofJson (match j.getObjVal? "program" with | .ok p => p | .error _ => j))
    let name := match j.getObjValAs? String "name" with | .ok n => n | .error _ => p.root
    match check p with
    | .error _ => throw (.userError s!"{name}: not a spec")
    | .ok c => return some {
        name, spec := c.spec, model := (c.models.head?).elim { name := "", atMost := 3 } id
        breaks := list "breaks", holds := list "holds", unshown := list "unshown" }

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

def aimOf : Finding s others → Aim
  | .broken b _ => .breaks b.what
  | .shown a .. | .notFound a .. | .notWritten a => a

def foreseen (e : Entry) : List String := e.breaks.filter fun b => !e.holds.contains b

def said (s : Service ts) (others : List (Party ts)) (a : Aim) : String := s!"{s.name}: {a.text s others}"

/-- What was found and not foreseen, or the other way round. With a mistake in the spec only rules are held
against it, since the mistake may well keep something from happening. -/
def differences (e : Entry) (fs : List (Finding s others)) : List String :=
  fs.filterMap fun f =>
    let what := said s others (aimOf f)
    match f with
    | .broken .. => if (foreseen e).contains what then none else some s!"BROKEN {what}"
    | .shown .. => if e.breaks.isEmpty && e.unshown.contains what then some s!"SHOWN {what}" else none
    | .notFound (.breaks _) .. => if (foreseen e).contains what then some s!"NOT FOUND {what}" else none
    | .notFound .. => if e.breaks.isEmpty && !e.unshown.contains what then some s!"NOT SHOWN {what}" else none
    | .notWritten _ => some s!"NOT WRITTEN {what}"

/-- What `verify` has to say of the run: that this rule is broken, where a log can show it, or that all is well. -/
def verifyAgrees (spec : Spec) : Finding s others → Bool
  | .broken b w => match Verify.verify spec (textOf w) with
    | .stopped (.broken _ rules) => rules.contains b.what
    | .passed p => p.notJudged.contains b.what
    | _ => false
  | .shown _ _ _ w => match Verify.verify spec (textOf w) with
    | .passed _ => true
    | _ => false
  | _ => true
where textOf (w : Written s others) : String := String.join (w.json.map fun j => j.text ++ "\n")

def ruleKind : Target → String
  | .promise .. => "promise"
  | .ensures .. => "ensures"
  | .always _ => "always"
  | .deadline _ => "deadline"
  | .rowTooLate _ => "rowTooLate"
  | .timeStands => "timeStands"

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | return 2
  let seed := ((args.find? (·.startsWith "seed=")).bind fun a => (a.drop 5).toString.toNat?).elim 1 id
  let quick := args.contains "quick"
  let parts := (args.drop 2).filter fun a => a != "quick" && !(a.splitOn "=").length > 1
  let all := (← entries path).filter fun e => parts.all fun p => (e.name.splitOn p).length > 1
  let wanted {ts : Topics} (s : Service ts) (others : List (Party ts)) : List Aim :=
    if args.contains "rules=no" then shows s others else everything s others
  let mut bad := false
  let mut kinds : List String := []
  for e in all do
    let t0 ← IO.monoNanosNow
    for i in List.finRange e.spec.services.length do
      let (s, others) := (e.spec.services[i], e.spec.others i)
      match args[1]? with
      | some "explore" => for f in explore e.model s others (wanted s others) seed do IO.println f.json.text
      | some "generate" =>
        let g := generate e.model s others seed
        IO.println g.json.text
        for r in g.runs do for l in r.json do IO.println l.text
      | some "check" =>
        let foreseen := (rules s).map .breaks |>.filter fun a => (foreseen e).contains (said s others a)
        let fs := if !quick then explore e.model s others (wanted s others) seed
          else if e.breaks.isEmpty then 
            explore e.model s others ((rules s).map .breaks) seed { walks := 200, walksForKind := 0 } ++
              explore e.model s others (shows s others) seed
          else explore e.model s others foreseen seed
        let broken := fs.countP fun | .broken .. => true | _ => false
        let shown := fs.countP fun | .shown .. => true | _ => false
        IO.println s!"{e.name}, {s.name}: {broken} broken, {shown} shown, {fs.length - broken - shown} not found"
        for d in differences e fs do
          bad := true
          IO.println s!"  {d}"
        for f in fs do
          if !verifyAgrees e.spec f then
            bad := true
            IO.println s!"  VERIFY SAYS OTHERWISE {said s others (aimOf f)}"
          if let .broken b _ := f then kinds := (ruleKind b.what) :: kinds
      | some "check-generated" =>
        let g := generate e.model s others seed
        let answers := g.runs.map fun r => Task.spawn fun _ =>
          match Verify.verify e.spec (String.join (r.json.map fun j => j.text ++ "\n")) with
          | .passed _ => true
          | _ => false
        let failed := answers.filter (!·.get)
        IO.println g.json.text
        if g.runs.length != 50 || !failed.isEmpty then
          bad := true
          IO.println s!"  {50 - g.runs.length} NOT WRITTEN, {failed.length} DO NOT PASS"
      | _ => return 2
    IO.eprintln s!"  {((← IO.monoNanosNow) - t0) / 1000000} ms {e.name}"
  if quick then
    for k in ["promise", "ensures", "always", "deadline", "rowTooLate", "timeStands"] do
      if !kinds.contains k then
        bad := true
        IO.println s!"NO RUN BREAKS A RULE OF THE KIND {k}"
  return if bad then 1 else 0
