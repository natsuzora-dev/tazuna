import EngineCheck.Args
import Tazuna.Check
import Tazuna.Explore
import Tazuna.Lines
import Lean.Data.Json.Parser

/-! Whether `explore` and `generate` do on the specs in `gleam/test` what is foreseen, each spec with its first model.

    engine-check explore <programs.jsonl> [quick] [seed=<n>] [<part of a name>..]
        what `explore` finds against what the file foresees and what `verify` says of each run, and whether `verify`
        passes each run of `generate` of a right spec

With `quick`, it looks in a spec with a mistake for the rules only that have to break by it, and in a right one less
long for a broken rule. The time for each spec goes to the standard error output. -/

namespace EngineCheck.Explore

open Tazuna Tazuna.Check Tazuna.Syntax Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Explore

structure Entry where
  name : String
  spec : Spec
  model : Model
  breaks : List String
  planted : Bool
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
        breaks := list "breaks", planted := !(list "breaks" ++ list "unproved").isEmpty
        unshown := list "unshown" }

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

def said {s : Service ts} (a : Aim s) : String := a.parts.text

/-- With a mistake in the spec only rules are held against it, since the mistake may keep something from happening. -/
def differences (e : Entry) (fs : List (Finding s others)) : List String :=
  fs.filterMap fun f =>
    let what := said f.aim
    match f with
    | .broken .. => if e.breaks.contains what then none else some s!"BROKEN {what}"
    | .shown .. => if !e.planted && e.unshown.contains what then some s!"SHOWN {what}" else none
    | .notFound (.breaks _) .. => if e.breaks.contains what then some s!"NOT FOUND {what}" else none
    | .notFound .. => if !e.planted && !e.unshown.contains what then some s!"NOT SHOWN {what}" else none
    | .notWritten _ => some s!"NOT WRITTEN {what}"

def verifyAgrees (spec : Spec) : Finding s others → Bool
  | .broken b w => match Verify.verify spec w.text with
    -- `verify` stops at the first rule that it can judge, and leaves out what else breaks there
    | .stopped _ (.broken _ rules _) => rules.contains b.what || (Verify.notJudged s others).contains b.what
    | .passed p => p.notJudged.contains b.what
    | _ => false
  | .shown _ _ w _ => match Verify.verify spec w.text with
    | .passed _ => true
    | _ => false
  | _ => true

def rulesOf (spec : Spec) (i : Fin spec.services.length) : List (Aim spec.services[i]) :=
  (Questions.rulesOf spec).filterMap fun r => if r.who == .service i then some (.breaks r.target) else none

def found (model : Model) (s : Service ts) (others : List (Party ts)) (wanted : List (Aim s)) (seed : Nat)
    (effort : Effort := {}) : List (Finding s others) := (explore model s others (wanted.map (·, none)) (seed := seed) (effort := effort)).findings

def ruleKind : Target → String
  | .promise .. => "promise"
  | .ensures .. => "ensures"
  | .always _ => "always"
  | .deadline _ => "deadline"
  | .rowTooLate _ => "rowTooLate"
  | .timeStands => "timeStands"

def main (args : List String) : IO UInt32 := do
  let path :: args := args | IO.eprintln "engine-check explore <programs.jsonl> .."; return 2
  let args ← Args.read ["quick"] ["seed"] args
  let seed ← args.number "seed" 1
  let quick := args.flags.contains "quick"
  let all ← args.meant Entry.name (← entries path)
  let mut bad := false
  let mut kinds : List String := []
  for e in all do
    let t0 ← IO.monoNanosNow
    for i in List.finRange e.spec.services.length do
      let rules := rulesOf e.spec i
      let (s, others) := (e.spec.services[i], e.spec.others i)
      let foreseen := rules |>.filter fun a => e.breaks.contains (said a)
      let fs := if !quick then found e.model _ others (rules ++ shows e.spec.services[i]) seed
        else if !e.planted then
          found e.model _ others rules seed { quiet := 200 } ++
            found e.model _ others (shows e.spec.services[i]) seed
        else found e.model _ others foreseen seed
      let broken := fs.countP fun | .broken .. => true | _ => false
      let shown := fs.countP fun | .shown .. => true | _ => false
      IO.println s!"{e.name}, {s.name}: {broken} broken, {shown} shown, {fs.length - broken - shown} not found"
      for d in differences e fs do
        bad := true
        IO.println s!"  {d}"
      for f in fs do
        if !verifyAgrees e.spec f then
          bad := true
          IO.println s!"  VERIFY SAYS OTHERWISE {said f.aim}"
        if let .broken b _ := f then kinds := (ruleKind b.what) :: kinds
    IO.eprintln s!"  {((← IO.monoNanosNow) - t0) / 1000000} ms {e.name}"
  let generated := (all.filter (!·.planted)).flatMap fun e => (List.finRange e.spec.services.length).map fun i =>
    (e.name, Task.spawn fun _ => match Lines.long e.spec e.model seed i with | .error why => some why | .ok _ => none)
  for (name, wrong) in generated do
    if let some why := wrong.get then
      bad := true
      IO.println s!"{name}\n  GENERATE: {why}"
  if quick then
    for k in ["promise", "ensures", "always", "deadline", "rowTooLate", "timeStands"] do
      if !kinds.contains k then
        bad := true
        IO.println s!"NO RUN BREAKS A RULE OF THE KIND {k}"
  return if bad then 1 else 0

end EngineCheck.Explore
