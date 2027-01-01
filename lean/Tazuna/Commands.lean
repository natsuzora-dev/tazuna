import Lean.Data.Json.Parser
import Tazuna.CommandLine
import Tazuna.Keep.Run
import Tazuna.Lines
import Tazuna.Prove.Rests
import Tazuna.Version
import Tazuna.Dir

/-! The commands: what each reads, asks, writes and prints. Every line is a `Kinds.OutputLine`, and every file is written by
`Tazuna.Dir`. -/

namespace Tazuna.Commands

open Tazuna.Core Tazuna.Meaning Tazuna.Kinds Tazuna.CommandLine Tazuna.Say

/-- The worst that a line of this run said. -/
abbrev Out := ReaderT (IO.Ref Exit) IO

def say (l : OutputLine) : Out Unit := do
  IO.println l.json.text
  (← read).modify ((info l.kind).exit.worse ·)

/-- How a path stands in a line, on every system. -/
def shownPath (p : System.FilePath) : String := "/".intercalate p.components

/-- Runs it for each on the workers that Lean has, and gives what each gives in their order. -/
def eachOf {α β : Type} (xs : List α) (f : α → β) : List β := (xs.map fun x => Task.spawn fun _ => f x).map Task.get

/-! ## Asking z3 -/

/-- What ends the z3 that are at work, for whoever has to leave at once. -/
abbrev Halt := IO.Ref (IO Unit)

/-- Every rule with what is said of it, in the order of the spec. -/
def proved (stop : Halt) (jobs : Nat) (spec : Spec) : IO (List (RuleOf × Prove.Judged)) := do
  let (judged, asked) ← Keep.withCrew jobs true {} fun c => do
    stop.set (c.workers.forM (·.stop))
    Keep.runPlan c (Prove.whole spec)
  -- To free all that was asked takes long and nobody waits for it, so this holds it until the process ends.
  let _ ← IO.asTask (prio := .dedicated) do
    IO.sleep 4294967295
    return asked.length
  return judged

def prove (stop : Halt) (jobs : Nat) (c : Check.Checked) : Out Unit := do
  let judged ← proved stop jobs c.spec
  (Lines.assumed c.spec).forM say
  for (r, j) in judged do say (Lines.verdict c.spec false r j)

/-! ## `explore` -/

private def fileOf (p : Parts) : Dir.Place := Dir.generatedFile [p.text ++ ".jsonl"]

/-- What a file says, and nothing where it is not there or is no text. -/
private def textAt (p : System.FilePath) : IO (Option String) := do
  unless ← p.pathExists do return none
  return String.fromUTF8? (← IO.FS.readBinFile p)

def explore (stop : Halt) (root model : String) (only : Option String) (jobs : Nat) (c : Check.Checked) : Out Unit := do
  let spec := c.spec
  let some model := c.models.find? (·.name == model) | say (Lines.noModel root model c.models)
  let names := Lines.explorable spec
  let isAsked (p : Parts) : Bool := only.all p.isUnder
  if !names.any isAsked then return ← say (Lines.noName root (only.elim "" id) names)
  -- Refused before anything is asked, and not only once an edit lets a run be found.
  for n in names do (fileOf n).fitsWhole
  let all ← proved stop jobs spec
  let judged := all.filter fun (r, _) => isAsked (r.parts spec)
  let tasks : List (Task (Lines.Looked spec)) ← (List.finRange spec.services.length).mapM fun i => do
    let wanted ← (Lines.wanted spec isAsked judged i).mapM fun a => return (a, ← textAt (fileOf a.parts).path)
    let mayBreak (t : Target) : Bool := !all.any fun | (⟨.service j, t'⟩, .holds _) => j == i.1 && t' == t | _ => false
    return Task.spawn (prio := .dedicated) fun _ => ⟨i, Explore.explore model spec.services[i] (spec.others i) wanted mayBreak⟩
  let looked := tasks.map Task.get
  let files := looked.flatMap fun l => l.found.findings.filterMap fun f =>
    f.lines.map fun w => ((fileOf f.aim.parts).names, w.text)
  if only.isNone then Dir.WriteTarget.generated.replace files
  else for n in names.filter isAsked do
    -- also of a rule that is proved by now
    let p := fileOf n
    match files.lookup p.names with
    | some t => p.write t
    | none => p.remove
  (Lines.explored spec model (fun p => shownPath (fileOf p).path) judged looked).forM say

/-! ## `generate` -/

def generate (root model : String) (seed : Nat) (c : Check.Checked) : Out Unit := do
  let some model := c.models.find? (·.name == model) | say (Lines.noModel root model c.models)
  match (eachOf (List.finRange c.spec.services.length) (Lines.long c.spec model seed)).mapM id with
  | .error e => say (Lines.internal e)
  | .ok made =>
    Dir.WriteTarget.generatedRuns.replace (made.flatMap fun l =>
      l.runs.zipIdx.map fun (r, i) => ([l.service, Lines.runFile i], r.1))
    for l in made do say (Lines.written model seed (shownPath (Dir.generatedRuns [l.service]).path) l)

/-! ## `verify` -/

/-- The first line that is no UTF-8. -/
private def lineNotText (bytes : ByteArray) : Nat := Id.run do
  let mut line := 1
  let mut from_ := 0
  for h : i in [0:bytes.size] do
    if bytes[i]'(h.upper) == 10 then
      if (String.fromUTF8? (bytes.extract from_ i)).isNone then return line
      line := line + 1
      from_ := i + 1
  return line

private def judgeFile (spec : Spec) (file : System.FilePath) : IO OutputLine := do
  let bytes ← IO.FS.readBinFile file
  return match String.fromUTF8? bytes with
    | some text => Lines.judgedTrace spec (shownPath file) (Verify.verify spec text)
    | none => ⟨.malformed, "trace" .= shownPath file, "line" .= lineNotText bytes,
        "message" .= "This line is no text in UTF-8. Write it in UTF-8.", ()⟩

def verify (directory : String) (c : Check.Checked) : Out Unit := do
  unless ← System.FilePath.isDir directory do
    return ← say (Lines.arguments s!"There is no directory `{directory}` with traces in it.")
  let files := ((← System.FilePath.walkDir directory).toList.filter (·.extension == some "jsonl")).mergeSort
    fun a b => shownPath a ≤ shownPath b
  if files.isEmpty then
    return ← say (Lines.arguments s!"There is no trace in `{directory}`: no file there ends in `.jsonl`.")
  let tasks ← files.mapM fun f => IO.asTask (judgeFile c.spec f)
  for t in tasks do say (← IO.ofExcept t.get)

/-! ## `explain` -/

def explain : Option String → Out Unit
  | none => all.forM (say <| explained ·)
  | some name => match all.find? fun k => (info k).name == name with
    | some k => say (explained k)
    | none => say (Lines.noKind name)

/-! ## A run -/

/-- The spec that the launcher wrote to this file. -/
private def onSpec (root path : String) (run : Check.Checked → Out Unit) : Out Unit := do
  match (Lean.Json.parse (← IO.FS.readFile path)).bind Syntax.Program.ofJson with
  | .error e => say (Lines.internal s!"the engine does not read what the launcher wrote: {e}")
  | .ok p =>
    if p.root != root then say (Lines.internal s!"the launcher wrote `{p.root}` and not `{root}`") else
    match Check.check p with
    | .error fs => fs.toList.forM (say <| Lines.ofFinding p ·)
    | .ok c => run c

private def start (root path : String) (what : OfSpec) (stop : Halt) : Out Unit := onSpec root path fun c => match what with
  | .check => say (Lines.checked root c)
  | .prove jobs => prove stop jobs c
  | .explore model only jobs => explore stop root model only jobs c
  | .generate model seed => generate root model seed c
  | .verify directory => verify directory c

/-- Ends the process once the launcher is gone, as by Ctrl-C or a closed terminal: nobody would read the rest. No
signal of the terminal reaches the engine, since Erlang starts it in a session of its own. -/
private def watch (stop : Halt) : IO Unit := do
  let stdin ← IO.getStdin
  let _ ← IO.asTask (prio := .dedicated) do
    repeat if (← stdin.read 1).isEmpty then break
    try (← stop.get) catch _ => pure ()
    IO.Process.forceExit (α := Unit) Exit.cannotRun.code.toUInt8

/-- What the engine is started for. -/
def run : List String → Out Unit
  | [] => refused []
  | flag :: rest =>
    if flag == askFlag then do
      IO.println version
      IO.println (match Order.read rest with | .ok (.spec root _) => root | _ => "")
    else if flag == programFlag then match rest with
      | path :: rest => do
        let watched := rest.head? == some watchFlag
        let line := if watched then rest.tail else rest
        match Order.read line with
        | .ok (.spec root what) =>
          let stop ← IO.mkRef (pure ())
          if watched then watch stop
          start root path what stop
        | _ => refused line
      | [] => say (Lines.internal s!"the launcher gave no path after {programFlag}")
    else match Order.read (flag :: rest) with
      | .ok (.explain kind) => explain kind
      | .ok (.spec ..) => say (Lines.internal "the launcher gave no program with a line about a spec")
      | .error _ => refused (flag :: rest)
where
  refused (line : List String) : Out Unit := match Order.read line with
    | .error e => say (Lines.arguments e)
    | .ok _ => say (Lines.internal "the launcher gave a program with a line about no spec")

/-- Runs it and ends the process with the code of its worst line. Where nobody reads the output any more, only the code
says what went wrong. `forceExit` waits for no thread that still reads the standard input. -/
def main (args : List String) : IO Unit := do
  let worst ← IO.mkRef Exit.ok
  try
    try run args worst
    catch e => say (Lines.system (toString e)) worst
    (← IO.getStdout).flush
  catch _ => worst.modify (Exit.cannotRun.worse ·)
  IO.Process.forceExit (← worst.get).code.toUInt8

end Tazuna.Commands
