import Lean.Data.Json.Parser
import Next.CommandLine
import Next.Keep.Run
import Next.Lines
import Next.Prove.Rests
import Next.Version
import Tazuna.Dir

/-! The commands: what each reads, asks, writes and prints. Every line is a `Kinds.Said`, and every file is written by
`Tazuna.Dir`. -/

namespace Tazuna.Commands

open Tazuna.Core Tazuna.Meaning Tazuna.Kinds Tazuna.CommandLine
open Tazuna.Questions (RuleOf rulesOf)
open Tazuna.Explore (Aim)

/-- The worst that a line of this run said. -/
abbrev Out := ReaderT (IO.Ref Exit) IO

def say (l : Said) : Out Unit := do
  IO.println l.json.text
  (← read).modify ((info l.kind).exit.worse ·)

/-- How a path stands in a line, on every system. -/
def shownPath (p : System.FilePath) : String := "/".intercalate p.components

/-- Runs it for each on the workers that Lean has, and gives what each gives in their order. -/
def eachOf {α β : Type} (xs : List α) (f : α → β) : List β := (xs.map fun x => Task.spawn fun _ => f x).map Task.get

/-! ## Asking z3 -/

/-- What ends the z3 that are at work, for whoever has to leave at once. -/
abbrev Stop := IO.Ref (IO Unit)

/-- Every rule with what is said of it, in the order of the spec. -/
def proved (stop : Stop) (jobs : Nat) (spec : Spec) : IO (List (RuleOf × Option Prove.Judged)) := do
  let (judged, asked) ← Keep.withCrew jobs true {} fun c => do
    stop.set (c.workers.forM (·.stop))
    Keep.runPlan c (Prove.whole spec)
  -- To free all that was asked takes long, so it is freed beside what follows, which may end the process before.
  let _ ← IO.asTask (prio := .dedicated) (IO.lazyPure fun _ => asked.length)
  return (rulesOf spec).map fun r => (r, (judged.find? (·.1 == r)).map (·.2))

def sayVerdict (spec : Spec) (lookedFor : Bool) (r : RuleOf) : Option Prove.Judged → Out Unit
  | some j => say (Lines.verdict spec lookedFor r j)
  | none => say (Lines.internal s!"nothing is said of `{(r.parts spec).text}`")

def prove (stop : Stop) (jobs : Nat) (c : Check.Checked) : Out Unit := do
  let judged ← proved stop jobs c.spec
  (Lines.assumed c.spec).forM say
  for (r, j) in judged do sayVerdict c.spec false r j

/-! ## `explore` -/

private def fileOf (p : Parts) : Dir.Place := Dir.generatedFile [p.text ++ ".jsonl"]

/-- What a file says, and nothing where it is not there or is no text. -/
private def textAt (p : System.FilePath) : IO (Option String) := do
  unless ← p.pathExists do return none
  return String.fromUTF8? (← IO.FS.readBinFile p)

/-- What a rule or something that can happen came to in a service. -/
private structure Looked (spec : Spec) where
  service : Fin spec.services.length
  found : Explore.Explored spec.services[service] (spec.others service)

private def Looked.broken {spec : Spec} (l : Looked spec) : List (Target × Said) := l.found.findings.filterMap fun
  | .broken b w => some (b.what, Lines.violated (shownPath (fileOf (ruleOf spec.services[l.service] b.what)).path) b w)
  | _ => none

def explore (stop : Stop) (root model : String) (only : Option String) (jobs : Nat) (c : Check.Checked) : Out Unit := do
  let spec := c.spec
  let some model := c.models.find? (·.name == model) | say (Lines.noModel root model c.models)
  let happens := (List.finRange spec.services.length).map fun i => (i, Explore.shows spec.services[i])
  let names := (rulesOf spec).map (·.parts spec) ++ happens.flatMap fun (i, as) => as.map (·.parts spec.services[i])
  let isAsked (p : Parts) : Bool := only.all p.isUnder
  if !names.any isAsked then return ← say (Lines.noName root (only.elim "" id) names)
  -- Refused before anything is asked, and not only once an edit lets a run be found.
  for n in names do (fileOf n).fitsWhole
  let judged := (← proved stop jobs spec).filter fun (r, _) => isAsked (r.parts spec)
  let looked : List (Looked spec) ← happens.mapM fun (i, shows) => do
    let s := spec.services[i]
    let open_ : List Aim := judged.filterMap fun
      | (⟨.service j, t⟩, some (.open _)) => if j = i.1 then some (.breaks t) else none
      | _ => none
    let wanted := open_ ++ shows.filter (isAsked <| ·.parts s)
    let before ← wanted.mapM fun a => return (a, ← textAt (fileOf (a.parts s)).path)
    return { service := i, found := Explore.explore model s (spec.others i) wanted
              (before := fun a => (before.find? (·.1 == a)).bind (·.2)) }
  let files := looked.flatMap fun l => l.found.findings.map fun f =>
    (fileOf (f.aim.parts spec.services[l.service]), f.lines.map (·.text))
  if only.isNone then
    Dir.WriteTarget.generated.replace (files.filterMap fun (p, text) => text.map (p.names, ·))
  else for (p, text) in files do
    match text with
    | some t => p.write t
    | none => p.remove
  (Lines.assumed spec).forM say
  for (r, j) in judged do
    let run := looked.findSome? fun l =>
      if r.who == .service l.service then (l.broken.find? (·.1 == r.target)).map (·.2) else none
    match run with
    | some line => say line
    | none => sayVerdict spec (r.who matches .service _) r j
  for l in looked do
    let s := spec.services[l.service]
    for f in l.found.findings do
      if let .notWritten a := f then say (Lines.internal s!"a run was found for `{(a.parts s).text}`, and its lines are not that run")
    if l.found.findings.any (!·.aim matches .breaks _) then
      say (Lines.tried model l.found (l.broken.map (ruleOf s ·.1)))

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

private def judgeFile (spec : Spec) (file : System.FilePath) : IO Said := do
  let bytes ← IO.FS.readBinFile file
  return match String.fromUTF8? bytes with
    | some text => Lines.judgedTrace spec (shownPath file) (Verify.verify spec text)
    | none => ⟨.malformed, shownPath file, lineNotText bytes, "This line is no text in UTF-8. Write it in UTF-8.", ()⟩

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

private def start (root path : String) (what : OfSpec) (stop : Stop) : Out Unit := onSpec root path fun c => match what with
  | .check => say (Lines.checked root c)
  | .prove jobs => prove stop jobs c
  | .explore model only jobs => explore stop root model only jobs c
  | .generate model seed => generate root model seed c
  | .verify directory => verify directory c

/-- Ends the process once the launcher is gone, as by Ctrl-C or a closed terminal: nobody would read the rest. No
signal of the terminal reaches the engine, since Erlang starts it in a session of its own. -/
private def watch (stop : Stop) : IO Unit := do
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
