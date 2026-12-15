import Tazuna.Cli.Check

namespace Tazuna.Cli

variable {T : List Ir.TypeDecl}

open Trace (Wire)
open Tazuna.Ir Tazuna.Trace

def readTrace (spec : SpecV T) (text : String) :
    Except (Nat × MalformedFile) ({ v : ServiceV T // v ∈ spec.services } × List (Nat × Line)) := do
  -- The text after the last newline is no line; an empty line anywhere else is one, and it reads as no JSON.
  let split := text.splitOn "\n"
  let raw := (if split.getLast? == some "" then split.dropLast else split).zipIdx.map fun (l, k) => (k + 1, l)
  let (n, first) :: rest := raw | throw (1, .empty)
  let some service := (Wire.parse first).toOption.bind headerService? |
    throw (n, ((Wire.parse first).toOption.bind otherFormat?).elim .noHeader .otherFormat)
  let some v := spec.services.attach.find? (·.1.name == service) | throw (n, .unknownService service)
  if rest.isEmpty then throw (n, .headerOnly)
  let lines ← rest.mapM fun (k, l) => match Wire.parse l with
    | .ok w => match Line.ofWire w with
      | .ok line => pure (k, line)
      | .error e => throw (k, .notTraceLine e)
    | .error e => throw (k, .notJson e)
  pure (v, lines)

def verify (dir name : String) (checked : CheckedRoot) : CliM Unit := do
  let some cm ← checked.model name | return
  let c := cm.checked
  unless ← System.FilePath.isDir dir do
    return ← emit (LineOf.usageArguments s!"there is no directory {dir}, so verify has no trace to compare")
  let files := (← System.FilePath.walkDir dir).toList.filter (·.extension == some "jsonl") |>.mergeSort
    fun a b => linePath a ≤ linePath b
  if files.isEmpty then
    return ← emit (LineOf.usageArguments s!"{dir} holds no .jsonl file, so verify has no trace to compare")
  for file in files do
    let at_ := linePath file
    let text ← IO.FS.readFile file
    match readTrace c.spec text with
    | .error (n, e) => emit (LineOf.verifyMalformedFile at_ n e)
    | .ok (⟨v, hv⟩, lines) =>
      have : Runnable v := c.runnable hv
      match replayAt v cm.model.tryLimit lines with
      | .passed => emit (LineOf.verifyPassed at_)
      | .differs n expected actual => emit (LineOf.verifyDiffers at_ n expected actual)
      | .notEnabled n w => emit (LineOf.verifyDiffersNotEnabled at_ n w)
      | .malformed n w => emit (LineOf.verifyMalformed at_ n w)
      | .fault n f => emit (LineOf.verifyFault at_ n f)
      | .tryLimit n => emit (LineOf.verifyUndecided at_ n name cm.model.tryLimit)

end Tazuna.Cli
