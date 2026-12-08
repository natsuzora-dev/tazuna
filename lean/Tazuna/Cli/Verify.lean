import Tazuna.Cli.Test

namespace Tazuna.Cli

open Trace (Wire)
open Tazuna.Ir Tazuna.Trace

def readTrace (spec : SpecV) (text : String) : Except (Nat × TraceFileError) ((_ : ServiceV) × List (Nat × Line)) := do
  let raw := (text.splitOn "\n").zipIdx.filterMap fun (l, k) => if l.isEmpty then none else some (k + 1, l)
  let (n, first) :: rest := raw | throw (1, .empty)
  let some service := (Wire.parse first).toOption.bind headerService? |
    throw (n, ((Wire.parse first).toOption.bind otherFormat?).elim .noHeader .otherFormat)
  let some v := spec.services.find? (·.name == service) | throw (n, .unknownService service)
  if rest.isEmpty then throw (n, .headerOnly)
  let lines ← rest.mapM fun (k, l) => match Wire.parse l with
    | .ok w => match Line.ofWire w with
      | .ok line => pure (k, line)
      | .error e => throw (k, .notTraceLine e)
    | .error e => throw (k, .notJson e)
  pure ⟨v, lines⟩

def verify (root dir : String) (model? : Option String) (checked : CheckedRoot) : CliM Unit := do
  let some (cm, name) ← checked.model root model? | return
  let c := cm.checked
  let files := (← System.FilePath.walkDir dir).toList.filter (·.extension == some "jsonl") |>.mergeSort
    fun a b => linePath a ≤ linePath b
  if files.isEmpty then
    return ← printLine (.usage .arguments)
      [(.message, Wire.str s!"{dir} holds no .jsonl file, so verify has no trace to compare")]
  for file in files do
    let at_ := (.trace, Wire.str (linePath file))
    let text ← IO.FS.readFile file
    match readTrace c.spec text with
    | .error (n, e) =>
      printLine .traceInvalid ([at_, (.line, Wire.num n)] ++ e.fields)
    | .ok ⟨v, lines⟩ =>
      match replayAt v cm.model.tries.toNat lines with
      | .passed => printLine .verifyPassed [at_, assumesField verifyAssumes]
      | .differs n expected actual =>
        let texts (ws : List Wire) := Wire.arr (ws.map (Wire.str ·.print))
        printLine .verifyDiffers [at_, (.line, Wire.num n), (.cause, Wire.str windowTag), (.expected, texts expected),
          (.actual, texts actual), assumesField verifyAssumes]
      | .refused n w =>
        printLine .verifyDiffers ([at_, (.line, Wire.num n)] ++ w.fields ++ [assumesField verifyAssumes])
      | .invalid n w =>
        printLine .traceInvalid ([at_, (.line, Wire.num n)] ++ w.fields)
      | .fault n f =>
        printLine (.fault f.kind) ([at_, (.line, Wire.num n)] ++ f.fields)
      | .tryLimit n =>
        printLine (.undecided .tryLimit) [at_, (.line, Wire.num n),
          (.scope, LineField.object [(.model, Wire.str name), (.tries, Wire.num cm.model.tries)])]

end Tazuna.Cli
