import Tazuna.Cli.Explanation
import Tazuna.Trace.Line

namespace Tazuna.Cli

open Lean (Json)

/-- The worst exit of the lines a command printed, which is its exit code. -/
abbrev CliM := ReaderT (IO.Ref Exit) IO

/-- A line's value: canonical, so the text `Wire.print` writes for it reads back as it (`Wire.parse_print`). -/
abbrev LineValue := { w : Trace.Wire // w.Canonical }

def _root_.Tazuna.Kind.line (kind : Kind) (fields : List (LineField × Json)) : Except String LineValue :=
  let keys := fields.map (·.1.toKey)
  if keys.eraseDups.length != keys.length then .error s!"a {kind.name} line has two fields with one key"
  else match h : Trace.Wire.ofJson (Json.mkObj (("kind", Json.str kind.name) :: fields.map fun (f, v) => (f.toKey, v))) with
    | .error m => .error s!"a {kind.name} line has no wire value: {m}"
    | .ok w => match Kind.validate w.toJson with
      | [] => .ok ⟨w, Trace.Wire.ofJson_canonical _ h⟩
      | problem :: _ => .error s!"a {kind.name} line does not read as its kind explains: {problem}"

/-- A line's text reads back as its value, and that value reads as its kind explains. -/
theorem _root_.Tazuna.Kind.line_print {kind : Kind} {fields : List (LineField × Json)} {l : LineValue}
    (h : kind.line fields = .ok l) : Trace.Wire.parse l.1.print = .ok l.1 ∧ Kind.validate l.1.toJson = [] := by
  refine ⟨Trace.Wire.parse_print _ l.2, ?_⟩
  unfold Kind.line at h
  simp only at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  assumption

/-- The line that says the engine built a line it should not have. -/
def bugLine (message : String) : LineValue :=
  ⟨.obj [("kind", .str (Kind.internal .engine).name), (LineField.message.toKey, .str message)],
    ⟨List.pairwise_pair.2 (show "kind" < LineField.message.toKey by decide), trivial, trivial, trivial⟩⟩

def printLine (kind : Kind) (fields : List (LineField × Json)) : CliM Unit := do
  let (kind, line) : Kind × LineValue := match kind.line fields with
    | .ok line => (kind, line)
    | .error m => (.internal .engine, bugLine m)
  IO.println line.1.print
  (← read).modify (·.max kind.info.exit)

/-- The fields of the `Engine.version` line of the version `v`, which the engine prints run with no arguments and the
launcher compares with its own version. -/
def versionFields (v : String) : List (LineField × Json) := [(.version, Json.str v)]

/-- Runs a command and ends the process with the code of its worst line: the one way the engine exits. -/
def CliM.exit (c : CliM Unit) : IO Unit := do
  let worst ← IO.mkRef Exit.ok
  try c.run worst
  catch e => (printLine (.usage .system) [(.message, Json.str (toString e))]).run worst
  (← IO.getStdout).flush
  IO.Process.exit (← worst.get).code.toUInt8

def internal (message : String) : CliM Unit := printLine (.internal .engine) [(.message, Json.str message)]

def stop {α : Type} (message : String) : CliM (Option α) := do
  internal message
  pure none

end Tazuna.Cli
