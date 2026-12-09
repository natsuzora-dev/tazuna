import Tazuna.Cli.Explanation
import Tazuna.Cli.Fields
import Tazuna.Trace.Line

namespace Tazuna.Cli

open Trace (Wire)

/-- The worst exit of the lines a command printed, which is its exit code. -/
abbrev CliM := ReaderT (IO.Ref Exit) IO

/-- A line's value: canonical, so the text `Wire.print` writes for it reads back as it (`Wire.parse_print`). -/
abbrev LineValue := { w : Trace.Wire // w.Canonical }

def _root_.Tazuna.Kind.line (kind : Kind) (fields : List (String × Wire)) : Except String LineValue :=
  match h : (Trace.Wire.obj (("kind", .str kind.name) :: fields)).canon with
  | .error m => .error s!"a {kind.name} line is no canonical value: {m}"
  | .ok w => match Kind.validate w with
    | [] => .ok ⟨w, Trace.Wire.canon_canonical _ h⟩
    | problem :: _ => .error s!"a {kind.name} line does not read as its kind explains: {problem}"

/-- A line's text reads back as its value, and that value reads as its kind explains. -/
theorem _root_.Tazuna.Kind.line_print {kind : Kind} {fields : List (String × Wire)} {l : LineValue}
    (h : kind.line fields = .ok l) : Trace.Wire.parse l.1.print = .ok l.1 ∧ Kind.validate l.1 = [] := by
  refine ⟨Trace.Wire.parse_print _ l.2, ?_⟩
  unfold Kind.line at h
  split at h <;> try cases h
  split at h <;> try cases h
  assumption

/-- The line that says the engine built a line it should not have. -/
def bugLine (message : String) : LineValue :=
  ⟨.obj [("kind", .str (Kind.internal .engine).name), (LineField.message.toKey, .str message)],
    ⟨List.pairwise_pair.2 (show "kind" < LineField.message.toKey by decide), trivial, trivial, trivial⟩⟩

/-- The line that says the engine built a bad line is no bad line itself, whatever its message. -/
theorem bugLine_print (message : String) :
    Trace.Wire.parse (bugLine message).1.print = .ok (bugLine message).1 ∧ Kind.validate (bugLine message).1 = [] := by
  refine ⟨Trace.Wire.parse_print _ (bugLine message).2, ?_⟩
  have hn : (Kind.internal .engine).name = "Internal.engine" := by decide
  have hk : LineField.message.toKey = "message" := by decide
  have hf : Kind.all.find? (·.name == "Internal.engine") = some (.internal .engine) := by decide
  have hs : (Kind.internal .engine).info.slots = [Slot.req .message] := by
    simp [Kind.info, Kind.ownInfo, InternalKind.info, KindInfo.lift]
  have hstr : ∀ k at_ narrow n (s : Shape) (h : s.Under n), s = .str →
      Shape.checkUnder k at_ narrow n s h (.str message) = [] := by
    rintro k at_ narrow n s h rfl
    simp [Shape.checkUnder]
  simp [bugLine, Kind.validate, strAt, checkSlots, checkSlotsUnder, Ir.Surface.field?, hn, hk, hf, hs, Slot.req,
    Trace.Wire.str?, Trace.Wire.keys, Presence.holds, List.lookup]
  exact hstr _ _ _ _ _ _ rfl

def printKeyed (kind : Kind) (fields : List (String × Wire)) : CliM Unit := do
  let (kind, line) : Kind × LineValue := match kind.line fields with
    | .ok line => (kind, line)
    | .error m => (.internal .engine, bugLine m)
  IO.println line.1.print
  (← read).modify (·.max kind.info.exit)

def printLine (kind : Kind) (fields : LineFields) : CliM Unit :=
  printKeyed kind (fields.map fun (f, v) => (f.toKey, v))

/-- Prints a line of the kind, which carries exactly the fields its slots give it. -/
def emit {kind : Kind} (line : LineOf kind) : CliM Unit := printKeyed kind line.fields

/-- Runs a command and ends the process with the code of its worst line: the one way the engine exits. -/
def CliM.exit (c : CliM Unit) : IO Unit := do
  let worst ← IO.mkRef Exit.ok
  try c.run worst
  catch e => (emit (LineOf.usage .system (toString e))).run worst
  (← IO.getStdout).flush
  IO.Process.exit (← worst.get).code.toUInt8

def internal (message : String) : CliM Unit := emit (LineOf.internalEngine message)

def stop {α : Type} (message : String) : CliM (Option α) := do
  internal message
  pure none

end Tazuna.Cli
