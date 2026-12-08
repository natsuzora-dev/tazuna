import Tazuna.Cli.Explanation
import Tazuna.Ir.Load
import Tazuna.Ir.SurfaceThm
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.BehaviorTarget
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

/-- Runs a command and ends the process with the code of its worst line: the one way the engine exits. -/
def CliM.exit (c : CliM Unit) : IO Unit := do
  let worst ← IO.mkRef Exit.ok
  try c.run worst
  catch e => (printLine (.usage .system) [(.message, Json.str (toString e))]).run worst
  (← IO.getStdout).flush
  IO.Process.exit (← worst.get).code.toUInt8

def internal (message : String) : CliM Unit := printLine (.internal .engine) [(.message, Json.str message)]

/-- The line that refuses an IR the engine cannot load. -/
def invalidIrLine (e : Ir.Elab.LoadError) : Kind × List (LineField × Json) :=
  (match e.cause with
    | .restricted k => .restricted k
    | .converterBug => .internal .invalidIr
    | .engineLimit => .internal .engine,
    (e.file.map fun f => (.file, Json.str f)).toList ++
      e.pos.toList.flatMap (fun p => [(.line, Json.num p.line), (.col, Json.num p.col)]) ++
      [(.message, Json.str e.message)])

-- A body whose reductions nest two deep, past a fuel of one, ends the load in `Internal.engine`, as one nested past
-- `Content.depth` does.
#guard
  let id : Ir.Content.ContentTerm Empty := .node .lam [.bind 1 (.var 0)]
  let body := .node .call [.node .lam [.bind 1 (.node .call [.var 0, .node (.int 1) []])], id]
  match Ir.Load.reduced 1 "m.f" Empty.elim body, Ir.Load.reduced 2 "m.f" Empty.elim body with
  | .error e, .ok _ => (invalidIrLine e).1.name == "Internal.engine"
  | _, _ => false

/-- The byte offset of the first difference between two texts. -/
def firstDifference (a b : String) : Nat :=
  ((a.toUTF8.toList.zip b.toUTF8.toList).takeWhile fun (x, y) => x == y).length

/-- The IR text as JSON, when it reads, it is stamped with the engine's version, its root module is `root`, and it is the text Lean's printer writes for the
value it holds (`irWire_print`). It is read as a trace line is (`Trace.Wire.parse`): an object that names a key twice,
which Lean's own parser reads as its last value, and a number with a fraction or an exponent are refused. The converter
writes only Lean's printed text, so another text, such as one with a space, another key order or another escape, is
a converter bug. The launcher and the engine are one release, so the stamp is checked first: an IR of another release,
or one with no stamp, is refused as that, whatever else differs. -/
def irWire (root text : String) : Except Ir.Elab.LoadError Trace.Wire :=
  match Trace.Wire.parse text with
  | .ok w => match Ir.Surface.field? w "tazuna" with
    | some (.str v) => if v != Tazuna.version then refused s!"is tazuna {v}'s" else rootAndText w
    | _ => refused "names no tazuna version"
  | .error e => .error ⟨none, none, s!"not JSON: {e}", .converterBug⟩
where
  refused (stamp : String) : Except Ir.Elab.LoadError Trace.Wire :=
    .error ⟨none, none, s!"the IR {stamp}, and this engine is tazuna {Tazuna.version}'s", .converterBug⟩
  rootAndText (w : Trace.Wire) : Except Ir.Elab.LoadError Trace.Wire :=
    match Ir.Surface.field? w "root" with
    | some (.str r) =>
      if r != root ++ ".spec" then
        .error ⟨none, none, s!"the IR's root is {r}, but the launcher was asked for {root}", .converterBug⟩
      else if w.print = text then .ok w
      else .error ⟨none, none,
        s!"offset {firstDifference text w.print}: the IR text is not the text Lean prints for its value", .converterBug⟩
    | some _ => .error ⟨none, none, "no root: String expected", .converterBug⟩
    | none => .error ⟨none, none, "no root: property not found: root", .converterBug⟩

-- An IR with no stamp is refused as another release's, before its root is read.
#guard match irWire "m" "{\"root\":\"x.spec\"}" with
  | .error e => e.message == s!"the IR names no tazuna version, and this engine is tazuna {Tazuna.version}'s"
  | .ok _ => false

theorem irWire_print {root text : String} {w : Trace.Wire} (h : irWire root text = .ok w) : w.print = text := by
  have rooted {v w : Trace.Wire} (h : irWire.rootAndText root text v = .ok w) : w.print = text := by
    unfold irWire.rootAndText at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> cases h
    assumption
  unfold irWire at h
  split at h
  · split at h
    · split at h
      · simp [irWire.refused] at h
      · exact rooted h
    · simp [irWire.refused] at h
  · cases h

/-- A program the engine reads from an IR text is the one whose printed text that text is: the converter's writer and
Lean's printer wrote the same bytes. -/
theorem irWire_readProgram {root text : String} {w : Trace.Wire} {p : Ir.Surface.Program}
    (h : irWire root text = .ok w) (hp : Ir.Surface.readProgram w = .ok p) : p.toWire.print = text :=
  Ir.Surface.toWire_of_readProgram hp ▸ irWire_print h

theorem reach_canon {P : List Ir.AnySite} {s : Ir.SpecV}
    (h : ∀ v ∈ s.services, v.Reach P) : ∀ v ∈ s.canon.services, v.Reach P := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
  have h := h w hw
  exact ⟨fun m hm => h.machines m hm, fun x hx => h.reactions x hx, h.apply,
    h.invariants, fun x hx => h.commands x (Ir.ServiceOf.mem_commands_canon.1 hx),
    fun x hx => h.queries x (Ir.ServiceOf.mem_queries_canon.1 hx),
    fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx), fun r hr => h.responses r (Ir.mem_byName.1 hr)⟩

theorem self_canon {s : Ir.SpecV} (h : ∀ R, ∀ v ∈ s.services, v.Self R) : ∀ R, ∀ v ∈ s.canon.services, v.Self R := by
  intro R v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
  have h := h R w hw
  exact ⟨h.initial, h.apply, fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx), fun x hx => h.commands x (Ir.ServiceOf.mem_commands_canon.1 hx),
    fun x hx => h.queries x (Ir.ServiceOf.mem_queries_canon.1 hx), fun m hm => h.machines m hm,
    fun x hx => h.reactions x hx, fun x hx => h.responses x (Ir.mem_byName.1 hx), h.invariants⟩

end Tazuna.Cli
