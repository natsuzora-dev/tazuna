import Tazuna.Cli.Explanation
import Tazuna.Ir.Load
import Tazuna.Ir.SurfaceThm
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.BehaviorTarget
import Tazuna.Trace.Line

namespace Tazuna.Cli

open Lean (Json)

structure Printed where
  worst : Exit := .ok
  undecided : Nat := 0

abbrev CliM := ReaderT (IO.Ref Printed) IO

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
  let undecided := match kind with
    | .undecided _ => 1
    | _ => 0
  (← read).modify fun p => { worst := p.worst.max kind.exit, undecided := p.undecided + undecided }

def CliM.exitCode (c : CliM Unit) : IO UInt32 := do
  let printed ← IO.mkRef ({} : Printed)
  try c.run printed
  catch e => (printLine (.usage .system) [(.message, Json.str (toString e))]).run printed
  return (← printed.get).worst.code

def internal (message : String) : CliM Unit := printLine (.internal .engine) [(.message, Json.str message)]

def invalidIr (e : Ir.Elab.LoadError) : CliM Unit :=
  printLine (match e.cause with | .restricted k => .restricted k | .converterBug => .internal .invalidIr)
    ((e.file.map fun f => (.file, Json.str f)).toList ++
      e.pos.toList.flatMap (fun p => [(.line, Json.num p.line), (.col, Json.num p.col)]) ++
      [(.message, Json.str e.message)])

/-- The byte offset of the first difference between two texts. -/
def firstDifference (a b : String) : Nat :=
  ((a.toUTF8.toList.zip b.toUTF8.toList).takeWhile fun (x, y) => x == y).length

/-- The IR text as JSON, when it reads, its root module is `root`, and it is the text Lean's printer writes for the
value it holds (`irWire_print`). It is read as a trace line is (`Trace.Wire.parse`): an object that names a key twice,
which Lean's own parser reads as its last value, and a number with a fraction or an exponent are refused. The converter
writes only Lean's printed text, so another text, such as one with a space, another key order or another escape, is
a converter bug. -/
def irWire (root text : String) : Except Ir.Elab.LoadError Trace.Wire :=
  match Trace.Wire.parse text with
  | .ok w => match Ir.Surface.field? w "root" with
    | some (.str r) =>
      if r != root ++ ".spec" then
        .error ⟨none, none, s!"the IR's root is {r}, but the launcher was asked for {root}", .converterBug⟩
      else if w.print = text then .ok w
      else .error ⟨none, none,
        s!"offset {firstDifference text w.print}: the IR text is not the text Lean prints for its value", .converterBug⟩
    | some _ => .error ⟨none, none, "no root: String expected", .converterBug⟩
    | none => .error ⟨none, none, "no root: property not found: root", .converterBug⟩
  | .error e => .error ⟨none, none, s!"not JSON: {e}", .converterBug⟩

theorem irWire_print {root text : String} {w : Trace.Wire} (h : irWire root text = .ok w) : w.print = text := by
  unfold irWire at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h
  assumption

/-- A program the engine reads from an IR text is the one whose printed text that text is: the converter's writer and
Lean's printer wrote the same bytes. -/
theorem irWire_readProgram {root text : String} {w : Trace.Wire} {p : Ir.Surface.Program}
    (h : irWire root text = .ok w) (hp : Ir.Surface.readProgram w = .ok p) : p.toWire.print = text :=
  Ir.Surface.toWire_of_readProgram hp ▸ irWire_print h

/-- The IR at `path` as JSON, when `irWire` accepts it; otherwise none, and the line is printed. -/
def readIr (root path : String) : CliM (Option Trace.Wire) := do
  match irWire root (← IO.FS.readFile path) with
  | .ok j => return some j
  | .error e =>
    invalidIr e
    return none

theorem reach_canon {P : List Ir.AnySite} {s : Ir.SpecV}
    (h : ∀ v ∈ s.services, v.Reach P) : ∀ v ∈ s.canon.services, v.Reach P := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
  have h := h w hw
  exact ⟨fun m hm => h.machines m (Ir.mem_byName.1 hm), fun x hx => h.reactions x (Ir.mem_byName.1 hx), h.apply,
    h.invariants, fun x hx => h.commands x (Ir.ServiceOf.mem_commands_canon.1 hx),
    fun x hx => h.queries x (Ir.ServiceOf.mem_queries_canon.1 hx),
    fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx), fun r hr => h.responses r (Ir.mem_byName.1 hr)⟩

theorem self_canon {s : Ir.SpecV} (h : ∀ R, ∀ v ∈ s.services, v.Self R) : ∀ R, ∀ v ∈ s.canon.services, v.Self R := by
  intro R v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
  have h := h R w hw
  exact ⟨h.initial, h.apply, fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx), fun x hx => h.commands x (Ir.ServiceOf.mem_commands_canon.1 hx),
    fun x hx => h.queries x (Ir.ServiceOf.mem_queries_canon.1 hx), fun m hm => h.machines m (Ir.mem_byName.1 hm),
    fun x hx => h.reactions x (Ir.mem_byName.1 hx), fun x hx => h.responses x (Ir.mem_byName.1 hx), h.invariants⟩

def checkedOf {r : Ir.Ty} (p : Ir.Program r) (s : Ir.SpecV) (modelFindings : List Ir.Finding)
    (model : Option String) (hreach : ∀ v ∈ s.services, v.Reach p.defs.sites)
    (hself : ∀ R, ∀ v ∈ s.services, v.Self R) :
    CliM (Option { c : Ir.CheckedSpec // c.spec = s ∧ modelFindings = [] }) := do
  let context := model.elim "" (s!"model {·}(): ")
  let report (findings : List Ir.Finding) : CliM Unit :=
    for f in findings do
      let fields := match f with
        | .rule _ message _ => [(.message, Json.str (context ++ message))]
        | .minimum r =>
          let place := match model, r.place with
            | none, at_ => at_
            | some n, "" => s!"model {n}()"
            | some n, at_ => s!"model {n}(): {at_}"
          [(.where, Json.str place), (.number, Json.str r.name), (.value, Json.num r.value),
            (.least, Json.num r.least)]
      printLine (.illegal f.kind) fields
  if hP : Ir.SitesUnique p.defs.sites then
    let callerFindings := s.services.flatMap (fun v => v.callerRules ++ v.ruleNameRules) ++ s.caseNameRules p.types ++
      (p.defs.outsideNameRules ++ p.defs.freshNameRules)
    match h : Ir.SpecV.illegal p.types s p.defs.handles p.defs.sites Ir.ServiceV.sentHandles, hc : callerFindings,
        hm : modelFindings with
    | [], [], [] =>
      have hrules : ∀ v ∈ s.services, v.ruleNameRules = [] := fun v hv =>
        (List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1
          (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hc).1).1 v hv)).2
      if htys : s.services.all (·.loadedTys) = true then
        if hw : s.services.all (·.wireOk) = true then
          return some ⟨⟨r, p, s, Ir.check_ok hP hreach (by simpa using htys) (by simpa using hw) h hrules,
            Ir.handles_ok h, hself⟩, rfl, hm⟩
        else
          internal "loading gave a wire type a type variable, a variant without a key per field, or no canonical order"
          return none
      else
        internal "loading gave a state, event, caller or pending entry type a type variable"
        return none
    | findings, callers, models =>
      report (findings ++ callers ++ models)
      return none
  else
    internal "loading named two kept functions by one site"
    return none

def loadSpecOf (j : Trace.Wire) : CliM (Option Ir.CheckedSpec) := do
  match Ir.Load.load j with
  | .error es =>
    es.forM invalidIr
    return none
  | .ok p =>
    have hreach : ∀ v ∈ (p.eval ()).services, v.Reach p.defs.sites := Ir.Program.reach p () trivial
    return (← checkedOf p (p.eval ()).canon [] none (reach_canon hreach)
      (self_canon fun R => Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial rfl)).map (·.1)

def loadSpec (root path : String) : CliM (Option Ir.CheckedSpec) := do
  let some j ← readIr root path | return none
  loadSpecOf j

structure CheckedModel where
  checked : Ir.CheckedSpec
  model : Ir.ModelV
  scope : ∀ v ∈ checked.spec.services, Ir.ScopeV
  /-- Each number the model gives is at least its floor (`ModelV.leasts`). -/
  floors : ∀ r ∈ model.leasts, r.least ≤ r.value

def CheckedModel.bounds (cm : CheckedModel) (v : Ir.ServiceV) (hv : v ∈ cm.checked.spec.services) :
    Ir.BoundsV v.records :=
  (cm.scope v hv).boundsOf v

def loadNamedModel (j : Trace.Wire) (name : String) : CliM (Option CheckedModel) := do
  match Ir.Load.loadModel j name with
  | .error es =>
    es.forM invalidIr
    return none
  | .ok (_, p) =>
    let m : Ir.ModelV := (p.eval ()).2.1
    have hs : Ir.Reach p.defs.sites Ir.Ty.spec (p.eval ()).1 := (Ir.Program.reach p () trivial).1
    let s := (p.eval ()).1.canon
    let some ⟨c, hc, hm⟩ ← checkedOf p s (m.illegal s) (some name) (reach_canon hs)
      (self_canon fun R => (Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial).1 rfl)
      | return none
    have hscope := Ir.ModelV.scopeOf_isSome hm
    return some ⟨c, m, fun v hv => (m.scopeOf v).get (hscope v (hc ▸ hv)),
      Ir.ModelV.floors_of_illegal hm⟩

def loadModel (root : String) (j : Trace.Wire) (name? : Option String) : CliM (Option (CheckedModel × String)) := do
  let some _ ← loadSpecOf j | return none
  let models ← match Ir.Load.models j with
    | .ok ms => pure ms
    | .error e =>
      invalidIr e
      return none
  let usage (message : String) : CliM (Option (CheckedModel × String)) := do
    printLine (.usage .arguments) [(.message, Json.str message)]
    return none
  let name ← match name?, models with
    | some n, _ =>
      if models.contains n then pure n
      else return ← usage s!"{root} defines no model function {n}() -> tazuna.Model; its models: {", ".intercalate models}"
    | none, [n] => pure n
    | none, [] => return ← usage s!"{root} defines no model: prove, explore and search need a function <name>() -> tazuna.Model"
    | none, ms => return ← usage s!"{root} defines the models {", ".intercalate ms}: name one with --model <name>"
  return (← loadNamedModel j name).map (·, name)

def check (root path : String) : CliM Unit := do
  let some j ← readIr root path | return
  if let some c ← loadSpecOf j then
    let models ← match Ir.Load.models j with
      | .ok ms => pure ms
      | .error e => return ← invalidIr e
    let mut ok := true
    for name in models do
      if (← loadNamedModel j name).isNone then ok := false
    if ok then
      c.spec.services.forM fun v => printLine .checkPassed [(.service, Json.str v.name)]

end Tazuna.Cli
