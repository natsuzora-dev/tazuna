import Tazuna.Cli.Explanation
import Tazuna.Ir.Load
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

def _root_.Tazuna.Kind.line (kind : Kind) (fields : List (LineField × Json)) : Except String String :=
  let explained := kind.explanation.fields
  let keys := LineField.keys fields
  if let some (f, _) := fields.find? fun (f, _) => !explained.any fun e => e.key == f.key && e.holds == f.holds then
    .error s!"a {kind.name} line has the field {f.key}, which its kind does not explain"
  else if (keys.map (·.1)).eraseDups.length != keys.length then
    .error s!"a {kind.name} line has two fields with one key"
  else .ok (Json.mkObj (("kind", Json.str kind.name) :: keys)).compress

def printLine (kind : Kind) (fields : List (LineField × Json)) : CliM Unit := do
  let (kind, text) : Kind × String := match kind.line fields with
    | .ok text => (kind, text)
    | .error m =>
      let bug : Kind := .internal .engine
      (bug, (Json.mkObj [("kind", Json.str bug.name), (LineField.message.key, Json.str m)]).compress)
  IO.println text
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

-- An error without a position has no line or column fields.
set_option linter.tazuna.silentDefault false in
def invalidIr (e : Ir.Elab.LoadError) : CliM Unit :=
  printLine (match e.cause with | .restricted k => .restricted k | .converterBug => .internal .invalidIr)
    ((e.file.map fun f => (.file, Json.str f)).toList ++
      (e.pos.map fun p => [(.line, Json.num p.line), (.col, Json.num p.col)]).getD [] ++
      [(.message, Json.str e.message)])

/-- The IR at `path` as JSON, when it reads and its root module is `root`; otherwise none, and the line is printed.
It is read as a trace line is (`Trace.Wire.parse`): an object that names a key twice, which Lean's own parser reads as
its last value, and a number with a fraction or an exponent are refused, as the converter writes neither. -/
def readIr (root path : String) : CliM (Option Json) := do
  let text ← IO.FS.readFile path
  let result : Except Ir.Elab.LoadError Json := match Trace.Wire.parse text with
    | .ok w => let j := w.toJson; match j.getObjValAs? String "root" with
      | .ok r =>
        if r == root ++ ".spec" then .ok j
        else .error ⟨none, none, s!"the IR's root is {r}, but the launcher was asked for {root}", .converterBug⟩
      | .error e => .error ⟨none, none, s!"no root: {e}", .converterBug⟩
    | .error e => .error ⟨none, none, s!"not JSON: {e}", .converterBug⟩
  match result with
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
      let row := match f.least with
        | none => []
        | some r =>
          let place := match model, r.place with
            | none, at_ => at_
            | some n, "" => s!"model {n}()"
            | some n, at_ => s!"model {n}(): {at_}"
          [(.place, Json.str place), (.numberName, Json.str r.name), (.numberValue, Json.num r.value),
            (.least, Json.num r.least)]
      printLine (.illegal f.kind) ((.message, Json.str (context ++ f.message)) :: row)
  if hP : Ir.SitesUnique p.defs.sites then
    let callerFindings := s.services.flatMap (fun v => v.callerRules ++ v.ruleNameRules) ++ s.caseNameRules p.types ++
      p.defs.outsideNameRules
    match h : Ir.SpecV.illegal p.types s p.defs.handles p.defs.sites Ir.ServiceV.sentHandles with
    | [] =>
      match hm : modelFindings with
      | _ :: _ =>
        report (callerFindings ++ modelFindings)
        return none
      | [] =>
        if hcf : !callerFindings.isEmpty then
          report callerFindings
          return none
        else
          have hnil : callerFindings = [] := by simpa using hcf
          have hrules : ∀ v ∈ s.services, v.ruleNameRules = [] := fun v hv =>
            (List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1
              (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hnil).1).1 v hv)).2
          if htys : s.services.all (·.loadedTys) = true then
            if hw : s.services.all (·.wireOk p.types) = true then
              return some ⟨⟨r, p, s, Ir.check_ok hP hreach (by simpa using htys) (by simpa using hw) h hrules,
                Ir.handles_ok h, hself⟩, rfl, hm⟩
            else
              internal "loading gave a wire type a type variable, a variant without a key per field, or no canonical order"
              return none
          else
            internal "loading gave a state, event, caller or pending entry type a type variable"
            return none
    | findings =>
      report (findings ++ callerFindings ++ modelFindings)
      return none
  else
    internal "loading named two kept functions by one site"
    return none

def loadSpecOf (j : Json) : CliM (Option Ir.CheckedSpec) := do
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

def CheckedModel.bounds (cm : CheckedModel) (v : Ir.ServiceV) (hv : v ∈ cm.checked.spec.services) :
    Ir.BoundsV v.records :=
  (cm.scope v hv).boundsOf v

def loadNamedModel (j : Json) (name : String) : CliM (Option CheckedModel) := do
  match Ir.Load.loadModel j name with
  | .error es =>
    es.forM invalidIr
    return none
  | .ok (_, p) =>
    let m : Ir.ModelV := (p.eval ()).2.1
    have hs : Ir.Reach p.defs.sites Ir.Ty.spec (p.eval ()).1 := (Ir.Program.reach p () trivial).1
    let s := (p.eval ()).1.canon
    let some ⟨c, hc, hm⟩ ← checkedOf p s (m.illegal p.types s) (some name) (reach_canon hs)
      (self_canon fun R => (Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial).1 rfl)
      | return none
    have hscope := Ir.ModelV.scopeOf_isSome hm
    return some ⟨c, m, fun v hv => (m.scopeOf v).get (hscope v (hc ▸ hv))⟩

def loadModel (root path : String) (name? : Option String) : CliM (Option (CheckedModel × String)) := do
  let some j ← readIr root path | return none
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
