import Tazuna.Cli.Kind
import Tazuna.Ir.Load
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.GenTarget
import Tazuna.Trace.Line

/-! The `check` command: it loads the IR, evaluates the spec and reports each broken structure rule. Every other
command runs it first. -/

namespace Tazuna.Cli

open Lean (Json)

/-- What a command's lines came to so far: the worst outcome they give, which is its exit code (`Kind.exit`), and how
many are Undecided lines, which a budget bounds. -/
structure Printed where
  worst : Exit := .ok
  undecided : Nat := 0

/-- A command: it prints its lines and keeps what they come to. -/
abbrev Cmd := ReaderT (IO.Ref Printed) IO

/-- Prints one line of the kind with its fields. -/
def printLine (kind : Kind) (fields : List (String × Json)) : Cmd Unit := do
  IO.println (Json.mkObj (("kind", Json.str kind.name) :: fields)).compress
  let undecided := match kind with
    | .undecided _ => 1
    | _ => 0
  (← read).modify fun p => { worst := p.worst.max kind.exit, undecided := p.undecided + undecided }

/-- Runs a command; its exit code. An error the system raises (a file that does not read, a program that does not
start) is a Usage.system line: none of the engine's own checks throws. -/
def Cmd.exitCode (c : Cmd Unit) : IO UInt32 := do
  let printed ← IO.mkRef ({} : Printed)
  try c.run printed
  catch e => (printLine (.usage .system) [("message", Json.str (toString e))]).run printed
  return (← printed.get).worst.code

/-- Prints the engine's bug: a state its proofs rule out. The command stops after it. -/
def internal (message : String) : Cmd Unit := printLine (.internal .engine) [("message", Json.str message)]

-- An error without a position has no line or column fields.
set_option linter.tazuna.silentDefault false in
/-- Prints why the IR did not load: the spec-subset rule the spec breaks, else the converter's bug. -/
def invalidIr (e : Ir.Elab.LoadError) : Cmd Unit :=
  printLine (match e.restricted with | some k => .restricted k | none => .internal .invalidIr)
    ((e.file.map fun f => ("file", Json.str f)).toList ++
      (e.pos.map fun p => [("line", Json.num p.line), ("col", Json.num p.col)]).getD [] ++
      [("message", Json.str e.message)])

/-- The IR at `path` as JSON, when it reads and its root module is `root`; otherwise none, and the line is printed.
It is read as a trace line is (`Trace.Wire.parse`): an object that names a key twice, which Lean's own parser reads as
its last value, and a number with a fraction or an exponent are refused, as the converter writes neither. -/
def readIr (root path : String) : Cmd (Option Json) := do
  let text ← IO.FS.readFile path
  let result : Except Ir.Elab.LoadError Json := match Trace.Wire.parse text with
    | .ok w => let j := w.toJson; match j.getObjValAs? String "root" with
      | .ok r =>
        if r == root ++ ".spec" then .ok j
        else .error ⟨none, none, s!"the IR's root is {r}, but the launcher was asked for {root}", none⟩
      | .error e => .error ⟨none, none, s!"no root: {e}", none⟩
    | .error e => .error ⟨none, none, s!"not JSON: {e}", none⟩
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
    h.invariants, fun x hx => h.commands x (Ir.mem_byName.1 hx), fun x hx => h.queries x (Ir.mem_byName.1 hx),
    fun x hx => h.subscribes x (Ir.mem_byName.1 hx), fun r hr => h.responses r (Ir.mem_byName.1 hr)⟩

theorem self_canon {s : Ir.SpecV} (h : ∀ R, ∀ v ∈ s.services, v.Self R) : ∀ R, ∀ v ∈ s.canon.services, v.Self R := by
  intro R v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
  have h := h R w hw
  exact ⟨h.init, h.apply, fun x hx => h.subscribes x (Ir.mem_byName.1 hx), fun x hx => h.commands x (Ir.mem_byName.1 hx),
    fun x hx => h.queries x (Ir.mem_byName.1 hx), fun m hm => h.machines m (Ir.mem_byName.1 hm),
    fun x hx => h.reactions x (Ir.mem_byName.1 hx), fun x hx => h.responses x (Ir.mem_byName.1 hx), h.invariants⟩

/-- The checked spec `s` of the program `p`, when `s` breaks no structure rule and its model has no finding of its
own (`modelFindings`, none for `spec()`); otherwise none, and one line per finding is printed, each naming the model
function `model` when there is one. Its services must reach only the program's sites and relate to themselves, as
`p`'s root gives them. -/
def checkedOf {r : Ir.Ty} (p : Ir.Program r) (s : Ir.SpecV) (modelFindings : List Ir.Finding)
    (model : Option String) (hreach : ∀ v ∈ s.services, v.Reach p.defs.sites)
    (hself : ∀ R, ∀ v ∈ s.services, v.Self R) :
    Cmd (Option { c : Ir.CheckedSpec // c.spec = s ∧ modelFindings = [] }) := do
  let context := model.elim "" (s!"model {·}(): ")
  let report (findings : List Ir.Finding) : Cmd Unit :=
    for f in findings do
      let row := match f.least with
        | none => []
        | some r =>
          let place := match model, r.place with
            | none, at_ => at_
            | some n, "" => s!"model {n}()"
            | some n, at_ => s!"model {n}(): {at_}"
          [("where", Json.str place), ("name", Json.str r.name), ("value", Json.num r.value),
            ("least", Json.num r.least)]
      printLine (.illegal f.kind) (("message", Json.str (context ++ f.message)) :: row)
  if hP : Ir.SitesUnique p.defs.sites then
    -- No proof reads the callers rule, a send it misses still being a fault (`Fault.invalidEffect`), nor the ruleName,
    -- caseName and outsideIdName rules. The computedRuleName rule gives `Checked.literalRules`.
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

/-- The spec `spec()` gives, with what check established of it, when the IR `j` loads and the structure breaks no
rule; otherwise none, and the lines are printed. -/
def loadSpecOf (j : Json) : Cmd (Option Ir.CheckedSpec) := do
  match Ir.Load.load j with
  | .error es =>
    es.forM invalidIr
    return none
  | .ok p =>
    have hreach : ∀ v ∈ (p.eval ()).services, v.Reach p.defs.sites := Ir.Program.reach p () trivial
    return (← checkedOf p (p.eval ()).canon [] none (reach_canon hreach)
      (self_canon fun R => Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial rfl)).map (·.1)

/-- `loadSpecOf` the IR at `path`, when it reads and `root` is its root module. -/
def loadSpec (root path : String) : Cmd (Option Ir.CheckedSpec) := do
  let some j ← readIr root path | return none
  loadSpecOf j

/-- A model that passed check: the checked spec it wraps, the model, and the scope it gives each service of the
spec, which check finds for every service (`ModelV.scopeOf_isSome`). -/
structure CheckedModel where
  checked : Ir.CheckedSpec
  model : Ir.ModelV
  scope : ∀ v ∈ checked.spec.services, Ir.ScopeV

/-- The slots and run length the scope gives a service, beside the service's meaning. -/
def CheckedModel.bounds (cm : CheckedModel) (v : Ir.ServiceV) (hv : v ∈ cm.checked.spec.services) :
    Ir.BoundsV v.records :=
  (cm.scope v hv).boundsOf v

/-- `spec()` as `loadSpec` checks it, paired with the model function `name` (`Load.loadModel`), with the model and
its bounds; none where it does not load or breaks a rule, and the lines are printed, each naming the model. -/
def loadNamedModel (j : Json) (name : String) : Cmd (Option CheckedModel) := do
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

/-- The checked model `--model` names, or of the root module's one model function where it names none;
none where there is no such model or it does not check, and the lines are printed. -/
def loadModel (root path : String) (name? : Option String) : Cmd (Option (CheckedModel × String)) := do
  let some j ← readIr root path | return none
  let some _ ← loadSpecOf j | return none
  let models ← match Ir.Load.models j with
    | .ok ms => pure ms
    | .error e =>
      invalidIr e
      return none
  let usage (message : String) : Cmd (Option (CheckedModel × String)) := do
    printLine (.usage .arguments) [("message", Json.str message)]
    return none
  let name ← match name?, models with
    | some n, _ =>
      if models.contains n then pure n
      else return ← usage s!"{root} defines no model function {n}() -> tazuna.Model; its models: {", ".intercalate models}"
    | none, [n] => pure n
    | none, [] => return ← usage s!"{root} defines no model: prove, explore and search need a function <name>() -> tazuna.Model"
    | none, ms => return ← usage s!"{root} defines the models {", ".intercalate ms}: name one with --model <name>"
  return (← loadNamedModel j name).map (·, name)

/-- Loads the IR at `path`, which the launcher converted from the root module `root`, printing one line per
finding, or one line per service when there is none. Every model function of the root module is checked too, so a
model that prove, explore or search would refuse shows here. -/
def check (root path : String) : Cmd Unit := do
  let some j ← readIr root path | return
  if let some c ← loadSpecOf j then
    let models ← match Ir.Load.models j with
      | .ok ms => pure ms
      | .error e => return ← invalidIr e
    let mut ok := true
    for name in models do
      if (← loadNamedModel j name).isNone then ok := false
    if ok then
      c.spec.services.forM fun v => printLine .checkPassed [("service", Json.str v.name)]

end Tazuna.Cli
