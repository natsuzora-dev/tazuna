import Tazuna.Cli.Service
import Tazuna.Ir.Load
import Tazuna.Ir.SurfaceThm
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.BehaviorTarget
import Tazuna.Trace.Line

namespace Tazuna.Cli

open Lean (Json)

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


open Lean (Json)
open Tazuna.Ir Tazuna.Smt

/-- A checked service's environment at the bounds `b`. -/
def senvAt (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV v.records) :
    ServiceEnv (Layout.ofService v b) v (shapes v) :=
  serviceEnvOf (serviceEnv_ofService (bnd := b) hv)

/-- The encodings of `Encodes` of a checked service at the bounds `b` that have no terms. -/
abbrev gapsAt (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV v.records) :
    List (GapAt (Layout.ofService v b) v (senvAt c hv b).nT × EncodeGap) :=
  gaps (Layout.ofService v b) c.P v (senvAt c hv b) (stateCoded_ofService c.program.defs (c.checked v hv)) b.stepsNat

/-- The line check prints for an encoding with no terms: the construct the spec subset leaves out, or the rule of the
model's bounds or of the spec's structure that the spec breaks. -/
def _root_.Tazuna.Smt.Unencodable.kind : Unencodable → Kind
  | .function _ => .restricted .functionChoice
  | .equality _ => .restricted .incomparable
  | .dynamicName => .illegal .handleName
  | .builtin _ | .effectClosure | .unsortable _ => .restricted .structureValue
  | .slots _ => .illegal .bounds
  | .tableKey _ => .illegal .tableKey

/-- Where a gap is, as a line names it: the input kind's step, the response at it, or search's run from the initial
state. -/
def gapPlace (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) {L : Layout} {n : Nat} :
    GapAt L v n → String
  | .step inp | .run (some inp) => inp.text (answerStep (shapes v)) src
  | .response r inp => s!"response {r} at {inp.text (answerStep (shapes v)) src}"
  | .run none => "the initial state"
where
  src (i : Fin v.subscriptions.length) : String :=
    (v.subscriptions.get i).source.get ((c.checked v hv).sourced _ (List.get_mem _ _))

/-- No gap of a checked service is a layout gap: the layout of `Layout.ofService` holds every type its encodings look
up (`stepAsk_ofService` and the other `_ofService` theorems), so each gap is a construct the encoding has no terms for. -/
theorem gapsAt_reported (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV v.records) :
    ∀ p ∈ gapsAt c hv b, p.2.isLayout = false := by
  intro p hp
  simp only [gapsAt, gaps, List.mem_append, List.mem_flatMap] at hp
  rcases hp with ⟨inp, hinp, hk⟩ | hr
  · unfold kindGaps at hk
    split at hk
    · rename_i r hr
      rw [List.mem_singleton] at hk; subst hk
      exact sound_error (stepAsk_ofService hv _ inp hinp) hr
    · split at hk
      · obtain ⟨resp, hresp, hq⟩ := List.mem_filterMap.1 hk
        split at hq
        · rename_i r hr; cases hq; exact sound_error (respQuestions_ofService c hv hresp _ inp _) hr
        · cases hq
      · cases hk
  · unfold runGaps at hr
    split at hr
    · rename_i r he; rw [List.mem_singleton] at hr; subst hr; exact sound_error (unrollBase_ofService hv _ _) he
    · rename_i B he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      have h := unrollBase_ofService hv (senvAt c hv b) (List.replicate b.stepsNat none)
      rw [he] at h
      exact h q hq

/-- check's lines for the gaps of each service at its scope's bounds, one per kind and text, at the first place that
has it. -/
def gapLines (c : CheckedSpec) (context : String) (bounds : ∀ v ∈ c.spec.services, BoundsV v.records) :
    List (Kind × String) :=
  let lines := c.spec.services.attach.flatMap fun ⟨v, hv⟩ =>
    (gapsAt c hv (bounds v hv)).attach.map fun ⟨(at_, r), hp⟩ =>
      let l := r.reported (gapsAt_reported c hv (bounds v hv) _ hp)
      match l.text (typeName c.T (Layout.ofService v (bounds v hv)).declared) with
      | some gap => (l.kind, gap, s!"{context}{v.name}: {gapPlace c hv at_}: {gap}")
      | none => (.internal .engine, "", "a gap names a type index past the type table")
  (lines.eraseDupsBy fun a b => a.1.name == b.1.name && a.2.1 == b.2.1).map fun (k, _, m) => (k, m)

theorem gapsAt_nil (c : CheckedSpec) (bounds : ∀ v ∈ c.spec.services, BoundsV v.records)
    (h : c.spec.services.attach.all (fun ⟨v, hv⟩ => (gapsAt c hv (bounds v hv)).isEmpty) = true) :
    ∀ v (hv : v ∈ c.spec.services), gapsAt c hv (bounds v hv) = [] := fun v hv => by
  have := List.all_eq_true.1 h ⟨v, hv⟩ (List.mem_attach _ _)
  simpa using this

/-- The lines check prints when it refuses an IR, in order. -/
abbrev Refusal := List (Kind × List (LineField × Json))

private def engineBug (message : String) : Refusal := [(.internal .engine, [(.message, Json.str message)])]

private def checkedOf {r : Ir.Ty} (p : Ir.Program r) (s : Ir.SpecV) (modelFindings : List Ir.Finding)
    (model : Option String) (hreach : ∀ v ∈ s.services, v.Reach p.defs.sites)
    (hself : ∀ R, ∀ v ∈ s.services, v.Self R) :
    Except Refusal { c : Ir.CheckedSpec // c.spec = s ∧ modelFindings = [] } :=
  let context := model.elim "" (s!"model {·}(): ")
  let report (findings : List Ir.Finding) : Refusal :=
    findings.map fun f =>
      let fields := match f with
        | .rule _ message _ => [(.message, Json.str (context ++ message))]
        | .minimum r =>
          let place := match model, r.place with
            | none, at_ => at_
            | some n, "" => s!"model {n}()"
            | some n, at_ => s!"model {n}(): {at_}"
          [(.where, Json.str place), (.number, Json.str r.name), (.value, Json.num r.value),
            (.least, Json.num r.least)]
      (.illegal f.kind, fields)
  if hP : Ir.SitesUnique p.defs.sites then
    let nameFindings := s.services.flatMap (·.ruleNameRules) ++ s.caseNameRules p.types ++
      (p.defs.outsideNameRules ++ p.defs.freshNameRules) ++ s.ownerRules p.types (p.defs.placed ownersC p.names)
    match h : Ir.SpecV.illegal p.types s (p.defs.placed handlesC p.names) p.defs.sites Ir.ServiceV.sentHandles, nameFindings,
        hm : modelFindings with
    | [], [], [] =>
      if htys : s.services.all (·.loadedTys) = true then
        if hw : s.services.all (·.wireOk) = true then
          .ok ⟨⟨r, p, s, Ir.check_ok hP hreach (by simpa using htys) (by simpa using hw) h,
            fun x hx => by
              have hx : x ∈ (p.defs.placed handlesC p.names).map (·.2) := by rw [Defs.placed_snd]; exact hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
              exact Ir.handles_ok h y hy, hself⟩, rfl, rfl⟩
        else
          .error (engineBug "loading gave a wire type a type variable, a variant without a key per field, or no canonical order")
      else
        .error (engineBug "loading gave a state, event, caller or pending entry type a type variable")
    | findings, names, models => .error (report (findings ++ names ++ models))
  else
    .error (engineBug "loading named two kept functions by one site")

private def specOf (j : Trace.Wire) : Except Refusal Ir.CheckedSpec :=
  match Ir.Load.load j with
  | .error es => .error (es.map invalidIrLine)
  | .ok p =>
    have hreach : ∀ v ∈ (p.eval ()).services, v.Reach p.defs.sites := Ir.Program.reach p () trivial
    (checkedOf p (p.eval ()).canon [] none (reach_canon hreach)
      (self_canon fun R => Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial rfl)).map (·.1)

/-- A model function and the spec, with each encoding prove and search build. -/
structure ModelParts where
  checked : Ir.CheckedSpec
  model : Ir.ModelV
  scope : ∀ v ∈ checked.spec.services, Ir.ScopeV
  /-- Each number the model gives is at least its floor (`ModelV.leasts`). -/
  floors : ∀ r ∈ model.leasts, r.least ≤ r.value
  /-- Every encoding of each service that prove and search build has terms at its scope's bounds, so no judging
  command meets a construct it cannot encode: check refuses the model otherwise (`encodes_of_gaps`). -/
  encodes : ∀ v (hv : v ∈ checked.spec.services), Encodes (Layout.ofService v ((scope v hv).boundsOf v)) checked.P v
    (senvAt checked hv ((scope v hv).boundsOf v)) (stateCoded_ofService checked.program.defs (checked.checked v hv))
    ((scope v hv).boundsOf v).stepsNat
  /-- Each service's initial state is within its scope's written bounds and has an encoding at them: check refuses
  the model otherwise. -/
  inits : ∀ v (hv : v ∈ checked.spec.services), initFits (Layout.ofService v ((scope v hv).boundsOf v)) v = true

/-- check of the model function `name` of the IR `j`. -/
def checkModel (j : Trace.Wire) (name : String) : Except Refusal ModelParts := do
  match Ir.Load.loadModel j name with
  | .error es => throw (es.map invalidIrLine)
  | .ok (_, p) =>
    let m : Ir.ModelV := (p.eval ()).2.1
    have hs : Ir.Reach p.defs.sites Ir.Ty.spec (p.eval ()).1 := (Ir.Program.reach p () trivial).1
    let s := (p.eval ()).1.canon
    let ⟨c, hc, hm⟩ ← checkedOf p s (m.illegal s) (some name) (reach_canon hs)
      (self_canon fun R => (Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial).1 rfl)
    have hscope := Ir.ModelV.scopeOf_isSome hm
    let scope : ∀ v ∈ c.spec.services, ScopeV := fun v hv => (m.scopeOf v).get (hscope v (hc ▸ hv))
    let bounds : ∀ v ∈ c.spec.services, BoundsV v.records := fun v hv => (scope v hv).boundsOf v
    if hg : c.spec.services.attach.all (fun ⟨v, hv⟩ => (gapsAt c hv (bounds v hv)).isEmpty) = true then
      if hi : c.spec.services.attach.all (fun ⟨v, hv⟩ => initFits (Layout.ofService v (bounds v hv)) v) = true then
        return ⟨c, m, scope, Ir.ModelV.floors_of_illegal hm,
          fun v hv => encodes_of_gaps _ _ _ _ _ _ (gapsAt_nil c bounds hg v hv),
          fun v hv => List.all_eq_true.1 hi ⟨v, hv⟩ (List.mem_attach _ _)⟩
      else
        throw (c.spec.services.attach.filterMap fun ⟨v, hv⟩ =>
          if initFits (Layout.ofService v (bounds v hv)) v then none
          else some (.illegal .bounds,
            [(.message, Json.str s!"model {name}(): {v.name}: the initial state is past the written bounds")]))
    else
      throw ((gapLines c s!"model {name}(): " bounds).map fun (k, message) => (k, [(.message, Json.str message)]))

/-- A model function that check passed. -/
structure CheckedModel extends ModelParts where
  /-- Only check builds one: its parts are what check makes of a model function of some IR. -/
  checkBuilt : ∃ j name, checkModel j name = .ok toModelParts

def CheckedModel.bounds (cm : CheckedModel) (v : Ir.ServiceV) (hv : v ∈ cm.checked.spec.services) :
    Ir.BoundsV v.records :=
  (cm.scope v hv).boundsOf v

def CheckedModel.services (cm : CheckedModel) : List (CheckedService cm.checked) :=
  cm.checked.spec.services.attach.map fun ⟨v, hv⟩ =>
    ⟨v, hv, cm.bounds v hv, senvAt cm.checked hv (cm.bounds v hv), cm.encodes v hv, cm.inits v hv⟩

/-- check of the IR text `text` of the root module `root`: the IR as JSON (`irWire`), the spec, and each model
function of the root module by name, or the lines that refuse them. -/
def checkRoot (root text : String) :
    Except Refusal (Trace.Wire × Ir.CheckedSpec × List (String × CheckedModel)) := do
  let j ← (irWire root text).mapError fun e => [invalidIrLine e]
  let c ← specOf j
  let names ← (Ir.Load.models j).mapError fun e => [invalidIrLine e]
  let tried : List (Except Refusal (String × CheckedModel)) := names.map fun name =>
    match h : checkModel j name with
    | .ok parts => .ok (name, ⟨parts, j, name, h⟩)
    | .error lines => .error lines
  let models := tried.filterMap (·.toOption)
  if models.length = names.length then return (j, c, models)
  else throw (tried.flatMap fun | .error lines => lines | .ok _ => [])

/-- A spec check passed: the IR it read, the spec, and each model function of the root module by name. Every
subcommand runs on one (`CheckedRoot.run`). -/
structure CheckedRoot where
  ir : Trace.Wire
  checked : Ir.CheckedSpec
  models : List (String × CheckedModel)
  /-- Only check builds one: its IR, spec and models are what check makes of some IR text. -/
  checkBuilt : ∃ root text, checkRoot root text = .ok (ir, checked, models)

/-- Runs a subcommand on the spec at `path` once check passes it: the one way a subcommand gets a spec. -/
def CheckedRoot.run (root path : String) (command : CheckedRoot → CliM Unit) : CliM Unit := do
  let text ← IO.FS.readFile path
  match h : checkRoot root text with
  | .ok (j, c, models) => command ⟨j, c, models, root, text, h⟩
  | .error lines => lines.forM fun (kind, fields) => printLine kind fields

/-- The model a judging subcommand runs, named by `--model` or the root module's only one. -/
def CheckedRoot.model (c : CheckedRoot) (root : String) (name? : Option String) : CliM (Option (CheckedModel × String)) := do
  let usage (message : String) : CliM (Option (CheckedModel × String)) := do
    printLine (.usage .arguments) [(.message, Json.str message)]
    return none
  match name?, c.models with
  | some n, ms => match ms.lookup n with
    | some cm => return some (cm, n)
    | none => usage s!"{root} defines no model function {n}() -> tazuna.Model; its models: {", ".intercalate (ms.map (·.1))}"
  | none, [(n, cm)] => return some (cm, n)
  | none, [] => usage s!"{root} defines no model: prove, explore and search need a function <name>() -> tazuna.Model"
  | none, ms => usage s!"{root} defines the models {", ".intercalate (ms.map (·.1))}: name one with --model <name>"

def check (c : CheckedRoot) : CliM Unit :=
  c.checked.spec.services.forM fun v => printLine .checkPassed [(.service, Json.str v.name)]

end Tazuna.Cli
