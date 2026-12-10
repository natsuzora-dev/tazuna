import Tazuna.Cli.Service
import Tazuna.Ir.Load
import Tazuna.Ir.SurfaceThm
import Tazuna.Semantics.Checked
import Tazuna.Semantics.SitesUnique
import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.BehaviorTarget
import Tazuna.Trace.Line

namespace Tazuna.Cli

open Trace (Wire)

/-- The line that refuses an IR the engine cannot load. A limit of the engine names no place: no load error of one has
one. -/
def invalidIrLine (e : Ir.Elab.LoadError) : AnyLine :=
  match e.cause with
  | .restricted k h => ⟨_, LineOf.restricted k h e.file e.pos e.message⟩
  | .converterBug => ⟨_, LineOf.invalidIr e.file e.pos e.message⟩
  | .engineLimit => ⟨_, LineOf.internalEngine e.message⟩

-- A body whose reductions nest two deep, past a fuel of one, ends the load in `Internal.engine`, as one nested past
-- `Content.depth` does, and its line names no place.
#guard
  let id : Ir.Content.ContentTerm Empty := .node .lam [.bind 1 (.var 0)]
  let body := .node .call [.node .lam [.bind 1 (.node .call [.var 0, .node (.int 1) []])], id]
  match Ir.Load.reduced 1 "m.f" Empty.elim body, Ir.Load.reduced 2 "m.f" Empty.elim body with
  | .error e, .ok _ => let ⟨k, l⟩ := invalidIrLine e
    (k.line l).1.print == "{\"kind\":\"Internal.engine\",\"message\":\"m.f: reducing its body for its sites' digests \
      nests deeper than 1 steps\"}"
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


open Trace (Wire)
open Tazuna.Ir Tazuna.Smt

/-- A checked service's environment at the bounds `b`. -/
def senvAt (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV v.records) :
    ServiceEnv (Layout.ofService v b) c.P v (shapes v) :=
  serviceEnvOf (serviceEnv_ofService (bnd := b) hv)

/-- The encodings of `Encodes` of a checked service at the bounds `b` that have no terms. -/
abbrev gapsAt (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV v.records) :
    List (GapAt (Layout.ofService v b) v (senvAt c hv b).nT × EncodeGap) :=
  gaps (Layout.ofService v b) c.P v (senvAt c hv b) (stateCoded_ofService c.program.defs (c.checked v hv)) b.stepsNat

/-- The line check prints for an encoding of the service `v` with no terms: the construct the spec subset leaves out,
named in `message`, or the rule of the model's bounds (at `bounds`, the scope's) or of the spec's structure that the
spec breaks. -/
def _root_.Tazuna.Smt.Unencodable.line (v : ServiceV) (model : String) (bounds : SpecPlace) (message : String) :
    Unencodable → AnyLine
  | .function _ => ⟨_, LineOf.restricted .functionChoice rfl none none message⟩
  | .equality _ => ⟨_, LineOf.restricted .incomparable rfl none none message⟩
  | .dynamicName => findingLine (fun _ => v.place) (.nameNotLiteral (.place v.place) .handle)
  | .builtin _ | .effectClosure | .unsortable _ => ⟨_, LineOf.restricted .structureValue rfl none none message⟩
  | .slots _ => ⟨_, LineOf.initialBounds bounds model v.name⟩
  | .tableKey _ => findingLine (fun _ => v.place) (.tableKey (.place v.place) .computed v.name)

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
up (`stepAsk_ofService` and the other `_ofService` theorems), so each gap is a construct the encoding has no terms for;
and its types are within the type table, as each is built from the service's and its functions' types. -/
theorem gapsAt_reported (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV v.records) :
    ∀ p ∈ gapsAt c hv b, p.2.isLayout = false ∧ p.2.within c.T.length = true := by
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

theorem EncodeGap.reported_within {tb : Nat} {r : EncodeGap} (h : r.isLayout = false ∧ r.within tb = true) :
    (r.reported h.1).within tb = true := by
  cases r with
  | unencodable l => exact h.2
  | layout _ => simp [EncodeGap.isLayout] at h

/-- Every declared type index of the service's layout is within the type table. -/
theorem declared_within (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) {b : BoundsV v.records}
    (hb : ∀ x ∈ b.except, x.of.Reach c.P) : ∀ j ∈ (Layout.ofService v b).declared, j < c.T.length := by
  intro j hj
  obtain ⟨⟨t, n⟩, ht, hj⟩ := List.mem_filterMap.1 hj
  have hw := layout_within hv hb _ ht
  cases t <;> simp only [Option.some.injEq, reduceCtorEq] at hj
  subst hj
  exact (Ty.within_adt.1 hw).1

/-- check's lines for the gaps of each service at its scope's bounds, one per kind and text, at the first place that
has it. -/
def gapLines (c : CheckedSpec) (model : String) (bounds : ∀ v ∈ c.spec.services, BoundsV v.records)
    (boundsAt : ∀ v ∈ c.spec.services, SpecPlace)
    (hb : ∀ v (hv : v ∈ c.spec.services), ∀ x ∈ (bounds v hv).except, x.of.Reach c.P) : List AnyLine :=
  let lines : List (AnyLine × String) := c.spec.services.attach.flatMap fun ⟨v, hv⟩ =>
    (gapsAt c hv (bounds v hv)).attach.map fun ⟨(at_, r), hp⟩ =>
      have hr := gapsAt_reported c hv (bounds v hv) _ hp
      let l := r.reported hr.1
      let gap := (l.text (typeName c.T (Layout.ofService v (bounds v hv)).declared)).get
        (Unencodable.text_isSome (fun _ hi => typeName_isSome (declared_within c hv (hb v hv)) hi)
          (EncodeGap.reported_within hr))
      (l.line v model (boundsAt v hv) s!"model {model}(): {v.name}: {gapPlace c hv at_}: {gap}", gap)
  (lines.eraseDupsBy fun a b => a.1.1.name == b.1.1.name && a.2 == b.2).map (·.1)

theorem gapsAt_nil (c : CheckedSpec) (bounds : ∀ v ∈ c.spec.services, BoundsV v.records)
    (h : c.spec.services.attach.all (fun ⟨v, hv⟩ => (gapsAt c hv (bounds v hv)).isEmpty) = true) :
    ∀ v (hv : v ∈ c.spec.services), gapsAt c hv (bounds v hv) = [] := fun v hv => by
  have := List.all_eq_true.1 h ⟨v, hv⟩ (List.mem_attach _ _)
  simpa using this

theorem boundsFor_reach {P : List AnySite} {sc : ScopeV} {v : ServiceV} (h : ∀ x ∈ sc.except, x.of.Reach P) :
    ∀ x ∈ sc.boundsFor v, x.of.Reach P := by
  obtain ⟨_, records, _, except, _, _, _, _, _, _, _, _, _, _⟩ := sc
  unfold ScopeV.boundsFor
  split
  · rename_i hr _
    simp only at hr
    subst hr
    exact h
  · intro x hx; cases hx

/-- The lines check prints when it refuses an IR, in order. -/
abbrev Refusal := List AnyLine

/-- The place a finding's `Where` names: the place itself, or the definition of the global or type of that name in the
program `prog` the IR holds. Check reads only findings of a program the engine loaded from that IR, so every global and
type a finding names is defined there; a name with no definition would be an engine bug, and its line names the
module's file at line 0. -/
def wherePlace (prog : Ir.Surface.Program) : Ir.Where → Ir.SpecPlace
  | .place pl => pl
  | .global g =>
    let name := String.ofList (g.toList.takeWhile (· != '('))
    let at_ : Option Ir.Surface.At := match prog.functions.find? (·.name == name) with
      | some f => some f.pos
      | none => (prog.constants.find? (·.name == name)).map (·.pos)
    placed name at_
  | .type n => placed n ((prog.types.find? (·.name == n)).map (·.pos))
where
  placed (name : String) (at_ : Option Ir.Surface.At) : Ir.SpecPlace :=
    let module := Ir.Load.moduleOf name
    let file := match prog.sources.lookup module with
      | some f => f
      | none => module
    match at_ with
    | some a => ⟨file, a.line, a.col⟩
    | none => ⟨file, 0, 0⟩

private def checkedOf {r : Ir.Ty} (p : Ir.Program r) (s : Ir.SpecV) (whereAt : Ir.Where → Ir.SpecPlace)
    (modelFindings : List Ir.ModelFinding) (model : String) (hreach : ∀ v ∈ s.services, v.Reach p.defs.sites)
    (hself : ∀ R, ∀ v ∈ s.services, v.Self R)
    (hsQ : s.TysWithin (Ty.Ok p.types true)) :
    Except Refusal { c : Ir.CheckedSpec // c.spec = s ∧ c.P = p.defs.sites ∧ modelFindings = [] } :=
  have hP : Ir.SitesUnique p.defs.sites := p.sitesUnique
  have hsw : s.TysWithin (·.within p.types.length = true) := hsQ.mono fun _ h => h.1
  let nameFindings := s.services.flatMap (·.ruleNameRules) ++ s.caseNameRules p.types ++
    (p.defs.outsideNameRules ++ p.defs.freshNameRules) ++ s.ownerRules (p.defs.placed ownersC p.names)
  match h : Ir.SpecV.illegal p.types s (p.defs.placed handlesC p.names) p.defs.sites Ir.ServiceV.sentHandles, nameFindings,
      hm : modelFindings with
  | [], [], [] =>
    .ok ⟨⟨r, p, s, Ir.check_ok hP hreach hsQ (fun x hx => (p.sitesOk x hx).2.2.2 rfl) h,
      fun x hx => by
        have hx : x ∈ (p.defs.placed handlesC p.names).map (·.2) := by rw [Defs.placed_snd]; exact hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact Ir.handles_ok h y hy, hself, hsw.services⟩, rfl, rfl, rfl⟩
  | findings, names, models =>
    .error ((findings ++ names).map (findingLine whereAt) ++ models.map (modelFindingLine model))

private def specOf (j : Trace.Wire) : Except Refusal Ir.CheckedSpec :=
  match Ir.Load.load j, Ir.Load.read j with
  | .error es, _ => .error (es.map invalidIrLine)
  | .ok _, .error e => .error [invalidIrLine e]
  | .ok p, .ok prog =>
    have hreach : ∀ v ∈ (p.eval ()).services, v.Reach p.defs.sites := Ir.Program.reach p () trivial
    (checkedOf p (p.eval ()).canon (wherePlace prog) [] "" (reach_canon hreach)
      (self_canon fun R => Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial rfl)
      (Ir.SpecV.tysWithin_canon (Ir.Program.tysIn p p.argsOk () trivial))).map (·.1)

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
  match Ir.Load.loadModel j name, Ir.Load.read j with
  | .error es, _ => throw (es.map invalidIrLine)
  | .ok _, .error e => throw [invalidIrLine e]
  | .ok (_, p), .ok prog =>
    let m : Ir.ModelV := (p.eval ()).2.1
    have hs : Ir.Reach p.defs.sites Ir.Ty.spec (p.eval ()).1 := (Ir.Program.reach p () trivial).1
    let s := (p.eval ()).1.canon
    let ⟨c, hc, hP, hm⟩ ← checkedOf p s (wherePlace prog) (m.illegal s) name (reach_canon hs)
      (self_canon fun R => (Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial).1 rfl)
      (Ir.SpecV.tysWithin_canon (Ir.Program.tysIn p p.argsOk () trivial).1)
    have hscope := Ir.ModelV.scopeOf_isSome hm
    let scope : ∀ v ∈ c.spec.services, ScopeV := fun v hv => (m.scopeOf v).get (hscope v (hc ▸ hv))
    let bounds : ∀ v ∈ c.spec.services, BoundsV v.records := fun v hv => (scope v hv).boundsOf v
    if hg : c.spec.services.attach.all (fun ⟨v, hv⟩ => (gapsAt c hv (bounds v hv)).isEmpty) = true then
      if hi : c.spec.services.attach.all (fun ⟨v, hv⟩ => initFits (Layout.ofService v (bounds v hv)) v) = true then
        let missing := c.spec.services.attach.flatMap fun ⟨v, hv⟩ =>
          (Explore.untried (triesOf c (scope v hv) v) v).map fun (k, fs) =>
            (⟨_, LineOf.valuesMissing (scope v hv).explorePlace name v.name k
              (fs.map fun (path, l) => (path, l.name))⟩ : AnyLine)
        unless missing.isEmpty do throw missing
        return ⟨c, m, scope, Ir.ModelV.floors_of_illegal hm,
          fun v hv => encodes_of_gaps _ _ _ _ _ _ (gapsAt_nil c bounds hg v hv),
          fun v hv => List.all_eq_true.1 hi ⟨v, hv⟩ (List.mem_attach _ _)⟩
      else
        throw (c.spec.services.attach.filterMap fun ⟨v, hv⟩ =>
          if initFits (Layout.ofService v (bounds v hv)) v then none
          else some ⟨_, LineOf.initialBounds (scope v hv).boundsPlace name v.name⟩)
    else
      have hmr : ∀ sc ∈ m.scopes, ∀ x ∈ sc.except, x.of.Reach c.P :=
        hP ▸ (Ir.Program.reach p () trivial).2.1
      throw (gapLines c name bounds (fun v hv => (scope v hv).boundsPlace) fun v hv => boundsFor_reach
        (hmr _ (List.mem_of_find?_eq_some (Option.get_mem (hscope v (hc ▸ hv))))))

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
  | .error lines => lines.forM fun ⟨_, l⟩ => emit l

/-- The model a judging subcommand runs, named by `--model` or the root module's only one. -/
def CheckedRoot.model (c : CheckedRoot) (root : String) (name? : Option String) : CliM (Option (CheckedModel × String)) := do
  let usage (message : String) : CliM (Option (CheckedModel × String)) := do
    emit (LineOf.usage .arguments message)
    return none
  match name?, c.models with
  | some n, ms => match ms.lookup n with
    | some cm => return some (cm, n)
    | none => usage s!"{root} defines no model function {n}() -> tazuna.Model; its models: {", ".intercalate (ms.map (·.1))}"
  | none, [(n, cm)] => return some (cm, n)
  | none, [] => usage s!"{root} defines no model: prove, explore and search need a function <name>() -> tazuna.Model"
  | none, ms => usage s!"{root} defines the models {", ".intercalate (ms.map (·.1))}: name one with --model <name>"

def check (c : CheckedRoot) : CliM Unit :=
  c.checked.spec.services.forM fun v => emit (LineOf.checkPassed v.name)

end Tazuna.Cli
