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

/-- The line that refuses an IR the engine cannot load. -/
def invalidIrLine (e : Ir.Elab.LoadError) : AnyLine :=
  match e.cause with
  | .restricted k _ place => ⟨_, LineOf.restricted k place e.message⟩
  | .converterBug place => ⟨_, LineOf.internalError (LineOf.placedMessage place e.message)⟩
  | .notFunctionBody place p h => findingLine (.notFunctionBody place (p.bodyCall h))
  | .engineLimit => ⟨_, LineOf.internalError e.message⟩

-- A body whose reductions nest two deep, past a fuel of one, ends the load in `Internal.error`, as one nested past
-- `Content.depth` does, and its line names no place.
#guard
  let id : Ir.Content.ContentTerm Empty := .node .lam [.bind 1 (.var 0)]
  let body := .node .call [.node .lam [.bind 1 (.node .call [.var 0, .node (.int 1) []])], id]
  match Ir.Load.reduced 1 "m.f" Empty.elim body, Ir.Load.reduced 2 "m.f" Empty.elim body with
  | .error e, .ok _ => let ⟨k, l⟩ := invalidIrLine e
    (k.line l).1.print == "{\"kind\":\"Internal.error\",\"message\":\"m.f: reducing its body for its sites' digests \
      nests deeper than 1 steps\"}"
  | _, _ => false

/-- The byte offset of the first difference between two texts. -/
def firstDifference (a b : String) : Nat :=
  ((a.toUTF8.toList.zip b.toUTF8.toList).takeWhile fun (x, y) => x == y).length

/-- The IR text as JSON, when it reads and is the text Lean's printer writes for the value it holds (`irWire_print`).
It is read as a trace line is (`Trace.Wire.parse`): an object that names a key twice, which Lean's own parser reads as
its last value, and a number with a fraction or an exponent are refused. The converter writes only Lean's printed text,
so another text, such as one with a space, another key order or another escape, is a converter bug. The IR names
neither a release nor its root module: the launcher runs only an engine of its own version (`--version`), and the
command line names the root. -/
def irWire (text : String) : Except Ir.Elab.LoadError Trace.Wire :=
  match Trace.Wire.parse text with
  | .ok w =>
    if w.print = text then .ok w
    else .error (.bug s!"offset {firstDifference text w.print}: the IR text is not the text Lean prints for its value")
  | .error e => .error (.bug s!"not JSON: {e}")

theorem irWire_print {text : String} {w : Trace.Wire} (h : irWire text = .ok w) : w.print = text := by
  unfold irWire at h
  split at h
  · split at h <;> cases h
    assumption
  · cases h

/-- A program the engine reads from an IR text is the one whose printed text that text is: the converter's writer and
Lean's printer wrote the same bytes. -/
theorem irWire_readProgram {text : String} {w : Trace.Wire} {p : Ir.Surface.Program}
    (h : irWire text = .ok w) (hp : Ir.Surface.readProgram w = .ok p) : p.toWire.print = text :=
  Ir.Surface.toWire_of_readProgram hp ▸ irWire_print h

theorem reach_canon {P : List Ir.AnySite} {s : Ir.UnresolvedSpec}
    (h : ∀ v ∈ s.services, v.Reach P) : ∀ v ∈ s.canon.services, v.Reach P := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
  have h := h w hw
  exact ⟨fun m hm => h.machines m hm, fun x hx => h.reactions x hx, h.apply,
    h.invariants, fun x hx => h.commands x (Ir.ServiceOf.mem_commands_canon.1 hx),
    fun x hx => h.queries x (Ir.ServiceOf.mem_queries_canon.1 hx),
    fun x hx => h.ownCommands x (Ir.ServiceOf.mem_ownCommands_canon.1 hx),
    fun x hx => h.ownQueries x (Ir.ServiceOf.mem_ownQueries_canon.1 hx),
    fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx), fun r hr => h.deadlines r (Ir.mem_byName.1 hr)⟩

theorem self_canon {s : Ir.UnresolvedSpec} (h : ∀ R, ∀ v ∈ s.services, v.Self R) : ∀ R, ∀ v ∈ s.canon.services, v.Self R := by
  intro R v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
  have h := h R w hw
  exact ⟨h.initial, h.apply, fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx), fun x hx => h.commands x (Ir.ServiceOf.mem_commands_canon.1 hx),
    fun x hx => h.queries x (Ir.ServiceOf.mem_queries_canon.1 hx),
    fun x hx => h.ownCommands x (Ir.ServiceOf.mem_ownCommands_canon.1 hx),
    fun x hx => h.ownQueries x (Ir.ServiceOf.mem_ownQueries_canon.1 hx), fun m hm => h.machines m hm,
    fun x hx => h.reactions x hx, fun x hx => h.deadlines x (Ir.mem_byName.1 hx), h.invariants⟩


open Trace (Wire)
open Tazuna.Ir Tazuna.Smt

/-- A checked service's environment at the bounds `b`. -/
def senvAt (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV Nat v.data) :
    ServiceEnv (Layout.ofService v b) c.P v (shapes v) :=
  serviceEnvOf (serviceEnv_ofService (bnd := b) hv)

/-- The encodings of `Encodes` of a checked service at the bounds `b` that have no terms. -/
abbrev gapsAt (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV Nat v.data) :
    List (GapAt (Layout.ofService v b) v (senvAt c hv b).nT × EncodeGap) :=
  gaps (Layout.ofService v b) c.P v (senvAt c hv b) (stateCoded_ofService c.program.defs (c.checked v hv)) b.maxSteps

/-- The line check prints for an encoding of the service `v` with no terms: the construct the spec subset leaves out,
named in `message`, at the place of the construct the encoding meets it in (`pl`; the service's where it meets it in a
step's own types, not in the spec's code), or the rule of the model's bounds (at `bounds`, the scope's) or of the
spec's structure that the spec breaks. -/
def _root_.Tazuna.Smt.Unencodable.line (v : ServiceV) (model : String) (bounds : SpecPlace) (pl : Option SpecPlace)
    (message : String) : Unencodable → AnyLine
  | .function _ => ⟨_, LineOf.restricted .functionChoice at_ message⟩
  | .equality _ => ⟨_, LineOf.restricted .incomparable at_ message⟩
  | .builtin _ | .requestClosure | .unsortable _ =>
    ⟨_, LineOf.restricted .structureValue at_ message⟩
  | .slots _ => ⟨_, LineOf.initialBounds bounds model v.name⟩
where
  /-- The construct's place, or the service's for a gap in a step's own types. -/
  at_ : SpecPlace := match pl with
    | some p => p
    | none => v.place

/-- Where a gap is, as a line names it: the input kind's step, the deadline at it, or search's run from the initial
state. -/
def gapPlace {v : ServiceV} {L : Layout} {n : Nat} : GapAt L v n → String
  | .step inp | .run (some inp) => inp.text (responseStep (shapes v))
  | .deadline r inp => s!"deadline {r} at {inp.text (responseStep (shapes v))}"
  | .run none => "the initial state"

/-- No gap of a checked service is a layout gap: the layout of `Layout.ofService` holds every type its encodings look
up (`stepAsk_ofService` and the other `_ofService` theorems), so each gap is a construct the encoding has no terms for;
and its types are within the type table, as each is built from the service's and its functions' types. -/
theorem gapsAt_reported (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV Nat v.data) :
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
      · obtain ⟨deadline, hdeadline, hq⟩ := List.mem_filterMap.1 hk
        split at hq
        · rename_i r hr; cases hq; exact sound_error (deadlineQuestions_ofService c hv hdeadline _ inp _) hr
        · cases hq
      · cases hk
  · unfold runGaps at hr
    split at hr
    · rename_i r he; rw [List.mem_singleton] at hr; subst hr; exact sound_error (unrollBase_ofService hv _ _) he
    · rename_i B he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      have h := unrollBase_ofService hv (senvAt c hv b) (List.replicate b.maxSteps none)
      rw [he] at h
      exact h q hq

theorem EncodeGap.reported_within {tb : Nat} {r : EncodeGap} (h : r.isLayout = false ∧ r.within tb = true) :
    (r.reported h.1).within tb = true := by
  cases r with
  | unencodable l _ => exact h.2
  | layout _ => simp [EncodeGap.isLayout] at h

/-- Every declared type index of the service's layout is within the type table. -/
theorem declared_within (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) {b : BoundsV Nat v.data}
    (hb : ∀ x ∈ b.except, x.of.Reach c.P) : ∀ j ∈ (Layout.ofService v b).declared, j < c.T.length := by
  intro j hj
  obtain ⟨⟨t, n⟩, ht, hj⟩ := List.mem_filterMap.1 hj
  have hw := layout_within hv hb _ ht
  cases t <;> simp only [Option.some.injEq, reduceCtorEq] at hj
  subst hj
  exact (Ty.within_adt.1 hw).1

/-- check's lines for the gaps of each service at its scope's bounds, one per kind, text and construct, at the first
step that has it. -/
def gapLines (c : CheckedSpec) (model : String) (bounds : ∀ v ∈ c.spec.services, BoundsV Nat v.data)
    (boundsAt : ∀ v ∈ c.spec.services, SpecPlace)
    (hb : ∀ v (hv : v ∈ c.spec.services), ∀ x ∈ (bounds v hv).except, x.of.Reach c.P) : List AnyLine :=
  let lines : List (AnyLine × String × Option SpecPlace) := c.spec.services.attach.flatMap fun ⟨v, hv⟩ =>
    (gapsAt c hv (bounds v hv)).attach.map fun ⟨(at_, r), hp⟩ =>
      have hr := gapsAt_reported c hv (bounds v hv) _ hp
      let l := r.reported hr.1
      let gap := (l.text (typeName c.T (Layout.ofService v (bounds v hv)).declared)).get
        (Unencodable.text_isSome (fun _ hi => typeName_isSome (declared_within c hv (hb v hv)) hi)
          (EncodeGap.reported_within hr))
      (l.line v model (boundsAt v hv) r.place? s!"model {model}(): {v.name}: {gapPlace at_}: {gap}", (gap, r.place?))
  (lines.eraseDupsBy fun a b => a.1.1.name == b.1.1.name && a.2 == b.2).map (·.1)

theorem gapsAt_nil (c : CheckedSpec) (bounds : ∀ v ∈ c.spec.services, BoundsV Nat v.data)
    (h : c.spec.services.attach.all (fun ⟨v, hv⟩ => (gapsAt c hv (bounds v hv)).isEmpty) = true) :
    ∀ v (hv : v ∈ c.spec.services), gapsAt c hv (bounds v hv) = [] := fun v hv => by
  have := List.all_eq_true.1 h ⟨v, hv⟩ (List.mem_attach _ _)
  simpa using this

theorem boundsAt_reach {P : List AnySite} {sc : ScopeV Int} {d : Ty} (hd : sc.toNat.data = d)
    (h : ∀ x ∈ sc.except, x.of.Reach P) : ∀ x ∈ (sc.toNat.boundsAt hd).except, x.of.Reach P := by
  obtain ⟨_, data, _, except, _, _, _, _, _, _, _, _, _, _⟩ := sc
  subst hd
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h y hy

/-- The labels of the `fresh` calls a command reaches from its `decide` and `ensures`, each call once. -/
def freshLabelsOf {d e c : Ir.Ty} (x : Ir.CommandV d e c) : List (String × SpecPlace) :=
  ((x.decide.any :: Ir.RuleV.anys x.ensures).flatMap fun f =>
    (f.2.uses fun D e => e.primUses D.consts (· == .fresh)).filterMap fun
      | .call _ [_, .lit (.str s)] pl => some (s.1, pl)
      | _ => none).eraseDups

/-- A command that reaches two `fresh` calls of one label: a label is one id of the command's run, so one call
writes it. Two commands may each write the label. -/
def freshLabelRules (s : Ir.UnresolvedSpec) : List Ir.Finding :=
  (s.services.flatMap fun v => v.commands.flatMap fun x =>
    (Ir.laterDups (·.1) (freshLabelsOf x)).map fun (n, pl) => .duplicateName pl .command n).eraseDups

/-- The lines check prints when it refuses an IR, in order. -/
abbrev Refusal := List AnyLine

/-- check of the spec `s` that `p` evaluates to, with a model function's findings `modelFindings`: the spec it resolves
(`UnresolvedSpec.resolve`) when neither has a finding. -/
private def checkedOf {r : Ir.Ty} (p : Ir.Program r) (s : Ir.UnresolvedSpec)
    (modelFindings : List Ir.ModelFinding) (model : String) (hreach : ∀ v ∈ s.services, v.Reach p.defs.sites)
    (hself : ∀ R, ∀ v ∈ s.services, v.Self R)
    (hsQ : s.TysWithin (Ty.Ok p.types true)) :
    Except Refusal { c : Ir.CheckedSpec // (∃ h, c.spec = s.resolve h) ∧ c.P = p.defs.sites ∧ modelFindings = [] } :=
  have hP : Ir.SitesUnique p.defs.sites := p.sitesUnique
  have hsw : s.TysWithin (·.within p.types.length = true) := hsQ.mono fun _ h => h.1
  let nameFindings := s.services.flatMap (·.ruleNameRules) ++ Ir.caseNameRules p.declared ++
    Ir.nameCharacterRules (s.givenNames ++ p.defs.freshLabels) ++
    (p.defs.outsideNameRules ++ p.defs.freshNameRules) ++ freshLabelRules s
  match h : Ir.UnresolvedSpec.illegal s (p.defs.collect handlesAtC) p.defs.sites Ir.ServiceIn.sentHandles, nameFindings,
      hm : modelFindings with
  | [], [], [] =>
    .ok ⟨⟨r, p, Ir.UnresolvedSpec.resolveChecked h, Ir.check_ok hP hreach hsQ (fun x hx => (p.sitesOk x hx).2.2.2 rfl) h,
      fun x hx => by
        have hx : x ∈ (p.defs.collect handlesAtC).map (·.2) := by rw [Defs.handlesAt_snd]; exact hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact Ir.handles_ok h y hy,
      fun R v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.self_resolve (hself R u hu),
      fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.tysWithin_resolve (hsw.services u hu)⟩, ⟨_, rfl⟩, rfl, rfl⟩
  | findings, names, models =>
    .error ((findings ++ names).map findingLine ++ models.map (modelFindingLine model))

private def specOf (j : Trace.Wire) (root : String) : Except Refusal Ir.CheckedSpec :=
  match Ir.Load.noSpec j root, Ir.Load.load j root with
  | .error e, _ => .error [invalidIrLine e]
  | .ok (some message), _ => .error [⟨_, LineOf.usageArguments message⟩]
  | .ok none, .error es => .error (es.map invalidIrLine)
  | .ok none, .ok p =>
    have hreach : ∀ v ∈ (p.eval ()).services, v.Reach p.defs.sites := Ir.Program.reach p () trivial
    (checkedOf p (p.eval ()).canon [] "" (reach_canon hreach)
      (self_canon fun R => Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial rfl)
      (Ir.UnresolvedSpec.tysWithin_canon (Ir.Program.tysIn p p.argsOk () trivial))).map (·.1)

/-- A model function and the spec, with each encoding prove and search build. -/
structure ModelParts where
  checked : Ir.CheckedSpec
  model : Ir.ModelV Nat
  /-- Each service's one scope, of its data type. -/
  scope : ∀ v ∈ checked.spec.services, { sc : Ir.ScopeV Nat // sc.data = v.data }
  /-- The solver's limit is positive: check found the model's `resource_limit` at least its floor, 1. -/
  resourceLimitPos : 0 < model.resourceLimit
  /-- Every encoding of each service that prove and search build has terms at its scope's bounds, so no judging
  command meets a construct it cannot encode: check refuses the model otherwise (`encodes_of_gaps`). -/
  encodes : ∀ v (hv : v ∈ checked.spec.services), Encodes (Layout.ofService v ((scope v hv).1.boundsAt (scope v hv).2)) checked.P v
    (senvAt checked hv ((scope v hv).1.boundsAt (scope v hv).2)) (stateCoded_ofService checked.program.defs (checked.checked v hv))
    ((scope v hv).1.boundsAt (scope v hv).2).maxSteps
  /-- Each service's initial state is within its scope's written bounds and has an encoding at them: check refuses
  the model otherwise. -/
  inits : ∀ v (hv : v ∈ checked.spec.services), initFits (Layout.ofService v ((scope v hv).1.boundsAt (scope v hv).2)) v = true

/-- check of the model function `name` of the root module `root` of the IR `j`. -/
def checkModel (j : Trace.Wire) (root name : String) : Except Refusal ModelParts := do
  match Ir.Load.loadModel j root name with
  | .error es => throw (es.map invalidIrLine)
  | .ok (_, p) =>
    let m : Ir.ModelV Int := (p.eval ()).2.1
    have hs : Ir.Reach p.defs.sites Ir.Ty.spec (p.eval ()).1 := (Ir.Program.reach p () trivial).1
    let s := (p.eval ()).1.canon
    let ⟨c, hc, hP, hm⟩ ← checkedOf p s (m.illegal s) name (reach_canon hs)
      (self_canon fun R => (Ir.Var.get_rel p.root (Ir.Defs.eval_rel (R := R) p.defs) () () trivial).1 rfl)
      (Ir.UnresolvedSpec.tysWithin_canon (Ir.Program.tysIn p p.argsOk () trivial).1)
    let found : ∀ v ∈ c.spec.services, { sc // m.scopeFor v.name v.data = .ok sc } := fun v hv =>
      match hs : m.scopeFor v.name v.data with
      | .ok sc => ⟨sc, rfl⟩
      | .error _ => False.elim (by
        obtain ⟨_, he⟩ := hc
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve (he ▸ hv)
        exact Ir.ModelV.scopeFor_ok hm hu hs)
    let scope : ∀ v ∈ c.spec.services, { sc : ScopeV Nat // sc.data = v.data } := fun v hv =>
      ⟨(found v hv).1.1.toNat, (found v hv).1.2⟩
    let bounds : ∀ v ∈ c.spec.services, BoundsV Nat v.data := fun v hv => (scope v hv).1.boundsAt (scope v hv).2
    if hg : c.spec.services.attach.all (fun ⟨v, hv⟩ => (gapsAt c hv (bounds v hv)).isEmpty) = true then
      if hi : c.spec.services.attach.all (fun ⟨v, hv⟩ => initFits (Layout.ofService v (bounds v hv)) v) = true then
        let missing := c.spec.services.attach.flatMap fun ⟨v, hv⟩ =>
          (Explore.untried (triesOf c (scope v hv).1 v) v).map fun (k, fs) =>
            (⟨_, LineOf.valuesMissing (scope v hv).1.explorePlace name v.name k
              (fs.map fun (path, l) => (path, l.name))⟩ : AnyLine)
        unless missing.isEmpty do throw missing
        return ⟨c, m.toNat, scope, Ir.ModelV.resourceLimit_pos (Ir.ModelV.floors_of_illegal hm),
          fun v hv => encodes_of_gaps _ _ _ _ _ _ (gapsAt_nil c bounds hg v hv),
          fun v hv => List.all_eq_true.1 hi ⟨v, hv⟩ (List.mem_attach _ _)⟩
      else
        throw (c.spec.services.attach.filterMap fun ⟨v, hv⟩ =>
          if initFits (Layout.ofService v (bounds v hv)) v then none
          else some ⟨_, LineOf.initialBounds (scope v hv).1.boundsPlace name v.name⟩)
    else
      have hmr : ∀ sc ∈ m.scopes, ∀ x ∈ sc.except, x.of.Reach c.P :=
        hP ▸ (Ir.Program.reach p () trivial).2.1
      throw (gapLines c name bounds (fun v hv => (scope v hv).1.boundsPlace) fun v hv => boundsAt_reach (scope v hv).2
        (hmr _ (Ir.ModelV.scopeFor_mem (found v hv).2)))

/-- A model function that check passed. -/
structure CheckedModel extends ModelParts where
  /-- Only check builds one: its parts are what check makes of a model function of some IR. -/
  checkBuilt : ∃ j root name, checkModel j root name = .ok toModelParts

def CheckedModel.bounds (cm : CheckedModel) (v : Ir.ServiceV) (hv : v ∈ cm.checked.spec.services) :
    Ir.BoundsV Nat v.data :=
  (cm.scope v hv).1.boundsAt (cm.scope v hv).2

def CheckedModel.services (cm : CheckedModel) : List (CheckedService cm.checked) :=
  cm.checked.spec.services.attach.map fun ⟨v, hv⟩ =>
    ⟨v, hv, cm.bounds v hv, senvAt cm.checked hv (cm.bounds v hv), cm.encodes v hv, cm.inits v hv⟩

/-- check of the IR text `text` of the root module `root`: the IR as JSON (`irWire`), the spec, and each model
function of the root module by name, or the lines that refuse them. -/
def checkRoot (root text : String) :
    Except Refusal (Trace.Wire × Ir.CheckedSpec × List (String × CheckedModel)) := do
  let j ← (irWire text).mapError fun e => [invalidIrLine e]
  let c ← specOf j root
  let names ← (Ir.Load.models j root).mapError fun e => [invalidIrLine e]
  let tried : List (Except Refusal (String × CheckedModel)) := names.map fun name =>
    match h : checkModel j root name with
    | .ok parts => .ok (name, ⟨parts, j, root, name, h⟩)
    | .error lines => .error lines
  let models := tried.filterMap (·.toOption)
  if models.length = names.length then return (j, c, models)
  else throw (tried.flatMap fun | .error lines => lines | .ok _ => [])

/-- A spec check passed: the root module, the IR it read, the spec, and each model function of the root module by
name. Every subcommand runs on one (`CheckedRoot.run`). -/
structure CheckedRoot where
  root : String
  ir : Trace.Wire
  checked : Ir.CheckedSpec
  models : List (String × CheckedModel)
  /-- Only check builds one: its IR, spec and models are what check makes of some IR text. -/
  checkBuilt : ∃ text, checkRoot root text = .ok (ir, checked, models)

/-- Runs a subcommand on the spec at `path` once check passes it: the one way a subcommand gets a spec. -/
def CheckedRoot.run (root path : String) (command : CheckedRoot → CliM Unit) : CliM Unit := do
  let text ← IO.FS.readFile path
  match h : checkRoot root text with
  | .ok (j, c, models) => command ⟨root, j, c, models, text, h⟩
  | .error lines => lines.forM fun ⟨_, l⟩ => emit l

/-- The model a judging subcommand runs, the one `--model` names. -/
def CheckedRoot.model (c : CheckedRoot) (name : String) : CliM (Option CheckedModel) := do
  match c.models.lookup name with
  | some cm => return some cm
  | none =>
    let models := match c.models with
      | [] => "it defines none"
      | ms => "its models: " ++ ", ".intercalate (ms.map Prod.fst)
    emit (LineOf.usageArguments s!"{c.root} defines no model function {name}() -> tazuna.Model; {models}")
    return none

def check (c : CheckedRoot) : CliM Unit :=
  c.checked.spec.services.forM fun v => emit (LineOf.checkPassed v.name)

end Tazuna.Cli
