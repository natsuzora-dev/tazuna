import Tazuna.Cli.Service
import Tazuna.Ir.Load
import Tazuna.Ir.SurfaceThm
import Tazuna.Semantics.Checked
import Tazuna.Semantics.FindingsPlaced
import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.BehaviorTarget
import Tazuna.Trace.Line

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Trace (Wire)

def invalidIrLine (e : Ir.Elab.PlacedError) : AnyLine :=
  match e.cause with
  | .restricted k _ place => ⟨_, LineOf.restricted k place e.message⟩
  | .converterBug place => ⟨_, LineOf.internalError (LineOf.placedMessage place e.message)⟩
  | .notFunctionBody place p h => notFunctionBodyLine place (p.bodyCall h)
  | .engineLimit => ⟨_, LineOf.internalError e.message⟩

-- A body whose reductions nest two deep, past a fuel of one, has no reduced form, and one past `Content.depth` ends the
-- load in `Internal.error` with a line that names no place.
#guard
  let id : Ir.Content.ContentTerm Empty := .node .lam [.bind 1 (.var 0)]
  let body := .node .call [.node .lam [.bind 1 (.node .call [.var 0, .node (.int 1) []])], id]
  (Ir.Content.reduce 1 body).isNone && (Ir.Content.reduce 2 body).isSome &&
    let ⟨k, l⟩ := invalidIrLine ((Ir.Load.tooDeep (W := Ir.SourceMap.empty.Writes) ⟨"m.f", []⟩ 1).map Ir.SourceMap.empty.at)
    (k.line l).1.print == "{\"kind\":\"Internal.error\",\"message\":\"m.f: reducing its body for its sites' digests \
      nests deeper than 1 steps\"}"

def firstDifference (a b : String) : Nat :=
  ((a.toUTF8.toList.zip b.toUTF8.toList).takeWhile fun (x, y) => x == y).length

/-- The IR text as JSON, when it reads and is the text Lean's printer writes for the value it holds (`irWire_print`).
It is read as a trace line is (`Trace.Wire.parse`): an object that names a key twice, which Lean's own parser reads as
its last value, and a number with a fraction or an exponent are refused. The converter writes only Lean's printed text,
so another text, such as one with a space, another key order or another escape, is a converter bug. The IR names
neither a release nor its root module: the launcher runs only an engine of its own version (`--version`), and the
command line names the root. -/
def irWire (text : String) : Except Ir.Elab.PlacedError Trace.Wire :=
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

theorem irWire_readProgram {text : String} {w : Trace.Wire} {p : Ir.Surface.Program}
    (h : irWire text = .ok w) (hp : Ir.Surface.readProgram w = .ok p) : p.toWire.print = text :=
  Ir.Surface.toWire_of_readProgram hp ▸ irWire_print h

theorem reach_canon {P : List (Ir.AnySite T)} {W : Ir.NodeRef → Prop} {s : Ir.UnresolvedSpec T} (h : s.Reach P W) :
    s.canon.Reach P W where
  services := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hv)
    have h := h.services w hw
    exact { machines := h.machines, reactions := h.reactions, apply := h.apply, invariants := h.invariants, ref := h.ref,
            declarations := fun d hd => h.declarations d (Ir.mem_byNameThen.1 hd),
            subscriptions := fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx),
            deadlines := fun r hr => h.deadlines r (Ir.mem_byName.1 hr) }
  externals := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hx)
    exact ⟨fun d hd => (h.externals y hy).declarations d (Ir.mem_byNameThen.1 hd), (h.externals y hy).ref⟩

theorem self_canon {s : Ir.UnresolvedSpec T} (h : ∀ R, ∀ v ∈ s.services, v.Self R) : ∀ R, ∀ v ∈ s.canon.services, v.Self R := by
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

/-- A checked service's layout and environment at the bounds `b`, built once: check's lines and every later question
of the service read these. -/
structure ServiceAt (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data) where
  lf : LayoutFacts v
  L : Layout
  L_eq : L = Layout.ofService lf b
  /-- The environment, or the gap of each handler whose body has no terms, whether or not a question calls it, and of
  each input type or initial state the layout does not code. -/
  built : Except (List EncodeGaps) (ServiceEnv L T.sites v lf)
  errors_reported : ∀ g ∈ errorsOf built, g.Reportable W

/-- The service's layout `L` and its environment at the bounds `b`, its table read from `lf`. -/
def ServiceAt.ofLayout (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data)
    (lf : LayoutFacts v) (L : Layout) (hL : L = Layout.ofService lf b) : ServiceAt c hv b :=
  ⟨lf, L, hL, ServiceEnv.of L T.sites v (c.checked v hv).termTys lf, by
    subst hL; exact serviceEnv_ofService hv (inputs_ofService hv lf)⟩

/-- The service's layout and environment at the bounds `b`, its kinds read from `U`, what the program's definitions use. -/
def ServiceAt.of (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data)
    (U : ProgramUses T) : ServiceAt c hv b :=
  let lf := LayoutFacts.ofService hv
  ServiceAt.ofLayout c hv b lf (Layout.ofServiceWith (Layout.kindsWith U lf) lf b) (Layout.ofServiceWith_eq U lf b)

/-- Whether check passes the service: its environment is built, so every handler is defined. -/
def ServiceAt.passes {c : CheckedSpec T W} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) : Bool :=
  s.built matches .ok _

def ServiceAt.passed {c : CheckedSpec T W} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) (h : s.passes = true) : ServiceEnv s.L T.sites v s.lf :=
  match hb : s.built with
  | .ok senv => senv
  | .error _ => False.elim (by simp [ServiceAt.passes, hb] at h)

/-- The line check prints for an encoding of the service `v` with no terms: the construct the spec subset leaves out,
named in `message`, at `place`, or the rule of the model's bounds (at `bounds`, the scope's) or of the spec's structure
that the spec breaks. -/
def _root_.Tazuna.Smt.Unencodable.line (v : ServiceV T) (model : String) (bounds place : SpecPlace) (message : String) :
    Unencodable → AnyLine
  | .function _ => ⟨_, LineOf.restricted .functionChoice place message⟩
  | .equality _ => ⟨_, LineOf.restricted .incomparable place message⟩
  | .builtin _ | .requestClosure | .unsortable _ => ⟨_, LineOf.restricted .structureValue place message⟩
  | .slots _ => ⟨_, LineOf.initialBounds bounds model v.name⟩

/-- A service of the spec with its layout and environment at its scope's bounds. -/
abbrev BuiltService (c : CheckedSpec T W) (bounds : ∀ v ∈ c.spec.services, BoundsV T Nat v.data) : Type :=
  (x : {v // v ∈ c.spec.services}) × ServiceAt c x.2 (bounds x.1 x.2)

/-- check's line for each gap of `gs`, gaps of the service `v`: the construct's kind and the gap's text, at the place of
the construct the encoding meets it in, or at the service's for a gap in a step's own types, which no code writes. -/
def gapLinesOf (c : CheckedSpec T W) (placeOf : RefIn W → SpecPlace) (model : String) {v : ServiceV T}
    (hv : v ∈ c.spec.services) (boundsAt : RefIn W) (gs : List EncodeGap) (hgs : ∀ r ∈ gs, r.Placed W) : List AnyLine :=
  gs.pmap (fun r hr =>
    let gap := r.reported hr
    let ref := match gap.ref with
      | some ref => ref
      | none => ⟨v.ref, (c.checked v hv).reach.ref⟩
    gap.lacks.line v model (placeOf boundsAt) (placeOf ref) gap.lacks.text) hgs

/-- check's lines for the gaps of each service at its scope's bounds: each handler whose body has no terms, and each
input type or initial state the layout does not code. -/
def gapLines (c : CheckedSpec T W) (placeOf : RefIn W → SpecPlace) (model : String)
    {bounds : ∀ v ∈ c.spec.services, BoundsV T Nat v.data} (built : List (BuiltService c bounds))
    (boundsAt : ∀ v ∈ c.spec.services, RefIn W) : List AnyLine :=
  built.flatMap fun ⟨⟨v, hv⟩, s⟩ =>
    match h : s.built with
    | .error es => gapLinesOf c placeOf model hv (boundsAt v hv) (es.flatMap EncodeGaps.toList) fun r hr => by
      obtain ⟨g, hg, hr⟩ := List.mem_flatMap.1 hr
      exact s.errors_reported g (by rw [h]; exact hg) r hr
    | .ok _ => []

/-- The labels each definition and every one it reaches calls `fresh` with. -/
def _root_.Tazuna.Ir.Program.reachedLabels (T : Ir.Program) : Vector (List (String × NodeRef)) T.size :=
  let consts := T.code.consts
  T.code.uses fun e => (e.primUses (·.2.entry consts) (· == .fresh)).filterMap (·.freshLabel?)

theorem reachedLabels_placed (h : T.code.Placed W) {t : Ty} (f : Ir.Closure T t) : ∀ x ∈ f.entry T.reachedLabels, W x.2 := by
  intro x hx
  refine Ir.Code.placed_collect (Q := fun x : String × NodeRef => W x.2) (fun e he x hx => ?_) h x (T.code.uses_sub _ f.source.2 x hx)
  obtain ⟨u, hu, hx⟩ := List.mem_filterMap.1 hx
  rw [Ir.PrimUse.freshLabel?_ref hx]
  exact Ir.ExprAt.placed_primUses e he u hu

/-- A command or an own command whose `decide` and `ensures` reach two `fresh` calls of one label: a label is one id of
the command's run, so one call writes it. Two commands may each write the label. -/
def freshLabelRules (s : Ir.UnresolvedSpec T) : List Ir.Finding :=
  let labels := T.reachedLabels
  let dups {side : Ir.Side} {d e : Ir.Ty} (x : Ir.CommandEntry T d e side) : List Ir.Finding :=
    let reached := ((x.decide.any :: Ir.RuleV.anys x.ensures).flatMap (·.2.entry labels)).eraseDups
    (Ir.laterDups (·.1) reached).map fun (n, pl) => ⟨pl, .duplicateName .command n⟩
  s.services.flatMap fun v => v.commands.flatMap dups ++ v.ownCommands.flatMap dups

theorem freshLabelRules_placed {s : Ir.UnresolvedSpec T} (hT : T.code.Placed W) : ∀ f ∈ freshLabelRules s, W f.ref := by
  intro f hf
  obtain ⟨v, -, hf⟩ := List.mem_flatMap.1 hf
  rcases List.mem_append.1 hf with hf | hf <;>
  · obtain ⟨x, -, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf
    obtain ⟨g, -, hy⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 (Ir.mem_of_laterDups hy))
    exact reachedLabels_placed hT g.2 y hy

abbrev Refusal := List AnyLine

/-- The lines, each once: two findings can be one line, as a generic function used at two types gives its own twice. -/
def Refusal.distinct (lines : Refusal) : Refusal := lines.eraseDupsBy fun a b => (a.1.line a.2).1.print == (b.1.line b.2).1.print

/-- check of the spec `s` that a function of the program evaluates to: the spec it resolves (`UnresolvedSpec.resolve`)
when it has no finding. -/
private def checkedOf (places : Ir.SourceMap) (p : Ir.Loaded T) (hplaced : p.Placed places.Writes)
    (root : T.Global (.fn [] Ir.Ty.spec)) (s : Ir.UnresolvedSpec T)
    (reaches : ∀ P, (∀ x ∈ root.2.entry (T.code.uses Ir.sitesC), x ∈ P) → s.Reach P places.Writes)
    (hself : ∀ R, ∀ v ∈ s.services, v.Self R) (hsQ : s.TysWithin (Ty.Ok T true)) :
    Except Refusal { c : Ir.CheckedSpec T places.Writes // ∃ h, c.spec = s.resolve h } :=
  have hreach := reaches T.sites fun x _ => Ir.AnySite.mem_sites x
  let nameFindings := s.services.flatMap (·.ruleNameRules) ++ Ir.caseNameRules p.declared ++
    Ir.nameCharacterRules (s.givenNames ++ T.freshLabels) ++
    (T.outsideNameRules root ++ T.freshNameRules) ++ freshLabelRules s
  have hnames : ∀ f ∈ nameFindings, places.Writes f.ref := by
    intro f hf
    simp only [nameFindings, List.mem_append] at hf
    rcases hf with (((hf | hf) | hf) | hf | hf) | hf
    · obtain ⟨v, hv, hf⟩ := List.mem_flatMap.1 hf
      exact Ir.UnresolvedService.ruleNameRules_placed (hreach.services v hv) f hf
    · exact Ir.caseNameRules_placed hplaced.declared f hf
    · exact Ir.nameCharacterRules_placed (fun x hx => (List.mem_append.1 hx).elim (Ir.UnresolvedSpec.givenNames_placed hreach x)
        (Ir.Program.freshLabels_placed hplaced.code x)) f hf
    · exact Ir.Program.outsideNameRules_placed hplaced.code root f hf
    · exact Ir.Program.freshNameRules_placed hplaced.code f hf
    · exact freshLabelRules_placed hplaced.code f hf
  let U := T.uses
  match h : Ir.UnresolvedSpec.illegal s (T.code.collect Ir.handlesAtC) (·.sentHandles U), hn : nameFindings with
  | [], [] =>
    .ok ⟨{
      loaded := p
      root
      spec := Ir.UnresolvedSpec.resolveChecked h
      sites := root.2.entry U.sites
      sites_eq := rfl
      reach := fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.reach_resolve ((reaches _ fun _ h => h).services u hu)
      placed := hplaced.code
      checked := Ir.check_ok p hreach.services hsQ h
      handles := fun x hx => by
        rw [← Ir.Code.handlesAt_snd] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact Ir.handles_ok h y hy
      self := fun R v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.self_resolve (hself R u hu)
      ok := fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.tysWithin_resolve (hsQ.services u hu) }, ⟨_, rfl⟩⟩
  | findings, names =>
    .error ((findings ++ names).pmap (fun f h => brokenLine (places.at ⟨f.ref, h⟩) f.broken) fun f hf => (List.mem_append.1 hf).elim
      (fun hf => Ir.UnresolvedSpec.illegal_placed hreach hplaced.code (Ir.Code.placed_handles hplaced.code) f (h ▸ hf))
      (fun hf => hnames f (hn ▸ hf)))

/-- The spec of the root module and its model functions, elaborated once as one program. -/
def specLoadOf (j : Trace.Wire) (root : String) : Except Refusal Ir.Load.SpecLoad :=
  match Ir.Load.noSpec j root, Ir.Load.loadSpec j root with
  | .error e, _ => .error [invalidIrLine e]
  | .ok (some message), _ => .error [⟨_, LineOf.usageArguments message⟩]
  | .ok none, .error es => .error (es.map invalidIrLine)
  | .ok none, .ok s => .ok s

abbrev _root_.Tazuna.Ir.Load.SpecLoad.program (s : Ir.Load.SpecLoad) : Ir.Program := s.rooted.program

section
variable (s : Ir.Load.SpecLoad)

/-- The spec before check: what `spec` returns, each of its lists in name order. -/
def _root_.Tazuna.Ir.Load.SpecLoad.spec : Ir.UnresolvedSpec s.program :=
  Ir.UnresolvedSpec.canon (s.program.look s.rooted.root ())

/-- What a model function returns. -/
def _root_.Tazuna.Ir.Load.SpecLoad.model (root : s.program.Global Ir.Load.modelTy) : Ir.ModelV s.program Int := s.program.look root ()

theorem _root_.Tazuna.Ir.Load.SpecLoad.model_reach (root : s.program.Global Ir.Load.modelTy) :
    (s.model root).Reach s.program.sites s.places.Writes :=
  Ir.Reach_dsl.1 (Ir.Reach_fn.1 (Ir.Program.reach_look _ _ s.rooted.placed.code root fun x _ => Ir.AnySite.mem_sites x) () trivial)

private def specOf : Except Refusal { c : Ir.CheckedSpec s.program s.places.Writes // ∃ h, c.spec = s.spec.resolve h } :=
  checkedOf s.places s.rooted.loaded s.rooted.placed s.rooted.root s.spec
    (fun _ hP => reach_canon (Ir.Reach_dsl.1
      (Ir.Reach_fn.1 (Ir.Program.reach_look _ _ s.rooted.placed.code s.rooted.root hP) () trivial)))
    (self_canon fun R => Ir.Ty.relWith_dsl.1
      (Ir.Ty.relWith_fn.1 (Ir.Program.look_rel (R := R) s.program s.rooted.root) () () trivial) rfl)
    (Ir.UnresolvedSpec.tysWithin_canon (Ir.TysIn_dsl.1
      (Ir.TysIn_fn.1 (Ir.Program.look_tysIn (Ir.Code.primArgs_of s.rooted.loaded.ok) s.rooted.root) () trivial)))

end

/-- The spec of a load, checked. -/
structure SpecParts where
  load : Ir.Load.SpecLoad
  checked : Ir.CheckedSpec load.program load.places.Writes
  resolved : ∃ h, checked.spec = load.spec.resolve h

structure ModelParts (s : SpecParts) where
  model : Ir.ModelV s.load.program Nat
  /-- Each service's one scope, of its data type. -/
  scope : ∀ v ∈ s.checked.spec.services, { sc : Ir.ScopeV s.load.program Nat // sc.data = v.data }
  /-- The solver's limit is positive: check found the model's `resource_limit` at least its floor, 1. -/
  resourceLimitPos : 0 < model.resourceLimit
  /-- Each service of the spec at its scope's bounds, in the spec's order, as check built it. -/
  services : List (CheckedService s.checked)

/-- check of the model function `name`, the definition `root` of the spec's program, with `U`, what the program's
definitions use. -/
def checkModel (s : SpecParts) (U : Ir.ProgramUses s.load.program) (name : String)
    (root : s.load.program.Global Ir.Load.modelTy) : Except Refusal (ModelParts s) := do
  let c := s.checked
  let places := s.load.places
  let m := s.load.model root
  have hmr := s.load.model_reach root
  match hm : m.illegal s.load.spec with
  | finding :: more =>
    throw ((finding :: more).pmap (fun f h => modelBrokenLine name (places.at ⟨f.ref, h⟩) f.broken) fun f hf =>
      Ir.ModelV.illegal_placed hmr f (hm ▸ hf))
  | [] =>
  let found : ∀ v ∈ c.spec.services, { sc // m.scopeFor v.name v.data = .ok sc } := fun v hv =>
    match hs : m.scopeFor v.name v.data with
    | .ok sc => ⟨sc, rfl⟩
    | .error _ => False.elim (by
      obtain ⟨_, he⟩ := s.resolved
      obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve (he ▸ hv)
      exact Ir.ModelV.scopeFor_ok hm hu hs)
  let scope : ∀ v ∈ c.spec.services, { sc : ScopeV s.load.program Nat // sc.data = v.data } := fun v hv =>
    ⟨(found v hv).1.1.toNat, (found v hv).1.2⟩
  have hsc : ∀ v hv, (found v hv).1.1.Reach s.load.program.sites places.Writes := fun v hv =>
    hmr.scopes _ (Ir.ModelV.scopeFor_mem (found v hv).2)
  let boundsAt : ∀ v ∈ c.spec.services, RefIn places.Writes := fun v hv => ⟨(scope v hv).1.boundsRef, (hsc v hv).boundsRef⟩
  let bounds : ∀ v ∈ c.spec.services, BoundsV s.load.program Nat v.data := fun v hv => (scope v hv).1.boundsAt (scope v hv).2
  let built : List (BuiltService c bounds) :=
    c.spec.services.attach.map fun ⟨v, hv⟩ => ⟨⟨v, hv⟩, ServiceAt.of c hv (bounds v hv) U⟩
  if hg : built.all (·.2.passes) = true then
    if hi : built.all (fun x => initFits x.2.L x.2.lf) = true then
      let missing := c.spec.services.attach.flatMap fun ⟨v, hv⟩ =>
        (Explore.untried (triesOf c (scope v hv).1 v) v).map fun (k, fs) =>
          ⟨_, LineOf.valuesMissing (places.at ⟨(scope v hv).1.exploreRef, (hsc v hv).exploreRef⟩) name v.name k
            (fs.map fun (path, l) => (path, l.name))⟩
      unless missing.isEmpty do throw missing
      return ⟨m.toNat, scope, Ir.ModelV.resourceLimit_pos (Ir.ModelV.floors_of_illegal hm),
        built.attach.zipIdx.map fun (⟨⟨⟨v, hv⟩, s⟩, hx⟩, place) =>
          ⟨v, place, hv, bounds v hv, s.lf, s.L, s.L_eq, s.passed (List.all_eq_true.1 hg _ hx),
            List.all_eq_true.1 hi _ hx, inputsFit s.L s.lf, rfl⟩⟩
    else
      throw (built.filterMap fun ⟨⟨v, hv⟩, x⟩ =>
        if initFits x.L x.lf then none
        else some ⟨_, LineOf.initialBounds (places.at (boundsAt v hv)) name v.name⟩)
  else
    throw (gapLines c places.at name built boundsAt)

/-- check of the spec of the IR `j`, whose root module is `root`. -/
def checkSpec (j : Trace.Wire) (root : String) : Except Refusal SpecParts := do
  let s ← specLoadOf j root
  let ⟨c, hc⟩ ← specOf s
  return ⟨s, c, hc⟩

structure CheckedModel (s : SpecParts) extends ModelParts s where
  /-- Only check builds one: its parts are what check makes of a model function of some IR, whose spec is `s`. -/
  checkBuilt : ∃ j module name root, checkSpec j module = .ok s ∧
    checkModel s s.load.program.uses name root = .ok toModelParts

/-- What check makes of an IR: the IR as JSON (`irWire`), the spec, and each model function of the root module by name. -/
structure RootParts where
  ir : Trace.Wire
  spec : SpecParts
  models : List (String × CheckedModel spec)

/-- check of the IR text `text` of the root module `root`, or the lines that refuse it. -/
def checkRoot (root text : String) : Except Refusal RootParts := Except.mapError Refusal.distinct do
  let j ← (irWire text).mapError fun e => [invalidIrLine e]
  match hs : checkSpec j root with
  | .error lines => throw lines
  | .ok s =>
  let U := s.load.program.uses
  let tried : List (Except Refusal (String × CheckedModel s)) := s.load.rooted.models.map fun (name, m) =>
    match h : checkModel s U name m with
    | .ok parts => .ok (name, ⟨parts, j, root, name, m, hs, h⟩)
    | .error lines => .error lines
  let models := tried.filterMap (·.toOption)
  if models.length = tried.length then return ⟨j, s, models⟩
  else throw (tried.flatMap fun | .error lines => lines | .ok _ => [])

/-- A spec check passed: the root module and what check makes of its IR. Every subcommand runs on one
(`CheckedRoot.run`). -/
structure CheckedRoot extends RootParts where
  root : String
  checkBuilt : ∃ text, checkRoot root text = .ok toRootParts

/-- Runs a subcommand on the spec at `path` once check passes it: the one way a subcommand gets a spec. -/
def CheckedRoot.run (root path : String) (command : CheckedRoot → CliM Unit) : CliM Unit := do
  let text ← IO.FS.readFile path
  match h : checkRoot root text with
  | .ok parts => command ⟨parts, root, text, h⟩
  | .error lines => lines.forM fun ⟨_, l⟩ => emit l

def CheckedRoot.model (c : CheckedRoot) (name : String) : CliM (Option (CheckedModel c.spec)) := do
  match c.models.lookup name with
  | some cm => return some cm
  | none =>
    let models := match c.models with
      | [] => "it defines none"
      | ms => "its models: " ++ ", ".intercalate (ms.map Prod.fst)
    emit (LineOf.usageArguments s!"{c.root} defines no model function {name}() -> tazuna.Model; {models}")
    return none

def check (c : CheckedRoot) : CliM Unit :=
  c.spec.checked.spec.services.forM fun v => emit (LineOf.checkPassed v.name)

end Tazuna.Cli
