import Tazuna.Cli.Service
import Tazuna.Ir.Load
import Tazuna.Ir.SurfaceThm
import Tazuna.Semantics.Checked
import Tazuna.Semantics.FindingsPlaced
import Tazuna.Semantics.Load
import Tazuna.Semantics.SitesUnique
import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.BehaviorTarget
import Tazuna.Trace.Line

namespace Tazuna.Cli

variable {T : Ir.TypeTable}

open Trace (Wire)

def invalidIrLine (e : Ir.Elab.PlacedError) : AnyLine :=
  match e.cause with
  | .restricted k _ place => ⟨_, LineOf.restricted k place e.message⟩
  | .converterBug place => ⟨_, LineOf.internalError (LineOf.placedMessage place e.message)⟩
  | .notFunctionBody place p h => notFunctionBodyLine place (p.bodyCall h)
  | .engineLimit => ⟨_, LineOf.internalError e.message⟩

-- A body whose reductions nest two deep, past a fuel of one, ends the load in `Internal.error`, as one nested past
-- `Content.depth` does, and its line names no place.
#guard
  let id : Ir.Content.ContentTerm Empty := .node .lam [.bind 1 (.var 0)]
  let body := .node .call [.node .lam [.bind 1 (.node .call [.var 0, .node (.int 1) []])], id]
  match Ir.Load.reduced (W := Ir.SourceMap.Writes []) 1 "m.f" Empty.elim body,
    Ir.Load.reduced (W := Ir.SourceMap.Writes []) 2 "m.f" Empty.elim body with
  | .error e, .ok _ => let ⟨k, l⟩ := invalidIrLine (e.map (Ir.SourceMap.at []))
    (k.line l).1.print == "{\"kind\":\"Internal.error\",\"message\":\"m.f: reducing its body for its sites' digests \
      nests deeper than 1 steps\"}"
  | _, _ => false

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
    exact { machines := h.machines, reactions := h.reactions, apply := h.apply, invariants := h.invariants, place := h.place,
            declarations := fun d hd => h.declarations d (Ir.mem_byNameThen.1 hd),
            subscriptions := fun x hx => h.subscriptions x (Ir.mem_byNameThen.1 hx),
            deadlines := fun r hr => h.deadlines r (Ir.mem_byName.1 hr) }
  externals := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Ir.mem_byName.1 hx)
    exact ⟨fun d hd => (h.externals y hy).declarations d (Ir.mem_byNameThen.1 hd), (h.externals y hy).place⟩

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
structure ServiceAt (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data) where
  lf : LayoutFacts v
  L : Layout
  L_eq : L = Layout.ofService lf b
  /-- The environment, or the gap of each handler whose body has no terms, whether or not a question calls it, and of
  each input type or initial state the layout does not code. -/
  built : Except (List EncodeGaps) (ServiceEnv L c.P v lf)
  errors_reported : ∀ g ∈ errorsOf built, g.Reportable c.nameable

/-- The service's layout `L` and its environment at the bounds `b`, its table read from `lf`. -/
def ServiceAt.ofLayout (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data)
    (lf : LayoutFacts v) (L : Layout) (hL : L = Layout.ofService lf b) : ServiceAt c hv b :=
  ⟨lf, L, hL, ServiceEnv.of L c.P v (c.checked v hv).termTys lf, by
    subst hL; exact serviceEnv_ofService hv (inputs_ofService hv lf)⟩

/-- The service's layout and environment at the bounds `b`, its kinds read from `U`, the tables of definitions that
extend its functions' (`hU`). -/
def ServiceAt.of (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data) {G : List Ty}
    {D : Defs T G} (U : DefsUses D) (hU : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) : ServiceAt c hv b :=
  let lf := LayoutFacts.ofService hv
  ServiceAt.ofLayout c hv b lf (Layout.ofServiceWith (U.kindsOf lf hU) lf b) (U.ofService_eq lf hU b)

/-- Whether check passes the service: its environment is built, so every handler is defined. -/
def ServiceAt.passes {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) : Bool :=
  s.built matches .ok _

def ServiceAt.passed {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) (h : s.passes = true) : ServiceEnv s.L c.P v s.lf :=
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

theorem ServiceAt.declared_within {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) (hb : ∀ x ∈ b.except, x.Reach c.P c.W) : ∀ j ∈ s.L.declared, j < T.layoutSize := by
  rw [s.L_eq]
  intro j hj
  obtain ⟨⟨t, n⟩, ht, hj⟩ := List.mem_filterMap.1 hj
  have hw := layout_within hv hb _ ht
  cases t <;> simp only [Option.some.injEq, reduceCtorEq] at hj
  subst hj
  exact (Ty.within_adt.1 hw).1

/-- A service of the spec with its layout and environment at its scope's bounds. -/
abbrev BuiltService (c : CheckedSpec T) (bounds : ∀ v ∈ c.spec.services, BoundsV T Nat v.data) : Type :=
  (x : {v // v ∈ c.spec.services}) × ServiceAt c x.2 (bounds x.1 x.2)

/-- check's line for each gap of `gs`, gaps of the service `s`: the construct's kind and the gap's text, at the place of
the construct the encoding meets it in, or at the service's for a gap in a step's own types, which no code writes. -/
def gapLinesOf (c : CheckedSpec T) (placeOf : RefIn c.W → SpecPlace) (model : String) {v : ServiceV T}
    {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data} (s : ServiceAt c hv b) (boundsAt : RefIn c.W)
    (hb : ∀ x ∈ b.except, x.Reach c.P c.W) (gs : List EncodeGap) (hgs : ∀ r ∈ gs, r.Named c.nameable) : List AnyLine :=
  gs.pmap (fun r hr =>
    let l := r.reported hr
    let gap := (l.text (typeName (s.lf.table.keys) s.L.declared)).get
      (Unencodable.text_isSome (fun _ hi => typeName_isSome
        (by rw [s.lf.table_eq, TypeTable.size_keys, TypeTable.size_push]; exact s.declared_within hb)
        (by rw [s.lf.table_eq, TypeTable.size_keys, TypeTable.size_push]; exact hi)) (EncodeGap.reported_within hr))
    let place := match r.place? hr with
      | some ref => ref
      | none => ⟨v.place, (c.checked v hv).reach.place⟩
    l.line v model (placeOf boundsAt) (placeOf place) gap) hgs

/-- check's lines for the gaps of each service at its scope's bounds: each handler whose body has no terms, and each
input type or initial state the layout does not code. -/
def gapLines (c : CheckedSpec T) (placeOf : RefIn c.W → SpecPlace) (model : String)
    {bounds : ∀ v ∈ c.spec.services, BoundsV T Nat v.data} (built : List (BuiltService c bounds))
    (boundsAt : ∀ v ∈ c.spec.services, RefIn c.W)
    (hb : ∀ v (hv : v ∈ c.spec.services), ∀ x ∈ (bounds v hv).except, x.Reach c.P c.W) : List AnyLine :=
  built.flatMap fun ⟨⟨v, hv⟩, s⟩ =>
    match h : s.built with
    | .error es => gapLinesOf c placeOf model s (boundsAt v hv) (hb v hv) (es.flatMap EncodeGaps.toList) fun r hr => by
      obtain ⟨g, hg, hr⟩ := List.mem_flatMap.1 hr
      exact s.errors_reported g (by rw [h]; exact hg) r hr
    | .ok _ => []

theorem boundsAt_reach {P : List (AnySite T)} {W : NodeRef → Prop} {sc : ScopeV T Int} {d : Ty} (hd : sc.toNat.data = d)
    (h : ∀ x ∈ sc.except, x.Reach P W) : ∀ x ∈ (sc.toNat.boundsAt hd).except, x.Reach P W := by
  obtain ⟨_, data, _, except, _, _, _, _, _, _, _, _, _, _⟩ := sc
  subst hd
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨(h y hy).of, (h y hy).place⟩

/-- The labels of the `fresh` calls a command or an own command reaches from its `decide` and `ensures`, each call
once. -/
def freshLabelsOf {d e : Ir.Ty} {side : Ir.Side} (x : Ir.CommandEntry T d e side) : List (String × NodeRef) :=
  ((x.decide.any :: Ir.RuleV.anys x.ensures).flatMap fun f =>
    (f.2.uses fun D e => e.primUses D.consts (· == .fresh)).filterMap fun
      | .call _ [_, .lit (.str s)] pl => some (s.1, pl)
      | _ => none).eraseDups

/-- A command or an own command that reaches two `fresh` calls of one label: a label is one id of the command's run,
so one call writes it. Two commands may each write the label. -/
def freshLabelRules (s : Ir.UnresolvedSpec T) : List Ir.Finding :=
  let dups {side : Ir.Side} {d e : Ir.Ty} (x : Ir.CommandEntry T d e side) : List Ir.Finding :=
    (Ir.laterDups (·.1) (freshLabelsOf x)).map fun (n, pl) => .duplicateName pl .command n
  s.services.flatMap fun v => v.commands.flatMap dups ++ v.ownCommands.flatMap dups

theorem freshLabelRules_placed {P : List (Ir.AnySite T)} {W : Ir.NodeRef → Prop} {s : Ir.UnresolvedSpec T}
    (h : s.Reach P W)
    (hP : ∀ x ∈ P, x.Placed W) : ∀ f ∈ freshLabelRules s, W f.place := by
  have dups {side : Ir.Side} {d e : Ir.Ty} {x : Ir.CommandEntry T d e side} (hx : x.Reach P W) :
      ∀ f ∈ (Ir.laterDups (·.1) (freshLabelsOf x)).map fun (n, pl) => Ir.Finding.duplicateName pl .command n, W f.place := by
    intro f hf
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf
    have hy := List.mem_eraseDups.1 (Ir.mem_of_laterDups hy)
    obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨u, hu, hy⟩ := List.mem_filterMap.1 hy
    have hsite : g.2.asSite ∈ P := by
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hx.decide
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
        exact (hx.ensures r hr).holds
    have := Ir.Closure.placed_uses (fun _ e _ he => Ir.ExprAt.placed_primUses e he) g.2 (hP _ hsite) u hu
    split at hy <;> cases hy
    exact this
  intro f hf
  obtain ⟨v, hv, hf⟩ := List.mem_flatMap.1 hf
  have hv := h.services v hv
  rcases List.mem_append.1 hf with hf | hf <;> obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 hf
  · exact dups (hv.commands x hx) f hf
  · exact dups (hv.ownCommands x hx) f hf

abbrev Refusal := List AnyLine

/-- The lines, each once: two findings can be one line, as a generic function used at two types gives its own twice. -/
def Refusal.distinct (lines : Refusal) : Refusal := lines.eraseDupsBy fun a b => (a.1.line a.2).1.print == (b.1.line b.2).1.print

/-- check of the spec `s` that `p` evaluates to, with a model function's findings `modelFindings`: the spec it resolves
(`UnresolvedSpec.resolve`) when neither has a finding. `U` holds the tables of definitions that extend those of each
function of the spec (`hU`). -/
private def checkedOf {r : Ir.Ty} (places : Ir.SourceMap) (p : Ir.Program T r) (s : Ir.UnresolvedSpec T) {G : List Ir.Ty} {D : Ir.Defs T G}
    (U : Ir.DefsUses D) (hU : ∀ v ∈ s.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix D)
    (modelFindings : List Ir.ModelFinding) (model : String) (hplaced : p.Placed places.Writes)
    (hreach : s.Reach p.defs.sites places.Writes) (hmodel : ∀ f ∈ modelFindings, places.Writes f.place)
    (hself : ∀ R, ∀ v ∈ s.services, v.Self R)
    (hsQ : s.TysWithin (Ty.Ok T true)) :
    Except Refusal { c : Ir.CheckedSpec T //
      (∃ h, c.spec = s.resolve h) ∧ c.P = p.defs.sites ∧ c.W = places.Writes ∧ modelFindings = [] } :=
  let nameFindings := s.services.flatMap (·.ruleNameRules) ++ Ir.caseNameRules p.declared ++
    Ir.nameCharacterRules (s.givenNames ++ p.defs.freshLabels) ++
    (p.defs.outsideNameRules ++ p.defs.freshNameRules) ++ freshLabelRules s
  have hsites := Ir.Defs.placed_sites p.defs hplaced.defs
  have hnames : ∀ f ∈ nameFindings, places.Writes f.place := by
    intro f hf
    simp only [nameFindings, List.mem_append] at hf
    rcases hf with (((hf | hf) | hf) | hf | hf) | hf
    · obtain ⟨v, hv, hf⟩ := List.mem_flatMap.1 hf
      exact Ir.UnresolvedService.ruleNameRules_placed (hreach.services v hv) f hf
    · exact Ir.caseNameRules_placed hplaced.declared f hf
    · exact Ir.nameCharacterRules_placed (fun x hx => (List.mem_append.1 hx).elim (Ir.UnresolvedSpec.givenNames_placed hreach x)
        (Ir.Defs.freshLabels_placed hplaced.defs x)) f hf
    · exact Ir.Defs.outsideNameRules_placed hplaced.defs f hf
    · exact Ir.Defs.freshNameRules_placed hplaced.defs f hf
    · exact freshLabelRules_placed hreach hsites f hf
  match h : Ir.UnresolvedSpec.illegal s (p.defs.collect handlesAtC) p.defs.sites (fun v hv => U.sentHandles v (hU v hv)),
      hn : nameFindings, hm : modelFindings with
  | [], [], [] =>
    .ok ⟨⟨r, p, Ir.UnresolvedSpec.resolveChecked h, places.Writes, hplaced.defs,
      Ir.check_ok p hreach.services hsQ (fun v hv => U.sentHandles_eq v (hU v hv)) h,
      fun x hx => by
        have hx : x ∈ (p.defs.collect handlesAtC).map (·.2) := by rw [Defs.handlesAt_snd]; exact hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact Ir.handles_ok h y hy,
      fun R v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.self_resolve (hself R u hu),
      fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.tysWithin_resolve (hsQ.services u hu)⟩, ⟨_, rfl⟩, rfl, rfl, rfl⟩
  | findings, names, models =>
    .error (Refusal.distinct
      ((findings ++ names).pmap (findingLine places) (fun f hf => (List.mem_append.1 hf).elim
          (fun hf => Ir.UnresolvedSpec.illegal_placed hreach hsites (Ir.Defs.placed_handles p.defs hplaced.defs) f (h ▸ hf))
          (fun hf => hnames f (hn ▸ hf))) ++
        models.pmap (modelFindingLine places model) fun f hf => hmodel f (hm ▸ hf)))

/-- The spec of the root module, elaborated once: check of the spec and of each model function read it. -/
def specLoadOf (j : Trace.Wire) (root : String) : Except Refusal Ir.Load.SpecLoad :=
  match Ir.Load.noSpec j root, Ir.Load.loadSpec j root with
  | .error e, _ => .error [invalidIrLine e]
  | .ok (some message), _ => .error [⟨_, LineOf.usageArguments message⟩]
  | .ok none, .error es => .error (es.map invalidIrLine)
  | .ok none, .ok s => .ok s

theorem _root_.Tazuna.Ir.Load.SpecLoad.reach (s : Ir.Load.SpecLoad) :
    (s.program.eval ()).Reach s.program.defs.sites s.places.Writes :=
  Ir.Reach_dsl.1 (Ir.Reach_fn.1 (s.program.reach s.placed) () trivial)

/-- Each function of the spec of `s` has definitions that the spec program's extend. -/
theorem _root_.Tazuna.Ir.Load.SpecLoad.rootFuns_prefix (s : Ir.Load.SpecLoad) :
    ∀ v ∈ (s.program.eval ()).canon.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix s.program.defs :=
  fun v hv f hf => Ir.Defs.within_of_sites _ _ (Ir.rootFuns_reach ((reach_canon s.reach).services v hv) f hf)

private def specOf (s : Ir.Load.SpecLoad) (U : Ir.DefsUses s.program.defs) : Except Refusal (Ir.CheckedSpec s.pr.T) :=
  let p := s.program
  (checkedOf s.places p (p.eval ()).canon U s.rootFuns_prefix [] "" s.placed (reach_canon s.reach) nofun
    (self_canon fun R => Ir.Ty.relWith_dsl.1 (Ir.Ty.relWith_fn.1 (Ir.Defs.get_rel (R := R) p.defs p.root) () () trivial) rfl)
    (Ir.UnresolvedSpec.tysWithin_canon (Ir.TysIn_dsl.1 (Ir.TysIn_fn.1 (Ir.Program.tysIn p p.argsOk) () trivial)))).map (·.1)

structure ModelParts (T : Ir.TypeTable) where
  checked : Ir.CheckedSpec T
  model : Ir.ModelV T Nat
  /-- Each service's one scope, of its data type. -/
  scope : ∀ v ∈ checked.spec.services, { sc : Ir.ScopeV T Nat // sc.data = v.data }
  /-- The solver's limit is positive: check found the model's `resource_limit` at least its floor, 1. -/
  resourceLimitPos : 0 < model.resourceLimit
  /-- Each service of the spec at its scope's bounds, in the spec's order, as check built it. -/
  services : List (CheckedService checked)

/-- check of the model function `name` of the spec load `s`, with `U`, the tables of the spec program's definitions:
the model's program evaluates to the spec of `s` (`SpecLoad.model_spec`), so the spec's functions are the ones the
tables cover. -/
def checkModel (s : Ir.Load.SpecLoad) (U : Ir.DefsUses s.program.defs) (name : String) : Except Refusal (ModelParts s.pr.T) := do
  match hp : s.model name with
  | .error es => throw (es.map invalidIrLine)
  | .ok ⟨p, hplaced⟩ =>
    let m : Ir.ModelV s.pr.T Int := (p.eval ()).2.1
    have hreach := Ir.Reach_tuple.1 (Ir.Reach_fn.1 (p.reach hplaced) () trivial)
    have hs : (p.eval ()).1.Reach p.defs.sites s.places.Writes := Ir.Reach_dsl.1 hreach.1
    have hmr : m.Reach p.defs.sites s.places.Writes := Ir.Reach_dsl.1 hreach.2.1
    have hU : ∀ v ∈ (p.eval ()).1.canon.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix s.program.defs := by
      rw [Ir.Load.SpecLoad.model_spec hp]; exact s.rootFuns_prefix
    let spec := (p.eval ()).1.canon
    let ⟨c, hc, hP, hW, hm⟩ ← checkedOf s.places p spec U hU (m.illegal spec) name hplaced (reach_canon hs)
      (Ir.ModelV.illegal_placed hmr)
      (self_canon fun R => Ir.Ty.relWith_dsl.1 (Ir.Ty.relWith_tuple.1 (Ir.Ty.relWith_fn.1 (Ir.Defs.get_rel (R := R) p.defs p.root) () () trivial)).1 rfl)
      (Ir.UnresolvedSpec.tysWithin_canon (Ir.TysIn_dsl.1 (Ir.TysIn_tuple.1 (Ir.TysIn_fn.1 (Ir.Program.tysIn p p.argsOk) () trivial)).1))
    let found : ∀ v ∈ c.spec.services, { sc // m.scopeFor v.name v.data = .ok sc } := fun v hv =>
      match hs : m.scopeFor v.name v.data with
      | .ok sc => ⟨sc, rfl⟩
      | .error _ => False.elim (by
        obtain ⟨_, he⟩ := hc
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve (he ▸ hv)
        exact Ir.ModelV.scopeFor_ok hm hu hs)
    have hUc : ∀ v ∈ c.spec.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix s.program.defs := fun v hv f hf => by
      obtain ⟨_, he⟩ := hc
      obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve (he ▸ hv)
      exact hU u hu f (Ir.UnresolvedService.rootFuns_resolve ▸ hf)
    let scope : ∀ v ∈ c.spec.services, { sc : ScopeV s.pr.T Nat // sc.data = v.data } := fun v hv =>
      ⟨(found v hv).1.1.toNat, (found v hv).1.2⟩
    let placeOf (ref : RefIn c.W) : SpecPlace := s.places.at ⟨ref.ref, congrFun hW ref.ref ▸ ref.holds⟩
    have hsc : ∀ v hv, (found v hv).1.1.Reach c.P c.W := fun v hv => by
      rw [hP, hW]; exact hmr.scopes _ (Ir.ModelV.scopeFor_mem (found v hv).2)
    let boundsAt : ∀ v ∈ c.spec.services, RefIn c.W := fun v hv => ⟨(scope v hv).1.boundsPlace, (hsc v hv).boundsPlace⟩
    let bounds : ∀ v ∈ c.spec.services, BoundsV s.pr.T Nat v.data := fun v hv => (scope v hv).1.boundsAt (scope v hv).2
    let built : List (BuiltService c bounds) :=
      c.spec.services.attach.map fun ⟨v, hv⟩ => ⟨⟨v, hv⟩, ServiceAt.of c hv (bounds v hv) U (hUc v hv)⟩
    if hg : built.all (·.2.passes) = true then
      if hi : built.all (fun x => initFits x.2.L x.2.lf) = true then
        let missing := c.spec.services.attach.flatMap fun ⟨v, hv⟩ =>
          (Explore.untried (triesOf c (scope v hv).1 v) v).map fun (k, fs) =>
            ⟨_, LineOf.valuesMissing (placeOf ⟨(scope v hv).1.explorePlace, (hsc v hv).explorePlace⟩) name v.name k
              (fs.map fun (path, l) => (path, l.name))⟩
        unless missing.isEmpty do throw missing
        return ⟨c, m.toNat, scope, Ir.ModelV.resourceLimit_pos (Ir.ModelV.floors_of_illegal hm),
          built.attach.zipIdx.map fun (⟨⟨⟨v, hv⟩, s⟩, hx⟩, place) =>
            ⟨v, place, hv, bounds v hv, s.lf, s.L, s.L_eq, s.passed (List.all_eq_true.1 hg _ hx),
              List.all_eq_true.1 hi _ hx, inputsFit s.L s.lf, rfl⟩⟩
      else
        throw (built.filterMap fun ⟨⟨v, hv⟩, x⟩ =>
          if initFits x.L x.lf then none
          else some ⟨_, LineOf.initialBounds (placeOf (boundsAt v hv)) name v.name⟩)
    else
      throw (gapLines c placeOf name built boundsAt fun v hv => boundsAt_reach (scope v hv).2 (hsc v hv).except)

structure CheckedModel (T : Ir.TypeTable) extends ModelParts T where
  /-- Only check builds one: its parts are what check makes of a model function of some IR, whose table is `T`. -/
  checkBuilt : ∃ j root name, ∃ s : Ir.Load.SpecLoad, ∃ hT : s.pr.T = T, specLoadOf j root = .ok s ∧
    checkModel s (Ir.DefsUses.of s.program.defs) name = .ok (hT ▸ toModelParts)

/-- check of the IR text `text` of the root module `root`: the IR as JSON (`irWire`), the spec's type table, the spec,
and each model function of the root module by name, or the lines that refuse them. -/
def checkRoot (root text : String) :
    Except Refusal (Trace.Wire × (T : Ir.TypeTable) × Ir.CheckedSpec T × List (String × CheckedModel T)) := do
  let j ← (irWire text).mapError fun e => [invalidIrLine e]
  match hs : specLoadOf j root with
  | .error lines => throw lines
  | .ok s =>
  let U := Ir.DefsUses.of s.program.defs
  let c ← specOf s U
  let names ← (Ir.Load.models j root).mapError fun e => [invalidIrLine e]
  let tried : List (Except Refusal (String × CheckedModel s.pr.T)) := names.map fun name =>
    match h : checkModel s U name with
    | .ok parts => .ok (name, ⟨parts, j, root, name, s, rfl, hs, h⟩)
    | .error lines => .error lines
  let models := tried.filterMap (·.toOption)
  if models.length = names.length then return (j, ⟨s.pr.T, c, models⟩)
  else throw (Refusal.distinct (tried.flatMap fun | .error lines => lines | .ok _ => []))

/-- A spec check passed: the root module, the IR it read, the spec's type table, the spec, and each model function of
the root module by name. Every subcommand runs on one (`CheckedRoot.run`). -/
structure CheckedRoot where
  root : String
  ir : Trace.Wire
  T : Ir.TypeTable
  checked : Ir.CheckedSpec T
  models : List (String × CheckedModel T)
  /-- Only check builds one: its IR, table, spec and models are what check makes of some IR text. -/
  checkBuilt : ∃ text, checkRoot root text = .ok (ir, ⟨T, checked, models⟩)

/-- Runs a subcommand on the spec at `path` once check passes it: the one way a subcommand gets a spec. -/
def CheckedRoot.run (root path : String) (command : CheckedRoot → CliM Unit) : CliM Unit := do
  let text ← IO.FS.readFile path
  match h : checkRoot root text with
  | .ok (j, ⟨T, c, models⟩) => command ⟨root, j, T, c, models, text, h⟩
  | .error lines => lines.forM fun ⟨_, l⟩ => emit l

def CheckedRoot.model (c : CheckedRoot) (name : String) : CliM (Option (CheckedModel c.T)) := do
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
