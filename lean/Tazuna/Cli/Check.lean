import Tazuna.Cli.Service
import Tazuna.Ir.Load
import Tazuna.Ir.SurfaceThm
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Load
import Tazuna.Semantics.SitesUnique
import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.BehaviorTarget
import Tazuna.Trace.Line

namespace Tazuna.Cli

variable {T : Ir.TypeTable}

open Trace (Wire)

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

theorem irWire_readProgram {text : String} {w : Trace.Wire} {p : Ir.Surface.Program}
    (h : irWire text = .ok w) (hp : Ir.Surface.readProgram w = .ok p) : p.toWire.print = text :=
  Ir.Surface.toWire_of_readProgram hp ▸ irWire_print h

theorem reach_canon {P : List (Ir.AnySite T)} {s : Ir.UnresolvedSpec T}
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

/-- A service's environment at the bounds `b`, built, with the encodings of `Encodes` that have no terms, but for some
that repeat the gap of one of these (`gapsFast_covers`). -/
structure ServiceAt.Built (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data)
    (lf : LayoutFacts v) (L : Layout) (hL : L = Layout.ofService lf b) where
  senv : ServiceEnv L c.P v lf
  gaps : List (GapAt L v lf senv.nT × EncodeGap)
  gaps_eq : gaps = Smt.gapsFast L c.P v senv (hL ▸ stateCoded_ofService c.program.defs (c.checked v hv) lf) b.maxSteps

/-- A checked service's layout and environment at the bounds `b`, built once: check's lines and every later question
of the service read these. -/
structure ServiceAt (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data) where
  lf : LayoutFacts v
  L : Layout
  L_eq : L = Layout.ofService lf b
  /-- The environment, or the gap of each handler whose body has no terms, whether or not a question calls it. -/
  built : Except (List EncodeGap) (ServiceAt.Built c hv b lf L L_eq)
  errors_reported : ∀ r ∈ errorsOf built, r.isLayout = false ∧ r.within T.layoutSize = true

/-- The service's layout `L` and its environment at the bounds `b`, its table read from `lf`. -/
def ServiceAt.ofLayout (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data)
    (lf : LayoutFacts v) (L : Layout) (hL : L = Layout.ofService lf b) : ServiceAt c hv b :=
  ⟨lf, L, hL, (fun senv => ⟨senv, Smt.gapsFast L c.P v senv (hL ▸ stateCoded_ofService c.program.defs (c.checked v hv) lf)
    b.maxSteps, rfl⟩) <$> ServiceEnv.of L c.P v (c.checked v hv).termTys lf, by
    rw [errorsOf_map]; subst hL; exact serviceEnv_ofService hv (inputs_ofService hv lf)⟩

/-- The service's layout and environment at the bounds `b`, its kinds read from `U`, the tables of definitions that
extend its functions' (`hU`). -/
def ServiceAt.of (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) (b : BoundsV T Nat v.data) {G : List Ty}
    {D : Defs T G} (U : DefsUses D) (hU : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) : ServiceAt c hv b :=
  let lf := LayoutFacts.ofService hv
  ServiceAt.ofLayout c hv b lf (Layout.ofServiceWith (U.kindsOf lf hU) lf b) (U.ofService_eq lf hU b)

/-- Whether check passes the service: its handlers are all defined and every encoding of `Encodes` has terms. -/
def ServiceAt.passes {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) : Bool :=
  match s.built with
  | .ok e => e.gaps.isEmpty
  | .error _ => false

def ServiceAt.passed {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) (h : s.passes = true) : {e : ServiceAt.Built c hv b s.lf s.L s.L_eq // e.gaps = []} :=
  match hb : s.built with
  | .ok e => ⟨e, by simpa [ServiceAt.passes, hb] using h⟩
  | .error _ => False.elim (by simp [ServiceAt.passes, hb] at h)

section
variable {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
  {lf : LayoutFacts v} {L : Layout} {hL : L = Layout.ofService lf b}

/-- The encodings of `Encodes` of the service that have no terms. -/
abbrev ServiceAt.Built.allGaps (e : ServiceAt.Built c hv b lf L hL) : List (GapAt L v lf e.senv.nT × EncodeGap) :=
  Smt.gaps L c.P v e.senv (hL ▸ stateCoded_ofService c.program.defs (c.checked v hv) lf) b.maxSteps

theorem ServiceAt.Built.gaps_covers (e : ServiceAt.Built c hv b lf L hL) :
    ∃ rest, e.allGaps = e.gaps ++ rest ∧ ∀ x ∈ rest, ∃ y ∈ e.gaps, y.2 = x.2 := by
  rw [e.gaps_eq]
  exact gapsFast_covers

end

/-- The line check prints for an encoding of the service `v` with no terms: the construct the spec subset leaves out,
named in `message`, at the place of the construct the encoding meets it in (`pl`; the service's where it meets it in a
step's own types, not in the spec's code), or the rule of the model's bounds (at `bounds`, the scope's) or of the
spec's structure that the spec breaks. -/
def _root_.Tazuna.Smt.Unencodable.line (v : ServiceV T) (model : String) (bounds : SpecPlace) (pl : Option SpecPlace)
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

theorem ServiceAt.Built.allGaps_reported {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services}
    {b : BoundsV T Nat v.data} {lf : LayoutFacts v} {L : Layout} {hL : L = Layout.ofService lf b}
    (e : ServiceAt.Built c hv b lf L hL) : ∀ p ∈ e.allGaps, p.2.isLayout = false ∧ p.2.within T.layoutSize = true := by
  obtain ⟨senv, -, -⟩ := e
  subst hL
  intro p hp
  simp only [ServiceAt.Built.allGaps, Smt.gaps, List.mem_append, List.mem_flatMap] at hp
  rcases hp with ⟨inp, hinp, hk⟩ | hr
  · unfold kindGaps kindGapsWith at hk
    split at hk
    · rename_i r hr
      rw [List.mem_singleton] at hk; subst hk
      exact sound_error (stepAsk_ofService hv _ inp hinp) hr
    · split at hk
      · obtain ⟨⟨deadline, dc⟩, hdeadline, hq⟩ := List.mem_filterMap.1 hk
        dsimp only at hq
        split at hq
        · rename_i r hr; cases hq
          exact sound_error (deadlineQuestions_ofService c hv (PerItem.mem_toSigma _ _ hdeadline) _ inp _) hr
        · cases hq
      · cases hk
  · unfold runGaps at hr
    split at hr
    · rename_i r he; rw [List.mem_singleton] at hr; subst hr; exact sound_error (unrollBase_ofService hv _ _) he
    · rename_i B he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      have h := unrollBase_ofService hv senv (List.replicate b.maxSteps none)
      rw [he] at h
      exact h q hq

theorem EncodeGap.reported_within {tb : Nat} {r : EncodeGap} (h : r.isLayout = false ∧ r.within tb = true) :
    (r.reported h.1).within tb = true := by
  cases r with
  | unencodable l _ => exact h.2
  | layout _ => simp [EncodeGap.isLayout] at h

theorem ServiceAt.declared_within {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) (hb : ∀ x ∈ b.except, x.of.Reach c.P) : ∀ j ∈ s.L.declared, j < T.layoutSize := by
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

theorem ServiceAt.Built.gaps_reported {c : CheckedSpec T} {v : ServiceV T} {hv : v ∈ c.spec.services}
    {b : BoundsV T Nat v.data} {lf : LayoutFacts v} {L : Layout} {hL : L = Layout.ofService lf b}
    (e : ServiceAt.Built c hv b lf L hL) : ∀ p ∈ e.gaps, p.2.isLayout = false ∧ p.2.within T.layoutSize = true := by
  intro p hp
  obtain ⟨rest, he, -⟩ := e.gaps_covers
  exact e.allGaps_reported p (he ▸ List.mem_append_left rest hp)

/-- check's line for each gap of `gs`, gaps of the service `s`: the construct's kind and place, and the gap's text. -/
def gapLinesOf (c : CheckedSpec T) (model : String) {v : ServiceV T} {hv : v ∈ c.spec.services} {b : BoundsV T Nat v.data}
    (s : ServiceAt c hv b) (boundsAt : SpecPlace) (hb : ∀ x ∈ b.except, x.of.Reach c.P) (gs : List EncodeGap)
    (hgs : ∀ r ∈ gs, r.isLayout = false ∧ r.within T.layoutSize = true) : List AnyLine :=
  gs.pmap (fun r hr =>
    let l := r.reported hr.1
    let gap := (l.text (typeName (s.lf.table.keys) s.L.declared)).get
      (Unencodable.text_isSome (fun _ hi => typeName_isSome
        (by rw [s.lf.table_eq, TypeTable.size_keys, TypeTable.size_push]; exact s.declared_within hb)
        (by rw [s.lf.table_eq, TypeTable.size_keys, TypeTable.size_push]; exact hi)) (EncodeGap.reported_within hr))
    l.line v model boundsAt r.place? gap) hgs

/-- check's lines for the gaps of each service at its scope's bounds: each handler whose body has no terms, or, when
every handler is defined, each encoding of a question that has none. -/
def gapLines (c : CheckedSpec T) (model : String) {bounds : ∀ v ∈ c.spec.services, BoundsV T Nat v.data}
    (built : List (BuiltService c bounds)) (boundsAt : ∀ v ∈ c.spec.services, SpecPlace)
    (hb : ∀ v (hv : v ∈ c.spec.services), ∀ x ∈ (bounds v hv).except, x.of.Reach c.P) : List AnyLine :=
  built.flatMap fun ⟨⟨v, hv⟩, s⟩ =>
    match h : s.built with
    | .error es => gapLinesOf c model s (boundsAt v hv) (hb v hv) es fun r hr => s.errors_reported r (by rw [h]; exact hr)
    | .ok e => gapLinesOf c model s (boundsAt v hv) (hb v hv) (e.gaps.map (·.2)) fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        exact e.gaps_reported p hp

theorem boundsAt_reach {P : List (AnySite T)} {sc : ScopeV T Int} {d : Ty} (hd : sc.toNat.data = d)
    (h : ∀ x ∈ sc.except, x.of.Reach P) : ∀ x ∈ (sc.toNat.boundsAt hd).except, x.of.Reach P := by
  obtain ⟨_, data, _, except, _, _, _, _, _, _, _, _, _, _⟩ := sc
  subst hd
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h y hy

/-- The labels of the `fresh` calls a command or an own command reaches from its `decide` and `ensures`, each call
once. -/
def freshLabelsOf {d e : Ir.Ty} {side : Ir.Side} (x : Ir.CommandEntry T d e side) : List (String × SpecPlace) :=
  ((x.decide.any :: Ir.RuleV.anys x.ensures).flatMap fun f =>
    (f.2.uses fun D e => e.primUses D.consts (· == .fresh)).filterMap fun
      | .call _ [_, .lit (.str s)] pl => some (s.1, pl)
      | _ => none).eraseDups

/-- A command or an own command that reaches two `fresh` calls of one label: a label is one id of the command's run,
so one call writes it. Two commands may each write the label. -/
def freshLabelRules (s : Ir.UnresolvedSpec T) : List Ir.Finding :=
  let dups {side : Ir.Side} {d e : Ir.Ty} (x : Ir.CommandEntry T d e side) : List Ir.Finding :=
    (Ir.laterDups (·.1) (freshLabelsOf x)).map fun (n, pl) => .duplicateName pl .command n
  (s.services.flatMap fun v => v.commands.flatMap dups ++ v.ownCommands.flatMap dups).eraseDups

abbrev Refusal := List AnyLine

/-- check of the spec `s` that `p` evaluates to, with a model function's findings `modelFindings`: the spec it resolves
(`UnresolvedSpec.resolve`) when neither has a finding. `U` holds the tables of definitions that extend those of each
function of the spec (`hU`). -/
private def checkedOf {r : Ir.Ty} (p : Ir.Program T r) (s : Ir.UnresolvedSpec T) {G : List Ir.Ty} {D : Ir.Defs T G}
    (U : Ir.DefsUses D) (hU : ∀ v ∈ s.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix D)
    (modelFindings : List Ir.ModelFinding) (model : String) (hreach : ∀ v ∈ s.services, v.Reach p.defs.sites)
    (hself : ∀ R, ∀ v ∈ s.services, v.Self R)
    (hsQ : s.TysWithin (Ty.Ok T true)) :
    Except Refusal { c : Ir.CheckedSpec T // (∃ h, c.spec = s.resolve h) ∧ c.P = p.defs.sites ∧ modelFindings = [] } :=
  let nameFindings := s.services.flatMap (·.ruleNameRules) ++ Ir.caseNameRules p.declared ++
    Ir.nameCharacterRules (s.givenNames ++ p.defs.freshLabels) ++
    (p.defs.outsideNameRules ++ p.defs.freshNameRules) ++ freshLabelRules s
  match h : Ir.UnresolvedSpec.illegal s (p.defs.collect handlesAtC) p.defs.sites (fun v hv => U.sentHandles v (hU v hv)),
      nameFindings, hm : modelFindings with
  | [], [], [] =>
    .ok ⟨⟨r, p, Ir.UnresolvedSpec.resolveChecked h, Ir.check_ok p hreach hsQ (fun v hv => U.sentHandles_eq v (hU v hv)) h,
      fun x hx => by
        have hx : x ∈ (p.defs.collect handlesAtC).map (·.2) := by rw [Defs.handlesAt_snd]; exact hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact Ir.handles_ok h y hy,
      fun R v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.self_resolve (hself R u hu),
      fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Ir.UnresolvedSpec.mem_resolve hv
        exact Ir.UnresolvedService.tysWithin_resolve (hsQ.services u hu)⟩, ⟨_, rfl⟩, rfl, rfl⟩
  | findings, names, models =>
    .error ((findings ++ names).map findingLine ++ models.map (modelFindingLine model))

/-- The spec of the root module, elaborated once: check of the spec and of each model function read it. -/
def specLoadOf (j : Trace.Wire) (root : String) : Except Refusal Ir.Load.SpecLoad :=
  match Ir.Load.noSpec j root, Ir.Load.loadSpec j root with
  | .error e, _ => .error [invalidIrLine e]
  | .ok (some message), _ => .error [⟨_, LineOf.usageArguments message⟩]
  | .ok none, .error es => .error (es.map invalidIrLine)
  | .ok none, .ok s => .ok s

/-- Each function of the spec of `s` has definitions that the spec program's extend. -/
theorem _root_.Tazuna.Ir.Load.SpecLoad.rootFuns_prefix (s : Ir.Load.SpecLoad) :
    ∀ v ∈ (s.program.eval ()).canon.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix s.program.defs :=
  fun v hv f hf => Ir.Defs.within_of_sites _ _ (Ir.rootFuns_reach (reach_canon (Ir.Reach_dsl.1 (Ir.Reach_fn.1 (Ir.Program.reach s.program) () trivial)) v hv) f hf)

private def specOf (s : Ir.Load.SpecLoad) (U : Ir.DefsUses s.program.defs) : Except Refusal (Ir.CheckedSpec s.pr.T) :=
  let p := s.program
  have hreach : ∀ v ∈ (p.eval ()).services, v.Reach p.defs.sites := Ir.Reach_dsl.1 (Ir.Reach_fn.1 (Ir.Program.reach p) () trivial)
  (checkedOf p (p.eval ()).canon U s.rootFuns_prefix [] "" (reach_canon hreach)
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
  | .ok p =>
    let m : Ir.ModelV s.pr.T Int := (p.eval ()).2.1
    have hs : Ir.Reach p.defs.sites Ir.Ty.spec (p.eval ()).1 := (Ir.Reach_tuple.1 (Ir.Reach_fn.1 (Ir.Program.reach p) () trivial)).1
    have hU : ∀ v ∈ (p.eval ()).1.canon.services, ∀ f ∈ Ir.rootFuns v, f.2.source.defs.IsPrefix s.program.defs := by
      rw [Ir.Load.SpecLoad.model_spec hp]; exact s.rootFuns_prefix
    let spec := (p.eval ()).1.canon
    let ⟨c, hc, hP, hm⟩ ← checkedOf p spec U hU (m.illegal spec) name (reach_canon (Ir.Reach_dsl.1 hs))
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
    let bounds : ∀ v ∈ c.spec.services, BoundsV s.pr.T Nat v.data := fun v hv => (scope v hv).1.boundsAt (scope v hv).2
    let built : List (BuiltService c bounds) :=
      c.spec.services.attach.map fun ⟨v, hv⟩ => ⟨⟨v, hv⟩, ServiceAt.of c hv (bounds v hv) U (hUc v hv)⟩
    if hg : built.all (·.2.passes) = true then
      if hi : built.all (fun x => initFits x.2.L x.2.lf) = true then
        let missing := c.spec.services.attach.flatMap fun ⟨v, hv⟩ =>
          (Explore.untried (triesOf c (scope v hv).1 v) v).map fun (k, fs) =>
            (⟨_, LineOf.valuesMissing (scope v hv).1.explorePlace name v.name k
              (fs.map fun (path, l) => (path, l.name))⟩ : AnyLine)
        unless missing.isEmpty do throw missing
        return ⟨c, m.toNat, scope, Ir.ModelV.resourceLimit_pos (Ir.ModelV.floors_of_illegal hm),
          built.attach.zipIdx.map fun (⟨⟨⟨v, hv⟩, s⟩, hx⟩, place) =>
            let e := s.passed (List.all_eq_true.1 hg _ hx)
            ⟨v, place, hv, bounds v hv, s.lf, s.L, s.L_eq, e.1.senv,
              encodes_of_gaps _ _ _ _ _ _ (gapsFast_nil (e.1.gaps_eq ▸ e.2)),
              List.all_eq_true.1 hi _ hx, inputsFit s.L s.lf, rfl⟩⟩
      else
        throw (built.filterMap fun ⟨⟨v, hv⟩, s⟩ =>
          if initFits s.L s.lf then none
          else some ⟨_, LineOf.initialBounds (scope v hv).1.boundsPlace name v.name⟩)
    else
      have hmr : ∀ sc ∈ m.scopes, ∀ x ∈ sc.except, x.of.Reach c.P :=
        hP ▸ Ir.Reach_dsl.1 (Ir.Reach_tuple.1 (Ir.Reach_fn.1 (Ir.Program.reach p) () trivial)).2.1
      throw (gapLines c name built (fun v hv => (scope v hv).1.boundsPlace) fun v hv => boundsAt_reach (scope v hv).2
        (hmr _ (Ir.ModelV.scopeFor_mem (found v hv).2)))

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
  else throw ((tried.flatMap fun | .error lines => lines | .ok _ => []).eraseDupsBy fun a b =>
    (a.1.line a.2).1.print == (b.1.line b.2).1.print)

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
