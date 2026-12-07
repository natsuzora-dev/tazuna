import Tazuna.Cli.Run

namespace Tazuna.Cli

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

/-- Where a gap is, as a line names it: the input kind's step, the response at it, the commute place's two own kinds,
or search's run from the initial state. -/
def gapPlace (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) {L : Layout} {n : Nat} :
    GapAt L v n → String
  | .step inp | .run (some inp) => (inp.step (answerStep (shapes v)) src).text
  | .response r inp => s!"response {r} at {(inp.step (answerStep (shapes v)) src).text}"
  | .commute k1 k2 =>
    let owns := L.ownsOf v.event
    s!"commute {ownPairKey (ownName owns owns[k1]) (ownName owns owns[k2])}"
  | .run none => "the initial state"
where
  src (i : Fin v.subscriptions.length) : String :=
    (v.subscriptions.get i).source.get ((c.checked v hv).sourced _ (List.get_mem _ _))

/-- No gap of a checked service is a layout gap: the layout of `Layout.ofService` holds every type its encodings look
up (`stepAsk_ofService` and the other `_ofService` theorems), so each gap is a construct the encoding has no terms for. -/
theorem gapsAt_reported (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) (b : BoundsV v.records) :
    ∀ p ∈ gapsAt c hv b, p.2.isLayout = false := by
  intro p hp
  simp only [gapsAt, gaps, List.mem_append, List.mem_flatMap, List.mem_filterMap] at hp
  rcases hp with (⟨inp, hinp, hk⟩ | ⟨k, -, hk⟩) | hr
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
  · unfold pairGap at hk
    split at hk
    · cases hk
    · split at hk
      · rename_i r hr; cases hk; exact sound_error (commuteQuestions_ofService hv _ _ _) hr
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

structure CheckedModel where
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

def CheckedModel.bounds (cm : CheckedModel) (v : Ir.ServiceV) (hv : v ∈ cm.checked.spec.services) :
    Ir.BoundsV v.records :=
  (cm.scope v hv).boundsOf v

def CheckedModel.services (cm : CheckedModel) : List (CheckedService cm.checked) :=
  cm.checked.spec.services.attach.map fun ⟨v, hv⟩ =>
    ⟨v, hv, cm.bounds v hv, senvAt cm.checked hv (cm.bounds v hv), cm.encodes v hv, cm.inits v hv⟩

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
    let scope : ∀ v ∈ c.spec.services, ScopeV := fun v hv => (m.scopeOf v).get (hscope v (hc ▸ hv))
    let bounds : ∀ v ∈ c.spec.services, BoundsV v.records := fun v hv => (scope v hv).boundsOf v
    if hg : c.spec.services.attach.all (fun ⟨v, hv⟩ => (gapsAt c hv (bounds v hv)).isEmpty) = true then
      if hi : c.spec.services.attach.all (fun ⟨v, hv⟩ => initFits (Layout.ofService v (bounds v hv)) v) = true then
        return some ⟨c, m, scope, Ir.ModelV.floors_of_illegal hm,
          fun v hv => encodes_of_gaps _ _ _ _ _ _ (gapsAt_nil c bounds hg v hv),
          fun v hv => List.all_eq_true.1 hi ⟨v, hv⟩ (List.mem_attach _ _)⟩
      else
        for ⟨v, hv⟩ in c.spec.services.attach do
          unless initFits (Layout.ofService v (bounds v hv)) v do
            printLine (.illegal .bounds) [(.message, Json.str
              s!"model {name}(): {v.name}: the initial state is past the written bounds")]
        return none
    else
      for (k, message) in gapLines c s!"model {name}(): " bounds do
        printLine k [(.message, Json.str message)]
      return none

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
