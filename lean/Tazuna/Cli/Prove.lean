import Tazuna.Cli.Check
import Tazuna.Cli.Command
import Tazuna.Cli.Pool
import Tazuna.Trace.Run
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Dead
import Tazuna.Smt.RespStepThm
import Tazuna.Ir.Content
import Tazuna.Ir.SurfaceThm
import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.ResponseVerdict
import Tazuna.Semantics.FaultCover
import Tazuna.Cli.ProveRead

namespace Tazuna.Cli

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

abbrev Show := StateM Bind

-- A report shows a value without a wire form (an outside id whose name another id has) as null.
def wireOf (t : Ty) (x : t.den0) : Show CanonicalWire := do
  let ns := (← get).bind (idsOf t x)
  set ns
  pure (match h : Trace.enc ns.idName t x with
    | some w => ⟨w, enc_canonical ns.idName t x w h⟩
    | none => .null)

theorem mapM_keys {σ α γ : Type} (key : α → String) (f : α → StateM σ (String × γ))
    (hf : ∀ a s, ((f a).run s).1.1 = key a) : ∀ (xs : List α) (s : σ), ((xs.mapM f).run s).1.map (·.1) = xs.map key
  | [], _ => rfl
  | x :: xs, s => by
    have := mapM_keys key f hf xs ((f x).run s).2
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, List.map_cons] at this ⊢
    rw [← hf x s, ← this]; rfl

def machineWire {r e : Ty} (x : (m : MachineV r e) × Instances m) : Show (String × CanonicalWire) := do
  let is ← x.2.1.mapM fun i => do
    pure (CanonicalWire.obj [("key", ← wireOf x.1.key i.key), ("state", ← wireOf x.1.state i.state)] (by simp))
  pure (x.1.name, .arr is)

/-- The machines' instances keyed by machine, whose names the service gives once each (`Checked.machineNames`). -/
def machinesWire {v : ServiceV} (hm : (v.machines.map (·.name)).Nodup) (ms : Machines v.machines) : Show CanonicalWire :=
  fun st => match h : (ms.toSigma.mapM machineWire).run st with
    | (kvs, st') => (CanonicalWire.obj kvs (by
        have := mapM_keys (fun x => x.1.name) machineWire (fun _ _ => rfl) ms.toSigma st
        rw [h] at this
        rw [this]
        have := congrArg (List.map (·.name)) (PerMachine.toSigma_fst ms)
        simp only [List.map_map, Function.comp_def] at this
        rw [this]
        exact hm), st')

def stateWire {v : ServiceV} (hm : (v.machines.map (·.name)).Nodup) (s : State v) : Show CanonicalWire := do
  let records ← wireOf v.records s.records
  let machines ← machinesWire hm s.machines
  let pending ← s.pending.mapM fun p => do
    pure (CanonicalWire.obj [("id", .num p.id), ("external", .str p.external), ("name", .str p.request.name),
      ("input", ← wireOf p.request.input p.request.value)] (by simp))
  pure (CanonicalWire.obj [("records", records), ("machines", machines), ("pending", .arr pending),
    ("now", .num s.now), ("fresh", .num s.fresh), ("nextId", .num s.nextId)] (by simp))

def inputWire {v : ServiceV} : Input v → Show CanonicalWire
  | .command i caller input => do
    let x := v.commands.get i
    pure (CanonicalWire.obj [("command", .str x.name), ("caller", ← wireOf v.caller caller),
      ("input", ← wireOf x.input input)] (by simp))
  | .query i caller input => do
    let q := v.queries.get i
    pure (CanonicalWire.obj [("query", .str q.name), ("caller", ← wireOf v.caller caller),
      ("input", ← wireOf q.input input)] (by simp))
  | .answer to ⟨t, value⟩ => do pure (CanonicalWire.obj [("answer", .num to), ("value", ← wireOf t value)] (by simp))
  | .event i value => do
    let x := v.subscriptions.get i
    pure (CanonicalWire.obj [("event", .str x.name), ("value", ← wireOf x.event value)] (by simp))
  | .clock time none => pure (CanonicalWire.obj [("clock", .num time)] (by simp))
  | .clock time (some t) => do
    let m := v.machines.get t.machine
    pure (CanonicalWire.obj [("clock", .num time), ("machine", .str m.name), ("key", ← wireOf m.key t.key)]
      (by simp))

/-- A question about one input kind's step of the service `v`: about the step alone, or about one target, a response
by its place in `v.responses`. -/
inductive KindQuestion (v : ServiceV) where
  | bounds
  | fault (g : FaultTarget)
  | responseBounds (j : Fin v.responses.length)
  | response (j : Fin v.responses.length)
deriving DecidableEq

def KindQuestion.ofTarget {v : ServiceV} : Option FaultTarget → KindQuestion v
  | some g => .fault g
  | none => .bounds

/-- What a target's lines read of the service `v` for it: a response target's response, by its place in
`v.responses`. -/
@[reducible] def Target.Objects (v : ServiceV) : Target → Type
  | .response n => {j : Fin v.responses.length // v.responses[j].name = n}
  | _ => Unit

/-- A target of the service `v` with what its lines read of `v` for it. -/
structure Aimed (v : ServiceV) where
  target : Target
  objects : target.Objects v

/-- The head of a line on the target, keyed `only`: a response's carries the response's time limit. -/
def Aimed.aim {v : ServiceV} (a : Aimed v) (only : String) : LineOf.Aim :=
  match a with
  | ⟨.response n, ⟨j, _⟩⟩ => ⟨v.name, .response n, v.responses[j].within, only⟩
  | ⟨t, _⟩ => ⟨v.name, t, 0, only⟩

theorem Aimed.aim_target {v : ServiceV} (a : Aimed v) (only : String) : (a.aim only).target = a.target := by
  rcases a with ⟨_ | _ | _ | _, _⟩ <;> rfl

def Aimed.ofResponse {v : ServiceV} (j : Fin v.responses.length) : Aimed v := ⟨.response v.responses[j].name, ⟨j, rfl⟩⟩

def lineKey (service : String) (target : Target) : Option String → String
  | some step => s!"{targetKey service target}/{step}"
  | none => targetKey service target

def Options.keeps (o : Options) (service : String) (target : Target) (step : Option String) : Bool :=
  match o.only with
  | some p => p.isPrefixOf (lineKey service target step)
  | none => true

/-- What `--only` keeps of the service: a key that is a prefix of a target's key is a prefix of each of its lines'. -/
def Options.keeping (o : Options) (service : String) : Only :=
  ⟨o.keeps service, fun t x h => by
    unfold Options.keeps at h ⊢
    cases hp : o.only with
    | none => rfl
    | some p =>
      rw [hp] at h
      simp only [lineKey, String.isPrefixOf, String.startsWith_string_iff] at h ⊢
      refine h.trans ?_
      rw [String.toList_append, String.toList_append, List.append_assoc]
      exact List.prefix_append _ _⟩

/-- Whether `--only` keeps the line on the target `t` at the input kind `K`, whose only field prints this key. -/
def Only.at (o : Only) (t : Target) (K : InputKind) : Bool := o.keeps t (some K.text)

/-- A target of the service `v` that prove judges by input kinds' lines, or a pair of input kinds, which it leaves to
explore. -/
inductive Other (v : ServiceV) where
  | fault (g : FaultTarget)
  | response (j : Fin v.responses.length)
  | pair (first second : InputKind)

def Other.aimed {v : ServiceV} : Other v → Aimed v
  | .fault g => ⟨.fault g, ()⟩
  | .response j => .ofResponse j
  | .pair a b => ⟨.pair a b, ()⟩

/-- The target question each input kind has a line on: a fault or response target's. -/
def Other.question? {v : ServiceV} : Other v → Option (KindQuestion v)
  | .fault g => some (.fault g)
  | .response j => some (.response j)
  | .pair .. => none

structure ServiceItems (c : CheckedSpec) (sv : CheckedService c) where
  /-- The fault, response and pair targets; the behavior targets are `asked.behaviors`. -/
  others : List (Other sv.v)
  /-- Every target a fault of the service can break is one of them (`faultTargets_cover_runnable`). -/
  faults : ∀ g ∈ faultTargetsOf sv.v, .fault g ∈ others
  firing : List Assumed
  o : Only
  asked : ServiceAsked sv

/-- The service's targets: the behavior targets, then the others. -/
def ServiceItems.targets {c : CheckedSpec} {sv : CheckedService c} (sc : ServiceItems c sv) : List (Aimed sv.v) :=
  sc.asked.behaviors.map (⟨.behavior ·.target, ()⟩) ++ sc.others.map (·.aimed)

/-- The target questions of the fault and response targets. -/
def ServiceItems.questions {c : CheckedSpec} {sv : CheckedService c} (sc : ServiceItems c sv) :
    List (KindQuestion sv.v) :=
  sc.others.filterMap (·.question?)

section
variable (solver : Solver) (c : CheckedSpec) (v : ServiceV)

def lineAnswerOf {α : Type} (sat : List (Nat × Val) → Except String (LineAnswer α)) :
    Smt.Answer → Except String (LineAnswer α)
  | .unsat => .ok .unsat
  | .sat vs => sat vs
  | .satNoLeanValue => .ok (.undecided (.unreadModel s!"a solver model {noLeanValue}"))
  | .solverUnknown cause => .ok (.undecided (.unknown cause))
  | .failed out => .error (solverFailed out)

-- No e2e case gets a model Lean cannot read (`KindInfo.e2e`); smt-check's surrogate check gets one from z3, and this is
-- the line answer prove makes of it.
#guard match lineAnswerOf (α := Unit) (fun _ => .ok .unsat) .satNoLeanValue with
  | .ok (.undecided (.unreadModel g)) => g == s!"a solver model {noLeanValue}"
  | _ => false

def stepCex [Runnable v] (chk : Checked c.P v) (s : State v) (hinv : PendingInv c.P s) (x : Input v) : Show LineOf.Cex := do
  let r := step v s x
  let st ← stateWire chk.machineNames s
  let inp ← inputWire x
  let aft : r.outcome.settles = true → CanonicalWire ← match hs : Step.settled s x with
    | some a => (fun w _ => w) <$> stateWire chk.machineNames a.state
    | none => pure fun h => absurd (settled_of_settles s x h) (by simp [hs])
  let o := outLines v (← get) x none r (step_writes chk hinv x none nofun)
  set o.1
  let outs := o.2.attach.map fun l => ⟨l.1.toWire, l.1.toWire_canonical (outLines_canonical v _ x none r _ l.1 l.2)⟩
  pure { state := st, input := inp, outcome := r.outcome, after := aft, out := outs }

/-- Why Lean's evaluation rejects a counterexample a solver model gives to a fault target's question: its state breaks
an invariant, or its step does not end in a fault the target names. -/
def ctiRejected [Runnable v] (g : FaultTarget) (s : State v) (x : Input v) : Option String :=
  if !(Step.invariants s).isEmpty then some "has a state whose invariants do not hold"
  else match (step v s x).outcome with
    | .halted (.fault f) =>
      if g.covers f then none else some s!"steps to {(Halt.fault f).summary}, which the target does not name"
    | o => some s!"steps to {o.summary}, not to a fault"

/-- A line for a solver model that Lean's evaluation rejects: it answers nothing, as a sat answer is not trusted. -/
def rejectedModel {α : Type} (why : String) : LineAnswer α :=
  .undecided (.unreadModel s!"a solver model {why}")

/-- What the answer to a step's question at `here` reads as: for a fault target's, a model's counterexample that Lean's
evaluation confirms. -/
def stepAnswer [Runnable v] (chk : Checked c.P v) (L : Layout) (senv : ServiceEnv L c.P v (shapes v)) (hc : v.caller.isData = true)
    (here : InputStep) : (q : Question L v (shapes v) senv.nT) → Smt.Answer → Except String (LineAnswer (StepShown q.target))
  | ⟨inp, none, _, _⟩ => lineAnswerOf fun vs =>
    let M := modelOf vs
    match (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L, inp.decode M L hc with
    | some _, some _ => .ok (.model ())
    -- Unreachable while the solver answers as SMT-LIB says (`questions_decode`).
    | _, _ => .error s!"a model of {here.text} does not decode"
  | ⟨inp, some g, _, _⟩ => lineAnswerOf fun vs =>
    let M := modelOf vs
    match hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L, inp.decode M L hc with
    | some s, some x => match ctiRejected v g s x with
      | some why => .ok (rejectedModel why)
      | none => .ok (.model ((stepCex c v chk s (decode_inv chk.reach hS) x).run' {}))
    | _, _ => .error s!"a model of {here.text} does not decode"

/-- What the answer to the response's target question at `here` reads as. -/
def respAnswer [Runnable v] (chk : Checked c.P v) (L : Layout) (senv : ServiceEnv L c.P v (shapes v)) (hc : v.caller.isData = true)
    (resp : ResponseV v.records v.event) (here : InputStep) (inp : SymInput L v (shapes v) senv.nT) :
    Smt.Answer → Except String (LineAnswer RespShown) :=
  lineAnswerOf fun vs =>
    let M := modelOf vs
    match hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L, inp.decode M L hc,
        decodeV L v.event (M.vars (trigVar inp)) with
    | some s, some x, some tr =>
      let tr := Ty.down _ v.event_data tr
      let shown : Show (LineOf.Cex × CanonicalWire) := do
        let cex ← stepCex c v chk s (decode_inv chk.reach hS) x
        let trw ← wireOf v.event tr
        pure (cex, trw)
      let (cex, trigger) := shown.run' {}
      match resp.breaks s x tr with
      | [] => .ok (rejectedModel "breaks no part of the response")
      | bs => .ok (.model (cex, if bs.any (·.waiting) then some trigger else none, bs))
    | _, _, _ => .error s!"a model of {here.text} does not decode"

theorem map_mapIdx_attach {α β : Type} (l : List α) (f : Nat → {x // x ∈ l} → β) (g : β → α)
    (h : ∀ i x, g (f i x) = x.1) : (l.attach.mapIdx f).map g = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx, h]

/-- Each prove step and its fault questions, in the steps' order. -/
def kindsOf (sv : CheckedService c) : List (KindAsked sv) :=
  (proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)).attach.mapIdx fun k ⟨inp, hinp⟩ =>
    let step := (inp.step? (answerStep (shapes sv.v)) sv.source).get (step?_of_proveInputs hinp)
    { inp, mem := hinp, index := k, step, place := inp.place (answerStep (shapes sv.v)) sv.source,
      ask := okOf _ (sv.encodes.asks inp (proveInputs_sub hinp)),
      qs := okOf _ (let ⟨_, ha⟩ := sv.encodes.asks inp (proveInputs_sub hinp); ⟨_, by unfold questions; rw [ha]; rfl⟩) }

theorem kindsOf_inputs (sv : CheckedService c) :
    (kindsOf c sv).map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v) :=
  map_mapIdx_attach _ _ _ fun _ _ => rfl

/-- One response's questions at each input kind whose step encodes. -/
def respKinds (sv : CheckedService c) (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v))
    (resp : ResponseV sv.v.records sv.v.event) (hr : resp ∈ sv.v.responses) : RespKinds sv :=
  { resp,
    asks := kas.map fun ka =>
      { inp := ka.inp, index := ka.index, step := ka.step, place := ka.place,
        qs := let ⟨a, ha⟩ := ka.ask
          let ⟨p, hp⟩ := okOf _ (sv.encodes.resps resp hr ka.inp ka.mem a ha)
          ⟨p, a, ha, hp⟩ },
    inputs := by rw [List.map_map]; exact hk }

/-- Each response's questions, in the responses' order. -/
def respsOf (sv : CheckedService c) (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)) :
    {rks : List (RespKinds sv) // rks.map (·.resp) = sv.v.responses} :=
  ⟨sv.v.responses.attach.map fun ⟨resp, hr⟩ => respKinds c sv kas hk resp hr, by
    rw [List.map_map]; exact (List.map_congr_left fun ⟨_, _⟩ _ => rfl).trans (List.attach_map_subtype_val _)⟩

abbrev StepAsked (sv : CheckedService c) : Type :=
  (inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT) × String × {a // stepAsk sv.L c.P sv.v sv.senv sv.coded inp = .ok a}

/-- Every kind's step ask. -/
def asksAll {sv : CheckedService c} (kas : List (KindAsked sv)) :
    {xs : List (StepAsked c sv) // xs.map (·.1) = kas.map (·.inp)} :=
  ⟨kas.map fun ka => ⟨ka.inp, ka.place, ka.ask⟩, by simp⟩

/-- Each behavior target with its dead questions, but a query's target's, which only a query's answer shows. No target is an own-only command's caller refusal (`byOwn_of_targets`). -/
def showsOf (sv : CheckedService c) (o : Only) (behaviors : List BehaviorTarget)
    (hown : ∀ g ∈ behaviors, g.byOwn sv.v = false) (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)) :
    List (BehaviorAsked sv) :=
  let ⟨xs, h⟩ := asksAll c kas
  behaviors.attach.map fun ⟨g, hg⟩ =>
    if hq : g.byQuery sv.v = false then
      if o.keeps (.behavior g) none then .asked ⟨g, hq, hown g hg, xs, h.trans hk⟩
      else .unasked g
    else .unasked g

def serviceItems (sv : CheckedService c) (o : Only) : ServiceItems c sv :=
  let v := sv.v
  let rules := ruleNamesOf v
  let behaviors := dedupBy (· == ·) (Tazuna.Ir.targets v rules)
  let kinds := kindsOf c sv
  let resps := respsOf c sv kinds (kindsOf_inputs c sv)
  let asked : ServiceAsked sv :=
    { kinds, inputs := kindsOf_inputs c sv, resps := resps.1, resps_resp := resps.2,
      behaviors := showsOf c sv o behaviors (fun _ hg => byOwn_of_targets (c.checked v sv.mem).requests
        ((mem_dedupBy (fun _ _ => beq_iff_eq) _ _).1 hg)) kinds (kindsOf_inputs c sv) }
  let named : List FaultTarget := kinds.foldl (fun acc ka =>
    ka.qs.1.1.foldl (fun acc g => if acc.contains g then acc else acc ++ [g]) acc) []
  let declared := faultTargetsOf v
  let faults := declared ++ named.filter (!declared.contains ·)
  let others : List (Other v) := faults.map .fault ++ (List.finRange v.responses.length).map .response ++
    (inputPairs v).map fun (a, b) => .pair a b
  { others, o, asked
    faults := fun _ hg => List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hg)))
    firing := v.timerAssumptions }
end

/-- The prove steps that take inputs of the kind `K`: those whose `unsplitKind` is `K`'s, so each variant's line rests
on every step of the command, query, answer or event. -/
abbrev Answered.Takes (r : Answered) (K : InputKind) (inp : SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT) :
    Prop :=
  inp ∈ r.Kinds ∧ inp.unsplitKind = some K.unsplit

/-- How far an input kind's line on a target holds: at any depth, or within the bounds. -/
inductive KindHolds where
  | proved
  | withinBounds

/-- The facts the theorem of an input kind's line on a target rests on: the line's verdict at every step that takes
inputs of the kind (`Answered.Takes`). -/
def Answered.KindBacked (r : Answered) (K : InputKind) : KindQuestion r.sv.v → KindHolds → Prop
  | .fault g, .proved => inputsFit r.sv.L r.sv.v = true ∧
    (∀ i ∈ r.Kinds, BoundLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded False i) ∧
    ∀ inp, r.Takes K inp → FaultLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded g False inp
  | .fault g, .withinBounds =>
    ∀ F, F → ∀ inp, r.Takes K inp → FaultLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded g F inp
  | .response j, .proved => inputsFit r.sv.L r.sv.v = true ∧
    (∀ i ∈ r.Kinds, BoundLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded False i) ∧
    ∀ inp, r.Takes K inp → RespLine r.sv.L r.c.P r.sv.senv r.sv.coded r.sv.v.responses[j] inp ∧
      RespBoundUnsat r.sv.L r.c.P r.sv.senv r.sv.coded r.sv.v.responses[j] inp
  | .response j, .withinBounds =>
    ∀ inp, r.Takes K inp → RespLine r.sv.L r.c.P r.sv.senv r.sv.coded r.sv.v.responses[j] inp
  | _, _ => False

section
variable {r : Answered}

/-- An input of the kind `K` that a prove step takes is one of the steps `K`'s line rests on. -/
theorem Answered.takes_of {K : InputKind} {s : State r.sv.v} {x : Input r.sv.v} (hk : inputKind r.sv.v s x = some K)
    {inp : SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT} (hm : inp ∈ r.Kinds) (hof : inp.OfKind (s.front x) x) :
    r.Takes K inp :=
  ⟨hm, ofKind_unsplit hm hof ((inputKind_front s x).trans hk)⟩

theorem Answered.faultLine_proved {K : InputKind} {g : FaultTarget} (h : r.KindBacked K (.fault g) .proved) (f : Fault)
    (hf : g.covers f = true) (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ lineAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) :
    Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1 ∧
      ∀ x, r.sv.L.written.input x = true → inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K →
        (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) := by
  obtain ⟨hin, hb, hq⟩ := h
  have hinit := r.sv.initHolds
  have chk := r.c.checked r.sv.v r.sv.mem
  have hvalid := lineAssumes_valid has
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ := run_state chk (r.c.equivariant r.sv.v r.sv.mem) hinit is hvalid
  have hW := run_within chk (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hin hb hinit r.sv.init is hvalid hib
  refine ⟨hW, fun x hxb hk => ?_⟩
  rcases inputs_fit chk hin hW x hxb with hx | hu
  · obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
    rcases covered_front chk r.sv.senv hkeys hW x hivs with ⟨inp, hm, hof, hcov⟩ | hno | ⟨i, c, y, rfl, ho⟩
    · exact kind_fault chk r.sv.senv g f hf hinv hsupp hkeys hheld hW.2 x hxb inp
        ((hq inp (Answered.takes_of hk hm hof)).imp_right fun ⟨a, ha, h⟩ => ⟨a, ha, h.imp_right False.elim⟩) hcov
    · exact hno.1 f
    · rw [step_command_own _ _ _ _ ho]; nofun
  · rw [hu]; exact fun h => nomatch h

theorem Answered.faultLine_within {K : InputKind} {g : FaultTarget} (h : r.KindBacked K (.fault g) .withinBounds)
    (f : Fault) (hf : g.covers f = true) (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ lineAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is) (x : Input r.sv.v)
    (hk : inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K)
    (hfit : StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x)
    (hs : Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1)
    (hx : (inputVals r.sv.L (r.c.checked r.sv.v r.sv.mem).callerData x).isSome)
    (hxb : r.sv.L.written.input x = true) :
    (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) := by
  have hl := h
  have hinit := r.sv.initHolds
  have chk := r.c.checked r.sv.v r.sv.mem
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ :=
    run_state chk (r.c.equivariant r.sv.v r.sv.mem) hinit is (lineAssumes_valid has)
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  rcases covered_front chk r.sv.senv hkeys hs x hivs with ⟨inp, hm, hof, hcov⟩ | hno | ⟨i, c, y, rfl, ho⟩
  · exact kind_fault chk r.sv.senv g f hf hinv hsupp hkeys hheld hs.2 x hxb inp
      (hl _ hfit inp (Answered.takes_of hk hm hof)) hcov
  · exact hno.1 f
  · rw [step_command_own _ _ _ _ ho]; nofun

theorem Answered.respLine_proved {K : InputKind} {j : Fin r.sv.v.responses.length}
    (h : r.KindBacked K (.response j) .proved) (firing : List Assumed) (unproved : List Target) :
    ∀ is,
      (∀ a ∈ lineAssumes firing unproved (.response r.sv.v.responses[j].name),
        a.Holds (Step.State.init r.sv.v) is) →
      (∀ y ∈ is, r.sv.L.written.input y = true) →
      Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1 ∧
        ∀ x, r.sv.L.written.input x = true → inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K →
          r.sv.v.responses[j].Keeps (instFitsAt r.sv.L.count r.sv.v.machines)
            (fun tr => (embedV r.sv.L r.sv.v.event (Ty.up _ r.sv.v.event_data tr)).isSome)
            (run r.sv.v (Step.State.init r.sv.v) is).1 x := by
  obtain ⟨hin, hb, hq⟩ := h
  have hinit := r.sv.initHolds
  intro is has hib
  have chk := r.c.checked r.sv.v r.sv.mem
  have hvalid := lineAssumes_valid has
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ := run_state chk (r.c.equivariant r.sv.v r.sv.mem) hinit is hvalid
  have hW := run_within chk (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hin hb hinit r.sv.init is hvalid hib
  refine ⟨hW, fun x hxb hk => ?_⟩
  exact state_keeps chk r.sv.senv (fun inp hm hof => (hq inp (Answered.takes_of hk hm hof)).1) hinv hsupp hheld hkeys
    hW hxb (inputs_fit chk hin hW x hxb) (.inr fun inp hm _ => hb inp hm)
    (.inr fun inp hm hof => (hq inp (Answered.takes_of hk hm hof)).2)

theorem Answered.respLine_within {K : InputKind} {j : Fin r.sv.v.responses.length}
    (h : r.KindBacked K (.response j) .withinBounds) (firing : List Assumed) (unproved : List Target) :
    ∀ (is : List (Input r.sv.v)),
      (∀ a ∈ lineAssumes firing unproved (.response r.sv.v.responses[j].name),
        a.Holds (Step.State.init r.sv.v) is) →
      ∀ x, inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K →
      Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1 → r.sv.L.written.input x = true →
      ((inputVals r.sv.L (r.c.checked r.sv.v r.sv.mem).callerData x).isSome ∨
        step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x =
          ⟨(run r.sv.v (Step.State.init r.sv.v) is).1, .halted (.refused .unmatched), [], []⟩) →
      (StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x ∨
        ∀ inp, r.Takes K inp → BoundLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded False inp) →
      ((∀ tr, (embedV r.sv.L r.sv.v.event (Ty.up _ r.sv.v.event_data tr)).isSome →
        RespFits r.sv.L r.sv.v.responses[j] (run r.sv.v (Step.State.init r.sv.v) is).1 x tr) ∨
        ∀ inp, r.Takes K inp → RespBoundUnsat r.sv.L r.c.P r.sv.senv r.sv.coded r.sv.v.responses[j] inp) →
      r.sv.v.responses[j].Keeps (instFitsAt r.sv.L.count r.sv.v.machines)
        (fun tr => (embedV r.sv.L r.sv.v.event (Ty.up _ r.sv.v.event_data tr)).isSome)
        (run r.sv.v (Step.State.init r.sv.v) is).1 x := by
  have hq := h
  have hinit := r.sv.initHolds
  intro is has x hk hW hxb hx hfit hrf
  have chk := r.c.checked r.sv.v r.sv.mem
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ :=
    run_state chk (r.c.equivariant r.sv.v r.sv.mem) hinit is (lineAssumes_valid has)
  exact state_keeps chk r.sv.senv (fun inp hm hof => hq inp (Answered.takes_of hk hm hof)) hinv hsupp hheld hkeys hW
    hxb hx (hfit.imp_right fun h inp hm hof => h inp (Answered.takes_of hk hm hof))
    (hrf.imp_right fun h inp hm hof => h inp (Answered.takes_of hk hm hof))



end

/-- An input kind's line on a fault or response target, with the facts its theorem rests on. -/
inductive KindLine (r : Answered) (K : InputKind) (q : KindQuestion r.sv.v) where
  | proved (backed : r.Trusted → r.KindBacked K q .proved)
  | withinBounds (backed : r.Trusted → r.KindBacked K q .withinBounds)

section
variable {c : CheckedSpec} {sv : CheckedService c} {o : Only}

def KindRead.about? (kr : KindRead sv o) (g : FaultTarget) :
    ((q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × kr.Cell o q) → Option (LineAnswer LineOf.Cex)
  | ⟨⟨_, some g', _, _⟩, a⟩ => if g' = g then Kept.get? a else none
  | ⟨⟨_, none, _, _⟩, _⟩ => none

theorem KindRead.status_about (kr : KindRead sv o) {g : FaultTarget} :
    ∀ {p : (q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × kr.Cell o q}, p.1.target = some g →
      Kept.status p.2 = LineAnswer.status? (kr.about? g p)
  | ⟨⟨_, some g', _, _⟩, a⟩, h => by
    cases h
    simp only [KindRead.about?, Kept.status, ite_true]

end

/-- The first answer with a model, with the step and what the model shows. -/
def firstModel {α : Type} (as : List (InputStep × LineAnswer α)) : Option (InputStep × α) :=
  as.findSome? fun | (step, .model shown) => some (step, shown) | _ => none

/-- The first answer with no answer, with the step. -/
def firstUndecided {α : Type} (as : List (InputStep × LineAnswer α)) : Option (InputStep × LineOf.Undecided) :=
  as.findSome? fun | (step, .undecided u) => some (step, u) | _ => none

theorem unsat_of_none {α : Type} {as : List (InputStep × LineAnswer α)} (hm : firstModel as = none)
    (hu : firstUndecided as = none) : ∀ a ∈ as, a.2 = .unsat := by
  intro ⟨step, a⟩ h
  have h1 := List.findSome?_eq_none_iff.1 hm _ h
  have h2 := List.findSome?_eq_none_iff.1 hu _ h
  cases a <;> simp_all

theorem firstUndecided_of {α : Type} {as : List (InputStep × LineAnswer α)} {step : InputStep}
    {u : LineOf.Undecided} (h : (step, .undecided u) ∈ as) : (firstUndecided as).isSome := by
  cases e : firstUndecided as with
  | some _ => rfl
  | none => simpa using List.findSome?_eq_none_iff.1 e _ h

theorem firstModel_some {α : Type} {as : List (InputStep × LineAnswer α)} {step : InputStep} {x : α}
    (h : (step, .model x) ∈ as) : ∃ y, firstModel as = some y := by
  cases e : firstModel as with
  | some y => exact ⟨y, rfl⟩
  | none => simpa using List.findSome?_eq_none_iff.1 e _ h

namespace Answered
variable (r : Answered)

/-- The answers to the fault target's questions at the steps that take inputs of the kind `K`, in the steps' order. -/
def faultAnswers (K : InputKind) (g : FaultTarget) : List (InputStep × LineAnswer LineOf.Cex) :=
  r.read.kinds.flatMap fun kr =>
    if kr.inp.unsplitKind = some K.unsplit then (kr.cells.filterMap (kr.about? g)).map (kr.step, ·) else []

def respAnswers (K : InputKind) (j : Fin r.sv.v.responses.length) :
    List (InputStep × (LineAnswer Unit × LineAnswer RespShown)) :=
  (r.read.resp j).1.asks.flatMap fun rr =>
    if rr.inp.unsplitKind = some K.unsplit then (Kept.get? rr.cell).toList.map (rr.step, ·) else []

/-- The answers to the response's target questions at the steps that take inputs of the kind `K`. -/
def respTargets (K : InputKind) (j : Fin r.sv.v.responses.length) : List (InputStep × LineAnswer RespShown) :=
  (r.respAnswers K j).map fun x => (x.1, x.2.2)

variable {r}

theorem mem_faultAnswers {K : InputKind} {g : FaultTarget} {kr : KindRead r.sv r.o} (hkr : kr ∈ r.read.kinds)
    (he : kr.inp.unsplitKind = some K.unsplit) {p} (hp : p ∈ kr.cells) {a : LineAnswer LineOf.Cex}
    (ha : kr.about? g p = some a) : (kr.step, a) ∈ r.faultAnswers K g :=
  List.mem_flatMap.2 ⟨kr, hkr, by simp only [he, ↓reduceIte]; exact List.mem_map.2 ⟨a, List.mem_filterMap.2 ⟨p, hp, ha⟩, rfl⟩⟩

theorem mem_respAnswers {K : InputKind} {j : Fin r.sv.v.responses.length} {rr : RespRead r.sv r.o (r.read.resp j).1.resp}
    (hrr : rr ∈ (r.read.resp j).1.asks) (he : rr.inp.unsplitKind = some K.unsplit) {x}
    (hx : Kept.get? rr.cell = some x) : (rr.step, x) ∈ r.respAnswers K j :=
  List.mem_flatMap.2 ⟨rr, hrr, by simp only [he, ↓reduceIte, hx]; exact List.mem_singleton_self _⟩

theorem takes_asked {K : InputKind} {inp : SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT}
    (h : r.Takes K inp) : ∃ kr ∈ r.read.kinds, kr.inp = inp := by
  have := h.1
  rw [Answered.Kinds, ← r.read.inputs] at this
  exact List.mem_map.1 this

/-- Where `--only` keeps the fault target's line at `K` and its answers there are unsat, each step that takes inputs
of `K` has the target's questions unsat: prove asked each, as it keeps the target at a kind the step takes. -/
theorem targetUnsat_of {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {g : FaultTarget}
    (hk : r.o.at (.fault g) K = true) (hu : ∀ a ∈ r.faultAnswers K g, a.2 = .unsat) {kr : KindRead r.sv r.o}
    (hkr : kr ∈ r.read.kinds) (he : kr.inp.unsplitKind = some K.unsplit) : kr.targetUnsat g = true := by
  refine List.all_eq_true.2 fun p hp => ?_
  by_cases hg : p.1.target = some g
  · have hkept : kr.kept r.o p.1 = true := by
      simp only [KindAsked.kept, hg]; exact Bool.or_eq_true_iff.2 (.inr (keepsAt_of (mem_stepKinds.2 ⟨hK, he⟩) hk))
    have hs := kr.status_about hg
    cases ha : kr.about? g p with
    | none =>
      rw [ha] at hs
      exact absurd (Kept.status_skipped hs) (by simp [hkept])
    | some a =>
      have := hu (kr.step, a) (mem_faultAnswers hkr he hp ha)
      simp only at this
      simp [hs, ha, this, LineAnswer.status?, LineAnswer.status]
  · simp [hg]

end Answered

/-- The kind's line on the fault target, where `--only` keeps it and each question about the target at each step that
takes inputs of the kind is unsat: proved where every step stays within the bounds, else within the bounds. -/
def faultLine (r : Answered) (K : InputKind) (hK : K ∈ inputKinds r.sv.v) (g : FaultTarget)
    (hk : r.o.at (.fault g) K = true) (hu : ∀ a ∈ r.faultAnswers K g, a.2 = .unsat) : KindLine r K (.fault g) :=
  have unsat {inp} (h : r.Takes K inp) : ∃ kr ∈ r.read.kinds, kr.inp = inp ∧ kr.targetUnsat g = true :=
    let ⟨kr, hkr, e⟩ := Answered.takes_asked h
    ⟨kr, hkr, e, Answered.targetUnsat_of hK hk hu hkr (e ▸ h.2)⟩
  if hb : r.read.boundsUnsat = true ∧ r.fits = true then
    .proved fun t => ⟨hb.2, r.read.boundLines t hb.1 False, fun _ h =>
      let ⟨kr, hkr, e, hu⟩ := unsat h
      e ▸ KindRead.faultLine (t.1 kr hkr) hu fun _ _ _ => r.read.boundLines t hb.1 False kr.inp (e ▸ h.1)⟩
  else .withinBounds fun t _ hF _ h =>
    let ⟨kr, hkr, e, hu⟩ := unsat h
    e ▸ KindRead.faultLine (t.1 kr hkr) hu fun _ _ hq => KindAsked.boundFits hq hF

/-- Whether some kind's step, tracking the response's waiting trigger, may go past the bounds, or a question about
the response has no answer. -/
def RespKindsRead.left {c : CheckedSpec} {sv : CheckedService c} {o : Only} (rk : RespKindsRead sv o) : Bool :=
  rk.asks.any fun rr => let st := rr.status; st.bound == .sat || st.bound == .undecided || st.target == .undecided

theorem RespRead.status_of {c : CheckedSpec} {sv : CheckedService c} {o : Only} {resp : ResponseV sv.v.records sv.v.event}
    {rr : RespRead sv o resp} {b : LineAnswer Unit} {t : LineAnswer RespShown} (h : Kept.get? rr.cell = some (b, t)) :
    rr.status = ⟨b.status, t.status⟩ := by
  simp [RespRead.status, h]

/-- The kind's line on the response, where `--only` keeps it and its target question at each step that takes inputs
of the kind is unsat: proved where every step stays within the bounds and so does each of these steps tracking the
trigger, else within them. -/
def respLine (r : Answered) (K : InputKind) (hK : K ∈ inputKinds r.sv.v) (j : Fin r.sv.v.responses.length)
    (hk : r.o.at (.response r.sv.v.responses[j].name) K = true) (hu : ∀ a ∈ r.respAnswers K j, a.2.2 = .unsat) :
    KindLine r K (.response j) :=
  let rk := (r.read.resp j).1
  have hrk : rk ∈ r.read.resps := (r.read.resp j).2.1
  have hr : rk.resp = r.sv.v.responses[j] := (r.read.resp j).2.2
  have asked {inp} (h : r.Takes K inp) : ∃ rr ∈ rk.asks, rr.inp = inp ∧ rr.inp.unsplitKind = some K.unsplit := by
    have := h.1
    rw [Answered.Kinds, ← rk.inputs] at this
    obtain ⟨rr, hrr, e⟩ := List.mem_map.1 this
    exact ⟨rr, hrr, e, e ▸ h.2⟩
  have target {rr} (hrr : rr ∈ rk.asks) (he : rr.inp.unsplitKind = some K.unsplit) : rr.status.target = .unsat := by
    have hkept : rr.kept r.o = true := by
      simp only [RespAsked.kept, hr]
      exact keepsAny_of hK hk
    have hx := Kept.get?_of_true hkept rr.cell
    generalize Kept.get hkept rr.cell = x at hx
    obtain ⟨b, t⟩ := x
    have hm := Answered.mem_respAnswers hrr he hx
    rw [RespRead.status_of hx]
    have : t = .unsat := hu _ hm
    simp [this, LineAnswer.status]
  if hb : r.read.boundsUnsat = true ∧ r.fits = true ∧ rk.left = false ∧
      rk.asks.all fun rr => rr.inp.unsplitKind != some K.unsplit || rr.status.bound == .unsat then
    .proved fun t => ⟨hb.2.1, r.read.boundLines t hb.1 False, fun inp h =>
      let ⟨rr, hrr, e, he⟩ := asked h
      have hs := RespRead.reads (t.2.1 rk hrk rr hrr)
      hr ▸ e ▸ ⟨hs.1 (target hrr he), hs.2 (by
        have := List.all_eq_true.1 hb.2.2.2 rr hrr; rw [he] at this; simpa using this)⟩⟩
  else .withinBounds fun t inp h =>
    let ⟨rr, hrr, e, he⟩ := asked h
    hr ▸ e ▸ (RespRead.reads (t.2.1 rk hrk rr hrr)).1 (target hrr he)

/-- What the kind's questions on a fault or response target came to: an `open` entry, from its first step whose
question has a model, else its first step whose question has no answer; or, where every question about the target at
its steps is unsat, the kind's line, which its theorem backs. -/
inductive KindEnd (r : Answered) (K : InputKind) (q : KindQuestion r.sv.v) where
  | opened (o : LineOf.Open)
  | backed (l : KindLine r K q)

def KindEnd.open? {r : Answered} {K : InputKind} {q : KindQuestion r.sv.v} : KindEnd r K q → Option LineOf.Open
  | .opened o => some o
  | .backed _ => none

/-- The kind's end on a target question, where `--only` keeps the target at the kind. -/
def kindEnd (r : Answered) (K : {K // K ∈ inputKinds r.sv.v}) : (q : KindQuestion r.sv.v) → Option (KindEnd r K.1 q)
  | .bounds | .responseBounds _ => none
  | .fault g =>
    if hk : r.o.at (.fault g) K.1 then
      let as := r.faultAnswers K.1 g
      match hm : firstModel as with
      | some (step, cex) => some (.opened (.notInductive K.1 step cex none none))
      | none => match hd : firstUndecided as with
        | some (step, u) => some (.opened (u.atStep K.1 step))
        | none => some (.backed (faultLine r K.1 K.2 g hk (unsat_of_none hm hd)))
    else none
  | .response j =>
    if hk : r.o.at (.response r.sv.v.responses[j].name) K.1 then
      let as := r.respTargets K.1 j
      match hm : firstModel as with
      | some (step, cex, trigger, bs) => some (.opened (.notInductive K.1 step cex trigger (some bs)))
      | none => match hd : firstUndecided as with
        | some (step, u) => some (.opened (u.atStep K.1 step))
        | none => some (.backed (respLine r K.1 K.2 j hk fun a ha =>
          unsat_of_none hm hd (a.1, a.2.2) (List.mem_map.2 ⟨a, ha, rfl⟩)))
    else none

/-- Why prove did not settle the target question: each input kind's `open` entry, in the input kinds' order. -/
def Answered.opens (r : Answered) (q : KindQuestion r.sv.v) : List LineOf.Open :=
  (inputKinds r.sv.v).attach.filterMap fun K => (kindEnd r K q).bind (·.open?)

/-- Whether prove judges the target by input kinds' lines. -/
def Target.stepped : Target → Bool
  | .fault _ | .response _ => true
  | .behavior _ | .pair .. => false

/-- A non-empty list of why the stages settled nothing. -/
abbrev Opens := {os : List LineOf.Open // os ≠ []}

/-- prove's verdict on the target `t`: each kind says which targets it can be of, and a verdict a theorem gives
carries what prove read and the facts that theorem rests on, given that the answers it read are Z3's. A verdict within
the bounds says why prove did not show that every step stays within them, and one that leaves the target open says
why. -/
inductive ProveVerdict (t : Target) where
  | proved (h : t.stepped = true) (r : Answered) (backed : r.Trusted → r.Proves t)
  | withinBounds (h : t.stepped = true) (r : Answered) (backed : r.Trusted → r.ProvesWithin t) (gap : BoundsGap)
  | unproved (h : t.stepped = true) (opens : Opens)
  /-- A question about `t` has no answer, and none about `t` has a model. -/
  | undecided (h : (t matches .pair ..) = false) (opens : Opens)
  | unreachable (h : (t matches .behavior _) = true) (r : Answered) (backed : r.Trusted → r.ShowsDead t)
  | unreachableWithinBounds (h : (t matches .behavior _) = true) (r : Answered)
    (backed : r.Trusted → r.ShowsDeadWithin t) (gap : BoundsGap)
  /-- prove did not show the behavior target `t` unreachable. -/
  | notUnreachable (h : (t matches .behavior _) = true)

/-- The stage that judges the target after prove. A target prove judges by input kinds' lines goes on only with a
verdict that leaves it open (`Target.route_open`). -/
def Target.route : (t : Target) → Option (ProveVerdict t) → Route
  | _, some (.proved ..) | _, some (.unreachable ..) => .prove
  | _, some (.withinBounds ..) | _, some (.unreachableWithinBounds ..) => .explore
  | t, some (.unproved ..) | t, some (.undecided ..) => searched t
  | _, some (.notUnreachable _) => .search
  | .fault _, none | .response _, none => .prove
  | .behavior _, none => .search
  | .pair .., none => .explore
where
  /-- Where a target prove leaves open goes on: a run that breaks a fault or reaches a behavior is searched for, and a
  response's or a pair's verdict is explore's. -/
  searched : Target → Route
    | .fault _ | .behavior _ => .search
    | .response _ | .pair .. => .explore

/-- Whether prove's verdict leaves the target open: all but a verdict at any depth, within the bounds included, whose
later lines speak within them too. -/
def ProveVerdict.open {t : Target} : ProveVerdict t → Bool
  | .proved .. | .unreachable .. => false
  | _ => true

theorem Target.route_open {t : Target} {v : Option (ProveVerdict t)} (hs : t.stepped = true) (h : t.route v ≠ .prove) :
    ∃ p, v = some p ∧ p.open = true := by
  cases t <;> simp [Target.stepped] at hs <;> rcases v with _ | p <;> simp [Target.route] at h ⊢ <;>
    cases p <;> simp_all [ProveVerdict.open]

/-- Only a target a fault breaks and a behavior target go on to search. -/
theorem Target.route_search {t : Target} {v : Option (ProveVerdict t)} (h : t.route v = .search) :
    (∀ n, t ≠ .response n) ∧ ∀ a b, t ≠ .pair a b := by
  cases t with
  | fault _ | behavior _ => simp
  | response _ | pair _ _ =>
    exfalso
    rcases v with _ | p
    · simp [Target.route] at h
    · cases p with
      | notUnreachable hb | unreachable hb _ _ | unreachableWithinBounds hb _ _ _ => cases hb
      | _ => simp [Target.route, Target.route.searched] at h

/-- prove's verdict on `t` with the assumptions its verdict at any depth or within the bounds rests on: a property's
the invariants it took and the timers' firing, an output kind's the runs that fault nowhere. -/
structure ProveEnd (t : Target) where
  verdict : ProveVerdict t
  assumes : List Assumed

def ProveEnd.of {t : Target} (firing : List Assumed) (unproved : List Target) (v : ProveVerdict t) : ProveEnd t :=
  ⟨v, if t.stepped then lineAssumes firing unproved t else deadAssumes firing⟩

/-- What explore or search gave a target: a run it found, with the fault its last step ends in for a target a fault
breaks; the range it looked in and found none; or, for search, a question with no answer. -/
inductive Later (t : Target) where
  | met (by_ : LineOf.Finder) (trace : String) (steps : Nat) (fault : t.MetFault)
  | looked (l : LineOf.Looked)
  | opened (o : LineOf.Open)

def Later.looked? {t : Target} : Later t → Option LineOf.Looked
  | .looked l => some l
  | _ => none

def Later.opened? {t : Target} : Later t → Option LineOf.Open
  | .opened o => some o
  | _ => none

/-- What prove left a target that explore judges: a verdict that does not settle it, or nothing, as prove judges no
pair. -/
inductive Prior (t : Target) where
  | judged (p : ProveEnd t) (h : t.route (some p.verdict) ≠ .prove)
  | pair (h : (t matches .pair ..) = true)

/-- Where a target is in the stage flow of docs/guarantees.md ("Three stages answer one question per target"): the
stage that ended it or the one that judges it next, with what the stages before gave it. -/
inductive Flow (t : Target) where
  /-- `--only` leaves the target out, so no stage judges it. -/
  | omitted
  /-- prove's verdict settles the target. -/
  | settled (p : ProveEnd t) (h : t.route (some p.verdict) = .prove)
  /-- explore judges the target next. -/
  | toExplore (prior : Prior t)
  /-- explore's result ends the target. -/
  | explored (prior : Prior t) (e : Later t)
  /-- explore met no run of the target, which search judges next. -/
  | toSearch (p : ProveEnd t) (h : t.route (some p.verdict) = .search) (e : Later t)
  /-- search's result ends the target. -/
  | searched (p : ProveEnd t) (e s : Later t)

def Prior.prove? {t : Target} : Prior t → Option (ProveEnd t)
  | .judged p _ => some p
  | .pair _ => none

def Flow.prove? {t : Target} : Flow t → Option (ProveEnd t)
  | .omitted => none
  | .settled p _ | .toSearch p .. | .searched p .. => some p
  | .toExplore prior | .explored prior _ => prior.prove?

/-- What explore and search gave the target, in their order. -/
def Flow.later {t : Target} : Flow t → List (Later t)
  | .omitted | .settled .. | .toExplore _ => []
  | .explored _ e | .toSearch _ _ e => [e]
  | .searched _ e s => [e, s]

/-- Where prove's verdict on a target `--only` keeps puts it: settled, or on to explore. -/
def Flow.ofEnd {t : Target} (p : ProveEnd t) : Flow t :=
  if h : t.route (some p.verdict) = .prove then .settled p h else .toExplore (.judged p h)

/-- A target the stages judge, with where it is in their flow. -/
structure TargetRun (v : ServiceV) extends Aimed v where
  flow : Flow target

/-- One service's targets as the stages judge them. -/
structure ServiceRun (c : CheckedSpec) where
  sv : CheckedService c
  targets : List (TargetRun sv.v)

structure Run where
  cm : CheckedModel
  name : String
  /-- The IR the run loaded, whose printed text keys the answer cache (`programKey`). -/
  ir : Trace.Wire
  opts : Options
  solver : Solver
  /-- The last stage the command runs: prove's own, explore's, or search's. -/
  stages : Route

def Run.rm (r : Run) : RunModel := ⟨r.name, r.cm.model⟩

structure Proven (c : CheckedSpec) where
  services : List (ServiceRun c)
  /-- Every target a fault of a service can break is one of its targets. -/
  faults : ∀ sr ∈ services, ∀ g ∈ faultTargetsOf sr.sv.v, ∃ t ∈ sr.targets, t.target = .fault g
  inputs : List String

/-- The part of the answer cache's key that names the program: the IR's printed text, which no two programs share, so
two programs never share a cached answer. -/
def programKey (ir : Trace.Wire) : { s : String // ∀ {j j' : Trace.Wire} {p p' : Surface.Program},
    Surface.readProgram j = .ok p → Surface.readProgram j' = .ok p' → j.print = s → j'.print = s → p = p' } :=
  ⟨ir.print, fun h h' e e' => Surface.readProgram_print_inj h h' (e.trans e'.symm)⟩

theorem faultVerdict_skipped {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .skipped) : .skipped ∈ meetingStatuses g ks := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hs; simpa using hs
  split at h <;> cases h

theorem faultVerdict_undecided {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .undecided) : .sat ∉ meetingStatuses g ks ∧ .undecided ∈ meetingStatuses g ks := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i hs hu; exact ⟨by simpa using hs, by simpa using hu⟩
  split at h
  · cases h
  split at h <;> cases h

theorem faultVerdict_unproved {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .unproved) : .sat ∈ meetingStatuses g ks := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · rename_i hs; simpa using hs
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h

theorem responseVerdict_skipped {rs : List RespStatus} {fits : Bool} {ks : List KindStatus}
    (h : responseVerdict rs fits ks = .skipped) : ∃ st ∈ rs, st.target = .skipped := by
  unfold responseVerdict at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hs; simpa using hs
  split at h <;> cases h

theorem responseVerdict_undecided {rs : List RespStatus} {fits : Bool} {ks : List KindStatus}
    (h : responseVerdict rs fits ks = .undecided) :
    (∀ st ∈ rs, st.target ≠ .sat) ∧ ∃ st ∈ rs, st.target = .undecided := by
  unfold responseVerdict at h
  split at h
  · cases h
  split at h
  · rename_i hs hu; exact ⟨by simpa using hs, by simpa using hu⟩
  split at h
  · cases h
  split at h <;> cases h

theorem responseVerdict_unproved {rs : List RespStatus} {fits : Bool} {ks : List KindStatus}
    (h : responseVerdict rs fits ks = .unproved) : ∃ st ∈ rs, st.target = .sat := by
  unfold responseVerdict at h
  split at h
  · rename_i hs; simpa using hs
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h

namespace Answered
variable (r : Answered)

/-- What the fault target's questions at every step came to together. -/
abbrev faultStatus (g : FaultTarget) : FaultVerdict := faultVerdict g r.fits (r.read.statuses.map (·.2))

/-- What the response's questions at every step came to together. -/
abbrev respStatus (j : Fin r.sv.v.responses.length) : ResponseVerdict :=
  responseVerdict (((r.read.resp j).1.asks.map fun rr => (rr.inp, rr.status)).map (·.2)) r.fits
    (r.read.statuses.map (·.2))

/-- Why prove did not show that every step stays within the bounds: an input type past them or a step the solver
found past them, else a bound question with no answer. -/
def gap : BoundsGap :=
  if !r.fits || r.read.statuses.any (·.2.bound == .sat) then .pastBounds else .noAnswer

/-- Why prove did not show that every step, tracking the response's waiting trigger, stays within the bounds. -/
def respGap (j : Fin r.sv.v.responses.length) : BoundsGap :=
  if r.gap == .pastBounds || (r.read.resp j).1.asks.any (·.status.bound == .sat) then .pastBounds else .noAnswer

variable {r}

theorem of_meeting {g : FaultTarget} {st : Status} (h : st ∈ meetingStatuses g (r.read.statuses.map (·.2))) :
    ∃ kr ∈ r.read.kinds, ∃ p ∈ kr.cells, p.1.target = some g ∧ Kept.status p.2 = st := by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
  simp only [ServiceRead.statuses, List.map_map, List.mem_map, Function.comp_def] at hk
  obtain ⟨kr, hkr, rfl⟩ := hk
  obtain ⟨⟨g', st'⟩, hm, rfl⟩ := List.mem_map.1 h
  obtain ⟨hab, hg⟩ := List.mem_filter.1 hm
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.1 hab
  cases ht : p.1.target with
  | none => simp [ht] at he
  | some g'' =>
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [beq_iff_eq] at hg
    exact ⟨kr, hkr, p, hp, by rw [ht, hg], rfl⟩

theorem faultStatus_ne_skipped {g : FaultTarget} (hw : r.o.keeps (.fault g) none = true) :
    r.faultStatus g ≠ .skipped := fun h => by
  obtain ⟨kr, hkr, p, hp, hg, hs⟩ := of_meeting (faultVerdict_skipped h)
  have := Kept.status_skipped hs
  simp only [KindAsked.kept, hg, keepsAt_whole kr.mem hw, Bool.or_true] at this
  cases this

theorem opens_ne_nil_of {q : KindQuestion r.sv.v} {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {e : LineOf.Open}
    (h : kindEnd r ⟨K, hK⟩ q = some (.opened e)) : r.opens q ≠ [] :=
  List.ne_nil_of_mem (a := e) (List.mem_filterMap.2 ⟨⟨K, hK⟩, List.mem_attach _ _, by rw [h]; rfl⟩)

/-- A kind whose answers on the fault target hold a model or no answer has an `open` entry. -/
theorem fault_opened {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {g : FaultTarget} (hk : r.o.at (.fault g) K = true)
    (h : (firstModel (r.faultAnswers K g)).isSome ∨ (firstUndecided (r.faultAnswers K g)).isSome) :
    r.opens (.fault g) ≠ [] := by
  have : ∃ e, kindEnd r ⟨K, hK⟩ (.fault g) = some (.opened e) := by
    unfold kindEnd
    simp only [hk, dite_true]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · simp_all
  obtain ⟨e, he⟩ := this
  exact opens_ne_nil_of hK he

/-- A kind whose answers on the response hold a model or no answer has an `open` entry. -/
theorem resp_opened {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {j : Fin r.sv.v.responses.length}
    (hk : r.o.at (.response r.sv.v.responses[j].name) K = true)
    (h : (firstModel (r.respTargets K j)).isSome ∨ (firstUndecided (r.respTargets K j)).isSome) :
    r.opens (.response j) ≠ [] := by
  have : ∃ e, kindEnd r ⟨K, hK⟩ (.response j) = some (.opened e) := by
    unfold kindEnd
    simp only [hk, dite_true]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · simp_all
  obtain ⟨e, he⟩ := this
  exact opens_ne_nil_of hK he

/-- The fault target's question at some step has the status `st`, a model or no answer, so the target has an
`open` entry. -/
theorem fault_opens_of {g : FaultTarget} {st : Status} (hst : st = .sat ∨ st = .undecided)
    (h : st ∈ meetingStatuses g (r.read.statuses.map (·.2))) (hw : r.o.keeps (.fault g) none = true) :
    r.opens (.fault g) ≠ [] := by
  obtain ⟨kr, hkr, p, hp, hg, hs⟩ := of_meeting h
  obtain ⟨K, hK⟩ := stepKinds_listed kr.mem
  obtain ⟨hKl, he⟩ := mem_stepKinds.1 hK
  have hab := kr.status_about hg
  rw [hs] at hab
  obtain ⟨a, ha, hau⟩ : ∃ a, kr.about? g p = some a ∧ a.status = st := by
    cases e : kr.about? g p with
    | none => rw [e] at hab; rcases hst with rfl | rfl <;> simp [LineAnswer.status?] at hab
    | some a => rw [e] at hab; exact ⟨a, rfl, hab.symm⟩
  have hmem := mem_faultAnswers hkr he hp ha
  refine fault_opened hKl (r.o.whole _ _ hw) ?_
  cases a with
  | model x => exact .inl (by obtain ⟨y, hy⟩ := firstModel_some hmem; simp [hy])
  | undecided u => exact .inr (firstUndecided_of hmem)
  | unsat => rcases hst with rfl | rfl <;> simp [LineAnswer.status] at hau

theorem respRead_mem {j : Fin r.sv.v.responses.length} {rr : RespRead r.sv r.o (r.read.resp j).1.resp}
    (hrr : rr ∈ (r.read.resp j).1.asks) : rr.inp ∈ proveInputs r.sv.v (shapes r.sv.v) r.sv.senv.nT (stateWidth r.sv.v) := by
  rw [← (r.read.resp j).1.inputs]; exact List.mem_map.2 ⟨rr, hrr, rfl⟩

theorem respKept {j : Fin r.sv.v.responses.length} (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true)
    (rr : RespRead r.sv r.o (r.read.resp j).1.resp) : rr.kept r.o = true := by
  simp only [RespAsked.kept, (r.read.resp j).2.2]
  exact keepsAny_whole hw

theorem respStatus_ne_skipped {j : Fin r.sv.v.responses.length}
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) : r.respStatus j ≠ .skipped := fun h => by
  obtain ⟨st, hst, hs⟩ := responseVerdict_skipped h
  simp only [List.map_map, List.mem_map, Function.comp_def] at hst
  obtain ⟨rr, hrr, rfl⟩ := hst
  have hx := Kept.get?_of_true (respKept hw rr) rr.cell
  generalize Kept.get (respKept hw rr) rr.cell = x at hx
  obtain ⟨b, t⟩ := x
  rw [RespRead.status_of hx] at hs
  cases t <;> simp [LineAnswer.status] at hs

/-- The response's target question at some step has the status `st`, a model or no answer, so the response has an
`open` entry. -/
theorem resp_opens_of {j : Fin r.sv.v.responses.length} {st : RespStatus} (hst : st.target = .sat ∨ st.target = .undecided)
    (h : st ∈ (((r.read.resp j).1.asks.map fun rr => (rr.inp, rr.status)).map (·.2)))
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) : r.opens (.response j) ≠ [] := by
  simp only [List.map_map, List.mem_map, Function.comp_def] at h
  obtain ⟨rr, hrr, rfl⟩ := h
  have hx := Kept.get?_of_true (respKept hw rr) rr.cell
  generalize Kept.get (respKept hw rr) rr.cell = x at hx
  obtain ⟨b, t⟩ := x
  rw [RespRead.status_of hx] at hst
  obtain ⟨K, hK⟩ := stepKinds_listed (respRead_mem hrr)
  obtain ⟨hKl, he⟩ := mem_stepKinds.1 hK
  have hmem : (rr.step, t) ∈ r.respTargets K j := List.mem_map.2 ⟨_, mem_respAnswers hrr he hx, rfl⟩
  refine resp_opened hKl (r.o.whole _ _ hw) ?_
  cases t with
  | model x => exact .inl (by obtain ⟨y, hy⟩ := firstModel_some hmem; simp [hy])
  | undecided u => exact .inr (firstUndecided_of hmem)
  | unsat => simp [LineAnswer.status] at hst

/-- prove's verdict on a fault target `--only` keeps whole. -/
def faultEnd (g : FaultTarget) (hw : r.o.keeps (.fault g) none = true) : ProveVerdict (.fault g) :=
  match h : r.faultStatus g with
  | .proved => .proved rfl r fun t => ⟨_, r.read.read t, h⟩
  | .withinBounds => .withinBounds rfl r (fun t => ⟨_, _, r.read.read t, h⟩) r.gap
  | .unproved => .unproved rfl ⟨r.opens (.fault g), fault_opens_of (.inl rfl) (faultVerdict_unproved h) hw⟩
  | .undecided => .undecided rfl ⟨r.opens (.fault g), fault_opens_of (.inr rfl) (faultVerdict_undecided h).2 hw⟩
  | .skipped => absurd h (faultStatus_ne_skipped hw)

/-- prove's verdict on a response `--only` keeps whole. -/
def respEnd (j : Fin r.sv.v.responses.length) (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) :
    ProveVerdict (.response r.sv.v.responses[j].name) :=
  match h : r.respStatus j with
  | .proved => .proved rfl r fun t =>
    ⟨_, by rw [(r.read.resp j).2.2]; exact List.getElem_mem _, by rw [(r.read.resp j).2.2], _, _,
      r.read.read t, RespKindsRead.read t (r.read.resp j).2.1, h⟩
  | .withinBounds => .withinBounds rfl r (fun t =>
    ⟨_, by rw [(r.read.resp j).2.2]; exact List.getElem_mem _, by rw [(r.read.resp j).2.2], _, _, _,
      r.read.read t, RespKindsRead.read t (r.read.resp j).2.1, h⟩) (r.respGap j)
  | .unproved => .unproved rfl ⟨r.opens (.response j), by
    obtain ⟨_, hm, hs⟩ := responseVerdict_unproved h
    exact resp_opens_of (.inl hs) hm hw⟩
  | .undecided => .undecided rfl ⟨r.opens (.response j), by
    obtain ⟨_, _, hm, hs⟩ := responseVerdict_undecided h
    exact resp_opens_of (.inr hs) hm hw⟩
  | .skipped => absurd h (respStatus_ne_skipped hw)

end Answered

section
variable {c : CheckedSpec} {sv : CheckedService c} (sc : ServiceItems c sv)

/-- The targets prove does not show to hold, proved or within the bounds, from the answers it read. -/
def ServiceItems.unproved (sr : ServiceRead sv sc.o) : List Target :=
  let holds : Other sv.v → Bool
    | .fault g =>
      let st := (Answered.mk sv sc.o sr).faultStatus g
      st == .proved || st == .withinBounds
    | .response j =>
      let st := (Answered.mk sv sc.o sr).respStatus j
      st == .proved || st == .withinBounds
    | .pair .. => false
  sc.asked.behaviors.map (.behavior ·.target) ++ (sc.others.filter (!holds ·)).map (·.aimed.target)

/-- A fault, response or pair target with prove's verdict on it, where `--only` keeps it. -/
def ServiceItems.otherRun (sr : ServiceRead sv sc.o) (unproved : List Target) : Other sv.v → TargetRun sv.v
  | .fault g =>
    { toAimed := ⟨.fault g, ()⟩,
      flow := if hw : sc.o.keeps (.fault g) none then
        Flow.ofEnd <| ProveEnd.of sc.firing unproved <| (Answered.mk sv sc.o sr).faultEnd g hw
      else .omitted }
  | .response j =>
    { toAimed := .ofResponse j,
      flow := if hw : sc.o.keeps (.response sv.v.responses[j].name) none then
        Flow.ofEnd <| ProveEnd.of sc.firing unproved <| (Answered.mk sv sc.o sr).respEnd j hw
      else .omitted }
  | .pair a b =>
    { toAimed := ⟨.pair a b, ()⟩, flow := if sc.o.keeps (.pair a b) none then .toExplore (.pair rfl) else .omitted }

/-- Each behavior target's verdict: one prove asked nothing about is not shown unreachable; of one it asked about,
none of its dead questions has a model where one has no answer, which leaves it undecided, or where every one is
unsat, which shows it unreachable, and within the bounds unless every bound question is unsat too. -/
def ServiceItems.deadRuns (sr : ServiceRead sv sc.o) (unproved : List Target) : List (TargetRun sv.v) :=
  let v := sv.v
  let o := sc.o
  let deadOf : (d : BehaviorRead sv) → d ∈ sr.behaviors → ProveVerdict (.behavior d.ask.target)
    | ⟨.unasked _, ()⟩, _ => .notUnreachable rfl
    | ⟨.asked sh, a⟩, hmem =>
      let r : Answered := ⟨sv, o, sr⟩
      match a, hmem with
      | .model _, _ => .notUnreachable rfl
      | .undecided u, _ => .undecided rfl ⟨[u.whole .prove], by simp⟩
      | .unsat, hmem =>
        if hb : sr.boundsUnsat = true ∧ r.fits = true then
          .unreachable rfl r fun t =>
            ⟨sh.byQuery, sh.byOwn, hb.2, sh.showsLine (t.2.2 _ hmem) rfl (sr.boundLines t hb.1 False)⟩
        else
          .unreachableWithinBounds rfl r (fun t =>
            ⟨sh.byQuery, sh.byOwn, fun _ hF => sh.showsLine (t.2.2 _ hmem) rfl (sh.boundFits hF)⟩) r.gap
  sr.behaviors.attach.map fun ⟨d, hd⟩ =>
    { toAimed := ⟨.behavior d.ask.target, ()⟩,
      flow := if o.keeps (.behavior d.ask.target) none then
        Flow.ofEnd (ProveEnd.of sc.firing unproved (deadOf d hd)) else .omitted }

end

/-- One service's targets with prove's verdicts. -/
structure ServiceJudged (c : CheckedSpec) where
  run : ServiceRun c
  /-- Every target a fault of the service can break is one of its targets. -/
  faults : ∀ g ∈ faultTargetsOf run.sv.v, ∃ t ∈ run.targets, t.target = .fault g

/-- What one service's questions came to: its targets' verdicts, read off the answers each question holds. -/
def judgeService {c : CheckedSpec} (sv : CheckedService c) (sc : ServiceItems c sv) (sr : ServiceRead sv sc.o) :
    ServiceJudged c :=
  let unproved := sc.unproved sr
  { run := ⟨sv, sc.deadRuns sr unproved ++ sc.others.map (sc.otherRun sr unproved)⟩,
    faults := fun g hg => ⟨_, List.mem_append_right _ (List.mem_map_of_mem (sc.faults g hg)), rfl⟩ }

/-- Where a prove or search question stands in the run: by its service's place, then its step's, question's,
response's or target's. A question's direct cache key reads its place, so no two questions share one
(`QName.words_inj`). -/
inductive QName where
  | kind (service step question : Nat)
  | resp (service response step : Nat) (target : Bool)
  | shows (service behavior step : Nat)
  /-- search's question whether the step breaks the fault target, by the target's place among the service's. -/
  | brk (service target step : Nat)
  /-- search's question whether the step breaks any fault target. -/
  | breaks (service step : Nat)

def QName.words : QName → List String
  | .kind s k i => ["kind", toString s, toString k, toString i]
  | .resp s j k t => [if t then "response" else "bound", toString s, toString j, toString k]
  | .shows s b k => ["shows", toString s, toString b, toString k]
  | .brk s t k => ["break", toString s, toString t, toString k]
  | .breaks s k => ["breaks", toString s, toString k]

theorem QName.words_inj {a b : QName} (h : a.words = b.words) : a = b := by
  have hn (m n : Nat) : toString m = toString n ↔ m = n := Nat.repr_inj
  rcases a with ⟨_, _, _⟩ | ⟨_, _, _, _ | _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
    rcases b with ⟨_, _, _⟩ | ⟨_, _, _, _ | _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> simp_all [QName.words]

/-- The job that asks a solver one question by its name and reads its answer. -/
def askBatch {α : Type} (solver : Solver) (inputs : List String) (name : QName) (script : Script)
    (read : Smt.Answer → Except String α) : Batch (Except String α) :=
  Batch.one (do return read (← solver.ask (directKey inputs name.words) script))

/-- The jobs that ask the service's questions, at its place `si`, and what their answers make together. -/
def readService (solver : Solver) (inputs : List String) (si : Nat) {c : CheckedSpec} (sv : CheckedService c)
    (sc : ServiceItems c sv) :
    Batch (Except String (ServiceRead sv sc.o)) :=
  let o := sc.o
  let sa := sc.asked
  let chk := c.checked sv.v sv.mem
  let cell (ka : KindAsked sv) (i : Nat) (q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) :
      Batch (Except String {p : (q' : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × ka.Cell o q' // p.1 = id q}) :=
    if hk : ka.kept o q then
      if solverAsks q then
        (fun e => e.map fun a => ⟨⟨q, Kept.of hk a⟩, rfl⟩) <$> askBatch solver inputs (.kind si ka.index i) q.script
          (stepAnswer c sv.v chk sv.L sv.senv sv.callerData ka.step q)
      else pure (.ok ⟨⟨q, Kept.of hk .unsat⟩, rfl⟩)
    else pure (.ok ⟨⟨q, Kept.skip (by simpa using hk)⟩, rfl⟩)
  let kinds := Batch.each (fun (kr : KindRead sv o) => kr.toKindAsked) id (fun _ ka =>
    (fun e => e.map fun ⟨cs, h⟩ => ⟨{ toKindAsked := ka, cells := cs, aligned := by simpa using h }, rfl⟩) <$>
      Batch.each (fun (p : (q' : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × ka.Cell o q') => p.1) id
        (cell ka) ka.qs.1.2) sa.kinds
  let resps := Batch.each (fun (rk : RespKindsRead sv o) => rk.resp) (fun (rk : RespKinds sv) => rk.resp) (fun j rk =>
    let asks := Batch.each (fun (rr : RespRead sv o rk.resp) => rr.inp) (fun (ra : RespAsked rk.resp) => ra.inp)
      (fun _ ra =>
      if hk : ra.kept o then
        let b := askBatch solver inputs (.resp si j ra.index false) ra.qs.1.1.script (lineAnswerOf fun _ => .ok (.model ()))
        let t := askBatch solver inputs (.resp si j ra.index true) ra.qs.1.2.script
          (respAnswer c sv.v chk sv.L sv.senv sv.callerData rk.resp ra.step ra.inp)
        (fun b t => do pure ⟨{ toRespAsked := ra, cell := Kept.of hk (← b, ← t) }, rfl⟩) <$> b <*> t
      else pure (.ok ⟨{ toRespAsked := ra, cell := Kept.skip (by simpa using hk) }, rfl⟩)) rk.asks
    (fun e => e.map fun ⟨as, h⟩ => ⟨{ resp := rk.resp, asks := as, inputs := h.trans rk.inputs }, rfl⟩) <$>
      asks) sa.resps
  let behaviors := Batch.each (fun (br : BehaviorRead sv) => br.ask) id (fun b ba => match ba with
    | .unasked g => pure (.ok ⟨⟨.unasked g, ()⟩, rfl⟩)
    | .asked sh =>
      let asks := sh.asks.zipIdx.map fun (⟨inp, _, a⟩, k) =>
        ((QName.shows si b k).words, Thunk.mk fun _ => showsAsk sv.L sh.target c.P inp a.1)
      (fun e => e.map fun a => ⟨⟨.asked sh, a⟩, rfl⟩) <$> Batch.one (do
        return (← answerAll solver inputs asks).bind (lineAnswerOf fun _ => .ok (.model ())))) sa.behaviors
  (fun ks rs bs => do
    let ⟨ks, hk⟩ ← ks
    let ⟨rs, hr⟩ ← rs
    let ⟨bs, _⟩ ← bs
    let sr : ServiceRead sv o :=
      { kinds := ks, resps := rs, behaviors := bs,
        inputs := by rw [← sa.inputs, ← List.map_id sa.kinds, ← hk, List.map_map]; rfl,
        resps_resp := by rw [← sa.resps_resp, hr] }
    pure sr) <$> kinds <*> resps <*> behaviors

def proveStage (r : Run) : CliM (Option (Proven r.cm.checked)) := do
  let cm := r.cm
  let opts := r.opts
  let solver := r.solver
  let c := cm.checked
  let engine ← IO.asTask (prio := .dedicated) do return Sha256.hex (← IO.FS.readBinFile (← IO.appPath))
  let all : List ((sv : CheckedService c) × ServiceItems c sv) :=
    cm.services.map fun sv => ⟨sv, serviceItems c sv (opts.keeping sv.v.name)⟩
  let judged (s : String) (t : Target) : Bool := match t with
    | .pair .. => r.stages != .prove && opts.keeps s t none
    | _ => opts.keeps s t none
  -- A service `--only` keeps no target of asks nothing: no line of another service rests on its answers.
  -- By its place in the spec, which names its questions in the cache.
  let scopes := all.zipIdx.filter fun (⟨sv, sc⟩, _) => opts.only.isNone || sc.targets.any (judged sv.v.name ·.target)
  if let some kept := opts.only then
    if !all.any fun ⟨sv, sc⟩ => sc.targets.any (judged sv.v.name ·.target) then
      let names := all.flatMap fun ⟨sv, sc⟩ =>
        ((sc.targets.map (·.target)).filter fun t => match t with | .pair .. => false | _ => true).map fun t =>
          lineKey sv.v.name t none
      let such := match names with
        | n :: _ => s!", such as {n}"
        | [] => ""
      emit (LineOf.usage .arguments s!"--only {kept} keeps no target, so the run would judge \
        nothing: a key reads as <service>/<target>, as a line's only field prints it{such}")
      return none
  let inputs := [← IO.ofExcept (← IO.wait engine), Sha256.hex (programKey r.ir).1.toUTF8, r.name]
  -- Each service's questions as jobs, each keeping its answer in the place of its question, keyed by that place.
  let mut asked : Batch (Array ((s : (sv : CheckedService c) × ServiceItems c sv) ×
    Except String (ServiceRead s.1 s.2.o))) := pure #[]
  for (⟨sv, sc⟩, si) in scopes do
    asked := (fun xs rd => xs.push ⟨⟨sv, sc⟩, rd⟩) <$> asked <*> readService solver inputs si sv sc
  let some results ← runAll solver opts.jobs asked | return none
  let mut read : Array ((s : (sv : CheckedService c) × ServiceItems c sv) × ServiceRead s.1 s.2.o) := #[]
  for ⟨scope, rd⟩ in results do
    match rd with
    | .ok rd => read := read.push ⟨scope, rd⟩
    | .error m => return ← stop m
  let judged := read.toList.map fun ⟨⟨sv, sc⟩, rd⟩ => judgeService sv sc rd
  return some
    { services := judged.map (·.run)
      inputs := inputs
      faults := fun sr hsr => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hsr; exact j.faults }

end Tazuna.Cli
