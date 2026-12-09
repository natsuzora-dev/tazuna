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

def KindQuestion.aimed? {v : ServiceV} : KindQuestion v → Option (Aimed v)
  | .bounds => none
  | .fault g => some ⟨.fault g, ()⟩
  | .responseBounds j | .response j => some (.ofResponse j)

def KindQuestion.target? {v : ServiceV} (q : KindQuestion v) : Option Target := q.aimed?.map (·.target)

def KindQuestion.line {v : ServiceV} : KindQuestion v → LineQuestion
  | .bounds => .bounds
  | .fault _ | .response _ => .target
  | .responseBounds _ => .responseBounds

/-- What a line shows of a solver model to the question: nothing, for a bounds question; a step's counterexample, for
a fault target's; or, for a response's, also the trigger whose deadline the step lets go, where it is waiting, and the
parts it breaks. -/
abbrev KindQuestion.Shown {v : ServiceV} : KindQuestion v → Type
  | .bounds | .responseBounds _ => Unit
  | .fault _ => LineOf.Cex
  | .response _ => LineOf.Cex × Option CanonicalWire × List ResponseV.Part

/-- A question's answer as a line reads it, a model showing an `α`. -/
inductive LineAnswer (α : Type) where
  | unsat
  | model (shown : α)
  | undecided (u : LineOf.Undecided)

/-- What one prove question about the service `v` came to, with where it was asked. -/
inductive Report (v : ServiceV) where
  /-- The initial state keeps the service's invariant `rule`, or breaks it, in the state, with the rules it breaks. -/
  | initial (service rule : String) (broken : Option (CanonicalWire × List String))
  | kind (service : String) (index : Nat) (step : InputStep) (q : KindQuestion v) (answer : LineAnswer q.Shown)

def Report.service {v : ServiceV} : Report v → String
  | .initial s .. | .kind s .. => s

def Report.target? {v : ServiceV} : Report v → Option Target
  | .initial _ r _ => some (.fault (.invariant none r))
  | .kind _ _ _ q _ => q.target?

def LineAnswer.status {α : Type} : LineAnswer α → Status
  | .unsat => .unsat
  | .model _ => .sat
  | .undecided .. => .undecided

def lineKey (service : String) (target : Target) : Option String → String
  | some step => s!"{targetKey service target}/{step}"
  | none => targetKey service target

def Options.keeps (o : Options) (service : String) (target : Target) (step : Option String) : Bool :=
  match o.only with
  | some p => p.isPrefixOf (lineKey service target step)
  | none => true

inductive Item (v : ServiceV) (α : Type) where
  | ready (r : Report v)
  /-- A question to ask; `target` is none for a kind's bound question, which `--only` never leaves out. -/
  | ask (service : String) (target : Option Target) (a : α)

structure ServiceItems (c : CheckedSpec) (sv : CheckedService c) where
  /-- The fault, response and pair targets; the behavior targets are `asked.behaviors`. -/
  others : List (Aimed sv.v)
  items : List (Item sv.v (Obligation (Except String (Report sv.v))))
  bare : Bool
  initHolds : Bool
  firing : List Assumed
  asked : ServiceAsked sv

/-- The service's targets: the behavior targets, then the others. -/
def ServiceItems.targets {c : CheckedSpec} {sv : CheckedService c} (sc : ServiceItems c sv) : List (Aimed sv.v) :=
  sc.asked.behaviors.map (⟨.behavior ·.target, ()⟩) ++ sc.others

/-- The target questions each input kind has a line on (`groupsOf`): every fault and response target, where the initial
state breaks no invariant. -/
def ServiceItems.kindTargets {c : CheckedSpec} {sv : CheckedService c} (sc : ServiceItems c sv) :
    List (KindQuestion sv.v) :=
  if sc.initHolds then sc.others.filterMap fun
    | ⟨.fault g, _⟩ => some (KindQuestion.fault g)
    | ⟨.response _, ⟨j, _⟩⟩ => some (.response j)
    | _ => none
  else []

/-- Whether `--only` keeps the line on the target `t` at the input kind `K`, whose only field prints this key. -/
def Options.keepsAt (o : Options) (service : String) (t : Target) (K : InputKind) : Bool :=
  o.keeps service t (some K.text)

section
variable (solver : Solver) (c : CheckedSpec) (v : ServiceV)

def lineAnswerOf {α : Type} (sat : List (Nat × Val) → Except String (LineAnswer α)) :
    Smt.Answer → Except String (LineAnswer α)
  | .unsat => .ok .unsat
  | .sat vs => sat vs
  | .satNoLeanValue => .ok (.undecided (.unreadModel s!"a solver model {noLeanValue}"))
  | .solverUnknown cause => .ok (.undecided (.unknown cause))
  | .failed out => .error (solverFailed out)

def reportOf {w : ServiceV} {α : Type} (report : LineAnswer α → Report w)
    (sat : List (Nat × Val) → Except String (LineAnswer α))
    (a : Smt.Answer) : Except String (Report w) :=
  report <$> lineAnswerOf sat a

-- No e2e case gets a model Lean cannot read (`KindInfo.e2e`); smt-check's surrogate check gets one from z3, and this is
-- the line answer prove makes of it.
#guard match lineAnswerOf (α := Unit) (fun _ => .ok .unsat) .satNoLeanValue with
  | .ok (.undecided (.unreadModel g)) => g == s!"a solver model {noLeanValue}"
  | _ => false

def stepCex (chk : Checked c.P v) (s : State v) (hinv : PendingInv c.P s) (x : Input v) : Show LineOf.Cex := do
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
def ctiRejected (g : FaultTarget) (s : State v) (x : Input v) : Option String :=
  if !(Step.invariants s).isEmpty then some "has a state whose invariants do not hold"
  else match (step v s x).outcome with
    | .halted (.fault f) =>
      if g.covers f then none else some s!"steps to {(Halt.fault f).summary}, which the target does not name"
    | o => some s!"steps to {o.summary}, not to a fault"

/-- A line for a solver model that Lean's evaluation rejects: it answers nothing, as a sat answer is not trusted. -/
def rejectedModel {α : Type} (why : String) : LineAnswer α :=
  .undecided (.unreadModel s!"a solver model {why}")

def answerReport (chk : Checked c.P v) (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true)
    (k : Nat) (here : InputStep) (q : Question L v (shapes v) senv.nT) : Smt.Answer → Except String (Report v) :=
  let name := here.text
  match q.target with
  | none => reportOf (.kind v.name k here .bounds) fun vs =>
    let M := modelOf vs
    match (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L, q.input.decode M L hc with
    | some _, some _ => .ok (.model ())
    -- Unreachable while the solver answers as SMT-LIB says (`questions_decode`).
    | _, _ => .error s!"a model of {name} does not decode"
  | some g => reportOf (.kind v.name k here (.fault g)) fun vs =>
    let M := modelOf vs
    match hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L, q.input.decode M L hc with
    | some s, some x => match ctiRejected v g s x with
      | some why => .ok (rejectedModel why)
      | none => .ok (.model ((stepCex c v chk s (decode_inv chk.reach hS) x).run' {}))
    | _, _ => .error s!"a model of {name} does not decode"

def respReport (chk : Checked c.P v) (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true)
    (j : Fin v.responses.length) (k : Nat) (here : InputStep) (inp : SymInput L v (shapes v) senv.nT) :
    Smt.Answer → Except String (Report v) :=
  let name := here.text
  let resp := v.responses[j]
  reportOf (.kind v.name k here (.response j)) fun vs =>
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
    | _, _, _ => .error s!"a model of {name} does not decode"

theorem map_mapIdx_attach {α β : Type} (l : List α) (f : Nat → {x // x ∈ l} → β) (g : β → α)
    (h : ∀ i x, g (f i x) = x.1) : (l.attach.mapIdx f).map g = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx, h]

/-- Each prove step and its fault questions, in the steps' order. `--only` keeps a step's question about a target where
it keeps the target's line at an input kind the step takes. -/
def kindsOf (sv : CheckedService c) (only : Target → Option String → Bool) : List (KindAsked sv) :=
  (proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)).attach.mapIdx fun k ⟨inp, hinp⟩ =>
    let step := (inp.step? (answerStep (shapes sv.v)) sv.source).get (step?_of_proveInputs hinp)
    let kinds := (inputKinds sv.v).filter (some ·.unsplit == inp.unsplitKind)
    { inp, mem := hinp, index := k, step, kinds, place := inp.place (answerStep (shapes sv.v)) sv.source,
      listed := let ⟨K, hK, he⟩ := proveInputs_kinds (c.checked sv.v sv.mem) hinp
        ⟨K, List.mem_filter.2 ⟨hK, by simp [he]⟩, hK⟩,
      keeps := fun t => kinds.any (only t <| some ·.text),
      ask := okOf _ (sv.encodes.asks inp (proveInputs_sub hinp)),
      qs := okOf _ (let ⟨_, ha⟩ := sv.encodes.asks inp (proveInputs_sub hinp); ⟨_, by unfold questions; rw [ha]; rfl⟩) }

theorem kindsOf_inputs (sv : CheckedService c) (only : Target → Option String → Bool) :
    (kindsOf c sv only).map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v) :=
  map_mapIdx_attach _ _ _ fun _ _ => rfl

/-- One response's questions at each input kind whose step encodes. -/
def respKinds (sv : CheckedService c) (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v))
    (resp : ResponseV sv.v.records sv.v.event) (hr : resp ∈ sv.v.responses) : RespKinds sv :=
  { resp,
    asks := kas.map fun ka =>
      { inp := ka.inp, step := ka.step, place := ka.place, keeps := ka.keeps (.response resp.name),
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

/-- Each behavior target with its dead questions, where the initial state breaks no invariant, but a query's target's,
which only a query's answer shows. No target is an own-only command's caller refusal (`byOwn_of_targets`). -/
def showsOf (sv : CheckedService c) (only : Target → Option String → Bool) (behaviors : List BehaviorTarget)
    (hown : ∀ g ∈ behaviors, g.byOwn sv.v = false) (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)) :
    List (BehaviorAsked sv) :=
  let ⟨xs, h⟩ := asksAll c kas
  behaviors.attach.map fun ⟨g, hg⟩ =>
    if hi : (Step.invariants (Step.State.init sv.v)).isEmpty then
      if hq : g.byQuery sv.v = false then
        if only (.behavior g) none then .asked ⟨g, List.isEmpty_iff.1 hi, hq, hown g hg, xs, h.trans hk⟩
        else .unasked g
      else .unasked g
    else .unasked g

def serviceItems (sv : CheckedService c) (only : Target → Option String → Bool) : Except String (ServiceItems c sv) := do
  let v := sv.v
  let L := sv.L
  let rules := ruleNamesOf v
  let behaviors := dedupBy (· == ·) (Tazuna.Ir.targets v rules)
  let initHolds := (Step.invariants (Step.State.init v)).isEmpty
  let kinds := kindsOf c sv only
  let resps := respsOf c sv kinds (kindsOf_inputs c sv only)
  let asked : ServiceAsked sv :=
    { kinds, inputs := kindsOf_inputs c sv only, resps := resps.1, resps_resp := resps.2,
      behaviors := showsOf c sv only behaviors (fun _ hg => byOwn_of_targets (c.checked v sv.mem).requests
        ((mem_dedupBy (fun _ _ => beq_iff_eq) _ _).1 hg)) kinds (kindsOf_inputs c sv only) }
  let mut items : List (Item v (Obligation (Except String (Report v)))) := []
  for hi : i in [0:kinds.length] do
    let ka := kinds[i]'hi.upper
    let k := ka.index
    let step := ka.step
    for j in List.finRange v.responses.length do
      let rk := (asked.resp j).1
      let g := Target.response v.responses[j].name
      have hl : rk.asks.length = kinds.length := by
        simpa using congrArg List.length (rk.inputs.trans asked.inputs.symm)
      let ra := rk.asks[i]'(hl ▸ hi.upper)
      if ra.keeps then
        let (bq, tq) := ra.qs.1
        items := items ++ [.ask v.name (some g) ⟨ra.name "bound", bq.script,
            reportOf (.kind v.name k step (.responseBounds j)) fun _ => .ok (.model ())⟩,
          .ask v.name (some g) ⟨ra.name "response", tq.script,
            respReport c v (c.checked v sv.mem) L sv.senv sv.callerData j k step ra.inp⟩]
    do
      let qs := ka.qs.1.2
      let kept := qs.filter fun q => match q.target with
        | some g => ka.keeps (.fault g)
        | none => true
      items := items ++ kept.map fun q =>
          if q.goalFalse then .ready (.kind v.name k step (.ofTarget q.target) .unsat)
          else .ask v.name (q.target.map .fault) ⟨ka.name q.target, q.script,
            answerReport c v (c.checked v sv.mem) L sv.senv sv.callerData k step q⟩
  let named : List FaultTarget := kinds.foldl (fun acc ka =>
    ka.qs.1.1.foldl (fun acc g => if acc.contains g then acc else acc ++ [g]) acc) []
  let declared := faultTargetsOf v
  let faults := declared ++ named.filter (!declared.contains ·)
  let others : List (Aimed v) := faults.map (⟨.fault ·, ()⟩) ++ (List.finRange v.responses.length).map .ofResponse ++
    (inputPairs v).map fun (a, b) => ⟨.pair a b, ()⟩
  let s0 := Step.State.init v
  let broken := Step.broken (rulesAt v.invariants s0.records)
  let init := others.filterMap fun a => match a.target with
    | .fault (.invariant none r) =>
      if !only a.target (some "initial") then none
      else if broken.contains r then
        some (.initial v.name r (some ((stateWire (c.checked v sv.mem).machineNames s0).run' {}, broken)))
      else some (.initial v.name r none)
    | _ => none
  return {
    others
    items := init.map .ready ++ if initHolds then items else []
    bare := L.types.all fun (t, _) => match t with
      | .table .. | .bag _ | .list _ => false
      | _ => true
    initHolds
    firing := v.timerAssumptions
    asked }
end

/-- The prove steps that take inputs of the kind `K`: those whose `unsplitKind` is `K`'s, so each variant's line rests
on every step of the command, query, answer or event. -/
abbrev Answered.Takes (r : Answered) (K : InputKind) (inp : SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT) :
    Prop :=
  inp ∈ r.Kinds ∧ inp.unsplitKind = some K.unsplit

/-- The facts the theorem of an input kind's line on a target rests on: the line's verdict at every step that takes
inputs of the kind (`Answered.Takes`). -/
def Answered.KindBacked (r : Answered) (K : InputKind) : KindQuestion r.sv.v → ProveKind → Prop
  | .fault g, .proved => r.InitHolds ∧ inputsFit r.sv.L r.sv.v = true ∧
    (∀ i ∈ r.Kinds, BoundLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded False i) ∧
    ∀ inp, r.Takes K inp → FaultLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded g False inp
  | .fault g, .withinBounds => r.InitHolds ∧
    ∀ F, F → ∀ inp, r.Takes K inp → FaultLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded g F inp
  | .response j, .proved => r.InitHolds ∧ inputsFit r.sv.L r.sv.v = true ∧
    (∀ i ∈ r.Kinds, BoundLine r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded False i) ∧
    ∀ inp, r.Takes K inp → RespLine r.sv.L r.c.P r.sv.senv r.sv.coded r.sv.v.responses[j] inp ∧
      RespBoundUnsat r.sv.L r.c.P r.sv.senv r.sv.coded r.sv.v.responses[j] inp
  | .response j, .withinBounds => r.InitHolds ∧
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
  obtain ⟨hinit, hin, hb, hq⟩ := h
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
  obtain ⟨hinit, hl⟩ := h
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
  obtain ⟨hinit, hin, hb, hq⟩ := h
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
  obtain ⟨hinit, hq⟩ := h
  intro is has x hk hW hxb hx hfit hrf
  have chk := r.c.checked r.sv.v r.sv.mem
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ :=
    run_state chk (r.c.equivariant r.sv.v r.sv.mem) hinit is (lineAssumes_valid has)
  exact state_keeps chk r.sv.senv (fun inp hm hof => hq inp (Answered.takes_of hk hm hof)) hinv hsupp hheld hkeys hW
    hxb hx (hfit.imp_right fun h inp hm hof => h inp (Answered.takes_of hk hm hof))
    (hrf.imp_right fun h inp hm hof => h inp (Answered.takes_of hk hm hof))

/-- A step `K`'s line rests on is one prove asked. -/
theorem Answered.takes_asked {K : InputKind} {inp : SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT}
    (h : r.Takes K inp) : ∃ ka ∈ r.asked.kinds, ka.inp = inp := by
  have := h.1
  rw [Answered.Kinds, ← r.asked.inputs] at this
  exact List.mem_map.1 this

end

/-- An input kind's line on a fault or response target, with the facts its theorem rests on. -/
inductive KindLine (r : Answered) (K : InputKind) (q : KindQuestion r.sv.v) where
  | proved (backed : r.Trusted → r.KindBacked K q .proved)
  | withinBounds (backed : r.Trusted → r.KindBacked K q .withinBounds)

/-- The kind's line on the fault target, where each question about the target at each step that takes inputs of the
kind is unsat: proved where every step stays within the bounds, else within the bounds. -/
def faultLine (r : Answered) (hi : r.InitHolds) (K : InputKind) (g : FaultTarget) : Option (KindLine r K (.fault g)) :=
  if hg : r.asked.kinds.all fun ka => ka.inp.unsplitKind != some K.unsplit || ka.targetUnsat r.ans g then
    have unsat {inp} (h : r.Takes K inp) : ∃ ka ∈ r.asked.kinds, ka.inp = inp ∧ ka.targetUnsat r.ans g = true :=
      let ⟨ka, hka, e⟩ := Answered.takes_asked h
      ⟨ka, hka, e, by have := List.all_eq_true.1 hg ka hka; rw [e, h.2] at this; simpa using this⟩
    if hb : r.asked.boundsUnsat r.ans = true ∧ r.fits = true then
      some (.proved fun t => ⟨hi, hb.2, r.asked.boundLines t hb.1 False, fun inp h =>
        let ⟨ka, hka, e, hu⟩ := unsat h
        e ▸ KindAsked.faultLine (t.1 ka hka) hu fun _ _ _ => r.asked.boundLines t hb.1 False ka.inp (e ▸ h.1)⟩)
    else some (.withinBounds fun t => ⟨hi, fun _ hF inp h =>
      let ⟨ka, hka, e, hu⟩ := unsat h
      e ▸ KindAsked.faultLine (t.1 ka hka) hu fun _ _ hq => KindAsked.boundFits hq hF⟩)
  else none

/-- Whether some kind's step, tracking the response's waiting trigger, may go past the bounds, or a question about
the response has no answer. -/
def RespKinds.left {c : CheckedSpec} {sv : CheckedService c} (ans : List String → Option Status) (rk : RespKinds sv) :
    Bool :=
  rk.asks.any fun ra => let st := ra.status ans; st.bound == .sat || st.bound == .undecided || st.target == .undecided

/-- The kind's line on the response, where its target question at each step that takes inputs of the kind is unsat:
proved where every step stays within the bounds and so does each of these steps tracking the trigger, else within
them. -/
def respLine (r : Answered) (hi : r.InitHolds) (j : Fin r.sv.v.responses.length) (K : InputKind) :
    Option (KindLine r K (.response j)) :=
  let ⟨rk, hrk, hr⟩ := r.asked.resp j
  have asked {inp} (h : r.Takes K inp) : ∃ ra ∈ rk.asks, ra.inp = inp ∧ ra.inp.unsplitKind = some K.unsplit := by
    have := h.1
    rw [Answered.Kinds, ← rk.inputs] at this
    obtain ⟨ra, hra, e⟩ := List.mem_map.1 this
    exact ⟨ra, hra, e, e ▸ h.2⟩
  if ht : rk.asks.all fun ra => ra.inp.unsplitKind != some K.unsplit || (ra.status r.ans).target == .unsat then
    have target {ra} (hra : ra ∈ rk.asks) (hk : ra.inp.unsplitKind = some K.unsplit) :
        (ra.status r.ans).target = .unsat := by
      have := List.all_eq_true.1 ht ra hra; rw [hk] at this; simpa using this
    if hb : r.asked.boundsUnsat r.ans = true ∧ r.fits = true ∧ rk.left r.ans = false ∧
        rk.asks.all fun ra => ra.inp.unsplitKind != some K.unsplit || (ra.status r.ans).bound == .unsat then
      some (.proved fun t => ⟨hi, hb.2.1, r.asked.boundLines t hb.1 False, fun inp h =>
        let ⟨ra, hra, e, hk⟩ := asked h
        have hs := RespAsked.reads (t.2.1 rk hrk ra hra)
        hr ▸ e ▸ ⟨hs.1 (target hra hk), hs.2 (by
          have := List.all_eq_true.1 hb.2.2.2 ra hra; rw [hk] at this; simpa using this)⟩⟩)
    else some (.withinBounds fun t => ⟨hi, fun inp h =>
      let ⟨ra, hra, e, hk⟩ := asked h
      hr ▸ e ▸ (RespAsked.reads (t.2.1 rk hrk ra hra)).1 (target hra hk)⟩)
  else none

/-- The answers to one question at the steps one line speaks of, in the steps' order: the steps that take inputs of
the input kind `kind`, each of which takes some kind (`proveInputs_kinds`). -/
structure Group (v : ServiceV) where
  service : String
  kind : InputKind
  q : KindQuestion v
  answers : List (InputStep × LineAnswer q.Shown)

/-- The step whose answer leaves the group's line undecided, with the answer: none where a target question has a model
at some step, as the line is then that step's counterexample. -/
def Group.undecided? {v : ServiceV} (g : Group v) : Option (InputStep × LineOf.Undecided) :=
  let first := g.answers.findSome? fun
    | (step, .undecided u) => some (step, u)
    | _ => none
  match g.q with
  | .bounds | .responseBounds _ => first
  | .fault _ | .response _ => if g.answers.any (· matches (_, .model _)) then none else first

/-- The groups of a service's answers: for each input kind in `inputKinds`' order, one per question at the steps that
take its inputs, or, where no step takes them, one per target question in `targets` with no answer, as none of its
inputs can change the state: a query's, or an answer's where no request can be pending within the bounds. `keeps`
says whether `--only` keeps a target's line at a kind. -/
def groupsOf {v : ServiceV} (service : String) (kinds : List InputKind)
    (steps : List (Nat × {ks : List InputKind // ∃ K ∈ ks, K ∈ kinds})) (targets : List (KindQuestion v))
    (keeps : Target → InputKind → Bool) (reports : List (Nat × InputStep × (q : KindQuestion v) × LineAnswer q.Shown)) :
    List (Group v) :=
  kinds.flatMap fun K =>
    let ks := (steps.filter (·.2.1.contains K)).map (·.1)
    (if ks.isEmpty then targets.map fun q => ⟨service, K, q, []⟩ else at_ K ks).filter fun g =>
      g.q.target?.all (keeps · K)
where
  at_ (kind : InputKind) (ks : List Nat) : List (Group v) :=
    let mine := reports.filter (ks.contains ·.1)
    let qs := mine.foldl (fun acc (_, _, ⟨q, _⟩) => if acc.contains q then acc else acc ++ [q]) []
    qs.map fun q => ⟨service, kind, q, mine.filterMap fun (_, step, ⟨q', a⟩) =>
      if h : q' = q then some (step, h ▸ a) else none⟩

/-- Every input kind has a line on each target question `--only` keeps for it: through the steps that take its inputs,
or, where no step does, a group of its own. -/
theorem groupsOf_covers {v : ServiceV} {service : String} {kinds : List InputKind}
    {steps : List (Nat × {ks : List InputKind // ∃ K ∈ ks, K ∈ kinds})}
    {targets : List (KindQuestion v)} {keeps : Target → InputKind → Bool}
    {reports : List (Nat × InputStep × (q : KindQuestion v) × LineAnswer q.Shown)} {K : InputKind} (hK : K ∈ kinds)
    {q : KindQuestion v} (hq : q ∈ targets) (hk : q.target?.all (keeps · K) = true) :
    (∃ st ∈ steps, K ∈ st.2.1) ∨ ⟨service, K, q, []⟩ ∈ groupsOf service kinds steps targets keeps reports := by
  by_cases hs : ∃ st ∈ steps, K ∈ st.2.1
  · exact .inl hs
  · refine .inr (List.mem_flatMap.2 ⟨K, hK, ?_⟩)
    have he : (steps.filter (·.2.1.contains K)).map (·.1) = [] := by
      simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.contains_iff_mem]
      exact fun st hst h => hs ⟨st, hst, h⟩
    simp only [he, List.isEmpty_nil, ite_true, List.mem_filter, List.mem_map]
    exact ⟨⟨q, hq, rfl⟩, hk⟩

def initialLine (service rule : String) (broken : Option (CanonicalWire × List String)) : AnyLine :=
  let only := lineKey service (.fault (.invariant none rule)) (some "initial")
  match broken with
  | none => ⟨_, LineOf.initialKept service rule only⟩
  | some (state, rules) => ⟨_, LineOf.initialBroken service rule only state rules⟩

def lineOf (r : Answered) (m : RunModel) (unproved : List Target)
    (kindLine : (K : InputKind) → (q : KindQuestion r.sv.v) → Option (KindLine r K q))
    {rt : Ty} (whole : BoundsV rt) (firing : List Assumed) (g : Group r.sv.v) : Except String (Option AnyLine) :=
  match g.undecided? with
  | some (step, u) =>
    let q := match g.q with
      | .bounds => LineOf.OpenQuestion.bounds g.service g.kind step
      | .fault f => LineOf.OpenQuestion.target (aimed ⟨.fault f, ()⟩) false g.kind step
      | .response j => LineOf.OpenQuestion.target (aimed (.ofResponse j)) false g.kind step
      | .responseBounds j => LineOf.OpenQuestion.target (aimed (.ofResponse j)) true g.kind step
    let ⟨k, l, _⟩ := LineOf.undecided m.name m.model.resourceLimit u q
    return some ⟨.undecided k.1, l⟩
  | none => match g with
    | ⟨_, _, .bounds, _⟩ | ⟨_, _, .responseBounds _, _⟩ => .ok none
    | ⟨_, _, .fault f, answers⟩ =>
      let it : Aimed r.sv.v := ⟨.fault f, ()⟩
      match firstModel answers with
      | some (step, c) =>
        .ok (some ⟨_, LineOf.unprovedFault (aimed it) f g.kind step c (lineAssumes firing unproved it.target)⟩)
      | none => unsat it (.fault f)
    | ⟨_, _, .response j, answers⟩ =>
      let it := Aimed.ofResponse j
      match firstModel answers with
      | some (step, c, trigger, bs) => .ok (some ⟨_, LineOf.unprovedResponse (aimed it) r.sv.v.responses[j].name g.kind
          step c trigger bs
          (lineAssumes firing unproved it.target)⟩)
      | none => unsat it (.response j)
where
  /-- The first step whose answer is a model, with what the model shows. -/
  firstModel {α : Type} (answers : List (InputStep × LineAnswer α)) : Option (InputStep × α) :=
    answers.findSome? fun | (step, .model shown) => some (step, shown) | _ => none
  unsat (it : Aimed r.sv.v) (q : KindQuestion r.sv.v) : Except String (Option AnyLine) :=
    let t := it.target
    let a := aimed it
    match kindLine g.kind q with
    | some (.proved _) => return some ⟨_, (LineOf.proved a g.kind (lineAssumes firing unproved t)).1⟩
    | some (.withinBounds _) =>
      return some ⟨_, (LineOf.withinBounds a g.kind (lineAssumes firing unproved t) m.name whole).1⟩
    | none => .error s!"service {g.service}, {t.key}: unsat answers at input kind {g.kind.text} read as no line"
  aimed (a : Aimed r.sv.v) : LineOf.Aim := a.aim (lineKey g.service a.target (some g.kind.text))

/-- Whether prove judges the target by input kinds' lines. -/
def Target.stepped : Target → Bool
  | .fault _ | .response _ => true
  | .behavior _ | .pair .. => false

section
/-- A target of each kind, to hold `Tazuna.Verdict.finalBasis` to the kinds prove's verdicts admit. -/
private def sampleTarget : Target.Tag → Target
  | .fault => .fault .cascade
  | .response => .response ""
  | .behavior => .behavior (.event none)
  | .pair => .pair (.command "" none) (.command "" none)

#guard Target.Tag.all.all fun t =>
  (Tazuna.Verdict.finalBasis t (.prove ⟨.proved, by decide⟩)).isSome == (sampleTarget t).stepped &&
    (Tazuna.Verdict.finalBasis t (.prove ⟨.withinBounds, by decide⟩)).isSome == (sampleTarget t).stepped
end

/-- prove's verdict on the target `t`: each kind says which targets it can be of, and a verdict a theorem gives
carries what prove read and the facts that theorem rests on, given that the answers it read are Z3's. -/
inductive ProveVerdict (t : Target) where
  | proved (h : t.stepped = true) (r : Answered) (backed : r.Trusted → r.Proves t)
  | withinBounds (h : t.stepped = true) (r : Answered) (backed : r.Trusted → r.ProvesWithin t)
  | violated (h : (t matches .fault _) = true)
  | unproved (h : t.stepped = true)
  /-- The initial state breaks another invariant, so prove asked no step question about `t`. -/
  | unasked (h : t.stepped = true)
  /-- A question about `t` has no answer, and none about `t` has a model. -/
  | undecided (h : (t matches .pair ..) = false) (k : UndecidedVerdict)
  | unreachable (h : (t matches .behavior _) = true) (r : Answered) (backed : r.Trusted → r.ShowsDead t)
  | unreachableWithinBounds (h : (t matches .behavior _) = true) (r : Answered)
    (backed : r.Trusted → r.ShowsDeadWithin t)
  /-- prove did not show the behavior target `t` unreachable. -/
  | notUnreachable (h : (t matches .behavior _) = true)

def ProveVerdict.verdict {t : Target} : ProveVerdict t → Verdict
  | .proved .. => .prove ⟨.proved, by decide⟩
  | .withinBounds .. => .prove ⟨.withinBounds, by decide⟩
  | .violated _ => .prove ⟨.violated, by decide⟩
  | .unproved _ => .prove ⟨.unproved, by decide⟩
  | .unasked _ => .prove ⟨.unasked, by decide⟩
  | .undecided _ k => .undecided k
  | .unreachable .. => .prove ⟨.unreachable, by decide⟩
  | .unreachableWithinBounds .. => .prove ⟨.unreachableWithinBounds, by decide⟩
  | .notUnreachable _ => .prove ⟨.notUnreachable, by decide⟩

/-- The stage that judges the target after prove. A target prove judges by input kinds' lines goes on only with a
verdict that leaves it open (`Target.route_open`), so a later stage's line never stands where prove printed none. -/
def Target.route : (t : Target) → Option (ProveVerdict t) → Route
  | _, some (.proved ..) | _, some (.violated _) | _, some (.unreachable ..) => .prove
  | _, some (.withinBounds ..) | _, some (.unreachableWithinBounds ..) => .explore
  | t, some (.unproved _) | t, some (.unasked _) | t, some (.undecided ..) => searched t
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

/-- Whether prove's verdict leaves the target open: within the bounds, whose later lines speak within them too, or a
kind that keeps the command undecided. -/
def ProveVerdict.open {t : Target} (v : ProveVerdict t) : Bool :=
  v matches .withinBounds .. || v.verdict.info.exit matches .undecided

theorem Target.route_open {t : Target} {v : Option (ProveVerdict t)} (hs : t.stepped = true) (h : t.route v ≠ .prove) :
    ∃ p, v = some p ∧ p.open = true := by
  cases t <;> simp [Target.stepped] at hs <;> rcases v with _ | p <;> simp [Target.route] at h ⊢ <;>
    cases p <;> simp_all [ProveVerdict.open, ProveVerdict.verdict, Verdict.info, ProveKind.info, UndecidedKind.info_exit]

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
      | notUnreachable hb | unreachable hb _ _ | unreachableWithinBounds hb _ _ | violated hb => cases hb
      | _ => simp [Target.route, Target.route.searched] at h

/-- What prove's line of the verdict on `t` rests on, which `Target.final` repeats with the verdict: the assumptions of
a verdict a run theorem gives, the scope of one that holds within the bounds, and the resource limit of one it left
undecided. `scope` is the service's written bounds and `unproved` the targets prove did not prove. -/
def ProveVerdict.rests {t : Target} (rm : RunModel) {rt : Ty} (scope : BoundsV rt) (firing : List Assumed)
    (unproved : List Target) : (p : ProveVerdict t) → LineOf.Rests p.verdict.kind
  | .proved .. | .unproved _ => { assumes := some (LineOf.assumes (lineAssumes firing unproved t)) }
  | .withinBounds .. =>
    { assumes := some (LineOf.assumes (lineAssumes firing unproved t)),
      scope := some (LineOf.boundsScope rm.name scope .withinBounds) }
  | .unreachable .. => { assumes := some (LineOf.assumes (deadAssumes firing)) }
  | .unreachableWithinBounds .. =>
    { assumes := some (LineOf.assumes (deadAssumes firing)),
      scope := some (LineOf.boundsScope rm.name scope .unreachableWithinBounds) }
  | .undecided _ ⟨.unknown, _⟩ => { scope := some (LineOf.unknownScope rm.name rm.model.resourceLimit) }
  | .undecided _ ⟨.unreadModel, _⟩ | .violated _ | .unasked _ | .notUnreachable _ => {}

/-- A target line a stage printed: its verdict and what it rests on, which its line carries. -/
structure Judged where
  verdict : Verdict
  rests : LineOf.Rests verdict.kind

/-- prove's verdict on `t` with what its line rests on. Only `ProveEnd.of` makes one, so the rests are always the
verdict's (`ProveVerdict.rests`). -/
structure ProveEnd (t : Target) where
  private mk ::
  verdict : ProveVerdict t
  rests : LineOf.Rests verdict.verdict.kind

def ProveEnd.of {t : Target} (rm : RunModel) {rt : Ty} (scope : BoundsV rt) (firing : List Assumed)
    (unproved : List Target) (v : ProveVerdict t) : ProveEnd t :=
  ⟨v, v.rests rm scope firing unproved⟩

def ProveEnd.line {t : Target} (p : ProveEnd t) : Judged := ⟨p.verdict.verdict, p.rests⟩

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
  /-- explore's line ends the target. -/
  | explored (prior : Prior t) (e : Judged)
  /-- explore met no run of the target, which search judges next. -/
  | toSearch (p : ProveEnd t) (h : t.route (some p.verdict) = .search) (e : Judged)
  /-- search's line ends the target. -/
  | searched (p : ProveEnd t) (e s : Judged)

def Prior.prove? {t : Target} : Prior t → Option (ProveEnd t)
  | .judged p _ => some p
  | .pair _ => none

def Flow.prove? {t : Target} : Flow t → Option (ProveEnd t)
  | .omitted => none
  | .settled p _ | .toSearch p .. | .searched p .. => some p
  | .toExplore prior | .explored prior _ => prior.prove?

/-- The lines explore and search printed on the target, in their order. -/
def Flow.later {t : Target} : Flow t → List Judged
  | .omitted | .settled .. | .toExplore _ => []
  | .explored _ e | .toSearch _ _ e => [e]
  | .searched _ e s => [e, s]

/-- The lines the stages printed on the target, prove's first. -/
def Flow.lines {t : Target} (f : Flow t) : List Judged := (f.prove?.map (·.line)).toList ++ f.later

/-- Where prove's verdict on a target `--only` keeps puts it: settled, or on to explore. Every target but a pair has a
verdict. -/
def Flow.ofProve {t : Target} (v : Option (ProveEnd t)) : Option (Flow t) :=
  match t, v with
  | t, some p => some (if h : t.route (some p.verdict) = .prove then .settled p h else .toExplore (.judged p h))
  | .pair .., none => some (.toExplore (.pair rfl))
  | .fault _, none | .response _, none | .behavior _, none => none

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
  /-- The `Undecided` lines prove printed, one per question it left undecided, a behavior target's step questions
  counting as one. -/
  undecided : Nat
  inputs : List String

/-- The part of the answer cache's key that names the program: the IR's printed text, which no two programs share, so
two programs never share a cached answer. -/
def programKey (ir : Trace.Wire) : { s : String // ∀ {j j' : Trace.Wire} {p p' : Surface.Program},
    Surface.readProgram j = .ok p → Surface.readProgram j' = .ok p' → j.print = s → j'.print = s → p = p' } :=
  ⟨ir.print, fun h h' e e' => Surface.readProgram_print_inj h h' (e.trans e'.symm)⟩

/-- A line prove prints, with the targets whose verdict it gives. -/
structure ProveLine where
  line : AnyLine
  about : List Target

/-- prove's lines on one service and its targets' verdicts: the input kinds' lines, then the behavior targets' dead
lines, which prove prints after every service's input kinds' lines. -/
structure ServiceJudged (c : CheckedSpec) where
  run : ServiceRun c
  lines : List ProveLine
  dead : List ProveLine

/-- What prove read for a behavior target: its dead questions' answer together, where it asked them. -/
abbrev BehaviorAsked.Answer {c : CheckedSpec} {sv : CheckedService c} : BehaviorAsked sv → Type
  | .asked _ => LineAnswer Unit
  | .unasked _ => Unit

/-- A behavior target of the service as prove read it. -/
structure DeadRead {c : CheckedSpec} {sv : CheckedService c} (sa : ServiceAsked sv) where
  ask : BehaviorAsked sv
  mem : ask ∈ sa.behaviors
  answer : ask.Answer

/-- What one service's questions came to: its behavior targets as prove read them, in their order, and its items'
reports in their order, each with the name a solver was asked it by. -/
def judgeService (rm : RunModel) (opts : Options) {c : CheckedSpec} (sv : CheckedService c)
    (sc : ServiceItems c sv) (deads : List (DeadRead sc.asked)) (reads : List (Option (List String) × Report sv.v)) :
    Except String (ServiceJudged c) := do
  let v := sv.v
  let s := v.name
  let sa := sc.asked
  let reports := reads.map (·.2)
  let answered : Std.HashMap (List String) Status := reads.foldl (init := {}) fun m read => match read with
    | (some n, .kind _ _ _ _ a) => m.insert n a.status
    | _ => m
  let ans (n : List String) : Option Status := answered[n]?
  let dead (g : BehaviorTarget) : Bool := deads.any fun
    | ⟨.asked sh, _, a⟩ => sh.target == g && (a matches .unsat)
    | ⟨.unasked _, _, _⟩ => false
  let ar : Answered := ⟨sv, sa, ans, dead⟩
  let held : Option {_u : Unit // ar.InitHolds} :=
    if hi : (Step.invariants (Step.State.init v)).isEmpty then some ⟨(), List.isEmpty_iff.1 hi⟩ else none
  let groups := groupsOf s (inputKinds v) (sa.kinds.map fun ka => (ka.index, ⟨ka.kinds, ka.listed⟩)) sc.kindTargets
    (opts.keepsAt s)
    (reports.filterMap fun | .kind _ k step q a => some (k, step, ⟨q, a⟩) | _ => none)
  -- The group an undecided verdict on `t` comes from, by its place in `groups`, with its kind: the first whose line is
  -- an undecided one among `t`'s target questions. A bound question only decides between a verdict and the same
  -- verdict within the bounds, so its undecided line gives no target its verdict.
  let source (t : Target) : Option (Nat × UndecidedVerdict) := groups.zipIdx.findSome? fun (g, i) =>
    if g.q.line matches .target && g.q.target? == some t then g.undecided?.map (i, ·.2.verdict) else none
  let verdict : (a : Aimed v) → Option (ProveVerdict a.target) := fun ⟨t, o⟩ =>
    if reports.any (fun | .initial _ rule (some _) => t == .fault (.invariant none rule) | _ => false) then
      match t with
      | .fault _ => some (.violated rfl)
      | _ => none
    else match held, t, o with
      | some ⟨_, hinit⟩, .fault g, _ =>
        match h : faultVerdict g ar.fits ((sa.statuses ans).map (·.2)) with
        | .proved => some (.proved rfl ar fun t => ⟨hinit, _, sa.read t, h⟩)
        | .withinBounds => some (.withinBounds rfl ar fun t => ⟨hinit, _, _, sa.read t, h⟩)
        | .unproved => some (.unproved rfl)
        | .skipped => none
        | .undecided => (source (.fault g)).map (.undecided rfl ·.2)
      | some ⟨_, hinit⟩, .response n, ⟨j, hn⟩ =>
        let ⟨rk, hrk, hr⟩ := sa.resp j
        let rsl := rk.asks.map fun ra => (ra.inp, ra.status ans)
        match h : responseVerdict (rsl.map (·.2)) ar.fits ((sa.statuses ans).map (·.2)) with
        | .proved => some (.proved rfl ar fun t =>
          ⟨hinit, rk.resp, hr ▸ List.getElem_mem _, hr ▸ hn, _, _, sa.read t, RespKinds.read t hrk, h⟩)
        | .withinBounds => some (.withinBounds rfl ar fun t =>
          ⟨hinit, rk.resp, hr ▸ List.getElem_mem _, hr ▸ hn, _, _, _, sa.read t, RespKinds.read t hrk, h⟩)
        | .unproved => some (.unproved rfl)
        | .skipped => none
        | .undecided => (source (.response n)).map (.undecided rfl ·.2)
      | none, .fault _, _ | none, .response _, _ => some (.unasked rfl)
      | _, .behavior _, _ | _, .pair .., _ => none
  let unproved := sc.targets.filterMap fun a => match verdict a with
    | some (.proved ..) | some (.withinBounds ..) => none
    | _ => some a.target
  let kindLine (K : InputKind) : (q : KindQuestion v) → Option (KindLine ar K q) := fun q =>
    match held, q with
    | some ⟨_, hinit⟩, .fault g => faultLine ar hinit K g
    | some ⟨_, hinit⟩, .response j => respLine ar hinit j K
    | _, _ => none
  let initial := reports.filterMap fun
    | .initial _ rule broken => some ⟨initialLine s rule broken, [.fault (.invariant none rule)]⟩
    | _ => none
  let kinds ← groups.zipIdx.filterMapM fun (g, i) => do
    let some line ← lineOf ar rm unproved kindLine sv.b sc.firing g | pure none
    -- An undecided line gives the verdict of the targets whose verdict comes from its group; any other, its own.
    let about := if line.1 matches .undecided _ then
        (sc.targets.map (·.target)).filter fun t => (source t).map (·.1) == some i
      else g.q.target?.toList
    pure (some ⟨line, about⟩)
  let broken := Step.broken (rulesAt v.invariants (Step.State.init v).records)
  let unasked := sc.others.filterMap fun a =>
    if verdict a matches some (.unasked _) && opts.keeps s a.target none then
      some ⟨⟨_, LineOf.unasked (a.aim (targetKey s a.target)) broken⟩, [a.target]⟩
    else none
  let lines := initial ++ kinds ++ unasked
  -- Each behavior target's verdict and dead line: one prove asked nothing about is not shown unreachable; of one it
  -- asked about, none of its dead questions has a model where one has no answer, which leaves it undecided, or where
  -- every one is unsat, which shows it unreachable, and within the bounds unless every bound question is unsat too.
  let deadOf : (d : DeadRead sa) → d ∈ deads → Option ProveLine × ProveVerdict (.behavior d.ask.target)
    | ⟨.unasked _, _, ()⟩, _ => (none, .notUnreachable rfl)
    | ⟨.asked sh, hsh, a⟩, hmem =>
      let aimed := (⟨.behavior sh.target, ()⟩ : Aimed v).aim (targetKey s (.behavior sh.target))
      match a with
      | .model _ => (none, .notUnreachable rfl)
      | .undecided u =>
        let ⟨k, l, _⟩ := LineOf.undecided rm.name rm.model.resourceLimit u (.shows aimed)
        (some ⟨⟨.undecided k.1, l⟩, [.behavior sh.target]⟩, .undecided rfl k)
      | .unsat =>
        have hd : ar.dead sh.target = true := List.any_eq_true.2 ⟨_, hmem, by simp⟩
        if hb : ar.asked.boundsUnsat ar.ans = true ∧ ar.fits = true then
          (some ⟨⟨_, (LineOf.unreachable aimed (deadAssumes sc.firing)).1⟩, [.behavior sh.target]⟩,
            .unreachable rfl ar fun t =>
              ⟨sh.init, sh.byQuery, sh.byOwn, hb.2, sh.showsLine (t.2.2 _ hsh) hd (ar.asked.boundLines t hb.1 False)⟩)
        else
          (some ⟨⟨_, (LineOf.unreachableWithinBounds aimed (deadAssumes sc.firing) rm.name sv.b).1⟩,
            [.behavior sh.target]⟩,
            .unreachableWithinBounds rfl ar fun t =>
              ⟨sh.init, sh.byQuery, sh.byOwn, fun _ hF => sh.showsLine (t.2.2 _ hsh) hd (sh.boundFits hF)⟩)
  let judgedDeads := deads.attach.map fun ⟨d, hd⟩ => (⟨d.ask.target, deadOf d hd⟩ :
    (g : BehaviorTarget) × Option ProveLine × ProveVerdict (.behavior g))
  let dead := judgedDeads.filterMap (·.2.1)
  let run (a : Aimed v) (p : Option (ProveVerdict a.target)) : Except String (TargetRun v) := do
    if !opts.keeps s a.target none then return { toAimed := a, flow := .omitted }
    let some flow := Flow.ofProve (p.map (ProveEnd.of rm sv.b sc.firing unproved))
      | throw s!"service {s}, {a.target.key}: prove kept the target and gave it no verdict"
    -- A target a later stage judges carries a prove line that leaves it open (`Target.route_open`), which the exit code
    -- then reads: the line of its verdict's kind. A within-bounds verdict has a within-bounds kind line, since every
    -- service has a kind (`clock_mem_inputKinds`).
    if let .toExplore (.judged p _) := flow then
      if a.target.stepped && !lines.any (fun l => l.about.contains a.target && l.line.1 == p.verdict.verdict.kind) then
        throw s!"service {s}, {a.target.key}: prove sends the target on with no {p.verdict.verdict.kind.name} line"
    return { toAimed := a, flow }
  let behaviors ← judgedDeads.mapM fun ⟨g, _, p⟩ => run ⟨.behavior g, ()⟩ (some p)
  let others ← sc.others.mapM fun a => run a (verdict a)
  return { run := ⟨sv, behaviors ++ others⟩, lines, dead }

def proveStage (r : Run) : CliM (Option (Proven r.cm.checked)) := do
  let cm := r.cm
  let opts := r.opts
  let solver := r.solver
  let c := cm.checked
  let engine ← IO.asTask (prio := .dedicated) do return Sha256.hex (← IO.FS.readBinFile (← IO.appPath))
  let mut scopes : List ((sv : CheckedService c) × ServiceItems c sv) := []
  for sv in cm.services do
    match serviceItems c sv (opts.keeps sv.v.name) with
    | .ok r => scopes := scopes ++ [⟨sv, r⟩]
    | .error m => return ← stop m
  if let some kept := opts.only then
    let asks {w : ServiceV} : Item w (Obligation (Except String (Report w))) → Bool
      | .ready r => r.target?.isSome
      | .ask _ t _ => t.isSome
    let judged (s : String) (t : Target) : Bool := match t with
      | .pair .. => r.stages != .prove && opts.keeps s t none
      | _ => opts.keeps s t none
    let atKind {sv : CheckedService c} (sc : ServiceItems c sv) : Bool :=
      (inputKinds sv.v).any fun K => sc.kindTargets.any (·.target?.any (opts.keepsAt sv.v.name · K))
    unless scopes.any fun ⟨sv, sc⟩ => sc.asked.behaviors.any (· matches .asked _) || sc.items.any asks ||
        sc.targets.any (judged sv.v.name ·.target) || atKind sc do
      let names := scopes.flatMap fun ⟨sv, sc⟩ =>
        ((sc.targets.map (·.target)).filter fun t => match t with | .pair .. => false | _ => true).map fun t =>
          lineKey sv.v.name t none
      let such := match names with
        | n :: _ => s!", such as {n}"
        | [] => ""
      emit (LineOf.usage .arguments s!"--only {kept} keeps no target, so the run would judge \
        nothing: a key reads as <service>/<target>, as a line's only field prints it{such}")
      return none
  let inputs := [← IO.ofExcept (← IO.wait engine), Sha256.hex (programKey r.ir).1.toUTF8, r.name]
  -- Each service's questions as jobs: its behavior targets' dead questions, each read with its target, then its items in
  -- their order, each giving its report with the name a solver was asked it by.
  let mut names : Std.HashSet (List String) := {}
  let mut asked : Batch (Array ((s : (sv : CheckedService c) × ServiceItems c sv) ×
    Array (Except String (DeadRead s.2.asked)) × Array (Except String (Option (List String) × Report s.1.v)))) :=
    pure #[]
  for ⟨sv, sc⟩ in scopes do
    let s := sv.v.name
    let mut deads := #[]
    for hb : b in sc.asked.behaviors do
      match b, hb with
      | .unasked g, hb => deads := deads.push (Job.of (pure (.ok ⟨.unasked g, hb, ()⟩)))
      | .asked sh, hb =>
        let mut asks := []
        for ⟨inp, step, a⟩ in sh.asks do
          let name := ["shows", s, (Target.behavior sh.target).key, step]
          if names.contains name then return ← stop s!"two questions are named {name}"
          names := names.insert name
          asks := asks ++ [(name, Thunk.mk fun _ => showsAsk sv.L sh.target c.P inp a.1)]
        deads := deads.push (Job.of do
          return (← answerAll solver inputs asks).bind fun a =>
            (lineAnswerOf (fun _ => .ok (.model ())) a).map fun a => ⟨.asked sh, hb, a⟩)
    let mut jobs := #[]
    for it in sc.items do
      match it with
      | .ready rep => jobs := jobs.push (Job.of (pure (.ok (none, rep))))
      | .ask _ _ o =>
        if names.contains o.name then return ← stop s!"two questions are named {o.name}"
        names := names.insert o.name
        jobs := jobs.push (Job.of do
          pure ((o.read (← solver.ask (directKey inputs o.name) o.script)).map fun rep => (some o.name, rep)))
    asked := (fun xs ds rs => xs.push ⟨⟨sv, sc⟩, ds, rs⟩) <$> asked <*> (← Batch.all deads) <*> (← Batch.all jobs)
  let some results ← runAll solver opts.jobs #[] asked | return none
  let mut read : Array ((s : (sv : CheckedService c) × ServiceItems c sv) ×
    List (DeadRead s.2.asked) × List (Option (List String) × Report s.1.v)) := #[]
  for ⟨scope, ds, rs⟩ in results do
    match ds.toList.mapM id, rs.toList.mapM id with
    | .ok ds, .ok rs => read := read.push ⟨scope, ds, rs⟩
    | .error m, _ | _, .error m => return ← stop m
  for ⟨⟨sv, sc⟩, _, rs⟩ in read do
    if sc.bare then
      if let some at_ := rs.findSome? fun
          | (_, .kind _ _ step .bounds (.model _)) | (_, .kind _ _ step (.responseBounds _) (.model _)) => some step.text
          | _ => none then
        return ← stop s!"service {sv.v.name}, {at_}: a step left the bounds of a layout with no collection"
  let judged ← match read.toList.mapM fun ⟨⟨sv, sc⟩, ds, rs⟩ => judgeService r.rm opts sv sc ds rs with
    | .ok js => pure js
    | .error m => return ← stop m
  for j in judged do
    for l in j.lines do emit l.line.2
  for j in judged do
    for l in j.dead do emit l.line.2
  for j in judged do
    let v := j.run.sv.v
    for t in j.run.targets do
      if t.flow.prove?.any (·.verdict matches .notUnreachable _) then
        emit (LineOf.notUnreachable (t.aim (targetKey v.name t.target)))
  let undecided := (judged.flatMap fun j => j.lines ++ j.dead).countP (·.line.1 matches .undecided _)
  return some { services := judged.map (·.run), undecided, inputs }

end Tazuna.Cli
