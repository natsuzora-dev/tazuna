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

/-- What a line shows of a solver model to the question: nothing, for a bounds question; a step's counterexample, for
a fault target's; or, for a response's, also the trigger whose deadline the step lets go, where it is waiting, and the
parts it breaks. -/
abbrev KindQuestion.Shown {v : ServiceV} : KindQuestion v → Type
  | .bounds | .responseBounds _ => Unit
  | .fault _ => LineOf.Cex
  | .response _ => RespShown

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
  /-- Every target a fault of the service can break is one of them (`faultTargets_cover_checked`). -/
  faults : ∀ g ∈ faultTargetsOf sv.v, .fault g ∈ others
  /-- The lines on the initial state: each service invariant whose initial line `--only` keeps, with the state and the
  rules it breaks where the initial state breaks it. -/
  initial : List (String × Option (CanonicalWire × List String))
  bare : Bool
  initHolds : Bool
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

/-- The target questions each input kind has a line on (`groupsOf`): every fault and response target, where the initial
state breaks no invariant. -/
def ServiceItems.kindTargets {c : CheckedSpec} {sv : CheckedService c} (sc : ServiceItems c sv) :
    List (KindQuestion sv.v) :=
  if sc.initHolds then sc.questions else []

/-- Whether prove asks a question about a target or has a line on one at the initial state, which `--only` needs. -/
def ServiceItems.asksTarget {c : CheckedSpec} {sv : CheckedService c} (sc : ServiceItems c sv) : Bool :=
  !sc.initial.isEmpty || sc.initHolds && sc.asked.kinds.any fun ka =>
    ka.qs.1.2.any (fun q => q.target.isSome && ka.kept sc.o q) ||
      (List.finRange sv.v.responses.length).any fun j => keepsAt sc.o ka.inp (.response sv.v.responses[j].name)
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

/-- What the answer to a step's question at `here` reads as: for a fault target's, a model's counterexample that Lean's
evaluation confirms. -/
def stepAnswer (chk : Checked c.P v) (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true)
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
def respAnswer (chk : Checked c.P v) (L : Layout) (senv : ServiceEnv L v (shapes v)) (hc : v.caller.isData = true)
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

/-- Each behavior target with its dead questions, where the initial state breaks no invariant, but a query's target's,
which only a query's answer shows. No target is an own-only command's caller refusal (`byOwn_of_targets`). -/
def showsOf (sv : CheckedService c) (o : Only) (behaviors : List BehaviorTarget)
    (hown : ∀ g ∈ behaviors, g.byOwn sv.v = false) (kas : List (KindAsked sv))
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)) :
    List (BehaviorAsked sv) :=
  let ⟨xs, h⟩ := asksAll c kas
  behaviors.attach.map fun ⟨g, hg⟩ =>
    if hi : (Step.invariants (Step.State.init sv.v)).isEmpty then
      if hq : g.byQuery sv.v = false then
        if o.keeps (.behavior g) none then .asked ⟨g, List.isEmpty_iff.1 hi, hq, hown g hg, xs, h.trans hk⟩
        else .unasked g
      else .unasked g
    else .unasked g

def serviceItems (sv : CheckedService c) (o : Only) : ServiceItems c sv :=
  let v := sv.v
  let L := sv.L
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
  let s0 := Step.State.init v
  let broken := Step.broken (rulesAt v.invariants s0.records)
  let initial := faults.filterMap fun
    | .invariant none r =>
      if !o.keeps (.fault (.invariant none r)) (some "initial") then none
      else if broken.contains r then
        some (r, some ((stateWire (c.checked v sv.mem).machineNames s0).run' {}, broken))
      else some (r, none)
    | _ => none
  { others, initial, o, asked
    faults := fun _ hg => List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hg)))
    bare := L.types.all fun (t, _) => match t with
      | .table .. | .bag _ | .list _ => false
      | _ => true
    initHolds := (Step.invariants s0).isEmpty
    firing := v.timerAssumptions }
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



end

/-- An input kind's line on a fault or response target, with the facts its theorem rests on. -/
inductive KindLine (r : Answered) (K : InputKind) (q : KindQuestion r.sv.v) where
  | proved (backed : r.Trusted → r.KindBacked K q .proved)
  | withinBounds (backed : r.Trusted → r.KindBacked K q .withinBounds)

section
variable {c : CheckedSpec} {sv : CheckedService c} {o : Only}

theorem Kept.true_of_get? {α : Type} : {b : Bool} → {k : Kept b α} → {a : α} → Kept.get? k = some a → b = true
  | true, _, _, _ => rfl

/-- The answer the step's question holds about the fault target `g`, where it is the target's question and prove
asked it. -/
def KindRead.about? (kr : KindRead sv o) (g : FaultTarget) :
    ((q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × kr.Cell o q) → Option (LineAnswer LineOf.Cex)
  | ⟨⟨_, some g', _, _⟩, a⟩ => if g' = g then Kept.get? a else none
  | ⟨⟨_, none, _, _⟩, _⟩ => none

/-- The answer the step's bound question holds. -/
def KindRead.bound? (kr : KindRead sv o) :
    ((q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × kr.Cell o q) → Option (LineAnswer Unit)
  | ⟨⟨_, none, _, _⟩, a⟩ => some a
  | ⟨⟨_, some _, _, _⟩, _⟩ => none

/-- The status of a question about `g` is the status of the answer it holds about `g`, or skipped. -/
theorem KindRead.status_about (kr : KindRead sv o) {g : FaultTarget} :
    ∀ {p : (q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × kr.Cell o q}, p.1.target = some g →
      Kept.status p.2 = LineAnswer.status? (kr.about? g p)
  | ⟨⟨_, some g', _, _⟩, a⟩, h => by
    cases h
    simp only [KindRead.about?, Kept.status, ite_true]

/-- A question holding an answer about `g` is about `g`, and prove asked it. -/
theorem KindRead.about?_some {kr : KindRead sv o} {g : FaultTarget}
    {p : (q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × kr.Cell o q} {a : LineAnswer LineOf.Cex}
    (h : kr.about? g p = some a) : p.1.target = some g ∧ kr.kept o p.1 = true := by
  rcases p with ⟨⟨_, _ | g', _, _⟩, c⟩
  · simp [KindRead.about?] at h
  · simp only [KindRead.about?] at h
    split at h
    · rename_i e; subst e; exact ⟨rfl, Kept.true_of_get? h⟩
    · cases h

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

theorem firstModel_mem {α : Type} {as : List (InputStep × LineAnswer α)} {step : InputStep} {x : α}
    (h : firstModel as = some (step, x)) : (step, .model x) ∈ as := by
  obtain ⟨⟨st, a⟩, hm, he⟩ := List.exists_of_findSome?_eq_some h
  cases a <;> simp at he
  obtain ⟨rfl, rfl⟩ := he
  exact hm

theorem firstModel_some {α : Type} {as : List (InputStep × LineAnswer α)} {step : InputStep} {x : α}
    (h : (step, .model x) ∈ as) : ∃ y, firstModel as = some y := by
  cases e : firstModel as with
  | some y => exact ⟨y, rfl⟩
  | none => simpa using List.findSome?_eq_none_iff.1 e _ h

theorem firstModel_none_of {α : Type} {as : List (InputStep × LineAnswer α)} (h : ∀ a ∈ as, a.2 = .unsat) :
    firstModel as = none :=
  List.findSome?_eq_none_iff.2 fun a ha => by rcases a with ⟨_, _⟩; cases h _ ha; rfl

theorem firstUndecided_none_of {α : Type} {as : List (InputStep × LineAnswer α)} (h : ∀ a ∈ as, a.2 = .unsat) :
    firstUndecided as = none :=
  List.findSome?_eq_none_iff.2 fun a ha => by rcases a with ⟨_, _⟩; cases h _ ha; rfl

theorem firstUndecided_mem {α : Type} {as : List (InputStep × LineAnswer α)} {step : InputStep}
    {u : LineOf.Undecided} (h : firstUndecided as = some (step, u)) : (step, .undecided u) ∈ as := by
  obtain ⟨⟨st, a⟩, hm, he⟩ := List.exists_of_findSome?_eq_some h
  cases a <;> simp at he
  obtain ⟨rfl, rfl⟩ := he
  exact hm

theorem LineOf.undecided_fst (m : String) (limit : Int) (u : LineOf.Undecided) (oq : LineOf.OpenQuestion) :
    (LineOf.undecided m limit u oq).1 = u.verdict := by
  unfold LineOf.undecided; split <;> rfl

theorem LineOf.undecided_rests (m : String) (limit : Int) (u : LineOf.Undecided) (oq : LineOf.OpenQuestion) :
    (⟨_, (LineOf.undecided m limit u oq).2.2⟩ : (k : Kind) × LineOf.Rests k) =
      ⟨_, LineOf.undecidedRests m limit u.verdict⟩ := by
  unfold LineOf.undecided; split <;> rfl

/-- The first answer with no answer where none has a model: a model makes the line that step's counterexample. -/
def undecidedOf {α : Type} (as : List (InputStep × LineAnswer α)) : Option LineOf.Undecided :=
  match firstModel as with
  | some _ => none
  | none => (firstUndecided as).map (·.2)

namespace Answered
variable (r : Answered)

/-- The answers to the fault target's questions at the steps that take inputs of the kind `K`, in the steps' order. -/
def faultAnswers (K : InputKind) (g : FaultTarget) : List (InputStep × LineAnswer LineOf.Cex) :=
  r.read.kinds.flatMap fun kr =>
    if kr.inp.unsplitKind = some K.unsplit then (kr.cells.filterMap (kr.about? g)).map (kr.step, ·) else []

/-- The answers to the bound questions at the steps that take inputs of the kind `K`. -/
def boundAnswers (K : InputKind) : List (InputStep × LineAnswer Unit) :=
  r.read.kinds.flatMap fun kr =>
    if kr.inp.unsplitKind = some K.unsplit then (kr.cells.filterMap kr.bound?).map (kr.step, ·) else []

/-- The answers to the response's bound and target questions at the steps that take inputs of the kind `K`. -/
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

theorem of_mem_faultAnswers {K : InputKind} {g : FaultTarget} {x : InputStep × LineAnswer LineOf.Cex}
    (h : x ∈ r.faultAnswers K g) :
    ∃ kr ∈ r.read.kinds, kr.inp.unsplitKind = some K.unsplit ∧ ∃ p ∈ kr.cells, kr.about? g p = some x.2 := by
  obtain ⟨kr, hkr, h⟩ := List.mem_flatMap.1 h
  split at h
  · rename_i hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.1 ha
    exact ⟨kr, hkr, hk, p, hp, he⟩
  · cases h

theorem mem_respAnswers {K : InputKind} {j : Fin r.sv.v.responses.length} {rr : RespRead r.sv r.o (r.read.resp j).1.resp}
    (hrr : rr ∈ (r.read.resp j).1.asks) (he : rr.inp.unsplitKind = some K.unsplit) {x}
    (hx : Kept.get? rr.cell = some x) : (rr.step, x) ∈ r.respAnswers K j :=
  List.mem_flatMap.2 ⟨rr, hrr, by simp only [he, ↓reduceIte, hx]; exact List.mem_singleton_self _⟩

theorem of_mem_respAnswers {K : InputKind} {j : Fin r.sv.v.responses.length} {x}
    (h : x ∈ r.respAnswers K j) :
    ∃ rr ∈ (r.read.resp j).1.asks, rr.inp.unsplitKind = some K.unsplit ∧ Kept.get? rr.cell = some x.2 := by
  obtain ⟨rr, hrr, h⟩ := List.mem_flatMap.1 h
  split at h
  · rename_i hk
    cases e : Kept.get? rr.cell with
    | none => rw [e] at h; cases h
    | some y =>
      rw [e] at h
      obtain rfl := List.mem_singleton.1 h
      exact ⟨rr, hrr, hk, e⟩
  · cases h

/-- A step `K`'s line rests on is one prove asked. -/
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
      simp only [KindAsked.kept, hg]; exact keepsAt_of (mem_stepKinds.2 ⟨hK, he⟩) hk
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
    .proved fun t => ⟨r.read.init, hb.2, r.read.boundLines t hb.1 False, fun _ h =>
      let ⟨kr, hkr, e, hu⟩ := unsat h
      e ▸ KindRead.faultLine (t.1 kr hkr) hu fun _ _ _ => r.read.boundLines t hb.1 False kr.inp (e ▸ h.1)⟩
  else .withinBounds fun t => ⟨r.read.init, fun _ hF _ h =>
    let ⟨kr, hkr, e, hu⟩ := unsat h
    e ▸ KindRead.faultLine (t.1 kr hkr) hu fun _ _ hq => KindAsked.boundFits hq hF⟩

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
      exact keepsAt_of (mem_stepKinds.2 ⟨hK, he⟩) hk
    have hx := Kept.get?_of_true hkept rr.cell
    generalize Kept.get hkept rr.cell = x at hx
    obtain ⟨b, t⟩ := x
    have hm := Answered.mem_respAnswers hrr he hx
    rw [RespRead.status_of hx]
    have : t = .unsat := hu _ hm
    simp [this, LineAnswer.status]
  if hb : r.read.boundsUnsat = true ∧ r.fits = true ∧ rk.left = false ∧
      rk.asks.all fun rr => rr.inp.unsplitKind != some K.unsplit || rr.status.bound == .unsat then
    .proved fun t => ⟨r.read.init, hb.2.1, r.read.boundLines t hb.1 False, fun inp h =>
      let ⟨rr, hrr, e, he⟩ := asked h
      have hs := RespRead.reads (t.2.1 rk hrk rr hrr)
      hr ▸ e ▸ ⟨hs.1 (target hrr he), hs.2 (by
        have := List.all_eq_true.1 hb.2.2.2 rr hrr; rw [he] at this; simpa using this)⟩⟩
  else .withinBounds fun t => ⟨r.read.init, fun inp h =>
    let ⟨rr, hrr, e, he⟩ := asked h
    hr ▸ e ▸ (RespRead.reads (t.2.1 rk hrk rr hrr)).1 (target hrr he)⟩

/-- The input kinds and questions prove has a line on, in their order: for each input kind in `inputKinds`' order, one
per question at the steps that take its inputs (`asked`, by the step's place, in the order prove asked them), then one
per target question in `unnamed`, which no step's question names, as no step can break that target; or, where no step
takes them, one per target question in `targets` with no answer, as none of its inputs can change the state: a
query's, or an answer's where no request can be pending within the bounds. -/
def groupsOf {v : ServiceV} (kinds : List InputKind) (steps : List (Nat × List InputKind))
    (targets unnamed : List (KindQuestion v)) (asked : List (Nat × KindQuestion v)) :
    List ({K // K ∈ kinds} × KindQuestion v) :=
  kinds.attach.flatMap fun K =>
    let ks := (steps.filter (·.2.contains K.1)).map (·.1)
    if ks.isEmpty then targets.map (K, ·) else
      let mine := asked.filter (ks.contains ·.1)
      (mine.foldl (fun acc (_, q) => if acc.contains q then acc else acc ++ [q]) [] ++ unnamed).map (K, ·)

/-- Every input kind has a line on each target question: through the steps that take its inputs, or, where no step
does, a group of its own. -/
theorem groupsOf_covers {v : ServiceV} {kinds : List InputKind} {steps : List (Nat × List InputKind)}
    {targets unnamed : List (KindQuestion v)} {asked : List (Nat × KindQuestion v)} {K : InputKind} (hK : K ∈ kinds)
    {q : KindQuestion v} (hq : q ∈ targets) :
    (∃ st ∈ steps, K ∈ st.2) ∨ (⟨K, hK⟩, q) ∈ groupsOf kinds steps targets unnamed asked := by
  by_cases hs : ∃ st ∈ steps, K ∈ st.2
  · exact .inl hs
  · refine .inr (List.mem_flatMap.2 ⟨⟨K, hK⟩, List.mem_attach _ _, ?_⟩)
    have he : (steps.filter (·.2.contains K)).map (·.1) = [] := by
      simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.contains_iff_mem]
      exact fun st hst h => hs ⟨st, hst, h⟩
    simp only [he, List.isEmpty_nil, ite_true, List.mem_map]
    exact ⟨q, hq, rfl⟩

theorem groupsOf_dedup {v : ServiceV} : ∀ (l : List (Nat × KindQuestion v)) (acc : List (KindQuestion v))
    {q : KindQuestion v}, (q ∈ acc ∨ ∃ i, (i, q) ∈ l) →
      q ∈ l.foldl (fun acc (_, q) => if acc.contains q then acc else acc ++ [q]) acc
  | [], _, _, h => h.elim id fun ⟨_, h⟩ => nomatch h
  | (i, x) :: l, acc, q, h => by
    simp only [List.foldl_cons]
    refine groupsOf_dedup l _ ?_
    rcases h with h | ⟨j, hj⟩
    · exact .inl (by split <;> simp [h])
    · rcases List.mem_cons.1 hj with e | hj
      · cases e
        refine .inl ?_
        split
        · rename_i hc; simpa using hc
        · simp
      · exact .inr ⟨j, hj⟩

/-- A question asked at a step that takes inputs of `K` is one of `K`'s groups. -/
theorem groupsOf_asked {v : ServiceV} {kinds : List InputKind} {steps : List (Nat × List InputKind)}
    {targets unnamed : List (KindQuestion v)} {asked : List (Nat × KindQuestion v)} {K : InputKind} (hK : K ∈ kinds)
    {i : Nat} {ks : List InputKind} (hs : (i, ks) ∈ steps) (hk : K ∈ ks) {q : KindQuestion v} (hq : (i, q) ∈ asked) :
    (⟨K, hK⟩, q) ∈ groupsOf kinds steps targets unnamed asked := by
  refine List.mem_flatMap.2 ⟨⟨K, hK⟩, List.mem_attach _ _, ?_⟩
  have hi : i ∈ (steps.filter (·.2.contains K)).map (·.1) :=
    List.mem_map.2 ⟨(i, ks), List.mem_filter.2 ⟨hs, by simpa using hk⟩, rfl⟩
  have hne : ((steps.filter (·.2.contains K)).map (·.1)).isEmpty = false := by
    cases e : (steps.filter (·.2.contains K)).map (·.1) with
    | nil => rw [e] at hi; cases hi
    | cons => rfl
  simp only [hne, Bool.false_eq_true, ite_false]
  exact List.mem_map.2 ⟨q, List.mem_append_left _
    (groupsOf_dedup _ [] (.inr ⟨i, List.mem_filter.2 ⟨hq, by simpa using hi⟩⟩)), rfl⟩

/-- A target question no step names is one of every kind's groups. -/
theorem groupsOf_unnamed {v : ServiceV} {kinds : List InputKind} {steps : List (Nat × List InputKind)}
    {targets unnamed : List (KindQuestion v)} {asked : List (Nat × KindQuestion v)} {K : InputKind} (hK : K ∈ kinds)
    {q : KindQuestion v} (hq : q ∈ targets) (hu : q ∈ unnamed) :
    (⟨K, hK⟩, q) ∈ groupsOf kinds steps targets unnamed asked := by
  refine List.mem_flatMap.2 ⟨⟨K, hK⟩, List.mem_attach _ _, ?_⟩
  simp only
  split
  · exact List.mem_map.2 ⟨q, hq, rfl⟩
  · exact List.mem_map.2 ⟨q, List.mem_append_right _ hu, rfl⟩

def initialLine (service rule : String) (broken : Option (CanonicalWire × List String)) : RestedLine :=
  let only := lineKey service (.fault (.invariant none rule)) (some "initial")
  match broken with
  | none => ⟨_, LineOf.initialKept service rule only, {}⟩
  | some (state, rules) => ⟨_, LineOf.initialBroken service rule only state rules, {}⟩

/-- The line of an input kind on one question, where `--only` keeps it: a bound question's only where it has no
answer; a target question's a model's counterexample, else an open question, else the line its unsat answers give. -/
def lineOf (r : Answered) (m : RunModel) (unproved : List Target) {rt : Ty} (whole : BoundsV rt)
    (firing : List Assumed) (K : {K // K ∈ inputKinds r.sv.v}) (q : KindQuestion r.sv.v) : Option RestedLine :=
  match q with
  | .bounds => (firstUndecided (r.boundAnswers K.1)).map fun (step, u) => undecided u (.bounds s K.1 step)
  | .responseBounds j =>
    if r.o.at (.response r.sv.v.responses[j].name) K.1 then
      (firstUndecided ((r.respAnswers K.1 j).map fun x => (x.1, x.2.1))).map fun (step, u) =>
        undecided u (.target (aimed (.ofResponse j)) true K.1 step)
    else none
  | .fault g =>
    if hk : r.o.at (.fault g) K.1 then
      let it : Aimed r.sv.v := ⟨.fault g, ()⟩
      let as := r.faultAnswers K.1 g
      match hm : firstModel as with
      | some (step, cex) =>
        some ⟨_, LineOf.unprovedFault (aimed it) g K.1 step cex (lineAssumes firing unproved it.target)⟩
      | none => match hd : firstUndecided as with
        | some (step, u) => some (undecided u (.target (aimed it) false K.1 step))
        | none => some (kindLine it (faultLine r K.1 K.2 g hk (unsat_of_none hm hd)))
    else none
  | .response j =>
    if hk : r.o.at (.response r.sv.v.responses[j].name) K.1 then
      let it := Aimed.ofResponse j
      let as := r.respTargets K.1 j
      match hm : firstModel as with
      | some (step, cex, trigger, bs) =>
        some ⟨_, LineOf.unprovedResponse (aimed it) r.sv.v.responses[j].name K.1 step cex trigger bs
          (lineAssumes firing unproved it.target)⟩
      | none => match hd : firstUndecided as with
        | some (step, u) => some (undecided u (.target (aimed it) false K.1 step))
        | none => some (kindLine it (respLine r K.1 K.2 j hk fun a ha =>
          unsat_of_none hm hd (a.1, a.2.2) (List.mem_map.2 ⟨a, ha, rfl⟩)))
    else none
where
  s : String := r.sv.v.name
  aimed (a : Aimed r.sv.v) : LineOf.Aim := a.aim (lineKey s a.target (some K.1.text))
  undecided (u : LineOf.Undecided) (oq : LineOf.OpenQuestion) : RestedLine :=
    let ⟨k, l⟩ := LineOf.undecided m.name m.model.resourceLimit u oq
    ⟨.undecided k.1, l⟩
  kindLine {q : KindQuestion r.sv.v} (it : Aimed r.sv.v) : KindLine r K.1 q → RestedLine
    | .proved _ => ⟨_, LineOf.proved (aimed it) K.1 (lineAssumes firing unproved it.target)⟩
    | .withinBounds _ => ⟨_, LineOf.withinBounds (aimed it) K.1 (lineAssumes firing unproved it.target) m.name whole⟩

namespace Answered
variable (r : Answered)

/-- The questions asked at each step, by the step's place: each response's bound and target question where `--only`
keeps the response at a kind the step takes, and each question the step asked. -/
def askedAt : List (Nat × KindQuestion r.sv.v) :=
  r.read.kinds.flatMap fun kr =>
    ((List.finRange r.sv.v.responses.length).filter fun j => keepsAt r.o kr.inp (.response r.sv.v.responses[j].name)).flatMap
      (fun j => [(kr.index, .responseBounds j), (kr.index, .response j)]) ++
    (kr.cells.filter fun p => kr.kept r.o p.1).map fun p => (kr.index, KindQuestion.ofTarget p.1.target)

/-- The fault target questions of `targets` that no step's question names. -/
def unnamed (targets : List (KindQuestion r.sv.v)) : List (KindQuestion r.sv.v) :=
  targets.filter fun
    | .fault g => !r.read.kinds.any fun kr => kr.cells.any (·.1.target == some g)
    | _ => false

/-- The input kinds and questions prove has a line on (`groupsOf`), `targets` being the target questions of a kind no
step takes. -/
def groups (targets : List (KindQuestion r.sv.v)) : List ({K // K ∈ inputKinds r.sv.v} × KindQuestion r.sv.v) :=
  groupsOf (inputKinds r.sv.v) (r.read.kinds.map fun kr => (kr.index, stepKinds kr.inp)) targets (r.unnamed targets)
    r.askedAt

/-- Each input kind's line on each question it has a line on, with the question. -/
def kindLines (m : RunModel) (unproved : List Target) {rt : Ty} (whole : BoundsV rt) (firing : List Assumed)
    (targets : List (KindQuestion r.sv.v)) : List (KindQuestion r.sv.v × RestedLine) :=
  (r.groups targets).filterMap fun (K, q) => (lineOf r m unproved whole firing K q).map (q, ·)

variable {r}

theorem mem_kindLines {m : RunModel} {unproved : List Target} {rt : Ty} {whole : BoundsV rt} {firing : List Assumed}
    {targets : List (KindQuestion r.sv.v)} {K : {K // K ∈ inputKinds r.sv.v}} {q : KindQuestion r.sv.v}
    (hg : (K, q) ∈ r.groups targets) {l : RestedLine} (hl : lineOf r m unproved whole firing K q = some l) :
    (q, l) ∈ r.kindLines m unproved whole firing targets :=
  List.mem_filterMap.2 ⟨(K, q), hg, by simp [hl]⟩

/-- A question a step that takes inputs of `K` asked is one of `K`'s groups. -/
theorem groups_of {targets : List (KindQuestion r.sv.v)} {K : InputKind} (hK : K ∈ inputKinds r.sv.v)
    {kr : KindRead r.sv r.o} (hkr : kr ∈ r.read.kinds) (he : kr.inp.unsplitKind = some K.unsplit)
    {q : KindQuestion r.sv.v} (hq : (kr.index, q) ∈ r.askedAt) : (⟨K, hK⟩, q) ∈ r.groups targets :=
  groupsOf_asked hK (List.mem_map.2 ⟨kr, hkr, rfl⟩) (mem_stepKinds.2 ⟨hK, he⟩) hq

end Answered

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
  | .undecided _ k => LineOf.undecidedRests rm.name rm.model.resourceLimit k
  | .violated _ | .unasked _ | .notUnreachable _ => {}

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
  /-- The `Undecided` lines prove printed, one per question it left undecided, a behavior target's step questions
  counting as one. -/
  undecided : Nat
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

theorem faultVerdict_eq_proved {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .proved) : fits = true ∧ ks.all (·.bound == .unsat) = true := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hc; simpa using hc
  · cases h

theorem faultVerdict_eq_within {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .withinBounds) : ¬(fits = true ∧ ks.all (·.bound == .unsat) = true) := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hc; intro ⟨h1, h2⟩; exact hc (by simp [h1, h2])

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

theorem responseVerdict_eq_proved {rs : List RespStatus} {fits : Bool} {ks : List KindStatus}
    (h : responseVerdict rs fits ks = .proved) :
    fits = true ∧ ks.all (·.bound == .unsat) = true ∧ rs.all (·.bound == .unsat) = true := by
  unfold responseVerdict at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · cases h

theorem responseVerdict_eq_within {rs : List RespStatus} {fits : Bool} {ks : List KindStatus}
    (h : responseVerdict rs fits ks = .withinBounds) :
    ¬(fits = true ∧ ks.all (·.bound == .unsat) = true ∧ rs.all (·.bound == .unsat) = true) := by
  unfold responseVerdict at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hc; intro ⟨h1, h2, h3⟩; exact hc (by simp [h1, h2, h3])

namespace Answered
variable (r : Answered)

/-- What the fault target's questions at every step came to together. -/
abbrev faultStatus (g : FaultTarget) : FaultVerdict := faultVerdict g r.fits (r.read.statuses.map (·.2))

/-- What the response's questions at every step came to together. -/
abbrev respStatus (j : Fin r.sv.v.responses.length) : ResponseVerdict :=
  responseVerdict (((r.read.resp j).1.asks.map fun rr => (rr.inp, rr.status)).map (·.2)) r.fits
    (r.read.statuses.map (·.2))

/-- The undecided verdict on the fault target: the first input kind's, in `inputKinds`' order, whose line on it is
undecided. -/
def faultSource (g : FaultTarget) : Option UndecidedVerdict :=
  (inputKinds r.sv.v).findSome? fun K =>
    if r.o.at (.fault g) K then (undecidedOf (r.faultAnswers K g)).map (·.verdict) else none

/-- The undecided verdict on the response: the first input kind's whose line on it is undecided. -/
def respSource (j : Fin r.sv.v.responses.length) : Option UndecidedVerdict :=
  (inputKinds r.sv.v).findSome? fun K =>
    if r.o.at (.response r.sv.v.responses[j].name) K then
      (undecidedOf (r.respTargets K j)).map (·.verdict)
    else none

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

theorem meeting_of {g : FaultTarget} {kr : KindRead r.sv r.o} (hkr : kr ∈ r.read.kinds) {p} (hp : p ∈ kr.cells)
    (hg : p.1.target = some g) : Kept.status p.2 ∈ meetingStatuses g (r.read.statuses.map (·.2)) := by
  refine List.mem_flatMap.2 ⟨kr.kindStatus, ?_, ?_⟩
  · simpa [ServiceRead.statuses, List.map_map] using ⟨kr, hkr, rfl⟩
  · exact List.mem_map.2 ⟨(g, Kept.status p.2), List.mem_filter.2
      ⟨List.mem_filterMap.2 ⟨p, hp, by simp [hg]⟩, by simp⟩, rfl⟩

/-- `--only` keeps every question about a target it keeps whole, so none of them is skipped. -/
theorem faultStatus_ne_skipped {g : FaultTarget} (hw : r.o.keeps (.fault g) none = true) :
    r.faultStatus g ≠ .skipped := fun h => by
  obtain ⟨kr, hkr, p, hp, hg, hs⟩ := of_meeting (faultVerdict_skipped h)
  have := Kept.status_skipped hs
  simp only [KindAsked.kept, hg, keepsAt_whole kr.mem hw] at this
  cases this

/-- An undecided fault target has an input kind whose line on it is undecided. -/
theorem faultSource_isSome {g : FaultTarget} (h : r.faultStatus g = .undecided)
    (hw : r.o.keeps (.fault g) none = true) : (r.faultSource g).isSome := by
  obtain ⟨hsat, hund⟩ := faultVerdict_undecided h
  obtain ⟨kr, hkr, p, hp, hg, hs⟩ := of_meeting hund
  obtain ⟨K, hK⟩ := stepKinds_listed kr.mem
  obtain ⟨hKl, he⟩ := mem_stepKinds.1 hK
  have hab := kr.status_about hg
  rw [hs] at hab
  obtain ⟨a, ha, hau⟩ : ∃ a, kr.about? g p = some a ∧ a.status = .undecided := by
    cases e : kr.about? g p with
    | none => rw [e] at hab; simp [LineAnswer.status?] at hab
    | some a => rw [e] at hab; exact ⟨a, rfl, hab.symm⟩
  obtain ⟨u, rfl⟩ : ∃ u, a = .undecided u := by
    cases a with
    | undecided u => exact ⟨u, rfl⟩
    | _ => simp [LineAnswer.status] at hau
  have hmem := mem_faultAnswers hkr he hp ha
  have hk : r.o.at (.fault g) K = true := r.o.whole _ _ hw
  have hm : firstModel (r.faultAnswers K g) = none := by
    cases e : firstModel (r.faultAnswers K g) with
    | none => rfl
    | some x =>
      obtain ⟨st, cx⟩ := x
      obtain ⟨kr', hkr', -, p', hp', ha'⟩ := of_mem_faultAnswers (firstModel_mem e)
      have hg' : p'.1.target = some g := by
        rcases p' with ⟨⟨_, _ | g', _, _⟩, _⟩ <;> simp [KindRead.about?] at ha'
        exact congrArg some ha'.1
      have hst : Kept.status p'.2 = .sat := by rw [kr'.status_about hg', ha']; rfl
      exact absurd (hst ▸ meeting_of hkr' hp' hg') hsat
  have hsome : (undecidedOf (r.faultAnswers K g)).isSome := by
    simp only [undecidedOf, hm, Option.isSome_map]
    exact firstUndecided_of hmem
  cases e : r.faultSource g with
  | some _ => rfl
  | none =>
    have := List.findSome?_eq_none_iff.1 e K hKl
    simp only [hk, ite_true, Option.map_eq_none_iff] at this
    simp [this] at hsome

theorem respRead_mem {j : Fin r.sv.v.responses.length} {rr : RespRead r.sv r.o (r.read.resp j).1.resp}
    (hrr : rr ∈ (r.read.resp j).1.asks) : rr.inp ∈ proveInputs r.sv.v (shapes r.sv.v) r.sv.senv.nT (stateWidth r.sv.v) := by
  rw [← (r.read.resp j).1.inputs]; exact List.mem_map.2 ⟨rr, hrr, rfl⟩

theorem respKept {j : Fin r.sv.v.responses.length} (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true)
    {rr : RespRead r.sv r.o (r.read.resp j).1.resp} (hrr : rr ∈ (r.read.resp j).1.asks) : rr.kept r.o = true := by
  simp only [RespAsked.kept, (r.read.resp j).2.2]
  exact keepsAt_whole (respRead_mem hrr) hw

theorem respStatus_ne_skipped {j : Fin r.sv.v.responses.length}
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) : r.respStatus j ≠ .skipped := fun h => by
  obtain ⟨st, hst, hs⟩ := responseVerdict_skipped h
  simp only [List.map_map, List.mem_map, Function.comp_def] at hst
  obtain ⟨rr, hrr, rfl⟩ := hst
  have hx := Kept.get?_of_true (respKept hw hrr) rr.cell
  generalize Kept.get (respKept hw hrr) rr.cell = x at hx
  obtain ⟨b, t⟩ := x
  rw [RespRead.status_of hx] at hs
  cases t <;> simp [LineAnswer.status] at hs

theorem respSource_isSome {j : Fin r.sv.v.responses.length} (h : r.respStatus j = .undecided)
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) : (r.respSource j).isSome := by
  obtain ⟨hsat, st, hst, hund⟩ := responseVerdict_undecided h
  simp only [List.map_map, List.mem_map, Function.comp_def] at hst
  obtain ⟨rr, hrr, rfl⟩ := hst
  have hx := Kept.get?_of_true (respKept hw hrr) rr.cell
  generalize Kept.get (respKept hw hrr) rr.cell = x at hx
  obtain ⟨b, t⟩ := x
  rw [RespRead.status_of hx] at hund
  obtain ⟨u, rfl⟩ : ∃ u, t = .undecided u := by
    cases t with
    | undecided u => exact ⟨u, rfl⟩
    | _ => simp [LineAnswer.status] at hund
  obtain ⟨K, hK⟩ := stepKinds_listed (respRead_mem hrr)
  obtain ⟨hKl, he⟩ := mem_stepKinds.1 hK
  have hmem : (rr.step, LineAnswer.undecided u) ∈ r.respTargets K j :=
    List.mem_map.2 ⟨_, mem_respAnswers hrr he hx, rfl⟩
  have hk : r.o.at (.response r.sv.v.responses[j].name) K = true := r.o.whole _ _ hw
  have hm : firstModel (r.respTargets K j) = none := by
    cases e : firstModel (r.respTargets K j) with
    | none => rfl
    | some x =>
      obtain ⟨st, cx⟩ := x
      obtain ⟨⟨ys, yb, yt⟩, hy, hye⟩ := List.mem_map.1 (firstModel_mem e)
      simp only [Prod.mk.injEq] at hye
      obtain ⟨-, rfl⟩ := hye
      obtain ⟨rr', hrr', -, hx'⟩ := of_mem_respAnswers hy
      have := hsat rr'.status (List.mem_map.2 ⟨(rr'.inp, rr'.status), List.mem_map.2 ⟨rr', hrr', rfl⟩, rfl⟩)
      rw [RespRead.status_of hx'] at this
      exact absurd rfl this
  have hsome : (undecidedOf (r.respTargets K j)).isSome := by
    simp only [undecidedOf, hm, Option.isSome_map]
    exact firstUndecided_of hmem
  cases e : r.respSource j with
  | some _ => rfl
  | none =>
    have := List.findSome?_eq_none_iff.1 e K hKl
    simp only [hk, ite_true, Option.map_eq_none_iff] at this
    simp [this] at hsome

/-- prove's verdict on a fault target `--only` keeps whole, where the initial state breaks no invariant. -/
def faultEnd (g : FaultTarget) (hw : r.o.keeps (.fault g) none = true) : ProveVerdict (.fault g) :=
  match h : r.faultStatus g with
  | .proved => .proved rfl r fun t => ⟨r.read.init, _, r.read.read t, h⟩
  | .withinBounds => .withinBounds rfl r fun t => ⟨r.read.init, _, _, r.read.read t, h⟩
  | .unproved => .unproved rfl
  | .undecided => .undecided rfl ((r.faultSource g).get (faultSource_isSome h hw))
  | .skipped => absurd h (faultStatus_ne_skipped hw)

/-- prove's verdict on a response `--only` keeps whole, where the initial state breaks no invariant. -/
def respEnd (j : Fin r.sv.v.responses.length) (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) :
    ProveVerdict (.response r.sv.v.responses[j].name) :=
  match h : r.respStatus j with
  | .proved => .proved rfl r fun t =>
    ⟨r.read.init, _, by rw [(r.read.resp j).2.2]; exact List.getElem_mem _, by rw [(r.read.resp j).2.2], _, _,
      r.read.read t, RespKindsRead.read t (r.read.resp j).2.1, h⟩
  | .withinBounds => .withinBounds rfl r fun t =>
    ⟨r.read.init, _, by rw [(r.read.resp j).2.2]; exact List.getElem_mem _, by rw [(r.read.resp j).2.2], _, _, _,
      r.read.read t, RespKindsRead.read t (r.read.resp j).2.1, h⟩
  | .unproved => .unproved rfl
  | .undecided => .undecided rfl ((r.respSource j).get (respSource_isSome h hw))
  | .skipped => absurd h (respStatus_ne_skipped hw)

/-- What the line of a target that holds rests on: its assumptions, and the scope where it holds within the bounds,
as `ProveVerdict.rests` gives them. -/
def holdsRests (m : RunModel) {rt : Ty} (whole : BoundsV rt) (as : List Assumed) (c : Prop) [Decidable c] :
    (k : Kind) × LineOf.Rests k :=
  if c then ⟨.prove .proved, { assumes := some (LineOf.assumes as) }⟩
  else ⟨.prove .withinBounds,
    { assumes := some (LineOf.assumes as), scope := some (LineOf.boundsScope m.name whole .withinBounds) }⟩

section
variable {m : RunModel} {unproved : List Target} {rt : Ty} {whole : BoundsV rt} {firing : List Assumed}
  {targets : List (KindQuestion r.sv.v)}

theorem lineOf_undecided_rests (u : LineOf.Undecided) (oq : LineOf.OpenQuestion) :
    (lineOf.undecided m u oq).rests = ⟨_, LineOf.undecidedRests m.name m.model.resourceLimit u.verdict⟩ := by
  unfold lineOf.undecided
  have h1 := LineOf.undecided_fst m.name m.model.resourceLimit u oq
  have h2 := LineOf.undecided_rests m.name m.model.resourceLimit u oq
  revert h1 h2
  cases LineOf.undecided m.name m.model.resourceLimit u oq
  intro h1 h2; subst h1; exact h2

theorem lineOf_faultModel {K : {K // K ∈ inputKinds r.sv.v}} {g : FaultTarget} (hk : r.o.at (.fault g) K.1 = true)
    {y} (hm : firstModel (r.faultAnswers K.1 g) = some y) :
    ∃ l, lineOf r m unproved whole firing K (.fault g) = some l ∧
      l.rests = ⟨.prove .unproved, { assumes := some (LineOf.assumes (lineAssumes firing unproved (.fault g))) }⟩ := by
  simp only [lineOf, hk, dite_true]
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i hm'; rw [hm] at hm'; cases hm'

theorem lineOf_faultUndecided {K : {K // K ∈ inputKinds r.sv.v}} {g : FaultTarget}
    (hk : r.o.at (.fault g) K.1 = true) (hm : firstModel (r.faultAnswers K.1 g) = none) {st : InputStep}
    {u : LineOf.Undecided} (hd : firstUndecided (r.faultAnswers K.1 g) = some (st, u)) :
    ∃ l, lineOf r m unproved whole firing K (.fault g) = some l ∧
      l.rests = ⟨_, LineOf.undecidedRests m.name m.model.resourceLimit u.verdict⟩ := by
  simp only [lineOf, hk, dite_true]
  split
  · rename_i hm'; rw [hm] at hm'; cases hm'
  · split
    · rename_i hd'; rw [hd] at hd'; cases hd'; exact ⟨_, rfl, lineOf_undecided_rests _ _⟩
    · rename_i hd'; rw [hd] at hd'; cases hd'

theorem lineOf_respModel {K : {K // K ∈ inputKinds r.sv.v}} {j : Fin r.sv.v.responses.length}
    (hk : r.o.at (.response r.sv.v.responses[j].name) K.1 = true) {y}
    (hm : firstModel (r.respTargets K.1 j) = some y) :
    ∃ l, lineOf r m unproved whole firing K (.response j) = some l ∧
      l.rests = ⟨.prove .unproved,
        { assumes := some (LineOf.assumes (lineAssumes firing unproved (.response r.sv.v.responses[j].name))) }⟩ := by
  simp only [lineOf, hk, dite_true]
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i hm'; rw [hm] at hm'; cases hm'

theorem lineOf_respUndecided {K : {K // K ∈ inputKinds r.sv.v}} {j : Fin r.sv.v.responses.length}
    (hk : r.o.at (.response r.sv.v.responses[j].name) K.1 = true) (hm : firstModel (r.respTargets K.1 j) = none)
    {st : InputStep} {u : LineOf.Undecided} (hd : firstUndecided (r.respTargets K.1 j) = some (st, u)) :
    ∃ l, lineOf r m unproved whole firing K (.response j) = some l ∧
      l.rests = ⟨_, LineOf.undecidedRests m.name m.model.resourceLimit u.verdict⟩ := by
  simp only [lineOf, hk, dite_true]
  split
  · rename_i hm'; rw [hm] at hm'; cases hm'
  · split
    · rename_i hd'; rw [hd] at hd'; cases hd'; exact ⟨_, rfl, lineOf_undecided_rests _ _⟩
    · rename_i hd'; rw [hd] at hd'; cases hd'

theorem askedAt_fault {kr : KindRead r.sv r.o} (hkr : kr ∈ r.read.kinds) {p} (hp : p ∈ kr.cells) {g : FaultTarget}
    (hg : p.1.target = some g) (hkept : kr.kept r.o p.1 = true) : (kr.index, KindQuestion.fault g) ∈ r.askedAt :=
  List.mem_flatMap.2 ⟨kr, hkr, List.mem_append_right _
    (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, hkept⟩, by simp [hg, KindQuestion.ofTarget]⟩)⟩

theorem askedAt_response {kr : KindRead r.sv r.o} (hkr : kr ∈ r.read.kinds) {j : Fin r.sv.v.responses.length}
    (hk : keepsAt r.o kr.inp (.response r.sv.v.responses[j].name) = true) :
    (kr.index, KindQuestion.response j) ∈ r.askedAt :=
  List.mem_flatMap.2 ⟨kr, hkr, List.mem_append_left _
    (List.mem_flatMap.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange _, hk⟩, by simp⟩)⟩

/-- A fault target a step's answer leaves unproved has that kind's `Prove.unproved` line. -/
theorem faultLine_unproved {g : FaultTarget} (hw : r.o.keeps (.fault g) none = true)
    (h : r.faultStatus g = .unproved) :
    ∃ x ∈ r.kindLines m unproved whole firing targets, x.1 = .fault g ∧
      x.2.rests = ⟨.prove .unproved, { assumes := some (LineOf.assumes (lineAssumes firing unproved (.fault g))) }⟩ := by
  obtain ⟨kr, hkr, p, hp, hg, hs⟩ := of_meeting (faultVerdict_unproved h)
  have hab := kr.status_about hg
  rw [hs] at hab
  obtain ⟨cx, ha⟩ : ∃ cx, kr.about? g p = some (.model cx) := by
    cases e : kr.about? g p with
    | none => rw [e] at hab; simp [LineAnswer.status?] at hab
    | some a =>
      rw [e] at hab
      cases a with
      | model cx => exact ⟨cx, rfl⟩
      | _ => simp [LineAnswer.status?, LineAnswer.status] at hab
  obtain ⟨K, hK⟩ := stepKinds_listed kr.mem
  obtain ⟨hKl, he⟩ := mem_stepKinds.1 hK
  obtain ⟨y, hy⟩ := firstModel_some (mem_faultAnswers hkr he hp ha)
  obtain ⟨l, hl, hk⟩ := lineOf_faultModel (m := m) (unproved := unproved) (whole := whole) (firing := firing)
    (K := ⟨K, hKl⟩) (r.o.whole _ _ hw) hy
  exact ⟨_, mem_kindLines (groups_of hKl hkr he (askedAt_fault hkr hp hg (KindRead.about?_some ha).2)) hl, rfl, hk⟩

/-- The kind an undecided fault target's verdict is taken from has its `Undecided` line on the target. -/
theorem faultLine_undecided {g : FaultTarget} {u : UndecidedVerdict} (h : r.faultSource g = some u) :
    ∃ x ∈ r.kindLines m unproved whole firing targets, x.1 = .fault g ∧
      x.2.rests = ⟨_, LineOf.undecidedRests m.name m.model.resourceLimit u⟩ := by
  obtain ⟨K, hKl, hK⟩ := List.exists_of_findSome?_eq_some h
  split at hK
  · rename_i hk
    obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hK
    simp only [undecidedOf] at hu'
    split at hu'
    · cases hu'
    · rename_i hm
      obtain ⟨⟨st, u''⟩, hd, rfl⟩ := Option.map_eq_some_iff.1 hu'
      obtain ⟨kr, hkr, he, p, hp, ha⟩ := of_mem_faultAnswers (firstUndecided_mem hd)
      obtain ⟨hg, hkept⟩ := KindRead.about?_some ha
      obtain ⟨l, hl, hk'⟩ := lineOf_faultUndecided (m := m) (unproved := unproved) (whole := whole)
        (firing := firing) (K := ⟨K, hKl⟩) hk hm hd
      exact ⟨_, mem_kindLines (groups_of hKl hkr he (askedAt_fault hkr hp hg hkept)) hl, rfl, hk'⟩
  · cases hK

/-- A response a step's answer leaves unproved has that kind's `Prove.unproved` line. -/
theorem respLine_unproved {j : Fin r.sv.v.responses.length}
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) (h : r.respStatus j = .unproved) :
    ∃ x ∈ r.kindLines m unproved whole firing targets, x.1 = .response j ∧
      x.2.rests = ⟨.prove .unproved,
        { assumes := some (LineOf.assumes (lineAssumes firing unproved (.response r.sv.v.responses[j].name))) }⟩ := by
  obtain ⟨st, hst, hsat⟩ := responseVerdict_unproved h
  simp only [List.map_map, List.mem_map, Function.comp_def] at hst
  obtain ⟨rr, hrr, rfl⟩ := hst
  have hx := Kept.get?_of_true (respKept hw hrr) rr.cell
  generalize Kept.get (respKept hw hrr) rr.cell = x at hx
  obtain ⟨b, t⟩ := x
  rw [RespRead.status_of hx] at hsat
  obtain ⟨cx, rfl⟩ : ∃ cx, t = .model cx := by
    cases t with
    | model cx => exact ⟨cx, rfl⟩
    | _ => simp [LineAnswer.status] at hsat
  obtain ⟨K, hK⟩ := stepKinds_listed (respRead_mem hrr)
  obtain ⟨hKl, he⟩ := mem_stepKinds.1 hK
  obtain ⟨kr, hkr, hki⟩ := takes_asked (r := r) (K := K) ⟨respRead_mem hrr, he⟩
  obtain ⟨y, hy⟩ := firstModel_some (List.mem_map.2 ⟨_, mem_respAnswers hrr he hx, rfl⟩ :
    (rr.step, LineAnswer.model cx) ∈ r.respTargets K j)
  obtain ⟨l, hl, hk⟩ := lineOf_respModel (m := m) (unproved := unproved) (whole := whole) (firing := firing)
    (K := ⟨K, hKl⟩) (r.o.whole _ _ hw) hy
  exact ⟨_, mem_kindLines (groups_of hKl hkr (by rw [hki]; exact he)
    (askedAt_response hkr (keepsAt_whole kr.mem hw))) hl, rfl, hk⟩

/-- The kind an undecided response's verdict is taken from has its `Undecided` line on the response. -/
theorem respLine_undecided {j : Fin r.sv.v.responses.length} {u : UndecidedVerdict}
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) (h : r.respSource j = some u) :
    ∃ x ∈ r.kindLines m unproved whole firing targets, x.1 = .response j ∧
      x.2.rests = ⟨_, LineOf.undecidedRests m.name m.model.resourceLimit u⟩ := by
  obtain ⟨K, hKl, hK⟩ := List.exists_of_findSome?_eq_some h
  split at hK
  · rename_i hk
    obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hK
    simp only [undecidedOf] at hu'
    split at hu'
    · cases hu'
    · rename_i hm
      obtain ⟨⟨st, u''⟩, hd, rfl⟩ := Option.map_eq_some_iff.1 hu'
      obtain ⟨⟨st', bt⟩, hmem, he'⟩ := List.mem_map.1 (firstUndecided_mem hd)
      obtain ⟨rr, hrr, he, -⟩ := of_mem_respAnswers hmem
      obtain ⟨kr, hkr, hki⟩ := takes_asked (r := r) (K := K) ⟨respRead_mem hrr, he⟩
      obtain ⟨l, hl, hk'⟩ := lineOf_respUndecided (m := m) (unproved := unproved) (whole := whole)
        (firing := firing) (K := ⟨K, hKl⟩) hk hm hd
      exact ⟨_, mem_kindLines (groups_of hKl hkr (by rw [hki]; exact he)
        (askedAt_response hkr (keepsAt_whole kr.mem hw))) hl, rfl, hk'⟩
  · cases hK


theorem lineOf_faultUnsat {K : {K // K ∈ inputKinds r.sv.v}} {g : FaultTarget} (hk : r.o.at (.fault g) K.1 = true)
    (hu : ∀ a ∈ r.faultAnswers K.1 g, a.2 = .unsat) :
    ∃ l, lineOf r m unproved whole firing K (.fault g) = some l ∧
      l.rests = holdsRests m whole (lineAssumes firing unproved (.fault g))
        (r.read.boundsUnsat = true ∧ r.fits = true) := by
  simp only [lineOf, hk, dite_true]
  split
  · rename_i hm; exact absurd hm (by rw [firstModel_none_of hu]; nofun)
  · split
    · rename_i hd; exact absurd hd (by rw [firstUndecided_none_of hu]; nofun)
    · refine ⟨_, rfl, ?_⟩
      by_cases hb : r.read.boundsUnsat = true ∧ r.fits = true
      · simp only [faultLine, holdsRests, hb, and_self, dite_true, ite_true]; rfl
      · simp only [faultLine, holdsRests, hb, dite_false, ite_false]; rfl

theorem lineOf_respUnsat {K : {K // K ∈ inputKinds r.sv.v}} {j : Fin r.sv.v.responses.length}
    (hk : r.o.at (.response r.sv.v.responses[j].name) K.1 = true) (hu : ∀ a ∈ r.respTargets K.1 j, a.2 = .unsat) :
    ∃ l, lineOf r m unproved whole firing K (.response j) = some l ∧
      l.rests = holdsRests m whole (lineAssumes firing unproved (.response r.sv.v.responses[j].name))
        (r.read.boundsUnsat = true ∧ r.fits = true ∧ (r.read.resp j).1.left = false ∧
          ((r.read.resp j).1.asks.all fun rr => rr.inp.unsplitKind != some K.1.unsplit || rr.status.bound == .unsat)) := by
  simp only [lineOf, hk, dite_true]
  split
  · rename_i hm; exact absurd hm (by rw [firstModel_none_of hu]; nofun)
  · split
    · rename_i hd; exact absurd hd (by rw [firstUndecided_none_of hu]; nofun)
    · refine ⟨_, rfl, ?_⟩
      by_cases hb : r.read.boundsUnsat = true ∧ r.fits = true ∧ (r.read.resp j).1.left = false ∧
          ((r.read.resp j).1.asks.all fun rr => rr.inp.unsplitKind != some K.1.unsplit || rr.status.bound == .unsat)
      · simp only [respLine, holdsRests, hb, and_self, dite_true, ite_true]; rfl
      · simp only [respLine, holdsRests, hb, dite_false, ite_false]; rfl

/-- Where prove shows a fault target to hold, proved or within the bounds, its answers at every kind are unsat. -/
theorem faultAnswers_unsat {g : FaultTarget} (h : r.faultStatus g = .proved ∨ r.faultStatus g = .withinBounds)
    {K : InputKind} : ∀ a ∈ r.faultAnswers K g, a.2 = .unsat := by
  intro a ha
  obtain ⟨kr, hkr, -, p, hp, hab⟩ := of_mem_faultAnswers ha
  have hg := (KindRead.about?_some hab).1
  have hs := faultVerdict_open h _ (meeting_of hkr hp hg)
  rw [kr.status_about hg, hab] at hs
  cases e : a.2 <;> simp_all [LineAnswer.status?, LineAnswer.status]

/-- Where prove shows a response to hold, proved or within the bounds, its target answers at every kind are unsat. -/
theorem respTargets_unsat {j : Fin r.sv.v.responses.length}
    (h : r.respStatus j = .proved ∨ r.respStatus j = .withinBounds) {K : InputKind} :
    ∀ a ∈ r.respTargets K j, a.2 = .unsat := by
  intro a ha
  obtain ⟨⟨st, b, t⟩, hm, rfl⟩ := List.mem_map.1 ha
  obtain ⟨rr, hrr, -, hx⟩ := of_mem_respAnswers hm
  have hs := responseVerdict_open h rr.status
    (by simp only [List.map_map, Function.comp_def]; exact List.mem_map.2 ⟨rr, hrr, rfl⟩)
  rw [RespRead.status_of hx] at hs
  cases t <;> simp_all [LineAnswer.status]

theorem boundsUnsat_eq : (r.read.statuses.map (·.2)).all (·.bound == .unsat) = r.read.boundsUnsat := by
  simp [ServiceRead.statuses, ServiceRead.boundsUnsat, List.all_map, Function.comp_def]

theorem faultStatus_proved {g : FaultTarget} (h : r.faultStatus g = .proved) :
    r.read.boundsUnsat = true ∧ r.fits = true := by
  obtain ⟨hf, hb⟩ := faultVerdict_eq_proved h
  rw [boundsUnsat_eq] at hb
  exact ⟨hb, hf⟩

theorem faultStatus_within {g : FaultTarget} (h : r.faultStatus g = .withinBounds) :
    ¬(r.read.boundsUnsat = true ∧ r.fits = true) := fun ⟨hb, hf⟩ =>
  faultVerdict_eq_within h ⟨hf, by rw [boundsUnsat_eq]; exact hb⟩

theorem respKept_bound {j : Fin r.sv.v.responses.length}
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) {rr : RespRead r.sv r.o (r.read.resp j).1.resp}
    (hrr : rr ∈ (r.read.resp j).1.asks) : rr.status.bound ≠ .skipped := by
  have hx := Kept.get?_of_true (respKept hw hrr) rr.cell
  generalize Kept.get (respKept hw hrr) rr.cell = x at hx
  obtain ⟨b, t⟩ := x
  rw [RespRead.status_of hx]
  cases b <;> simp [LineAnswer.status]

theorem respStatus_proved {j : Fin r.sv.v.responses.length} (h : r.respStatus j = .proved) (K : InputKind) :
    r.read.boundsUnsat = true ∧ r.fits = true ∧ (r.read.resp j).1.left = false ∧
      ((r.read.resp j).1.asks.all fun rr => rr.inp.unsplitKind != some K.unsplit || rr.status.bound == .unsat) := by
  have ht := responseVerdict_open (.inl h)
  obtain ⟨hf, hk, hb⟩ := responseVerdict_eq_proved h
  rw [boundsUnsat_eq] at hk
  simp only [List.map_map, Function.comp_def, List.all_map, List.all_eq_true, beq_iff_eq] at hb ht
  refine ⟨hk, hf, List.any_eq_false.2 fun rr hrr => ?_, List.all_eq_true.2 fun rr hrr => by simp [hb rr hrr]⟩
  simp [hb rr hrr, ht _ (List.mem_map.2 ⟨rr, hrr, rfl⟩)]

theorem respStatus_within {j : Fin r.sv.v.responses.length}
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) (h : r.respStatus j = .withinBounds)
    (K : InputKind) :
    ¬(r.read.boundsUnsat = true ∧ r.fits = true ∧ (r.read.resp j).1.left = false ∧
      ((r.read.resp j).1.asks.all fun rr => rr.inp.unsplitKind != some K.unsplit || rr.status.bound == .unsat)) := by
  rintro ⟨hk, hf, hl, -⟩
  refine responseVerdict_eq_within h ⟨hf, by rw [boundsUnsat_eq]; exact hk, ?_⟩
  simp only [List.map_map, Function.comp_def, List.all_map, List.all_eq_true, beq_iff_eq]
  intro rr hrr
  have hs := respKept_bound hw hrr
  have hl' := List.any_eq_false.1 hl rr hrr
  cases hb : rr.status.bound <;> simp_all

/-- A fault target prove shows to hold, proved or within the bounds, has a line of each kind its steps' questions
name, or of every kind where none does, whose kind its bound questions decide. -/
theorem faultLine_holds {g : FaultTarget} (hw : r.o.keeps (.fault g) none = true)
    (hq : KindQuestion.fault g ∈ targets) (h : r.faultStatus g = .proved ∨ r.faultStatus g = .withinBounds) :
    ∃ x ∈ r.kindLines m unproved whole firing targets, x.1 = .fault g ∧
      x.2.rests = holdsRests m whole (lineAssumes firing unproved (.fault g))
        (r.read.boundsUnsat = true ∧ r.fits = true) := by
  obtain ⟨K, hg⟩ : ∃ K, (K, KindQuestion.fault g) ∈ r.groups targets := by
    by_cases hn : ∃ kr ∈ r.read.kinds, ∃ p ∈ kr.cells, p.1.target = some g
    · obtain ⟨kr, hkr, p, hp, hg⟩ := hn
      obtain ⟨K, hK⟩ := stepKinds_listed kr.mem
      obtain ⟨hKl, he⟩ := mem_stepKinds.1 hK
      have hkept : kr.kept r.o p.1 = true := by
        simp only [KindAsked.kept, hg]; exact keepsAt_whole kr.mem hw
      exact ⟨⟨K, hKl⟩, groups_of hKl hkr he (askedAt_fault hkr hp hg hkept)⟩
    · refine ⟨⟨_, clock_mem_inputKinds _⟩, groupsOf_unnamed _ hq (List.mem_filter.2 ⟨hq, ?_⟩)⟩
      simp only [Bool.not_eq_true']
      refine List.any_eq_false.2 fun kr hkr hc => ?_
      obtain ⟨p, hp, he⟩ := List.any_eq_true.1 hc
      exact hn ⟨kr, hkr, p, hp, by simpa using he⟩
  obtain ⟨l, hl, hk⟩ := lineOf_faultUnsat (m := m) (unproved := unproved) (whole := whole) (firing := firing)
    (K := K) (r.o.whole _ _ hw) (faultAnswers_unsat h)
  exact ⟨_, mem_kindLines hg hl, rfl, hk⟩

/-- A response prove shows to hold, proved or within the bounds, has a line of every kind, whose kind its bound
questions decide. -/
theorem respLine_holds {j : Fin r.sv.v.responses.length}
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) (hq : KindQuestion.response j ∈ targets)
    (h : r.respStatus j = .proved ∨ r.respStatus j = .withinBounds) :
    ∃ K : InputKind, ∃ x ∈ r.kindLines m unproved whole firing targets, x.1 = .response j ∧
      x.2.rests = holdsRests m whole (lineAssumes firing unproved (.response r.sv.v.responses[j].name))
        (r.read.boundsUnsat = true ∧ r.fits = true ∧ (r.read.resp j).1.left = false ∧
          ((r.read.resp j).1.asks.all fun rr => rr.inp.unsplitKind != some K.unsplit || rr.status.bound == .unsat)) := by
  have hK := clock_mem_inputKinds r.sv.v
  have hg : (⟨_, hK⟩, KindQuestion.response j) ∈ r.groups targets := by
    rcases groupsOf_covers (steps := r.read.kinds.map fun kr => (kr.index, stepKinds kr.inp))
        (unnamed := r.unnamed targets) (asked := r.askedAt) hK hq with ⟨st, hst, hk⟩ | hg
    · obtain ⟨kr, hkr, rfl⟩ := List.mem_map.1 hst
      exact groups_of hK hkr (mem_stepKinds.1 hk).2 (askedAt_response hkr (keepsAt_whole kr.mem hw))
    · exact hg
  obtain ⟨l, hl, hk⟩ := lineOf_respUnsat (m := m) (unproved := unproved) (whole := whole) (firing := firing)
    (K := ⟨_, hK⟩) (r.o.whole _ _ hw) (respTargets_unsat h)
  exact ⟨_, _, mem_kindLines hg hl, rfl, hk⟩

/-- A fault target's verdict has a line on it of the verdict's kind, resting on what the verdict rests on. -/
theorem faultEnd_sent {g : FaultTarget} (hw : r.o.keeps (.fault g) none = true) (hq : KindQuestion.fault g ∈ targets)
    {p : ProveVerdict (.fault g)} (hp : r.faultEnd g hw = p) :
    ∃ x ∈ r.kindLines m unproved whole firing targets, x.1 = .fault g ∧
      x.2.rests = ⟨_, p.rests m whole firing unproved⟩ := by
  unfold faultEnd at hp
  split at hp <;> subst hp
  · rename_i h
    obtain ⟨x, hx, h1, h2⟩ := faultLine_holds hw hq (.inl h)
    refine ⟨x, hx, h1, ?_⟩
    rw [h2, holdsRests]; split
    · rfl
    · rename_i hc; exact absurd (faultStatus_proved h) hc
  · rename_i h
    obtain ⟨x, hx, h1, h2⟩ := faultLine_holds hw hq (.inr h)
    refine ⟨x, hx, h1, ?_⟩
    rw [h2, holdsRests]; split
    · rename_i hc; exact absurd hc (faultStatus_within h)
    · rfl
  · rename_i h; exact faultLine_unproved hw h
  · exact faultLine_undecided (Option.some_get _).symm
  · rename_i h; exact absurd h (faultStatus_ne_skipped hw)

/-- A response's verdict has a line on it of the verdict's kind, resting on what the verdict rests on. -/
theorem respEnd_sent {j : Fin r.sv.v.responses.length}
    (hw : r.o.keeps (.response r.sv.v.responses[j].name) none = true) (hq : KindQuestion.response j ∈ targets)
    {p : ProveVerdict (.response r.sv.v.responses[j].name)} (hp : r.respEnd j hw = p) :
    ∃ x ∈ r.kindLines m unproved whole firing targets, x.1 = .response j ∧
      x.2.rests = ⟨_, p.rests m whole firing unproved⟩ := by
  unfold respEnd at hp
  split at hp <;> subst hp
  · rename_i h
    obtain ⟨K, x, hx, h1, h2⟩ := respLine_holds hw hq (.inl h)
    refine ⟨x, hx, h1, ?_⟩
    rw [h2, holdsRests]; split
    · rfl
    · rename_i hc; exact absurd (respStatus_proved h K) hc
  · rename_i h
    obtain ⟨K, x, hx, h1, h2⟩ := respLine_holds hw hq (.inr h)
    refine ⟨x, hx, h1, ?_⟩
    rw [h2, holdsRests]; split
    · rename_i hc; exact absurd hc (respStatus_within hw h K)
    · rfl
  · rename_i h; exact respLine_unproved hw h
  · exact respLine_undecided hw (Option.some_get _).symm
  · rename_i h; exact absurd h (respStatus_ne_skipped hw)

end

end Answered

theorem Flow.ofEnd_prove? {t : Target} (p : ProveEnd t) : (Flow.ofEnd p).prove? = some p := by
  unfold Flow.ofEnd; split <;> rfl

section
variable (rm : RunModel) {c : CheckedSpec} {sv : CheckedService c} (sc : ServiceItems c sv)

/-- Whether the initial state breaks the invariant the target is about. -/
def ServiceItems.violated (t : Target) : Bool :=
  sc.initial.any fun (rule, broken) => broken.isSome && t == .fault (.invariant none rule)

theorem ServiceItems.violated_response (n : String) : sc.violated (.response n) = false := by
  simp [ServiceItems.violated]

/-- The targets prove does not show to hold, proved or within the bounds, from the answers it read, where it asked. -/
def ServiceItems.unproved (held : Option (ServiceRead sv sc.o)) : List Target :=
  let holds : Other sv.v → Bool
    | .fault g => !sc.violated (.fault g) && held.any fun sr =>
      let st := (Answered.mk sv sc.o sr).faultStatus g
      st == .proved || st == .withinBounds
    | .response j => held.any fun sr =>
      let st := (Answered.mk sv sc.o sr).respStatus j
      st == .proved || st == .withinBounds
    | .pair .. => false
  sc.asked.behaviors.map (.behavior ·.target) ++ (sc.others.filter (!holds ·)).map (·.aimed.target)

/-- prove's lines on the service's fault and response targets, each with the target it is about: each input kind's,
where prove asked its questions, else each kept target's `Prove.unasked` line. -/
def ServiceItems.proveLines (held : Option (ServiceRead sv sc.o)) (unproved : List Target) :
    List (Option Target × RestedLine) :=
  match held with
  | some sr =>
    ((Answered.mk sv sc.o sr).kindLines rm unproved sv.b sc.firing sc.questions).map fun (q, l) => (q.target?, l)
  | none =>
    let broken := Step.broken (rulesAt sv.v.invariants (Step.State.init sv.v).records)
    sc.others.filterMap fun x =>
      let a := x.aimed
      if a.target.stepped && !sc.violated a.target && sc.o.keeps a.target none then
        some (some a.target, ⟨_, LineOf.unasked (a.aim (targetKey sv.v.name a.target)) broken, {}⟩)
      else none

/-- prove's lines on the initial state, each with the invariant it is about. -/
def ServiceItems.initialLines : List (Option Target × RestedLine) :=
  sc.initial.map fun (rule, broken) => (some (.fault (.invariant none rule)), initialLine sv.v.name rule broken)

/-- A fault, response or pair target with prove's verdict on it, where `--only` keeps it. -/
def ServiceItems.otherRun (held : Option (ServiceRead sv sc.o)) (unproved : List Target) : Other sv.v → TargetRun sv.v
  | .fault g =>
    { toAimed := ⟨.fault g, ()⟩,
      flow := if hw : sc.o.keeps (.fault g) none then
        Flow.ofEnd <| ProveEnd.of rm sv.b sc.firing unproved <|
          if sc.violated (.fault g) then .violated rfl
          else match held with
            | some sr => (Answered.mk sv sc.o sr).faultEnd g hw
            | none => .unasked rfl
      else .omitted }
  | .response j =>
    { toAimed := .ofResponse j,
      flow := if hw : sc.o.keeps (.response sv.v.responses[j].name) none then
        Flow.ofEnd <| ProveEnd.of rm sv.b sc.firing unproved <|
          match held with
          | some sr => (Answered.mk sv sc.o sr).respEnd j hw
          | none => .unasked rfl
      else .omitted }
  | .pair a b =>
    { toAimed := ⟨.pair a b, ()⟩, flow := if sc.o.keeps (.pair a b) none then .toExplore (.pair rfl) else .omitted }

/-- prove's verdict on a fault or response target has a line about the target of the verdict's kind, resting on what
the verdict rests on: the line a later stage's line is weighed against, and the one whose `scope` and `assumes`
`Target.final` repeats where prove's verdict stands. -/
theorem ServiceItems.otherRun_sent {held : Option (ServiceRead sv sc.o)} {unproved : List Target} {x : Other sv.v}
    (hx : x ∈ sc.others) {p : ProveEnd (sc.otherRun rm held unproved x).target}
    (hp : (sc.otherRun rm held unproved x).flow.prove? = some p) :
    ∃ l ∈ sc.initialLines ++ sc.proveLines rm held unproved, l.1 = some (sc.otherRun rm held unproved x).target ∧
      l.2.rests = ⟨_, p.rests⟩ := by
  cases x with
  | fault g =>
    simp only [ServiceItems.otherRun] at hp ⊢
    split at hp
    · rename_i hw
      rw [Flow.ofEnd_prove?] at hp
      cases hp
      by_cases hv : sc.violated (.fault g) = true
      · rw [ite_eq_left hv]
        obtain ⟨⟨rule, broken⟩, hm, hb⟩ := List.any_eq_true.1 hv
        simp only [Bool.and_eq_true, beq_iff_eq, Target.fault.injEq] at hb
        obtain ⟨⟨st, rs⟩, rfl⟩ := Option.isSome_iff_exists.1 hb.1
        obtain rfl := hb.2
        exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨(rule, some (st, rs)), hm, rfl⟩), rfl, rfl⟩
      · rw [ite_eq_right hv]
        cases held <;> simp only
        case some sr =>
          obtain ⟨⟨q, l⟩, hl, hq, hk⟩ := Answered.faultEnd_sent (r := ⟨sv, sc.o, sr⟩) (m := rm) (unproved := unproved) (whole := sv.b)
            (firing := sc.firing) (targets := sc.questions) hw
            (show KindQuestion.fault g ∈ sc.questions from List.mem_filterMap.2 ⟨Other.fault g, hx, rfl⟩) rfl
          refine ⟨(q.target?, l), List.mem_append_right _ (List.mem_map.2 ⟨(q, l), hl, rfl⟩), ?_, hk⟩
          simp only at hq; subst hq; rfl
        case none =>
          refine ⟨(some (.fault g), ⟨.prove .unasked, LineOf.unasked ((⟨.fault g, ()⟩ : Aimed sv.v).aim
            (targetKey sv.v.name (.fault g))) (Step.broken (rulesAt sv.v.invariants (Step.State.init sv.v).records)),
            {}⟩),
            List.mem_append_right _ (List.mem_filterMap.2 ⟨.fault g, hx, ?_⟩), rfl, rfl⟩
          simp [Other.aimed, Target.stepped, hv, hw]
    · cases hp
  | response j =>
    simp only [ServiceItems.otherRun] at hp ⊢
    split at hp
    · rename_i hw
      rw [Flow.ofEnd_prove?] at hp
      cases hp
      cases held <;> simp only
      case some sr =>
        obtain ⟨⟨q, l⟩, hl, hq, hk⟩ := Answered.respEnd_sent (r := ⟨sv, sc.o, sr⟩) (m := rm) (unproved := unproved) (whole := sv.b)
          (firing := sc.firing) (targets := sc.questions) hw
          (show KindQuestion.response j ∈ sc.questions from List.mem_filterMap.2 ⟨Other.response j, hx, rfl⟩) rfl
        refine ⟨(q.target?, l), List.mem_append_right _ (List.mem_map.2 ⟨(q, l), hl, rfl⟩), ?_, hk⟩
        simp only at hq; subst hq; rfl
      case none =>
        refine ⟨(some (.response sv.v.responses[j].name), ⟨.prove .unasked, LineOf.unasked
          ((Aimed.ofResponse j : Aimed sv.v).aim (targetKey sv.v.name (.response sv.v.responses[j].name)))
          (Step.broken (rulesAt sv.v.invariants (Step.State.init sv.v).records)), {}⟩),
          List.mem_append_right _ (List.mem_filterMap.2 ⟨.response j, hx, ?_⟩), rfl, rfl⟩
        simpa [Other.aimed, Aimed.ofResponse, Target.stepped, sc.violated_response] using hw
    · cases hp
  | pair a b =>
    simp only [ServiceItems.otherRun] at hp
    split at hp <;> cases hp

/-- Each behavior target's verdict and dead line: one prove asked nothing about is not shown unreachable; of one it
asked about, none of its dead questions has a model where one has no answer, which leaves it undecided, or where every
one is unsat, which shows it unreachable, and within the bounds unless every bound question is unsat too. -/
def ServiceItems.deadRuns (held : Option (ServiceRead sv sc.o)) (unproved : List Target) :
    List (Option AnyLine × TargetRun sv.v) :=
  let v := sv.v
  let o := sc.o
  let flow {t : Target} (p : ProveVerdict t) : Flow t := Flow.ofEnd (ProveEnd.of rm sv.b sc.firing unproved p)
  let deadOf (sr : ServiceRead sv o) : (d : BehaviorRead sv) → d ∈ sr.behaviors →
      Option AnyLine × ProveVerdict (.behavior d.ask.target)
    | ⟨.unasked _, ()⟩, _ => (none, .notUnreachable rfl)
    | ⟨.asked sh, a⟩, hmem =>
      let r : Answered := ⟨sv, o, sr⟩
      let aimed := (⟨.behavior sh.target, ()⟩ : Aimed v).aim (targetKey v.name (.behavior sh.target))
      match a, hmem with
      | .model _, _ => (none, .notUnreachable rfl)
      | .undecided u, _ =>
        let ⟨k, l, _⟩ := LineOf.undecided rm.name rm.model.resourceLimit u (.shows aimed)
        (some ⟨.undecided k.1, l⟩, .undecided rfl k)
      | .unsat, hmem =>
        if hb : sr.boundsUnsat = true ∧ r.fits = true then
          (some ⟨_, (LineOf.unreachable aimed (deadAssumes sc.firing)).1⟩,
            .unreachable rfl r fun t =>
              ⟨sh.init, sh.byQuery, sh.byOwn, hb.2, sh.showsLine (t.2.2 _ hmem) rfl (sr.boundLines t hb.1 False)⟩)
        else
          (some ⟨_, (LineOf.unreachableWithinBounds aimed (deadAssumes sc.firing) rm.name sv.b).1⟩,
            .unreachableWithinBounds rfl r fun t =>
              ⟨sh.init, sh.byQuery, sh.byOwn, fun _ hF => sh.showsLine (t.2.2 _ hmem) rfl (sh.boundFits hF)⟩)
  match held with
  | some sr => sr.behaviors.attach.map fun ⟨d, hd⟩ =>
    let lp := deadOf sr d hd
    let run : TargetRun v :=
      { toAimed := ⟨.behavior d.ask.target, ()⟩,
        flow := if o.keeps (.behavior d.ask.target) none then flow lp.2 else .omitted }
    (lp.1, run)
  | none => sc.asked.behaviors.map fun b =>
    let run : TargetRun v :=
      { toAimed := ⟨.behavior b.target, ()⟩,
        flow := if o.keeps (.behavior b.target) none then flow (.notUnreachable rfl) else .omitted }
    (none, run)

theorem ServiceItems.deadRuns_behavior {held : Option (ServiceRead sv sc.o)} {unproved : List Target}
    {x : Option AnyLine × TargetRun sv.v} (hx : x ∈ sc.deadRuns rm held unproved) : x.2.target.stepped = false := by
  unfold ServiceItems.deadRuns at hx
  cases held with
  | some sr => obtain ⟨⟨d, hd⟩, -, rfl⟩ := List.mem_map.1 hx; rfl
  | none => obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; rfl

end

/-- prove's lines on one service and its targets' verdicts: the lines on the initial state and the input kinds', each
with the target it is about, then the behavior targets' dead lines, which prove prints after every service's input
kinds' lines. -/
structure ServiceJudged (c : CheckedSpec) where
  run : ServiceRun c
  lines : List (Option Target × RestedLine)
  dead : List AnyLine
  /-- prove printed a line about each target it judges by input kinds' lines, of the kind of its verdict on the target
  and resting on what the verdict rests on: the line a later stage's line is weighed against where the target goes on
  (`Target.route_open`), and the one whose `scope` and `assumes` `Target.final` repeats where prove's verdict stands
  (`ProveEnd.rests`). -/
  sent : ∀ t ∈ run.targets, ∀ p, t.flow.prove? = some p → t.target.stepped = true →
    ∃ l ∈ lines, l.1 = some t.target ∧ l.2.rests = ⟨_, p.rests⟩
  /-- Every target a fault of the service can break is one of its targets. -/
  faults : ∀ g ∈ faultTargetsOf run.sv.v, ∃ t ∈ run.targets, t.target = .fault g

/-- What one service's questions came to: its lines and its targets' verdicts, read off the answers each question
holds, where the initial state breaks no invariant, so prove asked them. -/
def judgeService (rm : RunModel) {c : CheckedSpec} (sv : CheckedService c) (sc : ServiceItems c sv)
    (read : Kept (Step.invariants (Step.State.init sv.v)).isEmpty (ServiceRead sv sc.o)) : ServiceJudged c :=
  let held := Kept.get? read
  let unproved := sc.unproved held
  let deads := sc.deadRuns rm held unproved
  { run := ⟨sv, deads.map (·.2) ++ sc.others.map (sc.otherRun rm held unproved)⟩,
    lines := sc.initialLines ++ sc.proveLines rm held unproved,
    dead := deads.filterMap (·.1),
    sent := fun t ht p hp hs => by
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
        rw [sc.deadRuns_behavior rm hx] at hs; cases hs
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
        exact sc.otherRun_sent rm hx hp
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
    (read : Smt.Answer → Except String α) : IO (Batch (Except String α)) :=
  Batch.one (Job.of do return read (← solver.ask (directKey inputs name.words) script))

/-- The jobs that ask the service's questions, at its place `si`, and what their answers make together. -/
def readService (solver : Solver) (inputs : List String) (si : Nat) {c : CheckedSpec} (sv : CheckedService c)
    (sc : ServiceItems c sv) :
    IO (Batch (Except String (Kept (Step.invariants (Step.State.init sv.v)).isEmpty (ServiceRead sv sc.o)))) := do
  let o := sc.o
  let sa := sc.asked
  if hi : (Step.invariants (Step.State.init sv.v)).isEmpty then
    let chk := c.checked sv.v sv.mem
    let cell (ka : KindAsked sv) (i : Nat) (q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) :
        IO (Batch (Except String {p : (q' : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × ka.Cell o q' // p.1 = id q})) :=
      if hk : ka.kept o q then
        if solverAsks q then do
          let b ← askBatch solver inputs (.kind si ka.index i) q.script
            (stepAnswer c sv.v chk sv.L sv.senv sv.callerData ka.step q)
          return (fun e => e.map fun a => ⟨⟨q, Kept.of hk a⟩, rfl⟩) <$> b
        else return pure (.ok ⟨⟨q, Kept.of hk .unsat⟩, rfl⟩)
      else return pure (.ok ⟨⟨q, Kept.skip (by simpa using hk)⟩, rfl⟩)
    let kinds ← Batch.each (fun (kr : KindRead sv o) => kr.toKindAsked) id (fun _ ka => do
      let cells ← Batch.each (fun (p : (q' : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × ka.Cell o q') => p.1) id
        (cell ka) ka.qs.1.2
      return (fun e => e.map fun ⟨cs, h⟩ => ⟨{ toKindAsked := ka, cells := cs, aligned := by simpa using h }, rfl⟩) <$>
        cells) sa.kinds
    let resps ← Batch.each (fun (rk : RespKindsRead sv o) => rk.resp) (fun (rk : RespKinds sv) => rk.resp) (fun j rk => do
      let asks ← Batch.each (fun (rr : RespRead sv o rk.resp) => rr.inp) (fun (ra : RespAsked rk.resp) => ra.inp)
        (fun _ ra => do
        if hk : ra.kept o then
          let b ← askBatch solver inputs (.resp si j ra.index false) ra.qs.1.1.script (lineAnswerOf fun _ => .ok (.model ()))
          let t ← askBatch solver inputs (.resp si j ra.index true) ra.qs.1.2.script
            (respAnswer c sv.v chk sv.L sv.senv sv.callerData rk.resp ra.step ra.inp)
          return (fun b t => do pure ⟨{ toRespAsked := ra, cell := Kept.of hk (← b, ← t) }, rfl⟩) <$> b <*> t
        else return pure (.ok ⟨{ toRespAsked := ra, cell := Kept.skip (by simpa using hk) }, rfl⟩)) rk.asks
      return (fun e => e.map fun ⟨as, h⟩ => ⟨{ resp := rk.resp, asks := as, inputs := h.trans rk.inputs }, rfl⟩) <$>
        asks) sa.resps
    let behaviors ← Batch.each (fun (br : BehaviorRead sv) => br.ask) id (fun b ba => match ba with
      | .unasked g => return pure (.ok ⟨⟨.unasked g, ()⟩, rfl⟩)
      | .asked sh => do
        let asks := sh.asks.zipIdx.map fun (⟨inp, _, a⟩, k) =>
          ((QName.shows si b k).words, Thunk.mk fun _ => showsAsk sv.L sh.target c.P inp a.1)
        let bt ← Batch.one (Job.of do
          return (← answerAll solver inputs asks).bind (lineAnswerOf fun _ => .ok (.model ())))
        return (fun e => e.map fun a => ⟨⟨.asked sh, a⟩, rfl⟩) <$> bt) sa.behaviors
    return (fun ks rs bs => do
      let ⟨ks, hk⟩ ← ks
      let ⟨rs, hr⟩ ← rs
      let ⟨bs, _⟩ ← bs
      let sr : ServiceRead sv o :=
        { init := List.isEmpty_iff.1 hi, kinds := ks, resps := rs, behaviors := bs,
          inputs := by rw [← sa.inputs, ← List.map_id sa.kinds, ← hk, List.map_map]; rfl,
          resps_resp := by rw [← sa.resps_resp, hr] }
      pure (Kept.of hi sr)) <$> kinds <*> resps <*> behaviors
  else return pure (.ok (Kept.skip (by simpa using hi)))

/-- The first step, by its place, whose bound question or a response's bound question has a model. -/
def ServiceRead.leftAt {c : CheckedSpec} {sv : CheckedService c} {o : Only} (sr : ServiceRead sv o) :
    Option InputStep :=
  let left := sr.kinds.filterMap (fun kr =>
      if kr.cells.any fun p => kr.bound? p matches some (.model _) then some (kr.index, kr.step) else none) ++
    sr.resps.flatMap fun rk => rk.asks.filterMap fun rr =>
      if Kept.get? rr.cell matches some (.model _, _) then some (rr.index, rr.step) else none
  (left.foldl (fun acc x => match acc with
    | some y => if x.1 < y.1 then some x else some y
    | none => some x) none).map (·.2)

def proveStage (r : Run) : CliM (Option (Proven r.cm.checked)) := do
  let cm := r.cm
  let opts := r.opts
  let solver := r.solver
  let c := cm.checked
  let engine ← IO.asTask (prio := .dedicated) do return Sha256.hex (← IO.FS.readBinFile (← IO.appPath))
  let scopes : List ((sv : CheckedService c) × ServiceItems c sv) :=
    cm.services.map fun sv => ⟨sv, serviceItems c sv (opts.keeping sv.v.name)⟩
  if let some kept := opts.only then
    let judged (s : String) (t : Target) : Bool := match t with
      | .pair .. => r.stages != .prove && opts.keeps s t none
      | _ => opts.keeps s t none
    let atKind {sv : CheckedService c} (sc : ServiceItems c sv) : Bool :=
      (inputKinds sv.v).any fun K => sc.kindTargets.any (·.target?.any (sc.o.at · K))
    unless scopes.any fun ⟨sv, sc⟩ => sc.asked.behaviors.any (· matches .asked _) || sc.asksTarget ||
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
  -- Each service's questions as jobs, each keeping its answer in the place of its question, keyed by that place.
  let mut asked : Batch (Array ((s : (sv : CheckedService c) × ServiceItems c sv) ×
    Except String (Kept (Step.invariants (Step.State.init s.1.v)).isEmpty (ServiceRead s.1 s.2.o)))) := pure #[]
  for (⟨sv, sc⟩, si) in scopes.zipIdx do
    asked := (fun xs rd => xs.push ⟨⟨sv, sc⟩, rd⟩) <$> asked <*> (← readService solver inputs si sv sc)
  let some results ← runAll solver opts.jobs #[] asked | return none
  let mut read : Array ((s : (sv : CheckedService c) × ServiceItems c sv) ×
    Kept (Step.invariants (Step.State.init s.1.v)).isEmpty (ServiceRead s.1 s.2.o)) := #[]
  for ⟨scope, rd⟩ in results do
    match rd with
    | .ok rd => read := read.push ⟨scope, rd⟩
    | .error m => return ← stop m
  for ⟨⟨sv, sc⟩, rd⟩ in read do
    if sc.bare then
      if let some sr := Kept.get? rd then
        if let some at_ := sr.leftAt then
          return ← stop s!"service {sv.v.name}, {at_.text}: a step left the bounds of a layout with no collection"
  let judged := read.toList.map fun ⟨⟨sv, sc⟩, rd⟩ => judgeService r.rm sv sc rd
  for j in judged do
    for l in j.lines do emit l.2.2.1
  for j in judged do
    for l in j.dead do emit l.2
  for j in judged do
    let v := j.run.sv.v
    for t in j.run.targets do
      if t.flow.prove?.any (·.verdict matches .notUnreachable _) then
        emit (LineOf.notUnreachable (t.aim (targetKey v.name t.target)))
  let undecided := (judged.flatMap fun j => j.lines.map (·.2.line) ++ j.dead).countP (·.1 matches .undecided _)
  return some
    { services := judged.map (·.run)
      undecided := undecided
      inputs := inputs
      faults := fun sr hsr => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hsr; exact j.faults }

end Tazuna.Cli
