import Tazuna.Cli.Check
import Tazuna.Cli.Command
import Tazuna.Cli.Pool
import Tazuna.Trace.Run
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Dead
import Tazuna.Smt.DeadlineStepThm
import Tazuna.Semantics.TargetsCover
import Tazuna.Ir.Content
import Tazuna.Ir.SurfaceThm
import Tazuna.Semantics.FaultCover
import Tazuna.Cli.ProveRead

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

abbrev Show := StateM PartialBinding

-- A request id by the name the entry's out lines give it, r1 for the first the entry shows (`PartialBinding.wire`).
def requestIdWire (n : Nat) : Show CanonicalWire := modifyGet fun b => let (b, w) := b.wire n; (.str w, b)

def wireOf (t : Ty) (he : t.encodes T = true) (x : t.den0 T) : Show CanonicalWire :=
  modifyGet fun b => (⟨(b.enc he x).2, enc_canonical _ t x _ (b.enc_wire he x).2⟩, (b.enc he x).1)

theorem mapM_keys {σ α γ : Type} (key : α → String) (f : α → StateM σ (String × γ))
    (hf : ∀ a s, ((f a).run s).1.1 = key a) : ∀ (xs : List α) (s : σ), ((xs.mapM f).run s).1.map (·.1) = xs.map key
  | [], _ => rfl
  | x :: xs, s => by
    have := mapM_keys key f hf xs ((f x).run s).2
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, List.map_cons] at this ⊢
    rw [← hf x s, ← this]; rfl

def machineWire {d e : Ty} (x : (m : MachineV T d e) × Instances m)
    (he : x.1.key.encodes T = true ∧ x.1.state.encodes T = true) : Show (String × CanonicalWire) := do
  let is ← x.2.1.mapM fun i => do
    pure (CanonicalWire.obj [("key", ← wireOf x.1.key he.1 i.key), ("state", ← wireOf x.1.state he.2 i.state)]
      (by simp))
  pure (x.1.name, .arr is)

/-- The machines' instances keyed by machine, whose names the service gives once each (`Checked.machineNames`). -/
def machinesWire {v : ServiceV T} (hm : (v.machines.map (·.name)).Nodup)
    (he : ∀ m ∈ v.machines, m.key.encodes T = true ∧ m.state.encodes T = true) (ms : Machines v.machines) :
    Show CanonicalWire :=
  let f (x : {x // x ∈ ms.toSigma}) := machineWire x.1 (he x.1.1 (ms.mem_toSigma x.2))
  fun st => match h : (ms.toSigma.attach.mapM f).run st with
    | (kvs, st') => (CanonicalWire.obj kvs (by
        have := mapM_keys (fun x => x.1.1.name) f (fun _ _ => rfl) ms.toSigma.attach st
        rw [h] at this
        rw [this]
        have := congrArg (List.map (·.name)) (PerMachine.toSigma_fst ms)
        simp only [List.map_map, Function.comp_def] at this
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map, this]
        exact hm), st')

/-- The state `s` as prove writes it: each value has a wire form, the state types' by the checked service, the pending
requests' payloads by their shapes. -/
def stateWire {v : ServiceV T} (chk : Checked v) (s : State v) (hinv : PendingInv s) :
    Show CanonicalWire := do
  let data ← wireOf v.data chk.storedWire.1 s.data
  let machines ← machinesWire chk.machineNames (fun m hm => ⟨wire_encodes chk (by
      simp only [ServiceIn.wireTys]; exact List.mem_append_right _ (List.mem_map_of_mem hm)),
    chk.storedWire.2 m hm⟩) s.machines
  let pending ← s.pending.attach.mapM fun ⟨p, hp⟩ => do
    pure (CanonicalWire.obj [("id", ← requestIdWire p.id), ("external", .str p.external), ("name", .str p.request.name),
      ("payload", ← wireOf p.request.payload (wire_encodes chk (atShapes_tys (hinv p hp)).1) p.request.value)]
      (by simp))
  pure (CanonicalWire.obj [("data", data), ("machines", machines), ("pending", .arr pending),
    ("now", .num s.now), ("fresh", .num s.fresh), ("nextId", .num s.nextId)] (by simp))

def Options.keeps (o : Options) (service : ServiceV T) (target : Target) : Bool :=
  match o.only with
  | some p => p.isPrefixOf (targetId service target)
  | none => true

def Options.keeping (o : Options) (service : ServiceV T) : Only service where
  keeps := o.keeps service
  shown := ⟨_, rfl⟩

inductive SafetyTarget (v : ServiceV T) where
  | fault (g : FaultTarget)
  | deadline (j : Fin v.deadlines.length)

def SafetyTarget.aimed {v : ServiceV T} : SafetyTarget v → Aimed v
  | .fault g => ⟨.fault g, ()⟩
  | .deadline j => .ofDeadline j

/-- Whether prove asks about the target. -/
def Only.asksOf {v : ServiceV T} (o : Only v) : SafetyTarget v → Bool
  | .fault g => o.asks g
  | .deadline j => o.keeps (.deadline v.deadlines[j].name)

theorem Only.asksOf_kept {v : ServiceV T} {o : Only v} : {q : SafetyTarget v} → o.keeps q.aimed.target = true → o.asksOf q = true
  | .fault _, h => Bool.or_eq_true_iff.2 (.inr h)
  | .deadline _, h => h

def safetyTargetsOf (v : ServiceV T) : List (SafetyTarget v) := (faultTargetsOf v).map .fault ++ (List.finRange v.deadlines.length).map .deadline

/-- The service's targets: the behavior targets, then the others. -/
def aimedOf (v : ServiceV T) : List (Aimed v) := (behaviorsOf v).map (⟨.behavior ·, ()⟩) ++ (safetyTargetsOf v).map (·.aimed)

section
variable (v : ServiceV T)

def questionAnswerOf {α : Type} (sat : List (Nat × Val) → Except String (QuestionAnswer α)) :
    Smt.Answer → Except String (QuestionAnswer α)
  | .unsat => .ok .unsat
  | .sat vs => sat vs
  | .satNoLeanValue => .ok (.undecided (.unreadModel s!"a solver model {noLeanValue}"))
  | .solverUnknown cause => .ok (.undecided (.unknown cause))
  | .failed out => .error (solverFailed out)

-- No e2e case gets a model Lean cannot read; smt-check's surrogate check gets one from z3, and this is
-- the answer prove makes of it.
#guard match questionAnswerOf (α := Unit) (fun _ => .ok .unsat) .satNoLeanValue with
  | .ok (.undecided (.unreadModel g)) => g == s!"a solver model {noLeanValue}"
  | _ => false

/-- What a step leaves before its invariant check keeps the pending invariant. -/
theorem settled_inv {v : ServiceV T} [Runnable v] {s : State v} (hs : PendingInv s) {x : Input v} {a : Acc v} (h : Step.settled s x = some a) :
    PendingInv a.state := by
  obtain ⟨a0, hb, hset⟩ := Option.bind_eq_some_iff.1 h
  exact settle_keeps (fun a => PendingInv a.state)
    (fun a req rest _ ha b h => runOwn_inv { a with own := rest } ha req h) v.cascadeLimit a0
    (Step.begins_stepInv hs hb) a (by
      revert hset; cases settle v.cascadeLimit a0 <;> simp [Except.toOption])

/-- A step's counterexample, its input as the trace's in line of the step writes it (`Recording.inLine`). -/
def stepCex [Runnable v] (chk : Checked v) (s : State v) (hinv : PendingInv s) (x : Input v)
    (hm : (step v s x).outcome ≠ .halted (.notEnabled .unmatched)) : Show LineOf.Cex := do
  let r := step v s x
  let st ← stateWire chk s hinv
  let rec0 : Recording v := { state := s, names := ← get }
  let i := rec0.inLine chk hinv x hm
  set i.names
  let inp : CanonicalWire := ⟨i.line.toWire, i.line.toWire_canonical (Recording.inLine_canonical chk rec0 hinv x hm)⟩
  let aft : r.outcome.settles = true → CanonicalWire ← match hs : Step.settled s x with
    | some a => (fun w _ => w) <$> stateWire chk a.state (settled_inv hinv hs)
    | none => pure fun h => absurd (settled_of_settles s x h) (by simp [hs])
  let o := outLines v (← get) x none r (step_writes chk hinv x none nofun)
  set o.1
  let outs := o.2.attach.map fun l => ⟨l.1.toWire, l.1.toWire_canonical (outLines_canonical v _ x none r _ l.1 l.2)⟩
  pure { state := st, input := inp, outcome := .of r.outcome, after := fun h => aft (LineOf.Ending.settles_of r.outcome ▸ h), out := outs }

/-- Why Lean's evaluation rejects a counterexample a solver model gives to a fault target's question: its state breaks
an invariant, or its step does not end in a fault the target names. -/
def ctiRejected [Runnable v] (g : FaultTarget) (s : State v) (x : Input v) : Option String :=
  if !(Step.invariants s).isEmpty then some "has a state whose invariants do not hold"
  else match (step v s x).outcome with
    | .halted (.fault f) =>
      if g.covers f then none else some s!"steps to {(Halt.fault (T := T) f).summary}, which the target does not name"
    | o => some s!"steps to {o.summary}, not to a fault"

theorem ctiRejected_matched [Runnable v] {g : FaultTarget} {s : State v} {x : Input v} (h : ctiRejected v g s x = none) :
    (step v s x).outcome ≠ .halted (.notEnabled .unmatched) := by
  intro hu
  simp only [ctiRejected, hu] at h
  split at h <;> cases h

theorem step_unmatched_quiet [Runnable v] {s : State v} {x : Input v}
    (h : (step v s x).outcome = .halted (.notEnabled .unmatched)) : (step v s x).events = [] ∧ (step v s x).state = s := by
  revert h
  refine step_cases (motive := fun r => r.outcome = .halted (.notEnabled .unmatched) → r.events = [] ∧ r.state = s)
    (fun _ _ hh => ?_) (fun a _ hh => ?_)
  · cases hh; exact ⟨rfl, rfl⟩
  · rcases finish_outcome s a with ho | ⟨f, ho⟩ <;> rw [ho] at hh <;> cases hh

/-- The answer for a solver model that Lean's evaluation rejects: it answers nothing, as a sat answer is not trusted. -/
def rejectedModel {α : Type} (why : String) : QuestionAnswer α :=
  .undecided (.unreadModel s!"a solver model {why}")

end

section
variable {c : CheckedSpec T W}

variable (sv : CheckedService c) (inp : SymInput sv.lf sv.senv.nT) (here : InputStep)

def cexOf (g : FaultTarget) (vs : List (Nat × Val)) : Except String (QuestionAnswer LineOf.Cex) :=
  let v := sv.v
  let M := modelOf vs
  let S := StateIn.vars (L := sv.L) (v := v) (t := .empty)
  match hS : S.val.val.decode S.tab M sv.L sv.lf, inp.decode M sv.L sv.callerStructureFree with
  | some s, some i => match hr : ctiRejected v g s i with
    | some why => .ok (rejectedModel why)
    | none => .ok (.model ((stepCex v sv.sound.checked s (decode_inv hS) i (ctiRejected_matched v hr)).run' {}))
  -- Unreachable while the solver answers as SMT-LIB says (`questions_decode`).
  | _, _ => .error s!"a model of {here.text} does not decode"

def deadlineCexOf (j : Fin sv.v.deadlines.length) (vs : List (Nat × Val)) : Except String (QuestionAnswer DeadlineShown) :=
  let v := sv.v
  let deadline := v.deadlines[j]
  let M := modelOf vs
  let S := StateIn.vars (L := sv.L) (v := v) (t := .empty)
  match hS : S.val.val.decode S.tab M sv.L sv.lf, inp.decode M sv.L sv.callerStructureFree,
      decodeV (T := T) sv.L v.event (M.vars (trigVar inp)) with
  | some s, some i, some tr =>
    let tr := Ty.down _ v.event_isStructureFree tr
    match hb : deadline.breaks s i tr with
    | [] => .ok (rejectedModel "breaks no part of the deadline")
    | b :: bs =>
      let hm := fun h => nomatch hb.symm.trans (deadline.breaks_quiet tr (step_unmatched_quiet v h).1
        (by rw [(step_unmatched_quiet v h).2]) (by rw [(step_unmatched_quiet v h).2]))
      let shown : Show (LineOf.Cex × CanonicalWire) := do
        let cex ← stepCex v sv.sound.checked s (decode_inv hS) i hm
        let trw ← wireOf v.event (wire_encodes sv.sound.checked (ServiceIn.wire_of_line (what := "event")
          (by simp [v, ServiceIn.lineTypes]))) tr
        pure (cex, trw)
      let (cex, trigger) := shown.run' {}
      .ok (.model (cex, ⟨if (b :: bs).any (·.waiting) then some trigger else none, ⟨b :: bs, by simp⟩⟩))
  | _, _, _ => .error s!"a model of {here.text} does not decode"

end

section
variable {c : CheckedSpec T W} {sv : CheckedService c} {o : Only sv.v}

/-- Prove's questions at one input, each answered where the cache keeps its answer. -/
structure InputAsked (sv : CheckedService c) (o : Only sv.v) (inp : SymInput sv.lf sv.senv.nT) where
  step : InputStep
  bound : Asked
  faults : List ((g : FaultTarget) × Kept (o.asks g) Asked)
  deadlines : PerItem (fun j => Kept (o.keeps (.deadline sv.v.deadlines[j].name)) (Asked × Asked)) (List.finRange sv.v.deadlines.length)
  shows : PerItem (fun _ => Asked) o.shown.1

/-- The input's terms are built here, and only a question still to be sent holds them after. -/
def InputAsked.of (solver : Solver) (sv : CheckedService c) (o : Only sv.v) (inp : SymInput sv.lf sv.senv.nT) (step : InputStep) :
    IO (InputAsked sv o inp) := do
  let a := stepAsk sv.L sv.v sv.senv sv.sound.checked sv.coded inp
  let shared := a.toQuestionEnv.shared
  return {
    step
    bound := ← Asked.of solver (a.toQuestionEnv.boundRequest solver.header shared)
    faults := ← (questionsOf a).mapM fun q => return ⟨q.target, ← Kept.make _ fun _ =>
      if q.goalFalse then pure (.known .unsat) else Asked.of solver (a.toQuestionEnv.targetRequest solver.header shared q.place)⟩
    deadlines := ← PerItem.makeA _ fun j _ => Kept.make _ fun _ => do
      let qs := sv.deadlineQuestions inp j a rfl
      return (← Asked.of solver (qs.bound.request solver.header shared), ← Asked.of solver (qs.target.request solver.header shared))
    shows := ← (PerItem.ofList _ _ (showsGoals_length o.shown.1 inp a)).mapA fun
      | _, none => pure (.known .unsat)
      | _, some r => Asked.of solver (a.toQuestionEnv.goalRequest solver.header shared r) }

def InputAsked.read {inp : SymInput sv.lf sv.senv.nT} (x : InputAsked sv o inp) : Batch (InputRead sv o inp) :=
  InputRead.mk x.step <$>
    Batch.first [x.bound] (questionAnswerOf fun _ => .ok (.model ())) <*>
    x.faults.mapA (fun ⟨g, q⟩ => (⟨g, ·⟩) <$> q.mapA fun q => Batch.first [q] (questionAnswerOf (cexOf sv inp x.step g))) <*>
    x.deadlines.mapA fun j qs => qs.mapA fun (bound, target) => Prod.mk <$>
      Batch.first [bound] (questionAnswerOf fun _ => .ok (.model ())) <*> Batch.first [target] (questionAnswerOf (deadlineCexOf sv inp x.step j))

def readService (kinds : PerItem (InputAsked sv o) sv.inputs) : Batch (ServiceRead sv o) :=
  ServiceRead.mk <$> kinds.mapA (fun _ => InputAsked.read) <*>
    (PerItem.collect (kinds.toSigma.map (·.2.shows))).mapA fun _ qs =>
      Batch.first qs (questionAnswerOf fun _ => .ok (.model ()))

end

/-- Up to `InputKind.unsplit`, so each variant's line rests on every step of the command, query, response or event. -/
abbrev Answered.Takes (r : Answered T) (K : InputKind) (k : StepKind r.sv.v) : Prop :=
  k.inputKind r.sv.lf = K.unsplit

/-- How far an input kind's proof on a target holds: at any depth, or within the bounds. -/
inductive KindHolds where
  | proved
  | withinBounds

def Answered.KindBounded (r : Answered T) (K : InputKind) : Prop :=
  ∀ p ∈ r.read.kinds.toSigma, p.1.kind.inputKind r.sv.lf = K.unsplit → p.2.bound.isUnsat = true

def Answered.DeadlineBounded (r : Answered T) (K : InputKind) (j : Fin r.sv.v.deadlines.length) : Prop :=
  ∀ p ∈ r.read.kinds.toSigma, p.1.kind.inputKind r.sv.lf = K.unsplit → (p.2.deadline j).boundUnsat = true

/-- What an input kind's proof on a target rests on: every step that takes inputs of the kind keeps the target. -/
def Answered.KindBacked (r : Answered T) (K : InputKind) : SafetyTarget r.sv.v → KindHolds → Prop
  | .fault g, .proved => r.Bounded ∧ r.Safe (r.Takes K) (fun _ _ => True) (NoFault g)
  | .fault g, .withinBounds => r.Safe (r.Takes K) (StepFits r.sv.L r.sv.v) (NoFault g)
  | .deadline j, .proved => r.Bounded ∧ r.Safe (r.Takes K) (fun _ _ => True) (KeepsDeadline r.sv.L.count r.sv.v.deadlines[j])
  | .deadline j, .withinBounds => r.Safe (r.Takes K)
      (fun s x => (StepFits r.sv.L r.sv.v s x ∨ r.KindBounded K) ∧ (DeadlineStepFits r.sv.L.count r.sv.v.deadlines[j] s x ∨ r.DeadlineBounded K j))
      (KeepsDeadline r.sv.L.count r.sv.v.deadlines[j])

section
variable {r : Answered T}

theorem Answered.takes_of {K : InputKind} {s : State r.sv.v} {x : Input r.sv.v} (hk : inputKind r.sv.v s x = some K)
    {k : StepKind r.sv.v} (hof : k.Of (s.front x) x) : r.Takes K k :=
  inputKind_of hof ((inputKind_front s x).trans hk)

theorem Answered.faultProof_proved {K : InputKind} {g : FaultTarget} (h : r.KindBacked K (.fault g) .proved) (f : Fault)
    (hf : g.covers f = true) (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ targetAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) :
    Within r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1 ∧
      ∀ x, r.sv.L.written.input x = true → inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K →
        (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) := by
  refine ⟨h.1.within is (targetAssumes_valid has) hib, fun x hxb hk => ?_⟩
  rcases h.1.inScope_or is (targetAssumes_valid has) hib hxb with hs | hu
  · exact noFault_of_kinds (fun k hof => h.2 k (Answered.takes_of hk hof)) hs trivial f hf
  · rw [hu]; exact nofun

theorem Answered.faultProof_within {K : InputKind} {g : FaultTarget} (h : r.KindBacked K (.fault g) .withinBounds)
    (f : Fault) (hf : g.covers f = true) (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ targetAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is) (x : Input r.sv.v)
    (hk : inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K)
    (hfit : StepFits r.sv.L r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x)
    (hs : Within r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1)
    (hx : x.Fits r.sv.L.count)
    (hxb : r.sv.L.written.input x = true) :
    (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) :=
  noFault_of_kinds (fun k hof => h k (Answered.takes_of hk hof))
    ⟨Answered.kept is (targetAssumes_valid has), hs, hxb, hx⟩ hfit f hf

theorem Answered.deadlineProof_proved {K : InputKind} {j : Fin r.sv.v.deadlines.length}
    (h : r.KindBacked K (.deadline j) .proved) (firing : List Assumed) (unproved : List Target) :
    ∀ is,
      (∀ a ∈ targetAssumes firing unproved (.deadline r.sv.v.deadlines[j].name),
        a.Holds (Step.State.init r.sv.v) is) →
      (∀ y ∈ is, r.sv.L.written.input y = true) →
      Within r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1 ∧
        ∀ x, r.sv.L.written.input x = true → inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K →
          KeepsDeadline r.sv.L.count r.sv.v.deadlines[j] (run r.sv.v (Step.State.init r.sv.v) is).1 x := by
  intro is has hib
  refine ⟨h.1.within is (targetAssumes_valid has) hib, fun x hxb hk => ?_⟩
  exact keeps_of_kinds (fun k hof => h.2 k (Answered.takes_of hk hof))
    (h.1.inScope_or is (targetAssumes_valid has) hib hxb) trivial

theorem Answered.deadlineProof_within {K : InputKind} {j : Fin r.sv.v.deadlines.length}
    (h : r.KindBacked K (.deadline j) .withinBounds) (firing : List Assumed) (unproved : List Target) :
    ∀ (is : List (Input r.sv.v)),
      (∀ a ∈ targetAssumes firing unproved (.deadline r.sv.v.deadlines[j].name),
        a.Holds (Step.State.init r.sv.v) is) →
      ∀ x, inputKind r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x = some K →
      Within r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1 → r.sv.L.written.input x = true →
      (x.Fits r.sv.L.count ∨
        step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x =
          ⟨(run r.sv.v (Step.State.init r.sv.v) is).1, .halted (.notEnabled .unmatched), [], []⟩) →
      (StepFits r.sv.L r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x ∨ r.KindBounded K) →
      (DeadlineStepFits r.sv.L.count r.sv.v.deadlines[j] (run r.sv.v (Step.State.init r.sv.v) is).1 x ∨ r.DeadlineBounded K j) →
      KeepsDeadline r.sv.L.count r.sv.v.deadlines[j] (run r.sv.v (Step.State.init r.sv.v) is).1 x :=
  fun is has _ hk hW hxb hx hfit hrf =>
    keeps_of_kinds (fun k hof => h k (Answered.takes_of hk hof))
      (hx.imp_left fun hx => ⟨Answered.kept is (targetAssumes_valid has), hW, hxb, hx⟩) ⟨hfit, hrf⟩

end

def FaultRead.about? {v : ServiceV T} {o : Only v} (g : FaultTarget) (p : (g : FaultTarget) × FaultRead o g) : Option (QuestionAnswer LineOf.Cex) :=
  if p.1 = g then Kept.get? p.2 else none

/-- The first answer with a model, with the step and what the model shows. -/
def firstModel {α : Type} (as : List (InputStep × QuestionAnswer α)) : Option (InputStep × α) :=
  as.findSome? fun | (step, .model shown) => some (step, shown) | _ => none

/-- The first answer with no answer, with the step. -/
def firstUndecided {α : Type} (as : List (InputStep × QuestionAnswer α)) : Option (InputStep × LineOf.Undecided) :=
  as.findSome? fun | (step, .undecided u) => some (step, u) | _ => none

theorem unsat_of_none {α : Type} {as : List (InputStep × QuestionAnswer α)} (hm : firstModel as = none)
    (hu : firstUndecided as = none) : ∀ a ∈ as, a.2 = .unsat := by
  intro ⟨step, a⟩ h
  have h1 := List.findSome?_eq_none_iff.1 hm _ h
  have h2 := List.findSome?_eq_none_iff.1 hu _ h
  cases a <;> simp_all

/-- The steps that take inputs of an input kind, with their answers. -/
structure KindRead (r : Answered T) where
  kind : InputKind
  steps : List ((inp : SymInput r.sv.lf r.sv.senv.nT) × InputRead r.sv r.o inp)
  all : ∀ p ∈ r.read.kinds.toSigma, r.Takes kind p.1.kind → p ∈ steps

/-- The service's input kinds with their steps. -/
abbrev KindReads (r : Answered T) := {ks : List (KindRead r) // ks.map (·.kind) = inputKinds r.sv.v}

def KindReads.of (r : Answered T) : KindReads r :=
  let steps := r.read.kinds.toSigma.map fun p => (p.1.kind.inputKind r.sv.lf, p)
  ⟨(inputKinds r.sv.v).map fun K =>
    { kind := K
      steps := steps.filterMap fun (of, p) => if of = K.unsplit then some p else none
      all := fun p hp hK => List.mem_filterMap.2 ⟨_, List.mem_map_of_mem hp, ite_eq_left hK⟩ }, by simp [Function.comp_def]⟩

namespace KindRead
variable {r : Answered T} (kr : KindRead r)

/-- The answers to the fault target's questions, in the steps' order. -/
def faultAnswers (g : FaultTarget) : List (InputStep × QuestionAnswer LineOf.Cex) :=
  kr.steps.flatMap fun p => (p.2.faults.filterMap (FaultRead.about? g)).map (p.2.step, ·)

/-- The answers to the deadline's target questions, in the steps' order. -/
def deadlineAnswers (j : Fin r.sv.v.deadlines.length) : List (InputStep × QuestionAnswer DeadlineShown) :=
  kr.steps.flatMap fun p => (Kept.get? (p.2.deadline j)).toList.map (p.2.step, ·.2)

variable {kr}

theorem faults_unsat {g : FaultTarget} (ha : r.o.asks g = true) (hu : ∀ a ∈ kr.faultAnswers g, a.2 = .unsat)
    {p : (inp : SymInput r.sv.lf r.sv.senv.nT) × InputRead r.sv r.o inp} (hp : p ∈ kr.steps) : p.2.targetUnsat g = true := by
  refine List.all_eq_true.2 fun q hq => ?_
  by_cases hg : q.1 = g
  · have hx := Kept.get?_of_true (hg ▸ ha) q.2
    have := hu (p.2.step, _) (List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨_, List.mem_filterMap.2
      ⟨q, hq, by simp only [FaultRead.about?, hg, ↓reduceIte]; exact hx⟩, rfl⟩⟩)
    simp only at this
    simp [Kept.isUnsat, hx, this, QuestionAnswer.isUnsat]
  · simp [hg]

theorem deadline_unsat {j : Fin r.sv.v.deadlines.length} (ha : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true)
    (hu : ∀ a ∈ kr.deadlineAnswers j, a.2 = .unsat) {p : (inp : SymInput r.sv.lf r.sv.senv.nT) × InputRead r.sv r.o inp}
    (hp : p ∈ kr.steps) : (p.2.deadline j).targetUnsat = true := by
  have hx := Kept.get?_of_true ha (p.2.deadline j)
  have := hu (p.2.step, _) (List.mem_flatMap.2 ⟨p, hp, by simp only [hx]; exact List.mem_singleton_self _⟩)
  simp only at this
  simp [DeadlineRead.targetUnsat, hx, this, QuestionAnswer.isUnsat]

end KindRead

/-- What an input kind's questions on a target came to: an `open` entry, or the fact that every step of the kind keeps
the target, given that the answers are Z3's. -/
inductive KindEnd (r : Answered T) (K : InputKind) (q : SafetyTarget r.sv.v) where
  | opened (o : LineOf.Open)
  | backed (holds : KindHolds) (h : r.Trusted → r.KindBacked K q holds)

namespace KindEnd
variable {r : Answered T} {K : InputKind} {q : SafetyTarget r.sv.v}

/-- Opened by the first step whose question has a model, else by the first whose question has no answer. -/
def of {α : Type} (as : List (InputStep × QuestionAnswer α)) (cex : InputStep → α → LineOf.Open)
    (backed : (∀ a ∈ as, a.2 = .unsat) → KindEnd r K q) : KindEnd r K q :=
  match hm : firstModel as with
  | some (step, shown) => .opened (cex step shown)
  | none => match hd : firstUndecided as with
    | some (step, u) => .opened (u.atStep K step)
    | none => backed (unsat_of_none hm hd)

def open? : KindEnd r K q → Option LineOf.Open
  | .opened o => some o
  | .backed .. => none

def isProved : KindEnd r K q → Bool
  | .backed .proved _ => true
  | .backed .withinBounds _ | .opened _ => false

theorem proved {e : KindEnd r K q} (h : e.isProved = true) (t : r.Trusted) : r.KindBacked K q .proved := by
  match e, h with
  | .backed .proved h, _ => exact h t

theorem within {e : KindEnd r K q} (h : e.open? = none) (t : r.Trusted) : r.KindBacked K q .withinBounds := by
  match e, h with
  | .backed .withinBounds h, _ => exact h t
  | .backed .proved h, _ =>
    cases q with
    | fault g => exact (h t).2.only fun _ _ _ => trivial
    | deadline j => exact (h t).2.only fun _ _ _ => trivial

end KindEnd

namespace KindRead
variable {r : Answered T} (kr : KindRead r)

/-- The kind's end on the fault target where each of its questions is unsat: proved where every step of every kind stays
within the bounds, else within them. -/
def faultBacked (g : FaultTarget) (ha : r.o.asks g = true) (hu : ∀ a ∈ kr.faultAnswers g, a.2 = .unsat) :
    KindEnd r kr.kind (.fault g) :=
  have safe (t : r.Trusted) {A : State r.sv.v → Input r.sv.v → Prop}
      (hA : ∀ s x, A s x → StepFits r.sv.L r.sv.v s x ∨ r.read.boundsUnsat = true) : r.Safe (r.Takes kr.kind) A (NoFault g) :=
    Answered.safe_of fun p hp hK =>
      ((t p hp).noFault (faults_unsat ha hu (kr.all p hp hK))).only fun s x h => (hA s x h).imp_right (List.all_eq_true.1 · p hp)
  if hb : r.read.boundsUnsat = true ∧ r.fits = true then
    .backed .proved fun t => ⟨r.bounded_of t hb, safe t fun _ _ _ => .inr hb.1⟩
  else .backed .withinBounds fun t => safe t fun _ _ => .inl

/-- The kind's end on the deadline where each of its target questions is unsat: proved where every step of every kind stays
within the bounds and so does each step of this one tracking the trigger, else within them. -/
def deadlineBacked (j : Fin r.sv.v.deadlines.length) (ha : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true)
    (hu : ∀ a ∈ kr.deadlineAnswers j, a.2 = .unsat) : KindEnd r kr.kind (.deadline j) :=
  have safe (t : r.Trusted) {b d : Prop}
      (hb : ∀ p ∈ r.read.kinds.toSigma, r.Takes kr.kind p.1.kind → b → p.2.bound.isUnsat = true)
      (hd : ∀ p ∈ r.read.kinds.toSigma, r.Takes kr.kind p.1.kind → d → (p.2.deadline j).boundUnsat = true) :
      r.Safe (r.Takes kr.kind) (fun s x => (StepFits r.sv.L r.sv.v s x ∨ b) ∧ (DeadlineStepFits r.sv.L.count r.sv.v.deadlines[j] s x ∨ d))
        (KeepsDeadline r.sv.L.count r.sv.v.deadlines[j]) :=
    Answered.safe_of fun p hp hK =>
      (t p hp).keepsDeadline (deadline_unsat ha hu (kr.all p hp hK)) (hb p hp hK) (hd p hp hK)
  if hb : (r.read.boundsUnsat = true ∧ r.fits = true) ∧ kr.steps.all fun p => (p.2.deadline j).boundUnsat then
    .backed .proved fun t => ⟨r.bounded_of t hb.1,
      (safe t (b := True) (d := True) (fun p hp _ _ => List.all_eq_true.1 hb.1.1 p hp) fun p hp hK _ =>
        List.all_eq_true.1 hb.2 p (kr.all p hp hK)).only fun _ _ _ => ⟨.inr trivial, .inr trivial⟩⟩
  else .backed .withinBounds fun t => safe t (fun p hp hK h => h p hp hK) fun p hp hK h => h p hp hK

/-- The kind's end on a target prove asks about. -/
def endOn : (q : SafetyTarget r.sv.v) → r.o.asksOf q = true → KindEnd r kr.kind q
  | .fault g, ha => .of (kr.faultAnswers g) (fun step cex => .notInductive kr.kind step cex none) (kr.faultBacked g ha)
  | .deadline j, ha =>
    .of (kr.deadlineAnswers j) (fun step (cex, broken) => .notInductive kr.kind step cex (some broken)) (kr.deadlineBacked j ha)

end KindRead

/-- prove's verdict on the target `t`. One that a theorem gives carries what prove read and the facts that theorem rests
on, given that the answers it read are Z3's, and one within the bounds says why prove did not show that every step stays
within them. -/
inductive ProveVerdict (T : Ir.Program) (t : Target) where
  | shown (r : Answered T) (backed : r.Trusted → r.Proves t)
  | shownWithin (r : Answered T) (backed : r.Trusted → r.ProvesWithin t) (gap : BoundsGap)
  /-- Why prove did not settle the target: for a property an entry per input kind, in the input kinds' order. -/
  | opened (os : {os : List LineOf.Open // os ≠ []})
  /-- Some step shows the output kind `t`, or prove asks about none. -/
  | notShown (h : (t matches .behavior _) = true)

/-- Whether prove's verdict leaves the target to explore: all but a verdict at any depth. A verdict within the bounds
does too, whose steps past them prove says nothing of. -/
def ProveVerdict.open {t : Target} : ProveVerdict T t → Bool
  | .shown .. => false
  | .shownWithin .. | .opened _ | .notShown _ => true

/-- prove's verdict on `t` with the assumptions its verdict at any depth or within the bounds rests on: a property's
the invariants it took and the timers' firing, an output kind's the runs that fault nowhere. -/
structure ProveEnd (T : Ir.Program) (t : Target) where
  verdict : ProveVerdict T t
  assumes : List Assumed

def ProveEnd.of {t : Target} (firing : List Assumed) (unproved : List Target) (v : ProveVerdict T t) : ProveEnd T t :=
  ⟨v, if t.breakable then targetAssumes firing unproved t else deadAssumes firing⟩

/-- A target of the service with what prove came to on it, or none where `--only` leaves the target out. -/
structure ProvedTarget (v : ServiceV T) extends Aimed v where
  end? : Option (ProveEnd T target)

structure ServiceTargets (c : CheckedSpec T W) where
  sv : CheckedService c
  targets : List (ProvedTarget sv.v)
  /-- Every target a fault of the service can break is one of its targets. -/
  faults : ∀ g ∈ faultTargetsOf sv.v, ∃ t ∈ targets, t.target = .fault g

structure Session where
  checked : CheckedRoot
  cm : CheckedModel checked.spec
  opts : Options
  solver : Solver

abbrev Session.spec (r : Session) : SpecParts := r.checked.spec

abbrev Session.name (r : Session) : String := r.cm.name

abbrev Session.program (r : Session) : Ir.Program := r.spec.load.program

namespace Answered
variable (r : Answered T)

/-- Why prove did not show that every step stays within the bounds: an input type past them or a step the solver
found past them, else a bound question with no answer. -/
def gap : BoundsGap :=
  if !r.fits || r.read.kinds.toSigma.any (·.2.bound.hasModel) then .pastBounds else .noAnswer

/-- The same, for a deadline of each step that tracks its waiting trigger too. -/
def gapOf : SafetyTarget r.sv.v → BoundsGap
  | .fault _ => r.gap
  | .deadline j =>
    if r.gap == .pastBounds || r.read.kinds.toSigma.any (fun p => (Kept.get? (p.2.deadline j)).any (·.1.hasModel))
    then .pastBounds else .noAnswer

variable {r}

theorem allSafe_of {A C : State r.sv.v → Input r.sv.v → Prop} (h : ∀ K ∈ inputKinds r.sv.v, r.Safe (r.Takes K) A C) :
    r.AllSafe A C := fun k _ =>
  let ⟨K, hK, he⟩ := k.inputKind_listed (lf := r.sv.lf)
  h K hK k he

theorem proves_of {q : SafetyTarget r.sv.v} (h : ∀ K ∈ inputKinds r.sv.v, r.KindBacked K q .proved) : r.Proves q.aimed.target := by
  have ⟨K, hK, _⟩ := StepKind.inputKind_listed (lf := r.sv.lf) .clock
  cases q with
  | fault g => exact ⟨(h K hK).1, allSafe_of fun K hK => (h K hK).2⟩
  | deadline j => exact ⟨_, List.getElem_mem j.2, rfl, (h K hK).1, allSafe_of fun K hK => (h K hK).2⟩

theorem provesWithin_of {q : SafetyTarget r.sv.v} (h : ∀ K ∈ inputKinds r.sv.v, r.KindBacked K q .withinBounds) :
    r.ProvesWithin q.aimed.target := by
  cases q with
  | fault g => exact allSafe_of h
  | deadline j => exact ⟨j, rfl, allSafe_of fun K hK => (h K hK).only fun _ _ hA =>
      ⟨hA.1.imp_right fun hb p hp _ => List.all_eq_true.1 hb p hp, hA.2.imp_right fun hb p hp _ => List.all_eq_true.1 hb p hp⟩⟩

end Answered

namespace KindReads
variable {r : Answered T} (krs : KindReads r)

/-- prove's verdict on a fault target or deadline: open where some input kind's end is, else as far as every kind's proof
holds. -/
def safetyEnd (q : SafetyTarget r.sv.v) (ha : r.o.asksOf q = true) : ProveVerdict T q.aimed.target :=
  let ends := krs.1.map fun kr => (⟨kr.kind, kr.endOn q ha⟩ : (K : InputKind) × KindEnd r K q)
  have mem {K} (hK : K ∈ inputKinds r.sv.v) : ∃ e, (⟨K, e⟩ : (K : InputKind) × KindEnd r K q) ∈ ends := by
    obtain ⟨kr, hkr, rfl⟩ := List.mem_map.1 (krs.2 ▸ hK)
    exact ⟨_, List.mem_map_of_mem hkr⟩
  match hos : ends.filterMap (·.2.open?) with
  | o :: os => .opened ⟨o :: os, nofun⟩
  | [] =>
    if hp : ends.all (·.2.isProved) then
      .shown r fun t => Answered.proves_of fun _ hK =>
        let ⟨_, he⟩ := mem hK
        KindEnd.proved (List.all_eq_true.1 hp _ he) t
    else
      .shownWithin r (fun t => Answered.provesWithin_of fun _ hK =>
        let ⟨_, he⟩ := mem hK
        KindEnd.within (List.filterMap_eq_nil_iff.1 hos _ he) t) (r.gapOf q)

/-- The invariants prove does not show to hold, asked where `--only` leaves them out too. -/
def unproved : List Target := (faultTargetsOf r.sv.v).filterMap fun
  | .invariant m n => match krs.safetyEnd (.fault (.invariant m n)) rfl with
    | .opened _ => some (.fault (.invariant m n))
    | .shown .. | .shownWithin .. | .notShown _ => none
  | .ensures .. | .cascade | .ownRequest _ => none

/-- A fault or deadline target with prove's verdict on it, where `--only` keeps it. -/
def safetyRun (unproved : List Target) (q : SafetyTarget r.sv.v) : ProvedTarget r.sv.v :=
  { toAimed := q.aimed,
    end? := if hw : r.o.keeps q.aimed.target then
      some <| ProveEnd.of r.sv.v.timerAssumptions unproved <| krs.safetyEnd q (Only.asksOf_kept hw)
    else none }

end KindReads

section
variable (r : Answered T)

def Answered.behaviorEnd (g : BehaviorTarget) (hg : g ∈ r.o.shown.1) : ProveVerdict T (.behavior g) :=
  match h : r.read.behaviors.find g hg with
  | .model _ => .notShown rfl
  | .undecided u => .opened ⟨[u.whole], by simp⟩
  | .unsat =>
    have hq := r.o.not_byQuery hg
    have safe (t : r.Trusted) {F : Prop} (hF : F → r.read.boundsUnsat = true) :
        r.AllSafe (fun s x => StepFits r.sv.L r.sv.v s x ∨ F) (Unshown g) :=
      Answered.safe_of fun p hp _ =>
        (t p hp).unshown (r.read.behaviors.find_mem g hg) (by rw [h]; rfl) hq fun hf => List.all_eq_true.1 (hF hf) p hp
    if hb : r.read.boundsUnsat = true ∧ r.fits = true then
      .shown r fun t => ⟨hq, r.bounded_of t hb, (safe t (F := True) fun _ => hb.1).only fun _ _ _ => .inr trivial⟩
    else
      .shownWithin r (fun t => ⟨hq, (safe t (F := False) False.elim).only fun _ _ => .inl⟩) r.gap

def Answered.behaviorRun (unproved : List Target) (g : BehaviorTarget) : ProvedTarget r.sv.v :=
  { toAimed := ⟨.behavior g, ()⟩,
    end? := if r.o.keeps (.behavior g) then
      some <| ProveEnd.of r.sv.v.timerAssumptions unproved <|
        if hg : g ∈ r.o.shown.1 then r.behaviorEnd g hg else .notShown rfl
      else none }

end

def judgeService {c : CheckedSpec T W} (sv : CheckedService c) (o : Only sv.v) (sr : ServiceRead sv o) : ServiceTargets c :=
  let r : Answered T := ⟨sv, o, sr⟩
  let krs := KindReads.of r
  let unproved := krs.unproved
  { sv
    targets := (behaviorsOf sv.v).map (r.behaviorRun unproved) ++ (safetyTargetsOf sv.v).map (krs.safetyRun unproved)
    faults := fun _ hg => ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hg))), rfl⟩ }

def proveStage (r : Session) : CliM (Option (List (ServiceTargets r.spec.checked))) := do
  let cm := r.cm
  let opts := r.opts
  let solver := r.solver
  let c := r.spec.checked
  let judged (s : ServiceV r.program) (t : Target) : Bool := opts.keeps s t
  let scopes := cm.services.filter fun sv => opts.only.isNone || (aimedOf sv.v).any (judged sv.v ·.target)
  if let some kept := opts.only then
    if scopes.isEmpty then
      let names := cm.services.flatMap fun sv => (aimedOf sv.v).map fun t => targetId sv.v t.target
      let such := match names with
        | n :: _ => s!", such as {n}"
        | [] => ""
      emit (LineOf.usageArguments s!"--only {kept} keeps no target, so the run would judge \
        nothing: a key reads as <service>/<target>, as a line's `id` prints it{such}")
      return none
  let infos := r.spec.load.rooted.infos
  let asking : Batch (List ((sv : CheckedService c) × (o : Only sv.v) × PerItem (InputAsked sv o) sv.inputs)) := scopes.mapA fun sv =>
    let o := opts.keeping sv.v
    (⟨sv, o, ·⟩) <$> PerItem.makeA _ fun inp _ =>
      .one (.ok <$> InputAsked.of solver sv o inp (inp.kind.step infos sv.lf))
  let some asked ← runAll solver opts.jobs asking | return none
  runAll solver opts.jobs (asked.mapA fun ⟨sv, _, kinds⟩ => judgeService sv _ <$> readService kinds)

end Tazuna.Cli
