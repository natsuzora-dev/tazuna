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
import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.DeadlineVerdict
import Tazuna.Semantics.FaultCover
import Tazuna.Cli.ProveRead
import Tazuna.Cli.UnitRecord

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

/-- A question about one input kind's step of the service `v`: about the step alone, or about one target, a deadline
by its place in `v.deadlines`. -/
inductive KindQuestion (v : ServiceV T) where
  | bounds
  | fault (g : FaultTarget)
  | deadlineBounds (j : Fin v.deadlines.length)
  | deadline (j : Fin v.deadlines.length)
deriving DecidableEq

/-- What a target's lines read of the service `v` for it: a deadline target's deadline, by its place in
`v.deadlines`. -/
@[reducible] def Target.Objects (v : ServiceV T) : Target → Type
  | .deadline n => {j : Fin v.deadlines.length // v.deadlines[j].name = n}
  | _ => Unit

/-- A target of the service `v` with what its lines read of `v` for it. -/
structure Aimed (v : ServiceV T) where
  target : Target
  objects : target.Objects v

/-- The head of a line on the target with the id `id`: a deadline's carries the deadline's time limit. -/
def Aimed.aim {v : ServiceV T} (a : Aimed v) (id : String) : LineOf.Aim :=
  match a with
  | ⟨.deadline n, ⟨j, _⟩⟩ => ⟨v.name, .deadline n, v.deadlines[j].within, id⟩
  | ⟨t, _⟩ => ⟨v.name, t, 0, id⟩

theorem Aimed.aim_target {v : ServiceV T} (a : Aimed v) (id : String) : (a.aim id).target = a.target := by
  rcases a with ⟨_ | _ | _ | _, _⟩ <;> rfl

def Aimed.ofDeadline {v : ServiceV T} (j : Fin v.deadlines.length) : Aimed v := ⟨.deadline v.deadlines[j].name, ⟨j, rfl⟩⟩

def Options.keeps (o : Options) (service : ServiceV T) (target : Target) : Bool :=
  match o.only with
  | some p => p.isPrefixOf (targetId service target)
  | none => true

def Options.keeping (o : Options) (service : ServiceV T) : Only := ⟨o.keeps service⟩

/-- A target of the service `v` that prove judges by input kinds' proofs, or a pair of input kinds, which it leaves to
explore. -/
inductive Other (v : ServiceV T) where
  | fault (g : FaultTarget)
  | deadline (j : Fin v.deadlines.length)

def Other.aimed {v : ServiceV T} : Other v → Aimed v
  | .fault g => ⟨.fault g, ()⟩
  | .deadline j => .ofDeadline j

/-- The target question each input kind has a proof on: a fault or deadline target's. -/
def Other.question? {v : ServiceV T} : Other v → Option (KindQuestion v)
  | .fault g => some (.fault g)
  | .deadline j => some (.deadline j)

/-- The service's fault and deadline targets. -/
def othersOf (v : ServiceV T) : List (Other v) := (faultTargetsOf v).map .fault ++ (List.finRange v.deadlines.length).map .deadline

/-- The service's targets: the behavior targets, then the others. -/
def aimedOf (v : ServiceV T) : List (Aimed v) := (behaviorsOf v).map (⟨.behavior ·, ()⟩) ++ (othersOf v).map (·.aimed)

section
variable (v : ServiceV T)

def questionAnswerOf {α : Type} (sat : List (Nat × Val) → Except String (QuestionAnswer α)) :
    Smt.Answer → Except String (QuestionAnswer α)
  | .unsat => .ok .unsat
  | .sat vs => sat vs
  | .satNoLeanValue => .ok (.undecided (.unreadModel s!"a solver model {noLeanValue}"))
  | .solverUnknown cause => .ok (.undecided (.unknown cause))
  | .failed out => .error (solverFailed out)

-- No e2e case gets a model Lean cannot read (`KindInfo.e2e`); smt-check's surrogate check gets one from z3, and this is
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

/-- The kind's unit with what it is asked. -/
structure UnitAsked (sv : Encoded c) (k : StepKind sv.v) where
  u : StepUnit
  eq : u = sv.unit k
  a : u.Asked

namespace UnitAsked
variable {sv : Encoded c} {k : StepKind sv.v} (x : UnitAsked sv k)

def of (sv : Encoded c) (k : StepKind sv.v) : Except String (UnitAsked sv k) := do
  let u : {u // u = sv.unit k} := ⟨_, rfl⟩
  return ⟨u.1, u.2, ← u.1.ask⟩

/-- The deadline's place among the unit's. -/
def at_ (j : Fin sv.v.deadlines.length) : Fin x.a.codes.1.size :=
  j.cast (by rw [x.a.codes_size, x.eq]; exact (sv.deadlines_unit k).symm)

/-- A model of a fault target's question at the step `here` as the counterexample that Lean's evaluation confirms. -/
def cexOf (here : InputStep) (g : FaultTarget) (vs : List (Nat × Val)) : Except String (QuestionAnswer LineOf.Cex) :=
  let v := x.u.v
  let M := modelOf vs
  let S := StateIn.vars (L := x.a.L) (v := v) (t := .empty) 0
  match hS : S.val.val.decode S.tab M x.a.L x.a.lf, x.a.inp.decode M x.a.L x.u.sound.checked.callerStructureFree with
  | some s, some i => match hr : ctiRejected v g s i with
    | some why => .ok (rejectedModel why)
    | none => .ok (.model ((stepCex v x.u.sound.checked s (decode_inv hS) i (ctiRejected_matched v hr)).run' {}))
  -- Unreachable while the solver answers as SMT-LIB says (`questions_decode`).
  | _, _ => .error s!"a model of {here.text} does not decode"

/-- A model of a deadline's target question at the step `here`. -/
def deadlineCexOf (here : InputStep) (j : Fin sv.v.deadlines.length) (vs : List (Nat × Val)) : Except String (QuestionAnswer DeadlineShown) :=
  let v := x.u.v
  let deadline := x.a.codes.1[x.at_ j].1
  let M := modelOf vs
  let S := StateIn.vars (L := x.a.L) (v := v) (t := .empty) 0
  match hS : S.val.val.decode S.tab M x.a.L x.a.lf, x.a.inp.decode M x.a.L x.u.sound.checked.callerStructureFree,
      decodeV (T := x.u.program) x.a.L v.event (M.vars (trigVar x.a.inp)) with
  | some s, some i, some tr =>
    let tr := Ty.down _ v.event_isStructureFree tr
    match hb : deadline.breaks s i tr with
    | [] => .ok (rejectedModel "breaks no part of the deadline")
    | b :: bs =>
      let hm := fun h => nomatch hb.symm.trans (deadline.breaks_quiet tr (step_unmatched_quiet v h).1
        (by rw [(step_unmatched_quiet v h).2]) (by rw [(step_unmatched_quiet v h).2]))
      let shown : Show (LineOf.Cex × CanonicalWire) := do
        let cex ← stepCex v x.u.sound.checked s (decode_inv hS) i hm
        let trw ← wireOf v.event (wire_encodes x.u.sound.checked (ServiceIn.wire_of_line (what := "event")
          (by simp [v, ServiceIn.lineTypes]))) tr
        pure (cex, trw)
      let (cex, trigger) := shown.run' {}
      .ok (.model (cex, if (b :: bs).any (·.waiting) then some trigger else none, b :: bs))
  | _, _, _ => .error s!"a model of {here.text} does not decode"

end UnitAsked

/-- A kind of step as prove asks about it: what the cache keeps under its unit's key, and the unit, made where a question is sent or a
model is read. -/
structure KindSource (sv : Encoded c) (k : StepKind sv.v) where
  key : String
  record : UnitRecord Entry
  known : UnitRecord UnitRecord.Known
  /-- What is known of whether the step shows a behavior target, by the target's id. -/
  knownShows : Std.HashMap String UnitRecord.Known
  unit : Thunk (Except String (UnitAsked sv k))
  /-- The questions whether the step shows each of the service's behavior targets, made together. -/
  shows : Thunk (Except String (Array (Option TypedScript)))

def KindSource.of (sv : Encoded c) (behaviors : List BehaviorTarget) (solver : Solver) (k : StepKind sv.v) (key : String) : IO (KindSource sv k) := do
  let record ← UnitRecord.load solver key
  let known ← record.withAnswers solver
  let unit := Thunk.mk fun _ => UnitAsked.of sv k
  return { key, record, known, knownShows := .ofList known.shows, unit
           shows := .mk fun _ => unit.get.map fun x => (showsAsks x.a.L behaviors x.a.inp x.a.step.1).toArray }

def _root_.Tazuna.Ir.FaultTarget.recordId (g : FaultTarget) : String := (Target.fault g).idInService

def _root_.Tazuna.Ir.BehaviorTarget.recordId (g : BehaviorTarget) : String := (Target.behavior g).idInService

namespace KindSource
variable {sv : Encoded c} {k : StepKind sv.v} (src : KindSource sv k) (o : Only) (header : List String)

abbrev FaultAsked : Type := (g? : Option FaultTarget) × Kept (o.asks g?) Asked

/-- The step's questions about faults, where the cache keeps the answer of each `o` asks: `target?` gives a target by its id. -/
def knownFaults (target? : String → Option FaultTarget) : Option (List (FaultAsked o)) := do
  guard !src.known.faults.isEmpty
  src.known.faults.mapM fun (id?, known?) => do
    let g? ← match id? with
      | none => some none
      | some id => some <$> target? id
    if hk : o.asks g? = true then return ⟨g?, .of hk (.known (← known?).1 (← known?).2)⟩
    else return ⟨g?, .skip (by simpa using hk)⟩

def faults (target? : String → Option FaultTarget) : Except String (List (FaultAsked o)) :=
  match src.knownFaults o target? with
  | some qs => .ok qs
  | none => do
    let x ← src.unit.get
    let env := x.a.step.1.toQuestionEnv
    let targets := env.targetsPrefix header
    return x.a.qs.1.2.mapIdx fun i q =>
      if hk : o.asks q.target = true then
        ⟨q.target, .of hk <| match src.known.faults[i]? with
          | some (_, some (e, a)) => .known e a
          | _ => if q.goalFalse then .known .folded .unsat else .send (.kind env header ⟨targets, rfl⟩ q.request)⟩
      else ⟨q.target, .skip (by simpa using hk)⟩

/-- What the answer to a question about faults at the step `here` reads as. -/
def faultAnswer (here : InputStep) : (g? : Option FaultTarget) → Smt.Answer → Except String (QuestionAnswer (StepShown g?))
  | none => questionAnswerOf fun _ => .ok (.model ())
  | some g => questionAnswerOf fun vs => do (← src.unit.get).cexOf here g vs

/-- The deadline's bound and target question at the step. -/
def deadline (j : Fin sv.v.deadlines.length) : Except String (Asked × Asked) :=
  match src.known.deadlines[j.1]? with
  | some (some (e, a), some (e', a')) => .ok (.known e a, .known e' a')
  | known => do
    let x ← src.unit.get
    let qs := x.a.deadline (x.at_ j)
    let asked (known? : Option UnitRecord.Known) (s : TypedScript) : Asked := match known? with
      | some (e, a) => .known e a
      | none => .send (.own s header)
    return (asked (known.bind (·.1)) qs.bound, asked (known.bind (·.2)) qs.target)

/-- Whether the step shows the behavior target with the id, the `i`th of the service's. -/
def behavior (id : String) (i : Nat) : Except String Asked :=
  match src.knownShows[id]? with
  | some (e, a) => .ok (.known e a)
  | none => do match (← src.shows.get)[i]? with
    | some (some s) => return .send (.own s header)
    | some none => return .known .folded .unsat
    | none => .error s!"no question whether a step shows {id}"

end KindSource

end

/-- Up to `InputKind.unsplit`, so each variant's line rests on every step of the command, query, response or event. -/
abbrev Answered.Takes (r : Answered T) (K : InputKind) (k : StepKind r.sv.v) : Prop :=
  k.inputKind r.sv.lf = K.unsplit

/-- How far an input kind's proof on a target holds: at any depth, or within the bounds. -/
inductive KindHolds where
  | proved
  | withinBounds

/-- Every bound question at the steps that take inputs of the kind is unsat. -/
def Answered.KindBounded (r : Answered T) (K : InputKind) : Prop :=
  ∀ p ∈ r.read.kinds.toSigma, p.1.inputKind r.sv.lf = K.unsplit → p.2.bound = .unsat

/-- So is every one that tracks the deadline's trigger. -/
def Answered.DeadlineBounded (r : Answered T) (K : InputKind) (j : Fin r.sv.v.deadlines.length) : Prop :=
  ∀ p ∈ r.read.kinds.toSigma, p.1.inputKind r.sv.lf = K.unsplit → (p.2.deadline j).status.bound = .unsat

/-- What an input kind's proof on a target rests on: every step that takes inputs of the kind keeps the target. -/
def Answered.KindBacked (r : Answered T) (K : InputKind) : KindQuestion r.sv.v → KindHolds → Prop
  | .fault g, .proved => r.Bounded ∧ r.Safe (r.Takes K) (fun _ _ => True) (NoFault g)
  | .fault g, .withinBounds => r.Safe (r.Takes K) (StepFits r.sv.L r.sv.v) (NoFault g)
  | .deadline j, .proved => r.Bounded ∧ r.Safe (r.Takes K) (fun _ _ => True) (KeepsDeadline r.sv.L.count r.sv.v.deadlines[j])
  | .deadline j, .withinBounds => r.Safe (r.Takes K)
      (fun s x => (StepFits r.sv.L r.sv.v s x ∨ r.KindBounded K) ∧ (DeadlineStepFits r.sv.L.count r.sv.v.deadlines[j] s x ∨ r.DeadlineBounded K j))
      (KeepsDeadline r.sv.L.count r.sv.v.deadlines[j])
  | .bounds, _ | .deadlineBounds _, _ => False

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
  · exact noFault_of_kinds (fun k hw hof => h.2 k hw (Answered.takes_of hk hof)) hs trivial f hf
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
  noFault_of_kinds (fun k hw hof => h k hw (Answered.takes_of hk hof))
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
  exact keeps_of_kinds (fun k hw hof => h.2 k hw (Answered.takes_of hk hof))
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
    keeps_of_kinds (fun k hw hof => h k hw (Answered.takes_of hk hof))
      (hx.imp_left fun hx => ⟨Answered.kept is (targetAssumes_valid has), hW, hxb, hx⟩) ⟨hfit, hrf⟩

end

/-- An input kind's proof on a fault or deadline target, with the facts its theorem rests on. -/
inductive KindProof (r : Answered T) (K : InputKind) (q : KindQuestion r.sv.v) where
  | proved (backed : r.Trusted → r.KindBacked K q .proved)
  | withinBounds (backed : r.Trusted → r.KindBacked K q .withinBounds)

/-- What the question read came to, where it asks about the target. -/
def FaultRead.about? {o : Only} (g : FaultTarget) : ((g? : Option FaultTarget) × FaultRead o g?) → Option (QuestionAnswer LineOf.Cex)
  | ⟨some g', a⟩ => if g' = g then Kept.get? a else none
  | ⟨none, _⟩ => none

theorem FaultRead.status_about {o : Only} {g : FaultTarget} :
    ∀ {p : (g? : Option FaultTarget) × FaultRead o g?}, p.1 = some g → Kept.status p.2 = QuestionAnswer.status? (FaultRead.about? g p)
  | ⟨some g', a⟩, h => by
    cases h
    simp only [FaultRead.about?, Kept.status, ite_true]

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

theorem firstUndecided_of {α : Type} {as : List (InputStep × QuestionAnswer α)} {step : InputStep}
    {u : LineOf.Undecided} (h : (step, .undecided u) ∈ as) : (firstUndecided as).isSome := by
  cases e : firstUndecided as with
  | some _ => rfl
  | none => simpa using List.findSome?_eq_none_iff.1 e _ h

theorem firstModel_some {α : Type} {as : List (InputStep × QuestionAnswer α)} {step : InputStep} {x : α}
    (h : (step, .model x) ∈ as) : ∃ y, firstModel as = some y := by
  cases e : firstModel as with
  | some y => exact ⟨y, rfl⟩
  | none => simpa using List.findSome?_eq_none_iff.1 e _ h

namespace Answered
variable (r : Answered T)

/-- The answers to the fault target's questions at the steps that take inputs of the kind `K`, in the steps' order. -/
def faultAnswers (K : InputKind) (g : FaultTarget) : List (InputStep × QuestionAnswer LineOf.Cex) :=
  r.read.kinds.toSigma.flatMap fun p =>
    if p.1.inputKind r.sv.lf = K.unsplit then (p.2.faults.filterMap (FaultRead.about? g)).map (p.2.step, ·) else []

def deadlineAnswers (K : InputKind) (j : Fin r.sv.v.deadlines.length) :
    List (InputStep × (QuestionAnswer Unit × QuestionAnswer DeadlineShown)) :=
  r.read.kinds.toSigma.flatMap fun p =>
    if p.1.inputKind r.sv.lf = K.unsplit then (Kept.get? (p.2.deadline j)).toList.map (p.2.step, ·) else []

/-- The answers to the deadline's target questions at the steps that take inputs of the kind `K`. -/
def deadlineTargets (K : InputKind) (j : Fin r.sv.v.deadlines.length) : List (InputStep × QuestionAnswer DeadlineShown) :=
  (r.deadlineAnswers K j).map fun x => (x.1, x.2.2)

variable {r}

theorem mem_faultAnswers {K : InputKind} {g : FaultTarget} {p : (k : StepKind r.sv.v) × KindRead r.sv r.o k} (hp : p ∈ r.read.kinds.toSigma)
    (he : p.1.inputKind r.sv.lf = K.unsplit) {q} (hq : q ∈ p.2.faults) {a : QuestionAnswer LineOf.Cex}
    (ha : FaultRead.about? g q = some a) : (p.2.step, a) ∈ r.faultAnswers K g :=
  List.mem_flatMap.2 ⟨p, hp, by simp only [he, ↓reduceIte]; exact List.mem_map.2 ⟨a, List.mem_filterMap.2 ⟨q, hq, ha⟩, rfl⟩⟩

theorem mem_deadlineAnswers {K : InputKind} {j : Fin r.sv.v.deadlines.length} {p : (k : StepKind r.sv.v) × KindRead r.sv r.o k}
    (hp : p ∈ r.read.kinds.toSigma) (he : p.1.inputKind r.sv.lf = K.unsplit) {x}
    (hx : Kept.get? (p.2.deadline j) = some x) : (p.2.step, x) ∈ r.deadlineAnswers K j :=
  List.mem_flatMap.2 ⟨p, hp, by simp only [he, ↓reduceIte, hx]; exact List.mem_singleton_self _⟩

theorem targetUnsat_of {K : InputKind} {g : FaultTarget}
    (hk : r.o.keeps (.fault g) = true) (hu : ∀ a ∈ r.faultAnswers K g, a.2 = .unsat) {p : (k : StepKind r.sv.v) × KindRead r.sv r.o k}
    (hp : p ∈ r.read.kinds.toSigma) (he : p.1.inputKind r.sv.lf = K.unsplit) : p.2.targetUnsat g = true := by
  refine List.all_eq_true.2 fun q hq => ?_
  by_cases hg : q.1 = some g
  · have hs := FaultRead.status_about hg
    cases ha : FaultRead.about? g q with
    | none =>
      rw [ha] at hs
      exact absurd (Kept.status_skipped hs) (by simp [hg, Only.asks, hk])
    | some a =>
      have := hu (p.2.step, a) (mem_faultAnswers hp he hq ha)
      simp only at this
      simp [hs, ha, this, QuestionAnswer.status?, QuestionAnswer.status]
  · simp [hg]

/-- What a deadline that `o` keeps came to at a kind. -/
theorem deadline_read {W : NodeRef → Prop} {c : CheckedSpec T W} {o : Only} {sv : CheckedService c} {k : StepKind sv.v} (kr : KindRead sv o k) {j : Fin sv.v.deadlines.length}
    (hk : o.keeps (.deadline sv.v.deadlines[j].name) = true) :
    ∃ b t, Kept.get? (kr.deadline j) = some (b, t) ∧ (kr.deadline j).status = ⟨b.status, t.status⟩ :=
  have hx := Kept.get?_of_true hk (kr.deadline j)
  ⟨(Kept.get hk (kr.deadline j)).1, (Kept.get hk (kr.deadline j)).2, hx, by unfold DeadlineRead.status; rw [hx]⟩

end Answered

/-- The kind's proof on the fault target, where `--only` keeps it and each question about the target at each step that
takes inputs of the kind is unsat: proved where every step stays within the bounds, else within the bounds. -/
def faultProof (r : Answered T) (K : InputKind) (g : FaultTarget)
    (hk : r.o.keeps (.fault g) = true) (hu : ∀ a ∈ r.faultAnswers K g, a.2 = .unsat) : KindProof r K (.fault g) :=
  have safe (t : r.Trusted) {A : State r.sv.v → Input r.sv.v → Prop}
      (hA : ∀ s x, A s x → StepFits r.sv.L r.sv.v s x ∨ r.read.boundsUnsat = true) : r.Safe (r.Takes K) A (NoFault g) :=
    Answered.safe_of fun p hp hK =>
      let ⟨_, h⟩ := t.unit hp
      (h.noFault (Answered.targetUnsat_of hk hu hp hK)).only fun s x ha =>
        (hA s x ha).imp_right fun hb => by simpa using List.all_eq_true.1 hb p hp
  if hb : r.read.boundsUnsat = true ∧ r.fits = true then
    .proved fun t => ⟨r.bounded_of t hb, safe t fun _ _ _ => .inr hb.1⟩
  else .withinBounds fun t => safe t fun _ _ => .inl

/-- Whether some kind's step, tracking the deadline's waiting trigger, may go past the bounds, or a question about
the deadline has no answer. -/
def deadlineLeft (sts : List DeadlineStatus) : Bool :=
  sts.any fun st => st.bound == .sat || st.bound == .undecided || st.target == .undecided

/-- The kind's proof on the deadline, where `--only` keeps it and its target question at each step that takes inputs
of the kind is unsat: proved where every step stays within the bounds and so does each of these steps tracking the
trigger, else within them. -/
def deadlineProof (r : Answered T) (K : InputKind) (j : Fin r.sv.v.deadlines.length)
    (hk : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true) (hu : ∀ a ∈ r.deadlineAnswers K j, a.2.2 = .unsat) :
    KindProof r K (.deadline j) :=
  have target {p} (hp : p ∈ r.read.kinds.toSigma) (he : p.1.inputKind r.sv.lf = K.unsplit) : (p.2.deadline j).status.target = .unsat := by
    obtain ⟨b, t, hx, hs⟩ := Answered.deadline_read p.2 hk
    have : t = .unsat := hu _ (Answered.mem_deadlineAnswers hp he hx)
    simp [hs, this, QuestionAnswer.status]
  have safe (t : r.Trusted) {b d : Prop}
      (hb : ∀ p ∈ r.read.kinds.toSigma, r.Takes K p.1 → b → p.2.bound = .unsat)
      (hd : ∀ p ∈ r.read.kinds.toSigma, r.Takes K p.1 → d → (p.2.deadline j).status.bound = .unsat) :
      r.Safe (r.Takes K) (fun s x => (StepFits r.sv.L r.sv.v s x ∨ b) ∧ (DeadlineStepFits r.sv.L.count r.sv.v.deadlines[j] s x ∨ d))
        (KeepsDeadline r.sv.L.count r.sv.v.deadlines[j]) :=
    Answered.safe_of fun p hp hK =>
      let ⟨_, h⟩ := t.unit hp
      h.keepsDeadline (target hp hK) (hb p hp hK) (hd p hp hK)
  if hb : r.read.boundsUnsat = true ∧ r.fits = true ∧ deadlineLeft (r.read.deadline j) = false ∧
      r.read.kinds.toSigma.all fun p => p.1.inputKind r.sv.lf != K.unsplit || (p.2.deadline j).status.bound == .unsat then
    .proved fun t => ⟨r.bounded_of t ⟨hb.1, hb.2.1⟩,
      (safe t (b := True) (d := True) (fun p hp _ _ => by simpa using List.all_eq_true.1 hb.1 p hp) fun p hp he _ => by
        have := List.all_eq_true.1 hb.2.2.2 p hp
        rw [show p.1.inputKind r.sv.lf = K.unsplit from he] at this
        simpa using this).only fun _ _ _ => ⟨.inr trivial, .inr trivial⟩⟩
  else .withinBounds fun t => safe t (fun p hp hK h => h p hp hK) fun p hp hK h => h p hp hK

/-- What the kind's questions on a fault or deadline target came to: an `open` entry, from its first step whose
question has a model, else its first step whose question has no answer; or, where every question about the target at
its steps is unsat, the kind's proof, which its theorem backs. -/
inductive KindEnd (r : Answered T) (K : InputKind) (q : KindQuestion r.sv.v) where
  | opened (o : (LineOf.Open))
  | backed (l : KindProof r K q)

def KindEnd.open? {r : Answered T} {K : InputKind} {q : KindQuestion r.sv.v} : KindEnd r K q → Option (LineOf.Open)
  | .opened o => some o
  | .backed _ => none

/-- The kind's end on a target question, where `--only` keeps the target. -/
def kindEnd (r : Answered T) (K : {K // K ∈ inputKinds r.sv.v}) : (q : KindQuestion r.sv.v) → Option (KindEnd r K.1 q)
  | .bounds | .deadlineBounds _ => none
  | .fault g =>
    if hk : r.o.keeps (.fault g) then
      let as := r.faultAnswers K.1 g
      match hm : firstModel as with
      | some (step, cex) => some (.opened (.notInductive K.1 step cex none none))
      | none => match hd : firstUndecided as with
        | some (step, u) => some (.opened (u.atStep K.1 step))
        | none => some (.backed (faultProof r K.1 g hk (unsat_of_none hm hd)))
    else none
  | .deadline j =>
    if hk : r.o.keeps (.deadline r.sv.v.deadlines[j].name) then
      let as := r.deadlineTargets K.1 j
      match hm : firstModel as with
      | some (step, cex, trigger, bs) => some (.opened (.notInductive K.1 step cex trigger (some bs)))
      | none => match hd : firstUndecided as with
        | some (step, u) => some (.opened (u.atStep K.1 step))
        | none => some (.backed (deadlineProof r K.1 j hk fun a ha =>
          unsat_of_none hm hd (a.1, a.2.2) (List.mem_map.2 ⟨a, ha, rfl⟩)))
    else none

/-- Why prove did not settle the target question: each input kind's `open` entry, in the input kinds' order. -/
def Answered.opens (r : Answered T) (q : KindQuestion r.sv.v) : List (LineOf.Open) :=
  (inputKinds r.sv.v).attach.filterMap fun K => (kindEnd r K q).bind (·.open?)

/-- Whether prove judges the target by input kinds' proofs. -/
def Target.stepped : Target → Bool
  | .fault _ | .deadline _ => true
  | .behavior _ => false

abbrev Opens := {os : List (LineOf.Open) // os ≠ []}

/-- prove's verdict on the target `t`: each kind says which targets it can be of, and a verdict a theorem gives
carries what prove read and the facts that theorem rests on, given that the answers it read are Z3's. A verdict within
the bounds says why prove did not show that every step stays within them, and one that leaves the target open says
why. -/
inductive ProveVerdict (T : Ir.Program) (t : Target) where
  | proved (h : t.stepped = true) (r : Answered T) (backed : r.Trusted → r.Proves t)
  | withinBounds (h : t.stepped = true) (r : Answered T) (backed : r.Trusted → r.ProvesWithin t) (gap : BoundsGap)
  | unproved (h : t.stepped = true) (opens : Opens)
  /-- A question about `t` has no answer, and none about `t` has a model. -/
  | undecided (opens : Opens)
  | unreachable (h : (t matches .behavior _) = true) (r : Answered T) (backed : r.Trusted → r.ShowsDead t)
  | unreachableWithinBounds (h : (t matches .behavior _) = true) (r : Answered T)
    (backed : r.Trusted → r.ShowsDeadWithin t) (gap : BoundsGap)
  /-- prove did not show the behavior target `t` unreachable. -/
  | notUnreachable (h : (t matches .behavior _) = true)

/-- The stage that judges the target after prove. A target prove judges by input kinds' proofs goes on only with a
verdict that leaves it open (`Target.route_open`). -/
def Target.route : (t : Target) → Option (ProveVerdict T t) → Route
  | _, some (.proved ..) | _, some (.unreachable ..) => .prove
  | _, some (.withinBounds ..) | _, some (.unreachableWithinBounds ..) => .explore
  | t, some (.unproved ..) | t, some (.undecided ..) => searched t
  | _, some (.notUnreachable _) => .search
  | .fault _, none | .deadline _, none => .prove
  | .behavior _, none => .search
where
  /-- Where a target prove leaves open goes on: a run that breaks a fault or reaches a behavior is searched for, and a
  deadline's verdict is explore's. -/
  searched : Target → Route
    | .fault _ | .behavior _ => .search
    | .deadline _ => .explore

/-- Whether prove's verdict leaves the target open: all but a verdict at any depth, within the bounds included, whose
later lines speak within them too. -/
def ProveVerdict.open {t : Target} : ProveVerdict T t → Bool
  | .proved .. | .unreachable .. => false
  | _ => true

theorem Target.route_open {t : Target} {v : Option (ProveVerdict T t)} (hs : t.stepped = true) (h : t.route v ≠ .prove) :
    ∃ p, v = some p ∧ p.open = true := by
  cases t <;> simp [Target.stepped] at hs <;> rcases v with _ | p <;> simp [Target.route] at h ⊢ <;>
    cases p <;> simp_all [ProveVerdict.open]

theorem Target.route_search {t : Target} {v : Option (ProveVerdict T t)} (h : t.route v = .search) :
    ∀ n, t ≠ .deadline n := by
  cases t with
  | fault _ | behavior _ => simp
  | deadline _ =>
    exfalso
    rcases v with _ | p
    · simp [Target.route] at h
    · cases p with
      | notUnreachable hb | unreachable hb _ _ | unreachableWithinBounds hb _ _ _ => cases hb
      | _ => simp [Target.route, Target.route.searched] at h

/-- prove's verdict on `t` with the assumptions its verdict at any depth or within the bounds rests on: a property's
the invariants it took and the timers' firing, an output kind's the runs that fault nowhere. -/
structure ProveEnd (T : Ir.Program) (t : Target) where
  verdict : ProveVerdict T t
  assumes : List Assumed

def ProveEnd.of {t : Target} (firing : List Assumed) (unproved : List Target) (v : ProveVerdict T t) : ProveEnd T t :=
  ⟨v, if t.stepped then targetAssumes firing unproved t else deadAssumes firing⟩

/-- What explore or search gave a target: a run it found, with the fault its last step ends in for a target a fault
breaks; the range it looked in and found none; or, for search, a question with no answer. -/
inductive Later (t : Target) where
  | met (by_ : LineOf.Finder) (trace : String) (steps : Nat) (fault : t.MetFault)
  | looked (l : LineOf.Looked)
  | opened (o : (LineOf.Open))

def Later.looked? {t : Target} : Later t → Option LineOf.Looked
  | .looked l => some l
  | _ => none

def Later.opened? {t : Target} : Later t → Option (LineOf.Open)
  | .opened o => some o
  | _ => none

/-- Where a target is in the stage flow of docs/guarantees.md ("Three stages answer one question per target"): the
stage that ended it or the one that judges it next, with what the stages before gave it. -/
inductive Flow (T : Ir.Program) (t : Target) where
  /-- `--only` leaves the target out, so no stage judges it. -/
  | omitted
  /-- prove's verdict settles the target. -/
  | settled (p : ProveEnd T t) (h : t.route (some p.verdict) = .prove)
  /-- explore judges the target next, as prove's verdict does not settle it. -/
  | toExplore (p : ProveEnd T t) (h : t.route (some p.verdict) ≠ .prove)
  /-- What explore gave ends the target. -/
  | explored (p : ProveEnd T t) (e : Later t)
  /-- explore met no run of the target, which search judges next. -/
  | toSearch (p : ProveEnd T t) (h : t.route (some p.verdict) = .search) (e : Later t)
  /-- What search gave ends the target. -/
  | searched (p : ProveEnd T t) (e s : Later t)

def Flow.prove? {t : Target} : Flow T t → Option (ProveEnd T t)
  | .omitted => none
  | .settled p _ | .toExplore p _ | .explored p _ | .toSearch p .. | .searched p .. => some p

/-- What explore and search gave the target, in their order. -/
def Flow.later {t : Target} : Flow T t → List (Later t)
  | .omitted | .settled .. | .toExplore .. => []
  | .explored _ e | .toSearch _ _ e => [e]
  | .searched _ e s => [e, s]

/-- Where prove's verdict on a target `--only` keeps puts it: settled, or on to explore. -/
def Flow.ofEnd {t : Target} (p : ProveEnd T t) : Flow T t :=
  if h : t.route (some p.verdict) = .prove then .settled p h else .toExplore p h

structure JudgedTarget (v : ServiceV T) extends Aimed v where
  flow : Flow T target
  /-- The test input file the target's line names, under examples/generated, with the trace it holds: written as the
  line is printed, so a run that stops before the line leaves no file of it. -/
  testInput : Option (String × TraceFile) := none

structure ServiceTargets (c : CheckedSpec T W) where
  sv : CheckedService c
  o : Only
  /-- What prove read, which search takes the kinds of step that break no target from. -/
  read : ServiceRead sv o
  targets : List (JudgedTarget sv.v)

/-- The two programs a run takes answers from, hashed while the spec loads: each hash reads a file of many megabytes. -/
structure Programs where
  /-- The engine's own hash, for the answer cache's keys. -/
  engine : Task (Except IO.Error String)
  solver : Task (Except IO.Error Solver)

def Programs.start : IO Programs :=
  return ⟨← IO.asTask (prio := .dedicated) do return Sha256.hex (← IO.FS.readBinFile (← IO.appPath)),
    ← IO.asTask (prio := .dedicated) Solver.find⟩

structure Session where
  /-- The engine's own hash. -/
  engine : Task (Except IO.Error String)
  checked : CheckedRoot
  cm : CheckedModel checked.spec
  opts : Options
  solver : Solver
  /-- The last stage the command runs: prove's own, explore's, or search's. -/
  stages : Route

abbrev Session.spec (r : Session) : SpecParts := r.checked.spec

abbrev Session.name (r : Session) : String := r.cm.name

abbrev Session.program (r : Session) : Ir.Program := r.spec.load.program

def Session.rm (r : Session) : SessionModel r.program := ⟨r.name, r.cm.model⟩

structure Proven (c : CheckedSpec T W) where
  services : List (ServiceTargets c)
  /-- Every target a fault of a service can break is one of its targets. -/
  faults : ∀ sr ∈ services, ∀ g ∈ faultTargetsOf sr.sv.v, ∃ t ∈ sr.targets, t.target = .fault g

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

theorem deadlineVerdict_skipped {rs : List DeadlineStatus} {fits : Bool} {ks : List KindStatus}
    (h : deadlineVerdict rs fits ks = .skipped) : ∃ st ∈ rs, st.target = .skipped := by
  unfold deadlineVerdict at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hs; simpa using hs
  split at h <;> cases h

theorem deadlineVerdict_undecided {rs : List DeadlineStatus} {fits : Bool} {ks : List KindStatus}
    (h : deadlineVerdict rs fits ks = .undecided) :
    (∀ st ∈ rs, st.target ≠ .sat) ∧ ∃ st ∈ rs, st.target = .undecided := by
  unfold deadlineVerdict at h
  split at h
  · cases h
  split at h
  · rename_i hs hu; exact ⟨by simpa using hs, by simpa using hu⟩
  split at h
  · cases h
  split at h <;> cases h

theorem deadlineVerdict_unproved {rs : List DeadlineStatus} {fits : Bool} {ks : List KindStatus}
    (h : deadlineVerdict rs fits ks = .unproved) : ∃ st ∈ rs, st.target = .sat := by
  unfold deadlineVerdict at h
  split at h
  · rename_i hs; simpa using hs
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h

namespace Answered
variable (r : Answered T)

/-- What the fault target's questions at every step came to together. -/
abbrev faultStatus (g : FaultTarget) : FaultVerdict := faultVerdict g r.fits r.read.statuses

/-- What the deadline's questions at every step came to together. -/
abbrev deadlineStatus (j : Fin r.sv.v.deadlines.length) : DeadlineVerdict :=
  deadlineVerdict (r.read.deadline j) r.fits r.read.statuses

/-- Why prove did not show that every step stays within the bounds: an input type past them or a step the solver
found past them, else a bound question with no answer. -/
def gap : BoundsGap :=
  if !r.fits || r.read.statuses.any (·.bound == .sat) then .pastBounds else .noAnswer

/-- Why prove did not show that every step, tracking the deadline's waiting trigger, stays within the bounds. -/
def deadlineGap (j : Fin r.sv.v.deadlines.length) : BoundsGap :=
  if r.gap == .pastBounds || (r.read.deadline j).any (·.bound == .sat) then .pastBounds else .noAnswer

variable {r}

theorem of_meeting {g : FaultTarget} {st : Status} (h : st ∈ meetingStatuses g r.read.statuses) :
    ∃ p ∈ r.read.kinds.toSigma, ∃ q ∈ p.2.faults, q.1 = some g ∧ Kept.status q.2 = st := by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
  simp only [ServiceRead.statuses, List.mem_map] at hk
  obtain ⟨p, hp, rfl⟩ := hk
  obtain ⟨⟨g', st'⟩, hm, rfl⟩ := List.mem_map.1 h
  obtain ⟨hab, hg⟩ := List.mem_filter.1 hm
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.1 hab
  cases ht : q.1 with
  | none => simp [ht] at he
  | some g'' =>
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [beq_iff_eq] at hg
    exact ⟨p, hp, q, hq, by rw [ht, hg], rfl⟩

theorem faultStatus_ne_skipped {g : FaultTarget} (hw : r.o.keeps (.fault g) = true) :
    r.faultStatus g ≠ .skipped := fun h => by
  obtain ⟨_, _, q, _, hg, hs⟩ := of_meeting (faultVerdict_skipped h)
  have := Kept.status_skipped hs
  simp only [Only.asks, hg, hw, Bool.or_true] at this
  cases this

theorem opens_ne_nil_of {q : KindQuestion r.sv.v} {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {e : (LineOf.Open)}
    (h : kindEnd r ⟨K, hK⟩ q = some (.opened e)) : r.opens q ≠ [] :=
  List.ne_nil_of_mem (a := e) (List.mem_filterMap.2 ⟨⟨K, hK⟩, List.mem_attach _ _, by rw [h]; rfl⟩)

theorem fault_opened {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {g : FaultTarget} (hk : r.o.keeps (.fault g) = true)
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

theorem fault_opens_of {g : FaultTarget} {st : Status} (hst : st = .sat ∨ st = .undecided)
    (h : st ∈ meetingStatuses g r.read.statuses) (hw : r.o.keeps (.fault g) = true) :
    r.opens (.fault g) ≠ [] := by
  obtain ⟨p, hp, q, hq, hg, hs⟩ := of_meeting h
  obtain ⟨K, hKl, he⟩ := p.1.inputKind_listed (lf := r.sv.lf)
  have hab := FaultRead.status_about hg
  rw [hs] at hab
  obtain ⟨a, ha, hau⟩ : ∃ a, FaultRead.about? g q = some a ∧ a.status = st := by
    cases e : FaultRead.about? g q with
    | none => rw [e] at hab; rcases hst with rfl | rfl <;> simp [QuestionAnswer.status?] at hab
    | some a => rw [e] at hab; exact ⟨a, rfl, hab.symm⟩
  have hmem := mem_faultAnswers hp he hq ha
  refine fault_opened hKl hw ?_
  cases a with
  | model x => exact .inl (by obtain ⟨y, hy⟩ := firstModel_some hmem; simp [hy])
  | undecided u => exact .inr (firstUndecided_of hmem)
  | unsat => rcases hst with rfl | rfl <;> simp [QuestionAnswer.status] at hau

theorem deadline_opened {K : InputKind} (hK : K ∈ inputKinds r.sv.v) {j : Fin r.sv.v.deadlines.length}
    (hk : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true)
    (h : (firstModel (r.deadlineTargets K j)).isSome ∨ (firstUndecided (r.deadlineTargets K j)).isSome) :
    r.opens (.deadline j) ≠ [] := by
  have : ∃ e, kindEnd r ⟨K, hK⟩ (.deadline j) = some (.opened e) := by
    unfold kindEnd
    simp only [hk, dite_true]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · simp_all
  obtain ⟨e, he⟩ := this
  exact opens_ne_nil_of hK he

theorem deadlineStatus_ne_skipped {j : Fin r.sv.v.deadlines.length}
    (hw : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true) : r.deadlineStatus j ≠ .skipped := fun h => by
  obtain ⟨st, hst, hs⟩ := deadlineVerdict_skipped h
  simp only [ServiceRead.deadline, List.mem_map] at hst
  obtain ⟨p, -, rfl⟩ := hst
  obtain ⟨_, t, _, e⟩ := deadline_read p.2 hw
  rw [e] at hs
  cases t <;> simp [QuestionAnswer.status] at hs

theorem deadline_opens_of {j : Fin r.sv.v.deadlines.length} {st : DeadlineStatus} (hst : st.target = .sat ∨ st.target = .undecided)
    (h : st ∈ r.read.deadline j)
    (hw : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true) : r.opens (.deadline j) ≠ [] := by
  simp only [ServiceRead.deadline, List.mem_map] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨b, t, hx, e⟩ := deadline_read p.2 hw
  rw [e] at hst
  obtain ⟨K, hKl, he⟩ := p.1.inputKind_listed (lf := r.sv.lf)
  have hmem : (p.2.step, t) ∈ r.deadlineTargets K j := List.mem_map.2 ⟨_, mem_deadlineAnswers hp he hx, rfl⟩
  refine deadline_opened hKl hw ?_
  cases t with
  | model x => exact .inl (by obtain ⟨y, hy⟩ := firstModel_some hmem; simp [hy])
  | undecided u => exact .inr (firstUndecided_of hmem)
  | unsat => simp [QuestionAnswer.status] at hst

theorem boundsUnsat_of (h : r.fits = true ∧ ∀ k ∈ r.read.statuses, k.bound = .unsat) :
    r.read.boundsUnsat = true ∧ r.fits = true :=
  ⟨List.all_eq_true.2 fun _ hkr => beq_iff_eq.2 (h.2 _ (List.mem_map_of_mem hkr)), h.1⟩

theorem noFaults (t : r.Trusted) {g : FaultTarget} (h : r.faultStatus g = .proved ∨ r.faultStatus g = .withinBounds) :
    r.AllSafe (fun s x => StepFits r.sv.L r.sv.v s x ∨ r.read.boundsUnsat = true) (NoFault g) := by
  refine safe_of fun p hp _ => ?_
  obtain ⟨_, hb⟩ := t.unit hp
  exact (hb.noFault (KindRead.targetUnsat_of (faultVerdict_open h _ (List.mem_map_of_mem hp)))).only
    fun _ _ => .imp_right fun hb => by simpa using List.all_eq_true.1 hb p hp

theorem keepsDeadlines (t : r.Trusted) {j : Fin r.sv.v.deadlines.length}
    (h : r.deadlineStatus j = .proved ∨ r.deadlineStatus j = .withinBounds) :
    r.AllSafe (fun s x => (StepFits r.sv.L r.sv.v s x ∨ r.read.boundsUnsat = true) ∧
      (DeadlineStepFits r.sv.L.count r.sv.v.deadlines[j] s x ∨ r.read.deadlineBoundsUnsat j = true)) (KeepsDeadline r.sv.L.count r.sv.v.deadlines[j]) := by
  refine safe_of fun p hp _ => ?_
  obtain ⟨_, hb⟩ := t.unit hp
  have hm : (p.2.deadline j).status ∈ r.read.deadline j := List.mem_map_of_mem hp
  exact hb.keepsDeadline (deadlineVerdict_open h _ hm) (fun hb => by simpa using List.all_eq_true.1 hb p hp)
    fun hd => by simpa using List.all_eq_true.1 hd _ hm

/-- prove's verdict on a fault target `--only` keeps. -/
def faultEnd (g : FaultTarget) (hw : r.o.keeps (.fault g) = true) : ProveVerdict T (.fault g) :=
  match h : r.faultStatus g with
  | .proved => .proved rfl r fun t => ⟨r.bounded_of t (boundsUnsat_of (faultVerdict_bounds h)), 
      (noFaults t (.inl h)).only fun _ _ _ => .inr (boundsUnsat_of (faultVerdict_bounds h)).1⟩
  | .withinBounds => .withinBounds rfl r (fun t => (noFaults t (.inr h)).only fun _ _ => .inl) r.gap
  | .unproved => .unproved rfl ⟨r.opens (.fault g), fault_opens_of (.inl rfl) (faultVerdict_unproved h) hw⟩
  | .undecided => .undecided ⟨r.opens (.fault g), fault_opens_of (.inr rfl) (faultVerdict_undecided h).2 hw⟩
  | .skipped => absurd h (faultStatus_ne_skipped hw)

/-- prove's verdict on a deadline `--only` keeps. -/
def deadlineEnd (j : Fin r.sv.v.deadlines.length) (hw : r.o.keeps (.deadline r.sv.v.deadlines[j].name) = true) :
    ProveVerdict T (.deadline r.sv.v.deadlines[j].name) :=
  match h : r.deadlineStatus j with
  | .proved => .proved rfl r fun t =>
    have hb := deadlineVerdict_bounds h
    have hb' := boundsUnsat_of ⟨hb.1, hb.2.1⟩
    ⟨_, List.getElem_mem j.2, rfl, r.bounded_of t hb', (keepsDeadlines t (.inl h)).only fun _ _ _ =>
      ⟨.inr hb'.1, .inr (List.all_eq_true.2 fun st hst => beq_iff_eq.2 (hb.2.2 st hst))⟩⟩
  | .withinBounds => .withinBounds rfl r (fun t => ⟨j, rfl, keepsDeadlines t (.inr h)⟩) (r.deadlineGap j)
  | .unproved => .unproved rfl ⟨r.opens (.deadline j), by
    obtain ⟨_, hm, hs⟩ := deadlineVerdict_unproved h
    exact deadline_opens_of (.inl hs) hm hw⟩
  | .undecided => .undecided ⟨r.opens (.deadline j), by
    obtain ⟨_, _, hm, hs⟩ := deadlineVerdict_undecided h
    exact deadline_opens_of (.inr hs) hm hw⟩
  | .skipped => absurd h (deadlineStatus_ne_skipped hw)

end Answered

section
variable (r : Answered T)

/-- The targets prove does not show to hold, proved or within the bounds, from the answers it read. -/
def Answered.unproved : List Target :=
  let holds : Other r.sv.v → Bool
    | .fault g =>
      let st := r.faultStatus g
      st == .proved || st == .withinBounds
    | .deadline j =>
      let st := r.deadlineStatus j
      st == .proved || st == .withinBounds
  (behaviorsOf r.sv.v).map .behavior ++ ((othersOf r.sv.v).filter (!holds ·)).map (·.aimed.target)

/-- A fault or deadline target with prove's verdict on it, where `--only` keeps it. -/
def Answered.otherRun (unproved : List Target) : Other r.sv.v → JudgedTarget r.sv.v
  | .fault g =>
    { toAimed := ⟨.fault g, ()⟩,
      flow := if hw : r.o.keeps (.fault g) then
        Flow.ofEnd (T := T) <| ProveEnd.of r.sv.v.timerAssumptions unproved <| r.faultEnd g hw
      else .omitted }
  | .deadline j =>
    { toAimed := .ofDeadline j,
      flow := if hw : r.o.keeps (.deadline r.sv.v.deadlines[j].name) then
        Flow.ofEnd (T := T) <| ProveEnd.of r.sv.v.timerAssumptions unproved <| r.deadlineEnd j hw
      else .omitted }

/-- What the questions whether some step shows the target say of it: one prove asked nothing about is not shown unreachable; of one it asked about,
none of its questions has a model where one has no answer, which leaves it undecided, or where every one is
unsat, which shows it unreachable, and within the bounds unless every bound question is unsat too. -/
def Answered.behaviorEnd (b : (g : BehaviorTarget) × BehaviorRead r.o g) (hm : b ∈ r.read.behaviors.toSigma) : ProveVerdict T (.behavior b.1) :=
  match h : Kept.get? b.2 with
  | none | some (.model _) => .notUnreachable rfl
  | some (.undecided u) => .undecided ⟨[u.whole .prove], by simp⟩
  | some .unsat =>
    have hu : Kept.status b.2 = .unsat := by simp [Kept.status, h, QuestionAnswer.status?, QuestionAnswer.status]
    have hq : b.1.byQuery = false := by
      have : r.o.asksShown b.1 = true := by
        cases e : r.o.asksShown b.1 with
        | true => rfl
        | false =>
          have := Kept.get?_of_false e b.2
          rw [h] at this
          cases this
      simpa using (Bool.and_eq_true_iff.1 this).1
    have safe (t : r.Trusted) {F : Prop} (hF : F → r.read.boundsUnsat = true) :
        r.AllSafe (fun s x => StepFits r.sv.L r.sv.v s x ∨ F) (Unshown b.1) :=
      Answered.safe_of fun p hp _ =>
        let ⟨_, hb⟩ := t.unit hp
        hb.unshown hm hu hq fun hf => by simpa using List.all_eq_true.1 (hF hf) p hp
    if hb : r.read.boundsUnsat = true ∧ r.fits = true then
      .unreachable rfl r fun t => ⟨hq, r.bounded_of t hb, (safe t (F := True) fun _ => hb.1).only fun _ _ _ => .inr trivial⟩
    else
      .unreachableWithinBounds rfl r (fun t => ⟨hq, (safe t (F := False) False.elim).only fun _ _ => .inl⟩) r.gap

def Answered.behaviorRuns (unproved : List Target) : List (JudgedTarget r.sv.v) :=
  r.read.behaviors.toSigma.attach.map fun ⟨b, hb⟩ =>
    { toAimed := ⟨.behavior b.1, ()⟩,
      flow := if r.o.keeps (.behavior b.1) then
        Flow.ofEnd (ProveEnd.of r.sv.v.timerAssumptions unproved (r.behaviorEnd b hb)) else .omitted }

end

structure ServiceJudged (c : CheckedSpec T W) where
  run : ServiceTargets c
  /-- Every target a fault of the service can break is one of its targets. -/
  faults : ∀ g ∈ faultTargetsOf run.sv.v, ∃ t ∈ run.targets, t.target = .fault g

/-- What one service's questions came to: its targets' verdicts, read off the answers. -/
def judgeService {c : CheckedSpec T W} (sv : CheckedService c) (o : Only) (sr : ServiceRead sv o) : ServiceJudged c :=
  let r : Answered T := ⟨sv, o, sr⟩
  let unproved := r.unproved
  { run := ⟨sv, o, sr, r.behaviorRuns unproved ++ (othersOf sv.v).map (r.otherRun unproved)⟩,
    faults := fun _ hg => ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hg))), rfl⟩ }

section
variable {c : CheckedSpec T W} (sv : CheckedService c) (o : Only) (header : List String)

/-- What a kind's questions about faults and deadlines came to, with what the cache keeps under the kind's key and what it is to keep. -/
structure KindCame (k : StepKind sv.v) where
  read : KindRead sv o k
  key : String
  before : UnitRecord Entry
  after : UnitRecord Entry

/-- What a question came to, from the answer to it and what the cache keeps of that. -/
def Came.one {α : Type} (x : Came) (read : Smt.Answer → Except String α) : Except String (α × Option Entry) :=
  (·, x.entries.head?.join) <$> read x.answer

/-- A kind's questions about faults and deadlines, and what their answers make together. -/
def readKind (target? : String → Option FaultTarget) (step : InputStep) {k : StepKind sv.v} (src : KindSource sv.toEncoded k) :
    Asks (Except String (KindCame sv o k)) :=
  let fault : KindSource.FaultAsked o → Asks (Except String (((g? : Option FaultTarget) × FaultRead o g?) × Option Entry))
    | ⟨g?, q⟩ =>
      if hk : o.asks g? = true then
        (fun x => do
          let (a, e) ← x.one (src.faultAnswer step g?)
          return (⟨g?, .of hk a⟩, e)) <$> Asks.one [q.get hk]
      else pure (.ok (⟨g?, .skip (by simpa using hk)⟩, none))
  let deadline (j : Fin sv.v.deadlines.length) : Asks (Except String (DeadlineRead sv o j × Option Entry × Option Entry)) :=
    if hk : o.keeps (.deadline sv.v.deadlines[j].name) = true then
      match src.deadline header j with
      | .error m => pure (.error m)
      | .ok (b, t) =>
        (fun x y => do
          let (a, e) ← x.one (questionAnswerOf fun _ => .ok (.model ()))
          let (a', e') ← y.one (questionAnswerOf fun vs => do (← src.unit.get).deadlineCexOf step j vs)
          return (.of hk (a, a'), e, e')) <$> Asks.one [b] <*> Asks.one [t]
    else pure (.ok (.skip (by simpa using hk), none, none))
  match src.faults o header target? with
  | .error m => pure (.error m)
  | .ok qs =>
    (fun fs ds => do
      let fs ← fs
      let ds ← ds
      let old := src.record
      return {
        read := ⟨step, fs.map (·.1), ds.map fun _ x => x.1⟩, key := src.key, before := old
        after := { old with
          faults := fs.mapIdx fun i (q, e) => (q.1.map (·.recordId), e <|> old.faults[i]?.bind (·.2))
          deadlines := ds.toSigma.mapIdx fun j ⟨_, _, b, t⟩ =>
            let known := old.deadlines[j]?
            (b <|> known.bind (·.1), t <|> known.bind (·.2)) } }) <$> Asks.all fault qs <*> Asks.each _ fun _ j _ => deadline j

/-- The questions whether each kind shows the target, up to one whose known answer has a model. -/
def showQuestions (id : String) (i : Nat) : List ((k : StepKind sv.v) × KindSource sv.toEncoded k) → Except String (List Asked)
  | [] => .ok []
  | ⟨_, src⟩ :: rest => do
    let q ← src.behavior header id i
    if q matches .known _ (.sat _) then return [q]
    return q :: (← showQuestions id i rest)

/-- The kind's record where this run changes it, given what the cache is to keep of the questions whether it shows a target. -/
def KindCame.record? {k : StepKind sv.v} (x : KindCame sv o k) (shows : List (String × Entry)) : Option (String × UnitRecord Entry) :=
  let ids := Std.HashSet.ofList (shows.map (·.1))
  let after := { x.after with shows := shows ++ x.after.shows.filter (!ids.contains ·.1) }
  if after = x.before then none else some (x.key, after)

/-- The service's questions, and what their answers make together, with each kind's record that changed. -/
def readService (I : T.code.SiteInfos) (srcs : PerItem (KindSource sv.toEncoded) sv.proveKinds) :
    Asks (Except String (ServiceRead sv o × List (String × UnitRecord Entry))) :=
  let targets : Std.HashMap String FaultTarget := .ofList ((faultTargetsOf sv.v).map fun g => (g.recordId, g))
  let kinds := Asks.each sv.proveKinds fun _ k hk =>
    readKind sv o header (targets[·]?) (k.step I sv.lf (sv.proveKinds_writes hk)) (srcs.find k hk)
  let behaviors := Asks.each (β := fun g => BehaviorRead o g × List (Option Entry)) (behaviorsOf sv.v) fun i g _ =>
    if hk : o.asksShown g = true then
      match showQuestions sv header g.recordId i srcs.toSigma with
      | .error m => pure (.error m)
      | .ok qs => (fun x => return (.of hk (← questionAnswerOf (fun _ => .ok (.model ())) x.answer), x.entries)) <$> Asks.one qs
    else pure (.ok (.skip (by simpa using hk), []))
  (fun ks bs => do
    let ks ← ks
    let bs ← bs
    let shows (i : Nat) : List (String × Entry) := bs.toSigma.filterMap fun ⟨g, _, es⟩ => es[i]?.join.map (g.recordId, ·)
    return (⟨ks.map fun _ x => x.read, bs.map fun _ x => x.1⟩, ks.toSigma.zipIdx.filterMap fun (⟨_, x⟩, i) => x.record? _ _ (shows i))) <$>
    kinds <*> behaviors

end

def proveStage (r : Session) : CliM (Option (Proven r.spec.checked)) := do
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
  let digests := Digests.of r.program
  let asker := (← IO.ofExcept (← IO.wait r.engine)) :: solver.header
  let mut asked : Asks (Array ((sv : CheckedService c) × Except String (ServiceRead sv (opts.keeping sv.v) × List (String × UnitRecord Entry)))) :=
    pure #[]
  for sv in scopes do
    let behaviors := behaviorsOf sv.v
    let srcs ← PerItem.makeM sv.proveKinds fun k =>
      KindSource.of sv.toEncoded behaviors solver k (unitKey digests sv.sl (sv.runs k).toMarks k asker).1
    asked := (fun xs rd => xs.push ⟨sv, rd⟩) <$> asked <*>
      readService sv (opts.keeping sv.v) solver.header r.spec.load.rooted.infos srcs
  let some results ← asked.run solver opts.jobs | return none
  let mut services : Array (ServiceJudged c) := #[]
  for ⟨sv, rd⟩ in results do
    match rd with
    | .ok (rd, records) =>
      for (key, record) in records do
        (UnitRecord.place solver.z3 key).write record.text
      services := services.push (judgeService sv (opts.keeping sv.v) rd)
    | .error m => return ← stop m
  return some
    { services := services.toList.map (·.run)
      faults := fun sr hsr => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hsr; exact j.faults }

end Tazuna.Cli
