import Tazuna.Cli.Service
import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.Cover
import Tazuna.Smt.Cti
import Tazuna.Smt.InternalDispatch
import Tazuna.Smt.Names
import Tazuna.Semantics.Settle
import Tazuna.Smt.DeadlineVerdict
import Tazuna.Smt.Dead
import Tazuna.Smt.Cube
import Tazuna.Smt.Safe
import Tazuna.Smt.DeadlineStepThm
import Tazuna.Semantics.TargetsCover

/-! What prove's questions came to, read off the answers each question holds by pure functions that return each fact
a verdict's theorem rests on. The one premise left is `ServiceRead.Trusted`. -/

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir Tazuna.Smt

/-- The bound status of a kind's bound questions: unsat when every one is, else the first that is not. -/
def boundOf (sts : List Status) : Status :=
  match sts.find? (· != .unsat) with
  | some st => st
  | none => if sts.isEmpty then .skipped else .unsat

theorem boundOf_unsat {sts : List Status} (h : boundOf sts = .unsat) : ∀ s ∈ sts, s = .unsat := by
  intro s hs
  unfold boundOf at h
  cases e : sts.find? (· != .unsat) with
  | some st =>
    rw [e] at h
    have := List.find?_some e
    simp [h] at this
  | none =>
    have := List.find?_eq_none.1 e s hs
    simpa using this

def Target.invariantTaken? : Target → Option Assumed
  | .fault (.invariant m r) => some (.invariantTaken m r)
  | _ => none

/-- The assumptions a prove line on the target prints, and that its theorem takes as hypotheses: ids are shown
before use, each machine's timers fire as written, and every invariant the run did not prove holds before the step,
as a target of its own. -/
def targetAssumes (firing : List Assumed) (unproved : List Target) : Target → List Assumed
  | .deadline _ => Step.Assumption.ofSteps.map .run ++ firing ++ unproved.filterMap (·.invariantTaken?)
  | g@(.fault _) | g@(.behavior _) =>
    Step.Assumption.ofSteps.map .run ++ firing ++ (unproved.filter (· != g)).filterMap (·.invariantTaken?)

/-- The assumptions a line about runs whose every step takes place prints and its theorem takes: prove's unreachable
and search's unreached. -/
def deadAssumes (firing : List Assumed) : List Assumed := Step.Assumption.ofRuns.map .run ++ firing

/-- The assumptions a line about runs that fault at their last step prints and its theorem takes: search's
notViolated. -/
def breakAssumes (firing : List Assumed) : List Assumed := Step.Assumption.ofBreaks.map .run ++ firing

theorem targetAssumes_shown {v : ServiceV T} [Runnable v] {firing : List Assumed} {unproved : List Target} {g : Target}
    {s : State v} {xs : List (Input v)} (h : ∀ a ∈ targetAssumes firing unproved g, a.Holds s xs) :
    Step.ShownRun [] s xs := by
  have hm : Assumed.run .idsShownBeforeUse ∈ targetAssumes firing unproved g := by
    unfold targetAssumes; split <;> simp [Step.Assumption.ofSteps]
  exact h _ hm

theorem targetAssumes_valid {v : ServiceV T} [Runnable v] {firing : List Assumed} {unproved : List Target} {g : Target}
    {s : State v} {xs : List (Input v)} (h : ∀ a ∈ targetAssumes firing unproved g, a.Holds s xs) :
    Step.ValidRun s xs :=
  (targetAssumes_shown h).valid

theorem deadAssumes_run {v : ServiceV T} [Runnable v] {firing : List Assumed} {is : List (Input v)} {x : Input v}
    (h : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init v) (is ++ [x])) :
    Step.ValidRun (Step.State.init v) is ∧
      ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  have hs : Step.ShownRun [] (Step.State.init v) (is ++ [x]) :=
    h (.run .idsShownBeforeUse) (by simp [deadAssumes, Step.Assumption.ofRuns])
  have ht : Step.TakenRun (Step.State.init v) (is ++ [x]) :=
    h (.run .stepsTaken) (by simp [deadAssumes, Step.Assumption.ofRuns])
  exact ⟨eachStep_prefix is [x] _ hs.valid, Outcome.taken_fault (eachStep_last is _ ht).2⟩

section
variable {c : CheckedSpec T W} (sv : CheckedService c)

def behaviorsOf (v : ServiceV T) : List BehaviorTarget := dedupBy (· == ·) (Tazuna.Ir.targets v (ruleNamesOf v))

/-- What `--only` keeps of one service: the targets whose id starts with its prefix. -/
structure Only (v : ServiceV T) where
  keeps : Target → Bool
  /-- The behavior targets prove asks about, computed once for the service. Only a query's response shows a query's
  target, and prove asks about no query's step. -/
  shown : {gs : List BehaviorTarget // gs = (behaviorsOf v).filter fun g => !g.byQuery && keeps (.behavior g)}

theorem Only.not_byQuery {v : ServiceV T} (o : Only v) {g : BehaviorTarget} (h : g ∈ o.shown.1) : g.byQuery = false := by
  rw [o.shown.2] at h
  simp_all

/-- A question's answer as a line reads it, a model showing an `α`. -/
inductive QuestionAnswer (α : Type) where
  | unsat
  | model (shown : α)
  | undecided (u : LineOf.Undecided)

def QuestionAnswer.status {α : Type} : QuestionAnswer α → Status
  | .unsat => .unsat
  | .model _ => .sat
  | .undecided .. => .undecided

/-- What prove holds of a question it asks where `b` holds: its answer, else nothing. -/
abbrev Kept : Bool → Type → Type
  | true, α => α
  | false, _ => Unit

/-- What `f` makes where `b` holds. -/
def Kept.make {m : Type → Type} [Applicative m] {α : Type} : (b : Bool) → (b = true → m α) → m (Kept b α)
  | true, f => f rfl
  | false, _ => pure ()

def Kept.mapA {m : Type → Type} [Applicative m] {α β : Type} (f : α → m β) : {b : Bool} → Kept b α → m (Kept b β)
  | true, a => f a
  | false, _ => pure ()

def Kept.get {α : Type} : {b : Bool} → b = true → Kept b α → α
  | true, _, a => a

def Kept.get? {α : Type} : {b : Bool} → Kept b α → Option α
  | true, a => some a
  | false, _ => none

theorem Kept.get?_of_true {α : Type} : {b : Bool} → (h : b = true) → (k : Kept b α) → Kept.get? k = some (Kept.get h k)
  | true, _, _ => rfl

/-- What a question came to: skipped where prove did not ask it. -/
def QuestionAnswer.status? {α : Type} : Option (QuestionAnswer α) → Status
  | some a => a.status
  | none => .skipped

/-- What a question prove asks where `b` holds came to: skipped where it does not. -/
def Kept.status {α : Type} {b : Bool} (k : Kept b (QuestionAnswer α)) : Status := QuestionAnswer.status? (Kept.get? k)

theorem Kept.status_skipped {α : Type} : {b : Bool} → {k : Kept b (QuestionAnswer α)} → k.status = .skipped → b = false
  | true, k, h => by cases k <;> simp [Kept.status, Kept.get?, QuestionAnswer.status?, QuestionAnswer.status] at h
  | false, _, _ => rfl

/-- What a model of a step's question shows: a counterexample for a fault target's, nothing for the bound one. -/
abbrev StepShown : Option FaultTarget → Type
  | some _ => LineOf.Cex
  | none => Unit

/-- What a model of a deadline's target question shows: the step's counterexample, the trigger whose due time the
step lets go where it is waiting, and the parts it breaks. -/
abbrev DeadlineShown : Type := LineOf.Cex × Option Trace.CanonicalWire × List DeadlineV.Part

/-- Whether prove asks a step's question about the target, none the bound one: the bound question and an invariant's always, as every
line rests on the bounds and on each invariant it did not prove (`targetAssumes`); another target's where `--only` keeps it. -/
def Only.asks {v : ServiceV T} (o : Only v) : Option FaultTarget → Bool
  | some g => (g matches .invariant ..) || o.keeps (.fault g)
  | none => true

abbrev FaultRead {v : ServiceV T} (o : Only v) (g? : Option FaultTarget) : Type := Kept (o.asks g?) (QuestionAnswer (StepShown g?))

abbrev DeadlineRead (o : Only sv.v) (j : Fin sv.v.deadlines.length) : Type :=
  Kept (o.keeps (.deadline sv.v.deadlines[j].name)) (QuestionAnswer Unit × QuestionAnswer DeadlineShown)

/-- The inputs prove asks about, one per kind of step that can change the state. -/
abbrev _root_.Tazuna.Cli.CheckedService.inputs : List (SymInput sv.lf sv.senv.nT) := proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)

/-- What the questions at one input came to. -/
structure InputRead (o : Only sv.v) (inp : SymInput sv.lf sv.senv.nT) where
  step : InputStep
  faults : List ((g? : Option FaultTarget) × FaultRead o g?)
  deadlines : PerItem (DeadlineRead sv o) (List.finRange sv.v.deadlines.length)

structure ServiceRead (o : Only sv.v) where
  kinds : PerItem (InputRead sv o) sv.inputs
  /-- What the questions whether some step shows the target came to together: unsat where each step's was. -/
  behaviors : PerItem (fun _ => QuestionAnswer Unit) o.shown.1

/-- The two questions of a deadline at an input, from the terms the service holds of the deadline. -/
def _root_.Tazuna.Cli.CheckedService.deadlineQuestions (inp : SymInput sv.lf sv.senv.nT) (j : Fin sv.v.deadlines.length)
    (a : StepAsk sv.L sv.v sv.lf inp.kind) (ha : stepAsk sv.L sv.v sv.senv sv.sound.checked sv.coded inp = a) : DeadlineQuestions :=
  Smt.deadlineQuestions sv.L sv.sound.checked sv.coded sv.senv _ (sv.senv.code.deadlines.get j) (sv.senv.ok.code.deadlines _ (PerItem.get_mem _ j))
    inp a ha

variable {sv}

def DeadlineRead.status {o : Only sv.v} {j : Fin sv.v.deadlines.length} (r : DeadlineRead sv o j) : DeadlineStatus :=
  match Kept.get? r with
  | some (b, t) => ⟨b.status, t.status⟩
  | none => ⟨.skipped, .skipped⟩

section
variable {o : Only sv.v} {inp : SymInput sv.lf sv.senv.nT} (kr : InputRead sv o inp)

def InputRead.deadline (j : Fin sv.v.deadlines.length) : DeadlineRead sv o j := kr.deadlines.find j (List.mem_finRange j)

def InputRead.bound : Status := boundOf ((kr.faults.filter (·.1.isNone)).map fun p => Kept.status p.2)

def InputRead.kindStatus : KindStatus := ⟨kr.bound, kr.faults.filterMap fun p => p.1.map (·, Kept.status p.2)⟩

/-- The target's questions at the kind are unsat. -/
def InputRead.targetUnsat (g : FaultTarget) : Bool := kr.faults.all fun p => p.1 != some g || Kept.status p.2 == .unsat

/-- The answers at the input are Z3's to the questions of the service there: each unsat one says that its question has no model. -/
structure InputRead.BackedBy (behaviors : PerItem (fun _ => QuestionAnswer Unit) o.shown.1) : Prop where
  faults : Forall2 (fun (p : (g? : Option FaultTarget) × FaultRead o g?) (q : Question sv.L sv.v sv.lf sv.senv.nT) =>
      p.1 = q.target ∧ (Kept.status p.2 = .unsat → q.ask.Unsat sv.L sv.lf.table ∨ q.goalFalse = true))
    kr.faults (questions sv.L sv.v sv.senv sv.sound.checked sv.coded inp).2
  deadlines : ∀ j, ((kr.deadline j).status.bound = .unsat → (sv.deadlineQuestions inp j _ rfl).bound.Unsat sv.L sv.lf.table) ∧
    ((kr.deadline j).status.target = .unsat → (sv.deadlineQuestions inp j _ rfl).target.Unsat sv.L sv.lf.table)
  behaviors : ∀ i, (behaviors.get i).status = .unsat → ∀ q,
    (showsAsks sv.L o.shown.1 inp (stepAsk sv.L sv.v sv.senv sv.sound.checked sv.coded inp))[i.1]? = some (some q) →
      q.Unsat sv.L sv.lf.table

end

section
variable {o : Only sv.v}

/-- What prove's verdicts take on trust: the answers read are Z3's to the questions of this service. -/
def ServiceRead.Trusted (sr : ServiceRead sv o) : Prop := ∀ p ∈ sr.kinds.toSigma, p.2.BackedBy sr.behaviors

theorem ServiceRead.asked {sr : ServiceRead sv o} {p : (inp : SymInput sv.lf sv.senv.nT) × InputRead sv o inp} (hp : p ∈ sr.kinds.toSigma) :
    p.1 ∈ sv.inputs := PerItem.toSigma_fst sr.kinds ▸ List.mem_map_of_mem hp

namespace InputRead
variable {inp : SymInput sv.lf sv.senv.nT} {kr : InputRead sv o inp} {bs : PerItem (fun _ => QuestionAnswer Unit) o.shown.1}

theorem BackedBy.fault (h : kr.BackedBy bs) {q : Question sv.L sv.v sv.lf sv.senv.nT}
    (hq : q ∈ (questions sv.L sv.v sv.senv sv.sound.checked sv.coded inp).2) :
    ∃ p ∈ kr.faults, p.1 = q.target ∧ (Kept.status p.2 = .unsat → q.ask.Unsat sv.L sv.lf.table ∨ q.goalFalse = true) :=
  forall2_mem_right h.faults q hq

theorem BackedBy.bound (h : kr.BackedBy bs) (hb : kr.bound = .unsat) (F : Prop) :
    BoundObligation sv.L sv.v sv.sound.checked sv.senv sv.coded F inp := by
  obtain ⟨q, hq, hn, hf, e⟩ := questions_bound (chk := sv.sound.checked) (coded := sv.coded) (inp := inp) rfl
  obtain ⟨p, hp, ht, hu⟩ := h.fault hq
  have hs := boundOf_unsat hb (Kept.status p.2) (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [ht, hn]⟩, rfl⟩)
  refine .inl ?_
  rcases e ▸ (hu hs).resolve_right (by simp [hf]) with h | ⟨_, h, -⟩
  · exact h
  · cases h

theorem targetUnsat_of {g : FaultTarget} (h : ∀ p ∈ kr.kindStatus.about, p.1 = g → p.2 = .unsat) : kr.targetUnsat g = true := by
  refine List.all_eq_true.2 fun p hp => ?_
  by_cases hg : p.1 = some g
  · have := h (g, Kept.status p.2) (List.mem_filterMap.2 ⟨p, hp, by simp [hg]⟩) rfl
    exact Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 this))
  · simp [hg]

variable (hm : inp ∈ sv.inputs)
include hm

theorem BackedBy.noFault (h : kr.BackedBy bs) {g : FaultTarget} (hg : kr.targetUnsat g = true) :
    inp.kind.Safe sv.L.count sv.L.written (fun s x => StepFits sv.L sv.v s x ∨ kr.bound = .unsat) (NoFault g) := by
  refine noFault_of_questions hm fun s x hA => ⟨⟨_, _, rfl, fun q hq ⟨g', hg', hm⟩ => ?_⟩, hA.elim .inr (h.bound · _)⟩
  obtain ⟨p, hp, ht, hu⟩ := h.fault hq
  have := List.all_eq_true.1 hg p hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  exact hu (this.resolve_left fun hn => hn (ht.trans (hg'.trans (congrArg some hm))))

theorem BackedBy.stays (h : kr.BackedBy bs) (hb : kr.bound = .unsat) :
    inp.kind.Safe sv.L.count sv.L.written (fun _ _ => True) (StaysWithin sv.L.count sv.L.written) := stays_of_bound hm (h.bound hb False)

theorem BackedBy.keepsDeadline (h : kr.BackedBy bs) {j : Fin sv.v.deadlines.length}
    (hu : (kr.deadline j).status.target = .unsat) {b d : Prop} (hb : b → kr.bound = .unsat) (hd : d → (kr.deadline j).status.bound = .unsat) :
    inp.kind.Safe sv.L.count sv.L.written
      (fun s x => (StepFits sv.L sv.v s x ∨ b) ∧ (DeadlineStepFits sv.L.count sv.v.deadlines[j] s x ∨ d)) (KeepsDeadline sv.L.count sv.v.deadlines[j]) :=
  keeps_of_questions hm ⟨_, _, (h.deadlines j).2 hu⟩ fun _ _ hA =>
    ⟨hA.1.imp_right fun hb' => h.bound (hb hb') False, hA.2.imp_right fun hd' => ⟨_, _, (h.deadlines j).1 (hd hd')⟩⟩

theorem BackedBy.unshown (h : kr.BackedBy bs) {b : (_ : BehaviorTarget) × QuestionAnswer Unit} (hb : b ∈ bs.toSigma)
    (hu : b.2.status = .unsat) (hq : b.1.byQuery = false) {F : Prop} (hF : F → kr.bound = .unsat) :
    inp.kind.Safe sv.L.count sv.L.written (fun s x => StepFits sv.L sv.v s x ∨ F) (Unshown b.1) := by
  obtain ⟨i, rfl⟩ := PerItem.mem_get hb
  exact unshown_of_questions hm i.2 hq fun s x hA =>
    ⟨hA.elim .inr fun hf => (h.bound (hF hf) False).imp_right False.elim, fun a ha q hq' => h.behaviors i hu q (ha ▸ hq')⟩

end InputRead

def ServiceRead.statuses (sr : ServiceRead sv o) : List KindStatus := sr.kinds.toSigma.map (·.2.kindStatus)

/-- Every input kind's bound question is unsat. -/
def ServiceRead.boundsUnsat (sr : ServiceRead sv o) : Bool := sr.kinds.toSigma.all (·.2.bound == .unsat)

def ServiceRead.deadline (sr : ServiceRead sv o) (j : Fin sv.v.deadlines.length) : List DeadlineStatus :=
  sr.kinds.toSigma.map fun p => (p.2.deadline j).status

def ServiceRead.deadlineBoundsUnsat (sr : ServiceRead sv o) (j : Fin sv.v.deadlines.length) : Bool := (sr.deadline j).all (·.bound == .unsat)

end

end

structure Answered (T : Ir.Program) where
  {W : NodeRef → Prop}
  {c : CheckedSpec T W}
  sv : CheckedService c
  o : Only sv.v
  read : ServiceRead sv o

namespace Answered
variable (r : Answered T)

def Trusted : Prop := r.read.Trusted

abbrev fits : Bool := r.sv.fits

/-- Every step of a kind `K` holds of does what `C` says, where it is as `A` says: from every state a run can be in, on every
input. A kind that changes no state, a query's, prove leaves out. -/
def Safe (K : StepKind r.sv.v → Prop) (A C : State r.sv.v → Input r.sv.v → Prop) : Prop :=
  ∀ k, k.writes = true → K k → k.Safe r.sv.L.count r.sv.L.written A C

abbrev AllSafe (A C : State r.sv.v → Input r.sv.v → Prop) : Prop := r.Safe (fun _ => True) A C

def Bounded : Prop :=
  inputsFit r.sv.L r.sv.lf = true ∧ r.AllSafe (fun _ _ => True) (StaysWithin r.sv.L.count r.sv.L.written)

variable {r} in
theorem safe_of {K : StepKind r.sv.v → Prop} {A C : State r.sv.v → Input r.sv.v → Prop}
    (h : ∀ p ∈ r.read.kinds.toSigma, K p.1.kind → p.1.kind.Safe r.sv.L.count r.sv.L.written A C) : r.Safe K A C :=
  fun _ hk hK => safe_of_inputs r.sv.senv hk fun inp hm e => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((PerItem.toSigma_fst r.read.kinds).symm ▸ hm : inp ∈ r.read.kinds.toSigma.map (·.1))
    exact h p hp (e ▸ hK)

theorem bounded_of (t : r.Trusted) (hb : r.read.boundsUnsat = true ∧ r.fits = true) : r.Bounded :=
  ⟨r.sv.fits_eq ▸ hb.2, safe_of fun p hp _ => (t p hp).stays (r.read.asked hp) (by simpa using List.all_eq_true.1 hb.1 p hp)⟩

/-- What prove's proved verdict on the target rests on. -/
def Proves : Target → Prop
  | .fault g => r.Bounded ∧ r.AllSafe (fun _ _ => True) (NoFault g)
  | .deadline n => ∃ deadline ∈ r.sv.v.deadlines, deadline.name = n ∧ r.Bounded ∧
    r.AllSafe (fun _ _ => True) (KeepsDeadline r.sv.L.count deadline)
  | .behavior _ => False

/-- What prove's verdict on the target within the bounds rests on. -/
def ProvesWithin : Target → Prop
  | .fault g => r.AllSafe (StepFits r.sv.L r.sv.v) (NoFault g)
  | .deadline n => ∃ j : Fin r.sv.v.deadlines.length, r.sv.v.deadlines[j].name = n ∧
    r.AllSafe (fun s x => (StepFits r.sv.L r.sv.v s x ∨ r.read.boundsUnsat = true) ∧
      (DeadlineStepFits r.sv.L.count r.sv.v.deadlines[j] s x ∨ r.read.deadlineBoundsUnsat j = true)) (KeepsDeadline r.sv.L.count r.sv.v.deadlines[j])
  | .behavior _ => False

/-- What prove's unreachable verdict on the target rests on. -/
def ShowsDead : Target → Prop
  | .behavior g => g.byQuery = false ∧ r.Bounded ∧ r.AllSafe (fun _ _ => True) (Unshown g)
  | .fault _ | .deadline _ => False

/-- What prove's unreachable verdict on the target within the bounds rests on. -/
def ShowsDeadWithin : Target → Prop
  | .behavior g => g.byQuery = false ∧ r.AllSafe (StepFits r.sv.L r.sv.v) (Unshown g)
  | .fault _ | .deadline _ => False

variable {r}

theorem Safe.only {K : StepKind r.sv.v → Prop} {A A' C : State r.sv.v → Input r.sv.v → Prop} (h : r.Safe K A C)
    (hA : ∀ s x, A' s x → A s x) : r.Safe K A' C := fun k hk hK => (h k hk hK).only hA

theorem kept (is : List (Input r.sv.v)) (hvalid : Step.ValidRun (Step.State.init r.sv.v) is) :
    Step.Kept (run r.sv.v (Step.State.init r.sv.v) is).1 :=
  (Step.Kept.init r.sv.sound.checked r.sv.sound.equivariant r.sv.initHolds).run r.sv.sound.equivariant is hvalid

theorem Bounded.within (h : r.Bounded) (is : List (Input r.sv.v)) (hvalid : Step.ValidRun (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) :
    Within r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1 :=
  run_within r.sv.sound.checked r.sv.sound.equivariant r.sv.coded h.1 (fun k hk => h.2 k hk trivial) is
    (.init r.sv.sound.checked r.sv.sound.equivariant r.sv.initHolds) (within_init r.sv.coded r.sv.init) hvalid hib

theorem Bounded.inScope_or (h : r.Bounded) (is : List (Input r.sv.v)) (hvalid : Step.ValidRun (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) {x : Input r.sv.v} (hxb : r.sv.L.written.input x = true) :
    InScope r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1 x ∨
      step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x =
        ⟨(run r.sv.v (Step.State.init r.sv.v) is).1, .halted (.notEnabled .unmatched), [], []⟩ :=
  Smt.inScope_or r.sv.sound.checked r.sv.coded h.1 (kept is hvalid) (h.within is hvalid hib) hxb

theorem proves_fault {g : FaultTarget} (h : r.Proves (.fault g)) (f : Fault) (hf : g.covers f = true)
    (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ targetAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) (x : Input r.sv.v) (hxb : r.sv.L.written.input x = true) :
    (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) := by
  rcases h.1.inScope_or is (targetAssumes_valid has) hib hxb with hs | hu
  · exact noFault_of_kinds (fun k hk _ => h.2 k hk trivial) hs trivial f hf
  · rw [hu]; exact nofun

theorem proves_deadline {n : String} (h : r.Proves (.deadline n)) (firing : List Assumed) (unproved : List Target) :
    ∃ deadline ∈ r.sv.v.deadlines, deadline.name = n ∧ ∀ xs,
      (∀ a ∈ targetAssumes firing unproved (.deadline n), a.Holds (Step.State.init r.sv.v) xs) →
      (∀ y ∈ xs, r.sv.L.written.input y = true) →
      ¬ deadline.Violated ((run r.sv.v (Step.State.init r.sv.v) xs).2.map Stepped.moment) :=
  let ⟨deadline, hm, hn, hb, hl⟩ := h
  let chk := r.c.checked r.sv.v r.sv.mem
  let he := r.sv.sound.equivariant
  ⟨deadline, hm, hn, fun xs has hib =>
    deadline_scoped chk he (b := True) (d := True) (fun k hk s x hs hof _ => hl k hk trivial s x hs hof trivial)
      r.sv.initHolds xs (targetAssumes_valid has)
      (scope_of_bounds chk he r.sv.coded hb.1 (fun k hk => hb.2 k hk trivial) trivial trivial xs _ (.init chk he r.sv.initHolds)
        (within_init r.sv.coded r.sv.init) (targetAssumes_valid has) hib)⟩

theorem dead_sound {g : BehaviorTarget} (h : r.ShowsDead (.behavior g)) (firing : List Assumed)
    (is : List (Input r.sv.v)) (x : Input r.sv.v)
    (has : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init r.sv.v) (is ++ [x]))
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) (hxb : r.sv.L.written.input x = true) :
    ¬ Hits r.sv.v g x (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x) :=
  let ⟨hg, hb, hl⟩ := h
  let ⟨hvalid, hno⟩ := deadAssumes_run has
  match hb.inScope_or is hvalid hib hxb with
  | .inl hs => unshown_of_kinds hg (fun k hk => hl k hk trivial) hs trivial hno
  | .inr hu => unshown_idle hg (.inr ⟨_, hu⟩) hno

theorem within_fault {g : FaultTarget} (h : r.ProvesWithin (.fault g)) (f : Fault) (hf : g.covers f = true)
    (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ targetAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is) (x : Input r.sv.v)
    (hfit : StepFits r.sv.L r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x)
    (hs : Within r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1)
    (hx : x.Fits r.sv.L.count)
    (hxb : r.sv.L.written.input x = true) :
    (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) :=
  noFault_of_kinds (fun k hk _ => h k hk trivial)
    ⟨kept is (targetAssumes_valid has), hs, hxb, hx⟩ hfit f hf

theorem within_deadline {n : String} (h : r.ProvesWithin (.deadline n)) (firing : List Assumed)
    (unproved : List Target) :
    ∃ j : Fin r.sv.v.deadlines.length, r.sv.v.deadlines[j].name = n ∧ ∀ xs,
      (∀ a ∈ targetAssumes firing unproved (.deadline n), a.Holds (Step.State.init r.sv.v) xs) →
      Step.EachStep (DeadlineScope r.sv.L r.sv.v.deadlines[j]
          (r.read.boundsUnsat = true) (r.read.deadlineBoundsUnsat j = true))
        (Step.State.init r.sv.v) xs →
      ¬ r.sv.v.deadlines[j].Violated ((run r.sv.v (Step.State.init r.sv.v) xs).2.map Stepped.moment) :=
  let ⟨j, hn, hl⟩ := h
  ⟨j, hn, fun xs has hscope =>
    deadline_scoped r.sv.sound.checked r.sv.sound.equivariant (fun k hk => hl k hk trivial) r.sv.initHolds xs
      (targetAssumes_valid has) hscope⟩

theorem dead_within {g : BehaviorTarget} (h : r.ShowsDeadWithin (.behavior g)) (firing : List Assumed)
    (is : List (Input r.sv.v)) (x : Input r.sv.v)
    (has : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init r.sv.v) (is ++ [x]))
    (hfit : StepFits r.sv.L r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x)
    (hs : Within r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1)
    (hx : x.Fits r.sv.L.count)
    (hxb : r.sv.L.written.input x = true) :
    ¬ Hits r.sv.v g x (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x) :=
  let ⟨hvalid, hno⟩ := deadAssumes_run has
  unshown_of_kinds h.1 (fun k hk => h.2 k hk trivial) ⟨kept is hvalid, hs, hxb, hx⟩ hfit hno

end Answered

end Tazuna.Cli
