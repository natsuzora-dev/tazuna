import Tazuna.Cli.Unit
import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.Cover
import Tazuna.Smt.Cti
import Tazuna.Smt.InternalDispatch
import Tazuna.Smt.Names
import Tazuna.Semantics.Settle
import Tazuna.Smt.DeadlineVerdict
import Tazuna.Smt.Dead
import Tazuna.Smt.Cube
import Tazuna.Smt.UnitKey
import Tazuna.Semantics.TargetsCover

/-! What prove's questions came to, read off the answers each question holds by pure functions that return each fact
a verdict's theorem rests on. The one premise left is `ServiceRead.Trusted`: what was read of a kind of step lists the
questions of a unit with the kind's key, each with its own answer, and Z3's unsat to a question's script means the
script has no model. -/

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

/-- What `--only` keeps of one service: the targets whose id starts with its prefix. -/
structure Only where
  keeps : Target → Bool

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

def Kept.of {α : Type} : {b : Bool} → b = true → α → Kept b α
  | true, _, a => a

def Kept.skip {α : Type} : {b : Bool} → b = false → Kept b α
  | false, _ => ()

def Kept.get {α : Type} : {b : Bool} → b = true → Kept b α → α
  | true, _, a => a

def Kept.get? {α : Type} : {b : Bool} → Kept b α → Option α
  | true, a => some a
  | false, _ => none

theorem Kept.get?_of_true {α : Type} : {b : Bool} → (h : b = true) → (k : Kept b α) → Kept.get? k = some (Kept.get h k)
  | true, _, _ => rfl

theorem Kept.get?_of_false {α : Type} : {b : Bool} → b = false → (k : Kept b α) → Kept.get? k = none
  | false, _, _ => rfl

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
def Only.asks (o : Only) : Option FaultTarget → Bool
  | some g => (g matches .invariant ..) || o.keeps (.fault g)
  | none => true

/-- Whether prove asks which steps show the target: not a query's, which only a query's response shows, nor one `--only` leaves out. -/
def Only.asksShown (o : Only) (g : BehaviorTarget) : Bool := !g.byQuery && o.keeps (.behavior g)

/-- One question about faults of a step with what it came to. -/
abbrev FaultRead (o : Only) (g? : Option FaultTarget) : Type := Kept (o.asks g?) (QuestionAnswer (StepShown g?))

/-- What a step's bound and target questions about a deadline came to. -/
abbrev DeadlineRead (o : Only) (j : Fin sv.v.deadlines.length) : Type :=
  Kept (o.keeps (.deadline sv.v.deadlines[j].name)) (QuestionAnswer Unit × QuestionAnswer DeadlineShown)

/-- What the questions whether some step shows the target came to together: unsat where each step's was. -/
abbrev BehaviorRead (o : Only) (g : BehaviorTarget) : Type := Kept (o.asksShown g) (QuestionAnswer Unit)

/-- The service's behavior targets. -/
def behaviorsOf (v : ServiceV T) : List BehaviorTarget := dedupBy (· == ·) (Tazuna.Ir.targets v (ruleNamesOf v))

/-- What prove read of one kind of step: each question by what it asks, with what it came to. It holds no unit: what the answers say of
one is `BackedBy`. -/
structure KindRead (o : Only) (k : StepKind sv.v) where
  step : InputStep
  /-- The step's questions about faults, in their order. -/
  faults : List ((g? : Option FaultTarget) × FaultRead o g?)
  deadlines : PerItem (DeadlineRead sv o) (List.finRange sv.v.deadlines.length)

/-- What prove read of the service. -/
structure ServiceRead (o : Only) where
  kinds : PerItem (KindRead sv o) sv.proveKinds
  behaviors : PerItem (BehaviorRead o) (behaviorsOf sv.v)

variable {sv}

/-- What the bound and the target question came to. -/
def DeadlineRead.status {o : Only} {j : Fin sv.v.deadlines.length} (r : DeadlineRead sv o j) : DeadlineStatus :=
  match Kept.get? r with
  | some (b, t) => ⟨b.status, t.status⟩
  | none => ⟨.skipped, .skipped⟩

section
variable {o : Only} {k : StepKind sv.v} (kr : KindRead sv o k)

def KindRead.deadline (j : Fin sv.v.deadlines.length) : DeadlineRead sv o j := kr.deadlines.find j (List.mem_finRange j)

/-- What the step's bound question came to. -/
def KindRead.bound : Status := boundOf ((kr.faults.filter (·.1.isNone)).map fun p => Kept.status p.2)

def KindRead.kindStatus : KindStatus := ⟨kr.bound, kr.faults.filterMap fun p => p.1.map (·, Kept.status p.2)⟩

/-- The target's questions at the kind are unsat. -/
def KindRead.targetUnsat (g : FaultTarget) : Bool := kr.faults.all fun p => p.1 != some g || Kept.status p.2 == .unsat

/-- The answers read are those to the questions `a`: the questions ask what was read, and each unsat one's script has no model. -/
structure KindRead.BackedBy (behaviors : List ((g : BehaviorTarget) × BehaviorRead o g)) {u : StepUnit} (a : u.Asked) : Prop where
  faults : Forall2 (fun (p : (g? : Option FaultTarget) × FaultRead o g?) (q : a.Question) =>
    p.1 = q.target ∧ (Kept.status p.2 = .unsat → Unsat a.L a.lf.table q.ask ∨ q.goalFalse = true)) kr.faults a.qs.1.2
  deadlines : ∀ (j : Fin sv.v.deadlines.length) (h : j.1 < a.codes.1.size),
    ((kr.deadline j).status.bound = .unsat → Unsat a.L a.lf.table (a.deadline ⟨j, h⟩).bound) ∧
      ((kr.deadline j).status.target = .unsat → Unsat a.L a.lf.table (a.deadline ⟨j, h⟩).target)
  behaviors : ∀ b ∈ behaviors, Kept.status b.2 = .unsat → ∃ (gs : List BehaviorTarget) (i : Nat) (h : i < gs.length), gs[i] = b.1 ∧
    ∀ q, (showsAsks a.L gs a.inp a.step.1)[i]? = some (some q) → Unsat a.L a.lf.table q

end

section
variable {o : Only}

/-- What prove's verdicts take on trust: the answers of each kind are Z3's to the questions of a unit with this kind's key, and SHA-256
gives no two of the texts hashed for the two keys one hash. A run that asks makes this kind's unit; one that reads what an earlier run
kept finds it by the key. -/
def ServiceRead.Trusted (sr : ServiceRead sv o) : Prop :=
  ∀ p ∈ sr.kinds.toSigma, ∃ (u : StepUnit) (a : u.Asked) (asker : Asker), u.parts.key asker = (sv.unitParts p.1).key asker ∧
    Apart (u.parts.hashed asker) ((sv.unitParts p.1).hashed asker) ∧ p.2.BackedBy sr.behaviors.toSigma a

/-- The unit was this kind's, as its key makes it. -/
theorem ServiceRead.Trusted.unit {sr : ServiceRead sv o} (ht : sr.Trusted) {p : (k : StepKind sv.v) × KindRead sv o k} (hp : p ∈ sr.kinds.toSigma) :
    ∃ a : (sv.unit p.1).Asked, p.2.BackedBy sr.behaviors.toSigma a := by
  obtain ⟨u, a, _, h, hs, hb⟩ := ht p hp
  obtain rfl := StepUnit.parts_inj ((UnitParts.key_inj hs h).trans (sv.unit_parts p.1).symm)
  exact ⟨a, hb⟩

namespace KindRead
variable {k : StepKind sv.v} {kr : KindRead sv o k} {bs : List ((g : BehaviorTarget) × BehaviorRead o g)}

theorem BackedBy.fault {u : StepUnit} {a : u.Asked} (h : kr.BackedBy bs a) {q : a.Question} (hq : q ∈ a.qs.1.2) :
    ∃ p ∈ kr.faults, p.1 = q.target ∧ (Kept.status p.2 = .unsat → Unsat a.L a.lf.table q.ask ∨ q.goalFalse = true) :=
  forall2_mem_right h.faults q hq

theorem BackedBy.bound {u : StepUnit} {a : u.Asked} (h : kr.BackedBy bs a) (hb : kr.bound = .unsat) (F : Prop) : a.BoundObligation F := by
  obtain ⟨q, hq, hn, hf, e⟩ := questions_bound a.qs.2
  obtain ⟨p, hp, ht, hu⟩ := h.fault hq
  have hs := boundOf_unsat hb (Kept.status p.2) (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [ht, hn]⟩, rfl⟩)
  exact .inl (e ▸ (hu hs).resolve_right (by simp [hf]))

theorem targetUnsat_of {g : FaultTarget} (h : ∀ p ∈ kr.kindStatus.about, p.1 = g → p.2 = .unsat) : kr.targetUnsat g = true := by
  refine List.all_eq_true.2 fun p hp => ?_
  by_cases hg : p.1 = some g
  · have := h (g, Kept.status p.2) (List.mem_filterMap.2 ⟨p, hp, by simp [hg]⟩) rfl
    exact Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 this))
  · simp [hg]

theorem BackedBy.noFault {a : (sv.unit k).Asked} (h : kr.BackedBy bs a) {g : FaultTarget} (hg : kr.targetUnsat g = true) :
    k.Safe sv.L.count sv.L.written (fun s x => StepFits sv.L sv.v s x ∨ kr.bound = .unsat) (NoFault g) := by
  refine a.noFault (noFault_of_questions a.asked fun s x hA => ⟨⟨_, _, a.qs.2, fun q hq ⟨g', hg', hm⟩ => ?_⟩, hA.elim .inr (h.bound · _)⟩)
  obtain ⟨p, hp, ht, hu⟩ := h.fault hq
  have := List.all_eq_true.1 hg p hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  exact hu (this.resolve_left fun hn => hn (ht.trans (hg'.trans (congrArg some hm))))

theorem BackedBy.stays {a : (sv.unit k).Asked} (h : kr.BackedBy bs a) (hb : kr.bound = .unsat) :
    k.Safe sv.L.count sv.L.written (fun _ _ => True) (StaysWithin sv.L.count sv.L.written) := a.stays (h.bound hb False)

theorem BackedBy.keepsDeadline {a : (sv.unit k).Asked} (h : kr.BackedBy bs a) {j : Fin sv.v.deadlines.length}
    (hu : (kr.deadline j).status.target = .unsat) {b d : Prop} (hb : b → kr.bound = .unsat) (hd : d → (kr.deadline j).status.bound = .unsat) :
    k.Safe sv.L.count sv.L.written
      (fun s x => (StepFits sv.L sv.v s x ∨ b) ∧ (DeadlineStepFits sv.L.count sv.v.deadlines[j] s x ∨ d)) (KeepsDeadline sv.L.count sv.v.deadlines[j]) := by
  have hj : j.1 < a.codes.1.size := Nat.lt_of_lt_of_eq j.2 ((sv.deadlines_unit k).symm.trans a.codes_size.symm)
  obtain ⟨h1, h2⟩ := h.deadlines j hj
  have hat := a.code_at j
  rw [Array.getElem?_eq_getElem hj] at hat
  have hdc := a.code_ok ⟨j, hj⟩
  exact a.keepsDeadline (List.getElem?_eq_getElem j.2) hat.symm (keeps_of_questions a.asked ⟨_, hdc, a.deadline_eq ⟨j, hj⟩ ▸ h2 hu⟩ fun _ _ hA =>
    ⟨hA.1.imp_right fun hb' => h.bound (hb hb') False, hA.2.imp_right fun hd' => ⟨_, hdc, a.deadline_eq ⟨j, hj⟩ ▸ h1 (hd hd')⟩⟩)

theorem BackedBy.unshown {a : (sv.unit k).Asked} (h : kr.BackedBy bs a) {b : (g : BehaviorTarget) × BehaviorRead o g} (hm : b ∈ bs)
    (hu : Kept.status b.2 = .unsat) (hq : b.1.byQuery = false) {F : Prop} (hF : F → kr.bound = .unsat) :
    k.Safe sv.L.count sv.L.written (fun s x => StepFits sv.L sv.v s x ∨ F) (Unshown b.1) := by
  obtain ⟨gs, i, hi, e, hs⟩ := h.behaviors b hm hu
  rw [← e] at hq ⊢
  refine a.unshown hq (unshown_of_questions a.asked hi hq fun s x hA =>
    ⟨hA.elim .inr fun hf => (h.bound (hF hf) False).imp_right False.elim, fun a' ha q hq' => ?_⟩)
  have e' : a.step.1 = a' := a.step.2.symm.trans ha
  subst e'
  exact hs q hq'

end KindRead

def ServiceRead.statuses (sr : ServiceRead sv o) : List KindStatus := sr.kinds.toSigma.map (·.2.kindStatus)

/-- Every input kind's bound question is unsat. -/
def ServiceRead.boundsUnsat (sr : ServiceRead sv o) : Bool := sr.kinds.toSigma.all (·.2.bound == .unsat)

/-- What each kind's questions about the deadline came to. -/
def ServiceRead.deadline (sr : ServiceRead sv o) (j : Fin sv.v.deadlines.length) : List DeadlineStatus :=
  sr.kinds.toSigma.map fun p => (p.2.deadline j).status

/-- The deadline's bound question is unsat at every input kind. -/
def ServiceRead.deadlineBoundsUnsat (sr : ServiceRead sv o) (j : Fin sv.v.deadlines.length) : Bool := (sr.deadline j).all (·.bound == .unsat)

end

end

structure Answered (T : Ir.Program) where
  {W : NodeRef → Prop}
  {c : CheckedSpec T W}
  sv : CheckedService c
  o : Only
  read : ServiceRead sv o

namespace Answered
variable (r : Answered T)

def Trusted : Prop := r.read.Trusted

abbrev fits : Bool := r.sv.fits

/-- Every step of a kind `K` holds of does what `C` says, where it is as `A` says: from every state a run can be in, on every
input. A kind that changes no state, a query's, prove leaves out. -/
def Safe (K : StepKind r.sv.v → Prop) (A C : State r.sv.v → Input r.sv.v → Prop) : Prop :=
  ∀ k, k.writes = true → K k → k.Safe r.sv.L.count r.sv.L.written A C

/-- Every step does. -/
abbrev AllSafe (A C : State r.sv.v → Input r.sv.v → Prop) : Prop := r.Safe (fun _ => True) A C

/-- No step goes past the bounds. -/
def Bounded : Prop :=
  inputsFit r.sv.L r.sv.lf = true ∧ r.AllSafe (fun _ _ => True) (StaysWithin r.sv.L.count r.sv.L.written)

variable {r} in
/-- What prove shows of the kinds it asks about holds of every one. -/
theorem safe_of {K : StepKind r.sv.v → Prop} {A C : State r.sv.v → Input r.sv.v → Prop}
    (h : ∀ p ∈ r.read.kinds.toSigma, K p.1 → p.1.Safe r.sv.L.count r.sv.L.written A C) : r.Safe K A C :=
  fun _ hk hK => safe_of_inputs r.sv.senv hk fun inp hm e => by
    have hu : inp.kind ∈ r.read.kinds.toSigma.map (·.1) := (PerItem.toSigma_fst _).symm ▸ List.mem_map_of_mem hm
    obtain ⟨p, hp, hi⟩ := List.mem_map.1 hu
    exact hi ▸ h p hp (hi ▸ e ▸ hK)

theorem bounded_of (t : r.Trusted) (hb : r.read.boundsUnsat = true ∧ r.fits = true) : r.Bounded :=
  ⟨r.sv.fits_eq ▸ hb.2, safe_of fun _ hp _ => let ⟨_, h⟩ := t.unit hp; h.stays (by simpa using List.all_eq_true.1 hb.1 _ hp)⟩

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
  (Step.Kept.init (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.initHolds).run (r.c.equivariant r.sv.v r.sv.mem) is hvalid

theorem Bounded.within (h : r.Bounded) (is : List (Input r.sv.v)) (hvalid : Step.ValidRun (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) :
    Within r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1 :=
  run_within (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.coded h.1 (fun k hk => h.2 k hk trivial) is
    (.init (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.initHolds) (within_init r.sv.coded r.sv.init) hvalid hib

/-- A step of a run within the written bounds is in the scope, or it answers no request. -/
theorem Bounded.inScope_or (h : r.Bounded) (is : List (Input r.sv.v)) (hvalid : Step.ValidRun (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) {x : Input r.sv.v} (hxb : r.sv.L.written.input x = true) :
    InScope r.sv.L.count r.sv.L.written (run r.sv.v (Step.State.init r.sv.v) is).1 x ∨
      step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x =
        ⟨(run r.sv.v (Step.State.init r.sv.v) is).1, .halted (.notEnabled .unmatched), [], []⟩ :=
  Smt.inScope_or (r.c.checked r.sv.v r.sv.mem) r.sv.coded h.1 (kept is hvalid) (h.within is hvalid hib) hxb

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
  let he := r.c.equivariant r.sv.v r.sv.mem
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
    deadline_scoped (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) (fun k hk => hl k hk trivial) r.sv.initHolds xs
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
