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

/-! What prove's questions came to, read off the answers each question holds by pure functions that return each fact
a verdict's theorem rests on. The one premise left is `ServiceRead.Trusted`: Z3's unsat answer to a question's script
means the script has no model. -/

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
  | some _ => (LineOf.Cex T)
  | none => Unit

/-- What a model of a deadline's target question shows: the step's counterexample, the trigger whose due time the
step lets go where it is waiting, and the parts it breaks. -/
abbrev DeadlineShown (T : Signatures) : Type := LineOf.Cex T × Option Trace.CanonicalWire × List DeadlineV.Part

/-- Whether prove asks a solver the question: not one about a target whose goal is false, which is unsat as asked. -/
def solverAsks {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (q : Question L v lf n) :
    Bool :=
  q.target.isNone || !q.goalFalse

/-- One input kind's step and its fault questions, as prove asks them. -/
structure KindAsked where
  inp : SymInput sv.lf sv.senv.nT
  /-- The step's place among `proveInputs`. -/
  index : Nat
  step : InputStep
  ask : {a // stepAsk sv.L sv.v sv.senv (c.checked sv.v sv.mem) sv.coded inp = a}
  qs : {p // questions sv.L sv.v sv.senv (c.checked sv.v sv.mem) sv.coded inp = p}

variable {sv}

/-- Whether prove asks the question at the step: a bound question and an invariant's always, as every line rests on
the bounds and on each invariant it did not prove (`targetAssumes`); another target's where `--only` keeps it. -/
def KindAsked.kept (o : Only) (_ka : KindAsked sv) (q : Question sv.L sv.v sv.lf sv.senv.nT) : Bool :=
  match q.target with
  | some g => (g matches .invariant ..) || o.keeps (.fault g)
  | none => true

abbrev KindAsked.Cell (o : Only) (ka : KindAsked sv) (q : Question sv.L sv.v sv.lf sv.senv.nT) : Type :=
  Kept (ka.kept o q) (QuestionAnswer (StepShown (T := T) q.target))

variable (sv) in
/-- One input kind's step with what each of its questions came to, in the questions' order. -/
structure KindRead (o : Only) extends KindAsked sv where
  cells : List ((q : Question sv.L sv.v sv.lf sv.senv.nT) × toKindAsked.Cell o q)
  aligned : cells.map (·.1) = qs.1.2

section
variable {o : Only}

def KindRead.kindStatus (kr : KindRead sv o) : KindStatus :=
  ⟨boundOf ((kr.cells.filter (·.1.target.isNone)).map fun p => Kept.status p.2),
    kr.cells.filterMap fun p => p.1.target.map fun g => (g, Kept.status p.2)⟩

/-- The answers read for the step's questions are Z3's: each unsat one a solver gave means its question's script has
no model. -/
def KindRead.Trusted (kr : KindRead sv o) : Prop :=
  ∀ p ∈ kr.cells, solverAsks p.1 = true → Kept.status p.2 = .unsat → Unsat sv.L sv.lf.table p.1.ask

theorem KindRead.status_unsat {kr : KindRead sv o} (ht : kr.Trusted) {p} (hp : p ∈ kr.cells)
    (h : Kept.status p.2 = .unsat) : Unsat sv.L sv.lf.table p.1.ask ∨ p.1.goalFalse = true := by
  cases e : p.1.goalFalse
  · exact .inl (ht p hp (by simp [solverAsks, e]) h)
  · exact .inr rfl

theorem KindRead.boundObligation {kr : KindRead sv o} (ht : kr.Trusted) (hb : kr.kindStatus.bound = .unsat) (F : Prop) :
    BoundObligation sv.L sv.v (c.checked sv.v sv.mem) sv.senv sv.coded F kr.inp := by
  obtain ⟨q, hq, hn, e⟩ := questions_bound kr.qs.2
  rw [← kr.aligned] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  have hst := boundOf_unsat hb (Kept.status p.2) (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [hn]⟩, rfl⟩)
  exact .inl (e ▸ ht p hp (by simp [solverAsks, hn]) hst)

end

section
variable {o : Only}

/-- The target's questions at the kind are unsat. -/
def KindRead.targetUnsat (kr : KindRead sv o) (g : FaultTarget) : Bool :=
  kr.cells.all fun p => p.1.target != some g || Kept.status p.2 == .unsat

theorem KindRead.targetUnsat_of {kr : KindRead sv o} {g : FaultTarget} (h : ∀ p ∈ kr.kindStatus.about, p.1 = g → p.2 = .unsat) :
    kr.targetUnsat g = true := by
  refine List.all_eq_true.2 fun p hp => ?_
  by_cases hg : p.1.target = some g
  · have := h (g, Kept.status p.2) (List.mem_filterMap.2 ⟨p, hp, by simp [hg]⟩) rfl
    exact Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 this))
  · simp [hg]

theorem KindRead.noFault {kr : KindRead sv o} (ht : kr.Trusted) (hm : kr.inp ∈ proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v))
    {g : FaultTarget} (hg : kr.targetUnsat g = true) :
    kr.inp.kind.Safe sv.L.count sv.L.written
      (fun s x => StepFits sv.L sv.v s x ∨ kr.kindStatus.bound = .unsat) (NoFault g) := by
  refine noFault_of_questions (chk := c.checked sv.v sv.mem) (coded := sv.coded) hm fun s x hA =>
    ⟨⟨_, _, kr.qs.2, fun q hq ⟨g', hg', hm⟩ => ?_⟩, hA.elim .inr (KindRead.boundObligation ht · _)⟩
  rw [← kr.aligned] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  have := List.all_eq_true.1 hg p hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h | h
  · exact absurd (hg'.trans (congrArg some hm)) h
  · exact KindRead.status_unsat ht hp h

end

/-- One deadline's questions at one input kind. -/
structure DeadlineAsked (deadline : DeadlineV T Nat sv.v.data sv.v.event) where
  inp : SymInput sv.lf sv.senv.nT
  /-- The step's place among `proveInputs`. -/
  index : Nat
  step : InputStep
  qs : {q // ∃ dc : DeadlineCode sv.L deadline, ∃ hdc : dc.Ok sv.senv.tab,
    deadlineQuestions sv.L (c.checked sv.v sv.mem) sv.coded sv.senv deadline dc hdc inp _ rfl = q}

/-- Whether prove asks the deadline's questions at the step: where `--only` keeps the deadline, as each kind's proof
on it rests on every step's (`DeadlineKindsRead.left`). -/
def DeadlineAsked.kept (o : Only) {deadline : DeadlineV T Nat sv.v.data sv.v.event} (_ra : DeadlineAsked deadline) : Bool :=
  o.keeps (.deadline deadline.name)

variable (sv) in
/-- One deadline's questions at one input kind with their answers, a bound one and a target one, where prove asks
them. -/
structure DeadlineRead (o : Only) (deadline : DeadlineV T Nat sv.v.data sv.v.event) extends DeadlineAsked deadline where
  cell : Kept (toDeadlineAsked.kept o) (QuestionAnswer Unit × QuestionAnswer (DeadlineShown T))

section
variable {o : Only}

def DeadlineRead.status {deadline : DeadlineV T Nat sv.v.data sv.v.event} (rr : DeadlineRead sv o deadline) : DeadlineStatus :=
  match Kept.get? rr.cell with
  | some (b, t) => ⟨b.status, t.status⟩
  | none => ⟨.skipped, .skipped⟩

def DeadlineRead.Trusted {deadline : DeadlineV T Nat sv.v.data sv.v.event} (rr : DeadlineRead sv o deadline) : Prop :=
  (rr.status.bound = .unsat → Unsat sv.L sv.lf.table rr.qs.1.bound) ∧ (rr.status.target = .unsat → Unsat sv.L sv.lf.table rr.qs.1.target)

theorem DeadlineRead.keeps {deadline : DeadlineV T Nat sv.v.data sv.v.event} {rr : DeadlineRead sv o deadline} (ht : rr.Trusted)
    (hm : rr.inp ∈ proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)) (hu : rr.status.target = .unsat) {b d : Prop}
    (hb : b → BoundObligation sv.L sv.v (c.checked sv.v sv.mem) sv.senv sv.coded False rr.inp) (hd : d → rr.status.bound = .unsat) :
    rr.inp.kind.Safe sv.L.count sv.L.written
      (fun s x => (StepFits sv.L sv.v s x ∨ b) ∧ (DeadlineStepFits sv.L.count deadline s x ∨ d)) (KeepsDeadline sv.L.count deadline) := by
  unfold DeadlineRead.Trusted at ht
  rcases e : rr.qs with ⟨p, dc, hdc, hq⟩
  rw [e] at ht
  subst hq
  exact keeps_of_questions (chk := c.checked sv.v sv.mem) (coded := sv.coded) hm ⟨dc, hdc, ht.2 hu⟩ fun _ _ h =>
    ⟨h.1.imp_right hb, h.2.imp_right fun h => ⟨dc, hdc, ht.1 (hd h)⟩⟩

end

/-- One deadline's questions at every input kind, in the kinds' order. -/
structure DeadlineKinds (sv : CheckedService c) where
  deadline : DeadlineV T Nat sv.v.data sv.v.event
  asks : List (DeadlineAsked deadline)
  inputs : asks.map (·.inp) = proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)

variable (sv) in
/-- One deadline's questions at every input kind with their answers, in the kinds' order. -/
structure DeadlineKindsRead (o : Only) where
  deadline : DeadlineV T Nat sv.v.data sv.v.event
  asks : List (DeadlineRead sv o deadline)
  inputs : asks.map (·.inp) = proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)

/-- One step's dead question about the `j`th of the behavior targets `gs`: the step's parts and the question, none
where the target's hit holds in no model, which prove does not ask. -/
structure ShowsAt (sv : CheckedService c) (gs : List BehaviorTarget) (j : Nat) where
  inp : SymInput sv.lf sv.senv.nT
  ask : {a // stepAsk sv.L sv.v sv.senv (c.checked sv.v sv.mem) sv.coded inp = a}
  shows : {o // (showsAsks sv.L gs inp ask.1)[j]? = some o}

/-- One behavior target's dead questions, the `j`th of each step's questions about the targets `gs`, one per input
kind in the kinds' order. A dead question rests on every kind's step, so the target has them only where every kind's
step encodes. -/
structure ShowsAsked (sv : CheckedService c) where
  gs : List BehaviorTarget
  j : Nat
  hj : j < gs.length
  byQuery : gs[j].byQuery = false
  asks : List (ShowsAt sv gs j)
  inputs : asks.map (·.inp) = proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)

def ShowsAsked.target (sh : ShowsAsked sv) : BehaviorTarget := sh.gs[sh.j]'sh.hj

/-- The answer read for the target's dead questions together is Z3's: unsat where each was unsat. -/
def ShowsAsked.Trusted (sh : ShowsAsked sv) (a : QuestionAnswer Unit) : Prop :=
  a = .unsat → ∀ p ∈ sh.asks, ∀ q, p.shows.1 = some q → Unsat sv.L sv.lf.table q

theorem ShowsAsked.unshown {sh : ShowsAsked sv} {a : QuestionAnswer Unit} (ht : sh.Trusted a) (hd : a = .unsat)
    {A : State sv.v → Input sv.v → Prop} (hA : ∀ inp ∈ proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v), ∀ s x, A s x →
      BoundObligation sv.L sv.v (c.checked sv.v sv.mem) sv.senv sv.coded (StepFits sv.L sv.v s x) inp) :
    ∀ inp ∈ proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v),
      inp.kind.Safe sv.L.count sv.L.written A (Unshown sh.target) := by
  intro inp hinp
  refine unshown_of_questions (chk := c.checked sv.v sv.mem) (coded := sv.coded) hinp sh.hj sh.byQuery fun s x h =>
    ⟨hA inp hinp s x h, fun a ha q hq => ?_⟩
  rw [← sh.inputs] at hinp
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hinp
  have e : p.ask.1 = a := p.ask.2.symm.trans ha
  subst e
  exact ht hd p hp q (Option.some.inj (p.shows.2.symm.trans hq))

/-- A behavior target of the service with its dead questions, where prove asks them. -/
inductive BehaviorAsked (sv : CheckedService c) where
  | asked (sh : ShowsAsked sv)
  /-- prove asks nothing about the target: a query's, which only a query's response shows, or one `--only` leaves out. -/
  | unasked (g : BehaviorTarget)

def BehaviorAsked.target : BehaviorAsked sv → BehaviorTarget
  | .asked sh => sh.target
  | .unasked g => g

/-- What prove reads for a behavior target: its dead questions' answer together, where it asked them. -/
abbrev BehaviorAsked.Answer : BehaviorAsked sv → Type
  | .asked _ => QuestionAnswer Unit
  | .unasked _ => Unit

variable (sv) in
structure BehaviorRead where
  ask : BehaviorAsked sv
  answer : ask.Answer

/-- Every question prove asks of the service, each kind's in the kinds' order. -/
structure ServiceAsked (sv : CheckedService c) where
  kinds : List (KindAsked sv)
  inputs : kinds.map (·.inp) = proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)
  deadlines : List (DeadlineKinds sv)
  /-- One deadline's questions per deadline, in the deadlines' order. -/
  deadlines_deadline : deadlines.map (·.deadline) = sv.v.deadlines
  /-- Each behavior target of the service, with its dead questions where prove asks them. -/
  behaviors : List (BehaviorAsked sv)

variable (sv) in
/-- What prove's questions about the service came to: each question holds its own answer, which its status and its
line both read. -/
structure ServiceRead (o : Only) where
  kinds : List (KindRead sv o)
  inputs : kinds.map (·.inp) = proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v)
  deadlines : List (DeadlineKindsRead sv o)
  /-- One deadline's questions per deadline, in the deadlines' order. -/
  deadlines_deadline : deadlines.map (·.deadline) = sv.v.deadlines
  behaviors : List (BehaviorRead sv)

section
variable {o : Only}

/-- The questions about the service's deadline at `j`. -/
def ServiceRead.deadline (sr : ServiceRead sv o) (j : Fin sv.v.deadlines.length) :
    {rk : DeadlineKindsRead sv o // rk ∈ sr.deadlines ∧ rk.deadline = sv.v.deadlines[j]} :=
  have hl : sr.deadlines.length = sv.v.deadlines.length := by simpa using congrArg List.length sr.deadlines_deadline
  ⟨sr.deadlines[j.1]'(by rw [hl]; exact j.2), List.getElem_mem _, by
    have := List.getElem_of_eq sr.deadlines_deadline (i := j.1) (by simp [hl]); simpa using this⟩

/-- The answers read for the service's questions are Z3's: each unsat one a solver gave means its question's script
has no model. -/
def ServiceRead.Trusted (sr : ServiceRead sv o) : Prop :=
  (∀ kr ∈ sr.kinds, kr.Trusted) ∧ (∀ rk ∈ sr.deadlines, ∀ rr ∈ rk.asks, rr.Trusted) ∧
    ∀ b ∈ sr.behaviors, match b with
      | ⟨.asked sh, a⟩ => sh.Trusted a
      | ⟨.unasked _, _⟩ => True

def ServiceRead.statuses (sr : ServiceRead sv o) : List KindStatus := sr.kinds.map (·.kindStatus)

/-- Every input kind's bound question is unsat. -/
def ServiceRead.boundsUnsat (sr : ServiceRead sv o) : Bool :=
  sr.kinds.all fun kr => kr.kindStatus.bound == .unsat

theorem ServiceRead.boundObligations {sr : ServiceRead sv o} (ht : sr.Trusted) (hb : sr.boundsUnsat = true) (F : Prop) :
    ∀ inp ∈ proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v),
      BoundObligation sv.L sv.v (c.checked sv.v sv.mem) sv.senv sv.coded F inp := by
  intro inp hinp
  rw [← sr.inputs] at hinp
  obtain ⟨kr, hkr, rfl⟩ := List.mem_map.1 hinp
  have := List.all_eq_true.1 hb kr hkr
  exact KindRead.boundObligation (ht.1 kr hkr) (by simpa using this) F

theorem ServiceRead.stays {sr : ServiceRead sv o} (ht : sr.Trusted) (hb : sr.boundsUnsat = true) :
    ∀ inp ∈ proveInputs sv.v sv.lf sv.senv.nT (stateWidth sv.v),
      inp.kind.Safe sv.L.count sv.L.written (fun _ _ => True) (StaysWithin sv.L.count sv.L.written) :=
  fun inp hm => stays_of_bound hm (sr.boundObligations ht hb False inp hm)

/-- The deadline's bound question is unsat at every input kind. -/
def DeadlineKindsRead.boundsUnsat (rk : DeadlineKindsRead sv o) : Bool :=
  rk.asks.all fun rr => rr.status.bound == .unsat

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

/-- The steps prove asks about. -/
abbrev Inputs : List (SymInput r.sv.lf r.sv.senv.nT) := proveInputs r.sv.v r.sv.lf r.sv.senv.nT (stateWidth r.sv.v)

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
/-- What prove shows of the steps it asks about of the kinds `K` holds of every one. -/
theorem safe_of {K : StepKind r.sv.v → Prop} {A C : State r.sv.v → Input r.sv.v → Prop}
    (h : ∀ inp ∈ r.Inputs, K inp.kind → inp.kind.Safe r.sv.L.count r.sv.L.written A C) : r.Safe K A C :=
  fun _ hk hK => safe_of_inputs r.sv.senv hk fun inp hm e => h inp hm (e ▸ hK)

theorem bounded_of (t : r.Trusted) (hb : r.read.boundsUnsat = true ∧ r.fits = true) : r.Bounded :=
  ⟨r.sv.fits_eq ▸ hb.2, safe_of fun inp hm _ => r.read.stays t hb.1 inp hm⟩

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
      (DeadlineStepFits r.sv.L.count r.sv.v.deadlines[j] s x ∨ (r.read.deadline j).1.boundsUnsat = true)) (KeepsDeadline r.sv.L.count r.sv.v.deadlines[j])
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
          (r.read.boundsUnsat = true) ((r.read.deadline j).1.boundsUnsat = true))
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
