import Tazuna.Cli.Service
import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.Cover
import Tazuna.Smt.Cti
import Tazuna.Smt.InternalDispatch
import Tazuna.Smt.Names
import Tazuna.Semantics.Settle
import Tazuna.Smt.ResponseVerdict
import Tazuna.Smt.Dead
import Tazuna.Smt.Cube

/-! What prove's questions came to, read off the answers each question holds by pure functions that return each fact
a verdict's theorem rests on. The one premise left is `ServiceRead.Trusted`: Z3's unsat answer to a question's script
means the script has no model. -/

namespace Tazuna.Cli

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
def lineAssumes (firing : List Assumed) (unproved : List Target) : Target → List Assumed
  | .response _ => Step.Assumption.ofSteps.map .run ++ firing ++ unproved.filterMap (·.invariantTaken?)
  | g@(.fault _) | g@(.behavior _) | g@(.pair ..) =>
    Step.Assumption.ofSteps.map .run ++ firing ++ (unproved.filter (· != g)).filterMap (·.invariantTaken?)

/-- The assumptions a line about runs whose every step takes place prints and its theorem takes: prove's unreachable
and search's unreached. -/
def deadAssumes (firing : List Assumed) : List Assumed := Step.Assumption.ofRuns.map .run ++ firing

/-- The assumptions a line about runs that fault at their last step prints and its theorem takes: search's
notViolated. -/
def breakAssumes (firing : List Assumed) : List Assumed := Step.Assumption.ofBreaks.map .run ++ firing

theorem lineAssumes_shown {v : ServiceV} [Runnable v] {firing : List Assumed} {unproved : List Target} {g : Target}
    {s : State v} {xs : List (Input v)} (h : ∀ a ∈ lineAssumes firing unproved g, a.Holds s xs) :
    Step.ShownRun [] s xs := by
  have hm : Assumed.run .idsShownBeforeUse ∈ lineAssumes firing unproved g := by
    unfold lineAssumes; split <;> simp [Step.Assumption.ofSteps]
  exact h _ hm

theorem lineAssumes_valid {v : ServiceV} [Runnable v] {firing : List Assumed} {unproved : List Target} {g : Target}
    {s : State v} {xs : List (Input v)} (h : ∀ a ∈ lineAssumes firing unproved g, a.Holds s xs) :
    Step.ValidRun s xs :=
  (lineAssumes_shown h).valid

/-- A run whose steps keep the unreachable line's assumptions is valid up to its last step, which faults nowhere. -/
theorem deadAssumes_run {v : ServiceV} [Runnable v] {firing : List Assumed} {is : List (Input v)} {x : Input v}
    (h : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init v) (is ++ [x])) :
    Step.ValidRun (Step.State.init v) is ∧
      ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  have hs : Step.ShownRun [] (Step.State.init v) (is ++ [x]) :=
    h (.run .idsShownBeforeUse) (by simp [deadAssumes, Step.Assumption.ofRuns])
  have ht : Step.TakenRun (Step.State.init v) (is ++ [x]) :=
    h (.run .stepsTaken) (by simp [deadAssumes, Step.Assumption.ofRuns])
  exact ⟨eachStep_prefix is [x] _ hs.valid, Outcome.taken_fault (eachStep_last is _ ht).2⟩

section
variable {c : CheckedSpec} (sv : CheckedService c)

/-- What `--only` keeps of one service: a target's line at an input kind, keyed by the kind's text, or the target's
whole, keyed by none. Keeping a target whole keeps its line at every kind. -/
structure Only where
  keeps : Target → Option String → Bool
  whole : ∀ t x, keeps t none = true → keeps t (some x) = true

/-- A question's answer as a line reads it, a model showing an `α`. -/
inductive LineAnswer (α : Type) where
  | unsat
  | model (shown : α)
  | undecided (u : LineOf.Undecided)

def LineAnswer.status {α : Type} : LineAnswer α → Status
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
def LineAnswer.status? {α : Type} : Option (LineAnswer α) → Status
  | some a => a.status
  | none => .skipped

/-- What a question prove asks where `b` holds came to: skipped where it does not. -/
def Kept.status {α : Type} {b : Bool} (k : Kept b (LineAnswer α)) : Status := LineAnswer.status? (Kept.get? k)

theorem Kept.status_skipped {α : Type} : {b : Bool} → {k : Kept b (LineAnswer α)} → k.status = .skipped → b = false
  | true, k, h => by cases k <;> simp [Kept.status, Kept.get?, LineAnswer.status?, LineAnswer.status] at h
  | false, _, _ => rfl

/-- What a model of a step's question shows: a counterexample for a fault target's, nothing for the bound one. -/
abbrev StepShown : Option FaultTarget → Type
  | some _ => LineOf.Cex
  | none => Unit

/-- What a model of a response's target question shows: the step's counterexample, the trigger whose deadline the
step lets go where it is waiting, and the parts it breaks. -/
abbrev RespShown : Type := LineOf.Cex × Option Trace.CanonicalWire × List ResponseV.Part

/-- Whether prove asks a solver the question: not one about a target whose goal is false, which is unsat as asked. -/
def solverAsks {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} (q : Question L v shs n) :
    Bool :=
  q.target.isNone || !q.goalFalse

/-- One input kind's step and its fault questions, as prove asks them. -/
structure KindAsked where
  inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT
  mem : inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)
  /-- The step's place among `proveInputs`. -/
  index : Nat
  step : InputStep
  place : String
  ask : {a // stepAsk sv.L c.P sv.v sv.senv sv.coded inp = .ok a}
  qs : {p // questions sv.L c.P sv.v sv.senv sv.coded inp = .ok p}

variable {sv}

/-- The input kinds whose inputs a step takes (`SymInput.unsplitKind`), in `inputKinds`' order. -/
def stepKinds (inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT) : List InputKind :=
  (inputKinds sv.v).filter (some ·.unsplit == inp.unsplitKind)

theorem mem_stepKinds {inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT} {K : InputKind} :
    K ∈ stepKinds inp ↔ K ∈ inputKinds sv.v ∧ inp.unsplitKind = some K.unsplit := by
  simp only [stepKinds, List.mem_filter, beq_iff_eq]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b.symm⟩, fun ⟨a, b⟩ => ⟨a, b.symm⟩⟩

/-- A step prove asks takes some listed kind, so its answers have a line (`proveInputs_kinds`). -/
theorem stepKinds_listed {inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT}
    (h : inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)) : ∃ K, K ∈ stepKinds inp := by
  obtain ⟨K, hK, he⟩ := proveInputs_kinds (c.checked sv.v sv.mem) h
  exact ⟨K, mem_stepKinds.2 ⟨hK, he⟩⟩

/-- Whether `--only` keeps the target's question at a step: where it keeps the target's line at a kind the step
takes. -/
def keepsAt (o : Only) (inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT) (t : Target) : Bool :=
  (stepKinds inp).any (o.keeps t <| some ·.text)

variable (sv) in
/-- Whether `--only` keeps the target's line at some input kind of the service. -/
def keepsAny (o : Only) (t : Target) : Bool :=
  (inputKinds sv.v).any (o.keeps t <| some ·.text)

theorem keepsAny_of {o : Only} {t : Target} {K : InputKind} (hK : K ∈ inputKinds sv.v)
    (h : o.keeps t (some K.text) = true) : keepsAny sv o t = true :=
  List.any_eq_true.2 ⟨K, hK, h⟩

theorem keepsAny_whole {o : Only} {t : Target} (h : o.keeps t none = true) : keepsAny sv o t = true :=
  keepsAny_of (clock_mem_inputKinds _) (o.whole _ _ h)

theorem keepsAt_of {o : Only} {inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT} {t : Target} {K : InputKind}
    (hK : K ∈ stepKinds inp) (h : o.keeps t (some K.text) = true) : keepsAt o inp t = true :=
  List.any_eq_true.2 ⟨K, hK, h⟩

theorem keepsAt_whole {o : Only} {inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT} {t : Target}
    (hm : inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)) (h : o.keeps t none = true) :
    keepsAt o inp t = true :=
  let ⟨_, hK⟩ := stepKinds_listed hm
  keepsAt_of hK (o.whole _ _ h)

/-- Whether prove asks the question at the step: a bound question and an invariant's always, as every line rests on
the bounds and on each invariant it did not prove (`lineAssumes`); another target's where `--only` keeps it. -/
def KindAsked.kept (o : Only) (ka : KindAsked sv) (q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) : Bool :=
  match q.target with
  | some g => (g matches .invariant ..) || keepsAt o ka.inp (.fault g)
  | none => true

abbrev KindAsked.Cell (o : Only) (ka : KindAsked sv) (q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) : Type :=
  Kept (ka.kept o q) (LineAnswer (StepShown q.target))

variable (sv) in
/-- One input kind's step with what each of its questions came to, in the questions' order. -/
structure KindRead (o : Only) extends KindAsked sv where
  cells : List ((q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) × toKindAsked.Cell o q)
  aligned : cells.map (·.1) = qs.1.2

section
variable {o : Only}

def KindRead.kindStatus (kr : KindRead sv o) : KindStatus :=
  ⟨boundOf ((kr.cells.filter (·.1.target.isNone)).map fun p => Kept.status p.2),
    kr.cells.filterMap fun p => p.1.target.map fun g => (g, Kept.status p.2)⟩

/-- The answers read for the step's questions are Z3's: each unsat one a solver gave means its question's script has
no model. -/
def KindRead.Trusted (kr : KindRead sv o) : Prop :=
  ∀ p ∈ kr.cells, solverAsks p.1 = true → Kept.status p.2 = .unsat → Unsat sv.L p.1.ask

theorem KindRead.status_unsat {kr : KindRead sv o} (ht : kr.Trusted) {p} (hp : p ∈ kr.cells)
    (h : Kept.status p.2 = .unsat) : Unsat sv.L p.1.ask ∨ p.1.goalFalse = true := by
  cases e : p.1.goalFalse
  · exact .inl (ht p hp (by simp [solverAsks, e]) h)
  · exact .inr rfl

theorem KindRead.reads {kr : KindRead sv o} (ht : kr.Trusted) :
    ∃ gs qs, questions sv.L c.P sv.v sv.senv sv.coded kr.inp = .ok (gs, qs) ∧ kr.kindStatus.Reads sv.L qs := by
  refine ⟨_, _, kr.qs.2, fun hb q hq hn => ?_, fun q hq g hg => ?_⟩
  · rw [← kr.aligned] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    have hst := boundOf_unsat hb (Kept.status p.2) (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [hn]⟩, rfl⟩)
    exact ht p hp (by simp [solverAsks, hn]) hst
  · rw [← kr.aligned] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ⟨Kept.status p.2, List.mem_filterMap.2 ⟨p, hp, by simp [hg]⟩, KindRead.status_unsat ht hp⟩

/-- Every bound question of the kind is unsat: the step stays within the bounds. -/
theorem KindRead.boundLine {kr : KindRead sv o} (ht : kr.Trusted) (hb : kr.kindStatus.bound = .unsat) (F : Prop) :
    BoundLine sv.L c.P sv.v sv.senv sv.coded F kr.inp := by
  obtain ⟨gs, qs, hq, hr⟩ := KindRead.reads ht
  obtain ⟨a, ha, q, hq', hn, e⟩ := questions_bound hq
  exact ⟨a, ha, .inl (e ▸ hr.1 hb q hq' hn)⟩

end

/-- The kind's step encodes, so its bound line holds wherever the step fits the bounds. -/
theorem KindAsked.boundFits {ka : KindAsked sv} {gs qs}
    (hq : questions sv.L c.P sv.v sv.senv sv.coded ka.inp = .ok (gs, qs)) {F : Prop} (hF : F) :
    BoundLine sv.L c.P sv.v sv.senv sv.coded F ka.inp := by
  obtain ⟨a, ha, -⟩ := questions_bound hq
  exact ⟨a, ha, .inr hF⟩

section
variable {o : Only}

/-- The target's questions at the kind are unsat. -/
def KindRead.targetUnsat (kr : KindRead sv o) (g : FaultTarget) : Bool :=
  kr.cells.all fun p => p.1.target != some g || Kept.status p.2 == .unsat

theorem KindRead.faultLine {kr : KindRead sv o} (ht : kr.Trusted) {g : FaultTarget} (hg : kr.targetUnsat g = true)
    {F : Prop} (hF : ∀ gs qs, questions sv.L c.P sv.v sv.senv sv.coded kr.inp = .ok (gs, qs) →
      BoundLine sv.L c.P sv.v sv.senv sv.coded F kr.inp) :
    FaultLine sv.L c.P sv.v sv.senv sv.coded g F kr.inp := by
  refine ⟨⟨_, _, kr.qs.2, fun q hq ⟨g', hg', hm⟩ => ?_⟩, hF _ _ kr.qs.2⟩
  rw [← kr.aligned] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  have := List.all_eq_true.1 hg p hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h | h
  · exact absurd (hg'.trans (congrArg some hm)) h
  · exact KindRead.status_unsat ht hp h

end

/-- One response's questions at one input kind. -/
structure RespAsked (resp : ResponseV sv.v.records sv.v.event) where
  inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT
  /-- The step's place among `proveInputs`. -/
  index : Nat
  step : InputStep
  place : String
  qs : {p // ∃ a, stepAsk sv.L c.P sv.v sv.senv sv.coded inp = .ok a ∧ respQuestions sv.L sv.senv resp inp a = .ok p}

/-- Whether prove asks the response's questions at the step: where `--only` keeps the response at any kind, as each
kind's line on it rests on every step's (`RespKindsRead.left`). -/
def RespAsked.kept (o : Only) {resp : ResponseV sv.v.records sv.v.event} (_ra : RespAsked resp) : Bool :=
  keepsAny sv o (.response resp.name)

variable (sv) in
/-- One response's questions at one input kind with their answers, a bound one and a target one, where prove asks
them. -/
structure RespRead (o : Only) (resp : ResponseV sv.v.records sv.v.event) extends RespAsked resp where
  cell : Kept (toRespAsked.kept o) (LineAnswer Unit × LineAnswer RespShown)

section
variable {o : Only}

def RespRead.status {resp : ResponseV sv.v.records sv.v.event} (rr : RespRead sv o resp) : RespStatus :=
  match Kept.get? rr.cell with
  | some (b, t) => ⟨b.status, t.status⟩
  | none => ⟨.skipped, .skipped⟩

def RespRead.Trusted {resp : ResponseV sv.v.records sv.v.event} (rr : RespRead sv o resp) : Prop :=
  (rr.status.bound = .unsat → Unsat sv.L rr.qs.1.1) ∧ (rr.status.target = .unsat → Unsat sv.L rr.qs.1.2)

theorem RespRead.reads {resp : ResponseV sv.v.records sv.v.event} {rr : RespRead sv o resp} (ht : rr.Trusted) :
    rr.status.Reads sv.L c.P sv.senv sv.coded resp rr.inp := by
  unfold RespRead.Trusted at ht
  rcases e : rr.qs with ⟨⟨bq, tq⟩, a, ha, hq⟩
  rw [e] at ht
  exact ⟨fun h => ⟨a, bq, tq, ha, hq, ht.2 h⟩, fun h => ⟨a, bq, tq, ha, hq, ht.1 h⟩⟩

theorem respStatusesRead {resp : ResponseV sv.v.records sv.v.event} {rrs : List (RespRead sv o resp)}
    (hk : rrs.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v))
    (ht : ∀ rr ∈ rrs, rr.Trusted) :
    RespStatusesRead sv.L c.P sv.v sv.senv sv.coded resp (rrs.map fun rr => (rr.inp, rr.status)) := by
  refine ⟨by rw [List.map_map]; exact hk, fun p hp => ?_⟩
  obtain ⟨rr, hrr, rfl⟩ := List.mem_map.1 hp
  exact RespRead.reads (ht rr hrr)

end

/-- One response's questions at every input kind, in the kinds' order. -/
structure RespKinds (sv : CheckedService c) where
  resp : ResponseV sv.v.records sv.v.event
  asks : List (RespAsked resp)
  inputs : asks.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)

variable (sv) in
/-- One response's questions at every input kind with their answers, in the kinds' order. -/
structure RespKindsRead (o : Only) where
  resp : ResponseV sv.v.records sv.v.event
  asks : List (RespRead sv o resp)
  inputs : asks.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)

/-- One behavior target's dead questions, one per input kind in the kinds' order. A dead question rests on every
kind's step, so the target has them only where every kind's step encodes and the initial state breaks no invariant. -/
structure ShowsAsked (sv : CheckedService c) where
  target : BehaviorTarget
  init : Step.invariants (Step.State.init sv.v) = []
  byQuery : target.byQuery sv.v = false
  byOwn : target.byOwn sv.v = false
  asks : List ((inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT) × String ×
    {a // stepAsk sv.L c.P sv.v sv.senv sv.coded inp = .ok a})
  inputs : asks.map (·.1) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)

/-- The answer read for the target's dead questions together is Z3's: unsat where each was unsat. -/
def ShowsAsked.Trusted (sh : ShowsAsked sv) (a : LineAnswer Unit) : Prop :=
  a = .unsat → ∀ p ∈ sh.asks, ∀ q, showsAsk sv.L sh.target c.P p.1 p.2.2.1 = some q → Unsat sv.L q

theorem ShowsAsked.showsLine {sh : ShowsAsked sv} {a : LineAnswer Unit} (ht : sh.Trusted a) (hd : a = .unsat)
    {F : Prop} (hb : ∀ inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v),
      BoundLine sv.L c.P sv.v sv.senv sv.coded F inp) :
    ∀ inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v),
      ShowsLine sv.L sh.target c.P sv.senv sv.coded F inp := by
  intro inp hinp
  refine ⟨hb inp hinp, fun a ha q hq => ?_⟩
  rw [← sh.inputs] at hinp
  obtain ⟨⟨inp', place, a', ha'⟩, hp, rfl⟩ := List.mem_map.1 hinp
  have : a' = a := Except.ok.inj (ha'.symm.trans ha)
  subst this
  exact ht hd _ hp q hq

theorem ShowsAsked.boundFits (sh : ShowsAsked sv) {F : Prop} (hF : F) :
    ∀ inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v),
      BoundLine sv.L c.P sv.v sv.senv sv.coded F inp := by
  intro inp hinp
  rw [← sh.inputs] at hinp
  obtain ⟨⟨inp', place, a, ha⟩, hp, rfl⟩ := List.mem_map.1 hinp
  exact ⟨a, ha, .inr hF⟩

/-- A behavior target of the service with its dead questions, where prove asks them. -/
inductive BehaviorAsked (sv : CheckedService c) where
  | asked (sh : ShowsAsked sv)
  /-- prove asks nothing about the target: a query's, which only a query's answer shows, one `--only` leaves out, or
  any where the initial state breaks an invariant. -/
  | unasked (g : BehaviorTarget)

def BehaviorAsked.target : BehaviorAsked sv → BehaviorTarget
  | .asked sh => sh.target
  | .unasked g => g

/-- What prove reads for a behavior target: its dead questions' answer together, where it asked them. -/
abbrev BehaviorAsked.Answer : BehaviorAsked sv → Type
  | .asked _ => LineAnswer Unit
  | .unasked _ => Unit

variable (sv) in
/-- A behavior target of the service as prove read it. -/
structure BehaviorRead where
  ask : BehaviorAsked sv
  answer : ask.Answer

/-- Every question prove asks of the service, each kind's in the kinds' order. -/
structure ServiceAsked (sv : CheckedService c) where
  kinds : List (KindAsked sv)
  inputs : kinds.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)
  resps : List (RespKinds sv)
  /-- One response's questions per response, in the responses' order. -/
  resps_resp : resps.map (·.resp) = sv.v.responses
  /-- Each behavior target of the service, with its dead questions where prove asks them. -/
  behaviors : List (BehaviorAsked sv)

variable (sv) in
/-- What prove's questions about the service came to, where the initial state breaks no invariant, so it asked them:
each question holds its own answer, which its status and its line both read. -/
structure ServiceRead (o : Only) where
  init : Step.invariants (Step.State.init sv.v) = []
  kinds : List (KindRead sv o)
  inputs : kinds.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)
  resps : List (RespKindsRead sv o)
  /-- One response's questions per response, in the responses' order. -/
  resps_resp : resps.map (·.resp) = sv.v.responses
  behaviors : List (BehaviorRead sv)

section
variable {o : Only}

/-- The questions about the service's response at `j`. -/
def ServiceRead.resp (sr : ServiceRead sv o) (j : Fin sv.v.responses.length) :
    {rk : RespKindsRead sv o // rk ∈ sr.resps ∧ rk.resp = sv.v.responses[j]} :=
  have hl : sr.resps.length = sv.v.responses.length := by simpa using congrArg List.length sr.resps_resp
  ⟨sr.resps[j.1]'(by rw [hl]; exact j.2), List.getElem_mem _, by
    have := List.getElem_of_eq sr.resps_resp (i := j.1) (by simp [hl]); simpa using this⟩

/-- The answers read for the service's questions are Z3's: each unsat one a solver gave means its question's script
has no model. -/
def ServiceRead.Trusted (sr : ServiceRead sv o) : Prop :=
  (∀ kr ∈ sr.kinds, kr.Trusted) ∧ (∀ rk ∈ sr.resps, ∀ rr ∈ rk.asks, rr.Trusted) ∧
    ∀ b ∈ sr.behaviors, match b with
      | ⟨.asked sh, a⟩ => sh.Trusted a
      | ⟨.unasked _, _⟩ => True

def ServiceRead.statuses (sr : ServiceRead sv o) : List (SymInput sv.L sv.v (shapes sv.v) sv.senv.nT × KindStatus) :=
  sr.kinds.map fun kr => (kr.inp, kr.kindStatus)

theorem ServiceRead.read {sr : ServiceRead sv o} (ht : sr.Trusted) :
    StatusesRead sv.L c.P sv.v sv.senv sv.coded sr.statuses := by
  refine ⟨by rw [ServiceRead.statuses, List.map_map]; exact sr.inputs, fun p hp => ?_⟩
  obtain ⟨kr, hkr, rfl⟩ := List.mem_map.1 hp
  exact KindRead.reads (ht.1 kr hkr)

/-- Every input kind's bound question is unsat. -/
def ServiceRead.boundsUnsat (sr : ServiceRead sv o) : Bool :=
  sr.kinds.all fun kr => kr.kindStatus.bound == .unsat

theorem ServiceRead.boundLines {sr : ServiceRead sv o} (ht : sr.Trusted) (hb : sr.boundsUnsat = true) (F : Prop) :
    ∀ inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v),
      BoundLine sv.L c.P sv.v sv.senv sv.coded F inp := by
  intro inp hinp
  rw [← sr.inputs] at hinp
  obtain ⟨kr, hkr, rfl⟩ := List.mem_map.1 hinp
  have := List.all_eq_true.1 hb kr hkr
  exact KindRead.boundLine (ht.1 kr hkr) (by simpa using this) F

theorem RespKindsRead.read {sr : ServiceRead sv o} (ht : sr.Trusted) {rk : RespKindsRead sv o} (hrk : rk ∈ sr.resps) :
    RespStatusesRead sv.L c.P sv.v sv.senv sv.coded rk.resp (rk.asks.map fun rr => (rr.inp, rr.status)) :=
  respStatusesRead rk.inputs (ht.2.1 rk hrk)

end

end

/-- What prove read for one service where it asked its questions. -/
structure Answered where
  {c : CheckedSpec}
  sv : CheckedService c
  o : Only
  read : ServiceRead sv o

namespace Answered
variable (r : Answered)

def Trusted : Prop := r.read.Trusted

abbrev fits : Bool := inputsFit r.sv.L r.sv.v

abbrev InitHolds : Prop := Step.invariants (Step.State.init r.sv.v) = []

abbrev Kinds : List (SymInput r.sv.L r.sv.v (shapes r.sv.v) r.sv.senv.nT) :=
  proveInputs r.sv.v (shapes r.sv.v) r.sv.senv.nT (stateWidth r.sv.v)

/-- The facts that `faultVerdict_proved` and `responseVerdict_proved` rest on, for prove's proved verdict on the
target. -/
def Proves : Target → Prop
  | .fault g => r.InitHolds ∧ ∃ ks, StatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded ks ∧
    faultVerdict g r.fits (ks.map (·.2)) = .proved
  | .response n => r.InitHolds ∧ ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ ∃ ks rs,
    StatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded ks ∧
    RespStatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded resp rs ∧
    responseVerdict (rs.map (·.2)) r.fits (ks.map (·.2)) = .proved
  | .behavior _ | .pair .. => False

/-- The facts that `faultVerdict_within` and `responseVerdict_within` rest on, for prove's verdict on the target
within the bounds. -/
def ProvesWithin : Target → Prop
  | .fault g => r.InitHolds ∧ ∃ ks fits, StatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded ks ∧
    faultVerdict g fits (ks.map (·.2)) = .withinBounds
  | .response n => r.InitHolds ∧ ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ ∃ ks rs fits,
    StatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded ks ∧
    RespStatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded resp rs ∧
    responseVerdict (rs.map (·.2)) fits (ks.map (·.2)) = .withinBounds
  | .behavior _ | .pair .. => False

/-- The facts that `unshown_sound` rests on, for prove's unreachable verdict on the target. -/
def ShowsDead : Target → Prop
  | .behavior g => r.InitHolds ∧ g.byQuery r.sv.v = false ∧ g.byOwn r.sv.v = false ∧
    inputsFit r.sv.L r.sv.v = true ∧ ∀ inp ∈ r.Kinds, ShowsLine r.sv.L g r.c.P r.sv.senv r.sv.coded False inp
  | .fault _ | .response _ | .pair .. => False

/-- The facts that `unshown_within` rests on, for prove's unreachable verdict on the target within the bounds: each
kind's line wherever the step fits the bounds. -/
def ShowsDeadWithin : Target → Prop
  | .behavior g => r.InitHolds ∧ g.byQuery r.sv.v = false ∧ g.byOwn r.sv.v = false ∧
    ∀ F, F → ∀ inp ∈ r.Kinds, ShowsLine r.sv.L g r.c.P r.sv.senv r.sv.coded F inp
  | .fault _ | .response _ | .pair .. => False

variable {r}

theorem proves_fault {g : FaultTarget} (h : r.Proves (.fault g)) (f : Fault) (hf : g.covers f = true)
    (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ lineAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) (x : Input r.sv.v) (hxb : r.sv.L.written.input x = true) :
    (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) :=
  let ⟨hinit, _, hr, hv⟩ := h
  faultVerdict_proved (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) hr r.sv.init hv f hf hinit is
    (lineAssumes_valid has) hib x hxb

theorem proves_response {n : String} (h : r.Proves (.response n)) (firing : List Assumed) (unproved : List Target) :
    ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ ∀ xs,
      (∀ a ∈ lineAssumes firing unproved (.response n), a.Holds (Step.State.init r.sv.v) xs) →
      (∀ y ∈ xs, r.sv.L.written.input y = true) →
      ¬ resp.Violated ((run r.sv.v (Step.State.init r.sv.v) xs).2.map Result.moment) :=
  let ⟨hinit, resp, hm, hn, _, _, hk, hrs, hv⟩ := h
  ⟨resp, hm, hn, fun xs has hib =>
    responseVerdict_proved (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) hk hrs r.sv.init hv hinit xs
      (lineAssumes_valid has) hib⟩

theorem dead_sound {g : BehaviorTarget} (h : r.ShowsDead (.behavior g)) (firing : List Assumed)
    (is : List (Input r.sv.v)) (x : Input r.sv.v)
    (has : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init r.sv.v) (is ++ [x]))
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) (hxb : r.sv.L.written.input x = true) :
    ¬ Hits r.sv.v g x (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x) :=
  let ⟨hinit, hg, hown, hin, hl⟩ := h
  let ⟨hvalid, hno⟩ := deadAssumes_run has
  unshown_sound (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hg hown hinit r.sv.init hin hl is hvalid
    hib x hxb hno

theorem within_fault {g : FaultTarget} (h : r.ProvesWithin (.fault g)) (f : Fault) (hf : g.covers f = true)
    (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ lineAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is) (x : Input r.sv.v)
    (hfit : StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x)
    (hs : Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1)
    (hx : (inputVals r.sv.L (r.c.checked r.sv.v r.sv.mem).callerData x).isSome)
    (hxb : r.sv.L.written.input x = true) :
    (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) :=
  let ⟨hinit, _, _, hr, hv⟩ := h
  faultVerdict_within (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) hr (.inr hv) f hf hinit is
    (lineAssumes_valid has) x hfit hs hx hxb

theorem within_response {n : String} (h : r.ProvesWithin (.response n)) (firing : List Assumed)
    (unproved : List Target) :
    ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ ∀ xs,
      (∀ a ∈ lineAssumes firing unproved (.response n), a.Holds (Step.State.init r.sv.v) xs) →
      Step.EachStep (RespScope r.sv.L r.c.P r.sv.senv r.sv.coded (r.c.checked r.sv.v r.sv.mem).callerData resp)
        (Step.State.init r.sv.v) xs →
      ¬ resp.Violated ((run r.sv.v (Step.State.init r.sv.v) xs).2.map Result.moment) :=
  let ⟨hinit, resp, hm, hn, _, _, _, _, hrs, hv⟩ := h
  ⟨resp, hm, hn, fun xs has hscope =>
    responseVerdict_within (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) hrs (.inr hv) hinit xs
      (lineAssumes_valid has) hscope⟩

theorem dead_within {g : BehaviorTarget} (h : r.ShowsDeadWithin (.behavior g)) (firing : List Assumed)
    (is : List (Input r.sv.v)) (x : Input r.sv.v)
    (has : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init r.sv.v) (is ++ [x]))
    (hfit : StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x)
    (hs : Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1)
    (hx : (inputVals r.sv.L (r.c.checked r.sv.v r.sv.mem).callerData x).isSome)
    (hxb : r.sv.L.written.input x = true) :
    ¬ Hits r.sv.v g x (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x) :=
  let ⟨hinit, hg, hown, hl⟩ := h
  let ⟨hvalid, hno⟩ := deadAssumes_run has
  unshown_within (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hg hown hinit is hvalid x
    (hl _ hfit) hs hx hxb hno

end Answered

end Tazuna.Cli
