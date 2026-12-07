import Tazuna.Cli.Run
import Tazuna.Smt.CommuteVerdict
import Tazuna.Smt.ResponseVerdict
import Tazuna.Smt.Dead
import Tazuna.Smt.Cube

/-! What prove's questions came to, read off their answers by pure functions that return each fact a verdict's
theorem rests on. The one premise left is `Trusts`: Z3's unsat answer to a question's script means the script has
no model. -/

namespace Tazuna.Cli

open Tazuna.Ir Tazuna.Smt

/-- An encoding's result, with its equation where it succeeds. -/
def Sound.got {α : Type} (x : Except EncodeGap α) (h : Sound (fun _ => True) x) : Except Unencodable {a // x = .ok a} :=
  (Sound.get x (sound_self h)).map fun ⟨a, ha⟩ => ⟨a, ha.2⟩

/-- The answer read for the question named `n`, if unsat, means its script has no model. -/
def Trusts (L : Layout) (ans : List String → Option Status) (n : List String) (q : TypedScript) : Prop :=
  ans n = some .unsat → Unsat L q

/-- An answer the run did not read, as `--only` left its question out, is skipped. -/
def statusOf (ans : List String → Option Status) (n : List String) : Status :=
  match ans n with
  | some st => st
  | none => .skipped

theorem statusOf_unsat {ans : List String → Option Status} {n : List String} (h : statusOf ans n = .unsat) :
    ans n = some .unsat := by
  unfold statusOf at h
  split at h
  · rename_i e; rw [e, h]
  · cases h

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
before use, each machine's timers fire as written, and, but for a commute target, every invariant the run did not
prove holds before the step, as a target of its own. -/
def lineAssumes (firing : List Assumed) (unproved : List Target) : Target → List Assumed
  | .commute .. => Step.Assumption.ofSteps.map .run
  | .response _ => Step.Assumption.ofSteps.map .run ++ firing ++ unproved.filterMap (·.invariantTaken?)
  | g => Step.Assumption.ofSteps.map .run ++ firing ++ (unproved.filter (· != g)).filterMap (·.invariantTaken?)

/-- The assumptions a line about runs whose every step takes place prints and its theorem takes: prove's unreachable,
search's unreached, and explore's lines on what no covered run reaches or breaks but a fault target. -/
def deadAssumes (firing : List Assumed) : List Assumed := Step.Assumption.ofRuns.map .run ++ firing

/-- The assumptions a line about runs that fault at their last step prints and its theorem takes: search's unsettled
and explore's notViolated on a fault target. -/
def breakAssumes (firing : List Assumed) : List Assumed := Step.Assumption.ofBreaks.map .run ++ firing

theorem lineAssumes_shown {v : ServiceV} {firing : List Assumed} {unproved : List Target} {g : Target}
    {s : State v} {xs : List (Input v)} (h : ∀ a ∈ lineAssumes firing unproved g, a.Holds s xs) :
    Step.ShownRun [] s xs := by
  have hm : Assumed.run .idsShownBeforeUse ∈ lineAssumes firing unproved g := by
    unfold lineAssumes; split <;> simp [Step.Assumption.ofSteps]
  exact h _ hm

theorem lineAssumes_valid {v : ServiceV} {firing : List Assumed} {unproved : List Target} {g : Target}
    {s : State v} {xs : List (Input v)} (h : ∀ a ∈ lineAssumes firing unproved g, a.Holds s xs) :
    Step.ValidRun s xs :=
  (lineAssumes_shown h).valid

/-- A run whose steps keep the unreachable line's assumptions is valid up to its last step, which faults nowhere. -/
theorem deadAssumes_run {v : ServiceV} {firing : List Assumed} {is : List (Input v)} {x : Input v}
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

/-- One input kind's step and its fault questions, as prove asks them. -/
structure KindAsked where
  inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT
  mem : inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)
  index : Nat
  step : InputStep
  place : String
  /-- Whether `--only` keeps the target's question at this kind. -/
  keeps : Target → Bool
  ask : Except Unencodable {a // stepAsk sv.L c.P sv.v sv.senv sv.coded inp = .ok a}
  qs : Except Unencodable {p // questions sv.L c.P sv.v sv.senv sv.coded inp = .ok p}

variable {sv}

def KindAsked.name (ka : KindAsked sv) : Option FaultTarget → List String
  | some g => ["target", sv.v.name, (Target.fault g).key, ka.place]
  | none => ["bound", sv.v.name, "", ka.place]

/-- What the question came to: a target question `--only` leaves out is skipped, and one whose goal is false is unsat
without asking. -/
def KindAsked.status (ans : List String → Option Status) (ka : KindAsked sv)
    (q : Question sv.L sv.v (shapes sv.v) sv.senv.nT) : Status :=
  match q.target with
  | some g => if !ka.keeps (.fault g) then .skipped else if q.goalFalse then .unsat else statusOf ans (ka.name (some g))
  | none => statusOf ans (ka.name none)

def KindAsked.kindStatus (ans : List String → Option Status) (ka : KindAsked sv) : Option KindStatus :=
  match ka.qs with
  | .error _ => none
  | .ok ⟨(_, qs), _⟩ =>
    some ⟨boundOf ((qs.filter (·.target.isNone)).map (ka.status ans)),
      qs.filterMap fun q => q.target.map fun g => (g, ka.status ans q)⟩

def KindAsked.Trusted (ans : List String → Option Status) (ka : KindAsked sv) : Prop :=
  match ka.qs with
  | .ok ⟨(_, qs), _⟩ => ∀ q ∈ qs, Trusts sv.L ans (ka.name q.target) q.ask
  | .error _ => True

theorem KindAsked.status_unsat {ans : List String → Option Status} {ka : KindAsked sv}
    {q : Question sv.L sv.v (shapes sv.v) sv.senv.nT} (ht : Trusts sv.L ans (ka.name q.target) q.ask)
    (h : ka.status ans q = .unsat) : Unsat sv.L q.ask ∨ q.goalFalse = true := by
  unfold KindAsked.status at h
  cases e : q.target with
  | none =>
    rw [e] at h ht
    exact .inl (ht (statusOf_unsat h))
  | some g =>
    rw [e] at h ht
    simp only at h
    split at h
    · cases h
    split at h
    · exact .inr (by assumption)
    · exact .inl (ht (statusOf_unsat h))

theorem KindAsked.reads {ans : List String → Option Status} {ka : KindAsked sv} (ht : ka.Trusted ans) :
    ∀ k, ka.kindStatus ans = some k → ∃ gs qs, questions sv.L c.P sv.v sv.senv sv.coded ka.inp = .ok (gs, qs) ∧
      k.Reads sv.L qs := by
  intro k hk
  unfold KindAsked.kindStatus at hk
  unfold KindAsked.Trusted at ht
  rcases e : ka.qs with _ | ⟨⟨gs, qs⟩, hq⟩
  · rw [e] at hk; cases hk
  · rw [e] at hk ht
    cases hk
    refine ⟨gs, qs, hq, fun hb q hq' hn => ?_, fun q hq' g hg => ?_⟩
    · have hst := boundOf_unsat hb (ka.status ans q)
        (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq', by simp [hn]⟩, rfl⟩)
      unfold KindAsked.status at hst
      rw [hn] at hst
      have := ht q hq'
      rw [hn] at this
      exact this (statusOf_unsat hst)
    · refine ⟨ka.status ans q, List.mem_filterMap.2 ⟨q, hq', by simp [hg]⟩, fun hu => ?_⟩
      exact KindAsked.status_unsat (ht q hq') hu

theorem statusesRead {ans : List String → Option Status} {kas : List (KindAsked sv)}
    (hk : kas.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v))
    (ht : ∀ ka ∈ kas, ka.Trusted ans) :
    StatusesRead sv.L c.P sv.v sv.senv sv.coded (kas.map fun ka => (ka.inp, ka.kindStatus ans)) := by
  refine ⟨by rw [List.map_map]; exact hk, fun p hp k hpk => ?_⟩
  obtain ⟨ka, hka, rfl⟩ := List.mem_map.1 hp
  exact KindAsked.reads (ht ka hka) k hpk

/-- Every bound question of the kind is unsat: the step stays within the bounds. -/
theorem KindAsked.boundLine {ans : List String → Option Status} {ka : KindAsked sv} (ht : ka.Trusted ans)
    {k : KindStatus} (hk : ka.kindStatus ans = some k) (hb : k.bound = .unsat) (F : Prop) :
    BoundLine sv.L c.P sv.v sv.senv sv.coded F ka.inp := by
  obtain ⟨gs, qs, hq, hr⟩ := KindAsked.reads ht k hk
  obtain ⟨a, ha, q, hq', hn, e⟩ := questions_bound hq
  exact ⟨a, ha, .inl (e ▸ hr.1 hb q hq' hn)⟩

/-- The kind's step encodes, so its bound line holds wherever the step fits the bounds. -/
theorem KindAsked.boundFits {ka : KindAsked sv} {gs qs} (hq : questions sv.L c.P sv.v sv.senv sv.coded ka.inp = .ok (gs, qs))
    {F : Prop} (hF : F) : BoundLine sv.L c.P sv.v sv.senv sv.coded F ka.inp := by
  obtain ⟨a, ha, -⟩ := questions_bound hq
  exact ⟨a, ha, .inr hF⟩

/-- The target's questions at the kind are unsat. -/
def KindAsked.targetUnsat (ans : List String → Option Status) (ka : KindAsked sv) (g : FaultTarget) : Bool :=
  match ka.qs with
  | .error _ => false
  | .ok ⟨(_, qs), _⟩ => qs.all fun q => q.target != some g || ka.status ans q == .unsat

theorem KindAsked.faultLine {ans : List String → Option Status} {ka : KindAsked sv} (ht : ka.Trusted ans)
    {g : FaultTarget} (hg : ka.targetUnsat ans g = true) {F : Prop}
    (hF : ∀ gs qs, questions sv.L c.P sv.v sv.senv sv.coded ka.inp = .ok (gs, qs) →
      BoundLine sv.L c.P sv.v sv.senv sv.coded F ka.inp) :
    FaultLine sv.L c.P sv.v sv.senv sv.coded g F ka.inp := by
  unfold KindAsked.targetUnsat at hg
  unfold KindAsked.Trusted at ht
  rcases e : ka.qs with _ | ⟨⟨gs, qs⟩, hq⟩
  · rw [e] at hg; cases hg
  · rw [e] at hg ht
    refine ⟨⟨gs, qs, hq, fun q hq' ⟨g', hg', hm⟩ => ?_⟩, hF gs qs hq⟩
    have := List.all_eq_true.1 hg q hq'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd (hg'.trans (congrArg some hm)) h
    · exact KindAsked.status_unsat (ht q hq') h

/-- One response's questions at one input kind. -/
structure RespAsked (resp : ResponseV sv.v.records sv.v.event) where
  inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT
  step : InputStep
  place : String
  keeps : Bool
  /-- None where the kind's step does not encode. -/
  qs : Option (Except Unencodable {p // ∃ a, stepAsk sv.L c.P sv.v sv.senv sv.coded inp = .ok a ∧
    respQuestions sv.L sv.senv resp inp a = .ok p})

def RespAsked.name {resp : ResponseV sv.v.records sv.v.event} (ra : RespAsked resp) (word : String) : List String :=
  [word, sv.v.name, (Target.response resp.name).key, ra.place]

def RespAsked.status {resp : ResponseV sv.v.records sv.v.event} (ans : List String → Option Status)
    (ra : RespAsked resp) : RespStatus :=
  match ra.qs with
  | none => ⟨.undecided, .undecided⟩
  | some (.error _) => if ra.keeps then ⟨.undecided, .undecided⟩ else ⟨.skipped, .skipped⟩
  | some (.ok _) =>
    if ra.keeps then ⟨statusOf ans (ra.name "bound"), statusOf ans (ra.name "response")⟩ else ⟨.skipped, .skipped⟩

def RespAsked.Trusted {resp : ResponseV sv.v.records sv.v.event} (ans : List String → Option Status)
    (ra : RespAsked resp) : Prop :=
  match ra.qs with
  | some (.ok ⟨(bq, tq), _⟩) => Trusts sv.L ans (ra.name "bound") bq ∧ Trusts sv.L ans (ra.name "response") tq
  | _ => True

theorem RespAsked.reads {resp : ResponseV sv.v.records sv.v.event} {ans : List String → Option Status}
    {ra : RespAsked resp} (ht : ra.Trusted ans) :
    (ra.status ans).Reads sv.L c.P sv.senv sv.coded resp ra.inp := by
  unfold RespAsked.Trusted at ht
  unfold RespAsked.status
  rcases e : ra.qs with _ | _ | ⟨⟨bq, tq⟩, a, ha, hq⟩
  · exact ⟨by intro h; simp at h, by intro h; simp at h⟩
  · simp only
    split <;> exact ⟨by intro h; simp at h, by intro h; simp at h⟩
  · rw [e] at ht
    simp only
    split
    · exact ⟨fun h => ⟨a, bq, tq, ha, hq, ht.2 (statusOf_unsat h)⟩,
        fun h => ⟨a, bq, tq, ha, hq, ht.1 (statusOf_unsat h)⟩⟩
    · exact ⟨by intro h; simp at h, by intro h; simp at h⟩

theorem respStatusesRead {resp : ResponseV sv.v.records sv.v.event} {ans : List String → Option Status}
    {ras : List (RespAsked resp)}
    (hk : ras.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v))
    (ht : ∀ ra ∈ ras, ra.Trusted ans) :
    RespStatusesRead sv.L c.P sv.v sv.senv sv.coded resp (ras.map fun ra => (ra.inp, ra.status ans)) := by
  refine ⟨by rw [List.map_map]; exact hk, fun p hp => ?_⟩
  obtain ⟨ra, hra, rfl⟩ := List.mem_map.1 hp
  exact RespAsked.reads (ht ra hra)

/-- One response's questions at every input kind, in the kinds' order. -/
structure RespKinds (sv : CheckedService c) where
  resp : ResponseV sv.v.records sv.v.event
  mem : resp ∈ sv.v.responses
  index : Nat
  asks : List (RespAsked resp)
  inputs : asks.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)

/-- One commute place's questions. -/
structure PairAsked (sv : CheckedService c) where
  k1 : OwnPlace sv.L sv.v.event
  k2 : OwnPlace sv.L sv.v.event
  place : Nat
  first : OwnName
  second : OwnName
  ask : CommuteAsk
  asks : ask = sv.L.commuteAsk c.P sv.v sv.senv k1 k2
  keeps : Bool
  qs : Except Unencodable {p // commuteQuestions sv.L c.P sv.v sv.senv sv.coded k1 k2 = .ok p}

def PairAsked.name (pa : PairAsked sv) (word : String) : List String :=
  [word, sv.v.name, (Target.commute pa.first pa.second).key, s!"own {pa.k1} {pa.k2}"]

def PairAsked.status (ans : List String → Option Status) (pa : PairAsked sv) : PairStatus :=
  if pa.ask = .none then .unasked
  else if !pa.keeps then .asked .skipped .skipped
  else match pa.qs with
    | .error _ => .asked .skipped .undecided
    | .ok _ => .asked (statusOf ans (pa.name "bound")) (if pa.ask = .bound then .unsat else statusOf ans (pa.name "target"))

def PairAsked.Trusted (ans : List String → Option Status) (pa : PairAsked sv) : Prop :=
  match pa.qs with
  | .ok ⟨(_, tq), _⟩ => Trusts sv.L ans (pa.name "target") tq
  | .error _ => True

theorem PairAsked.reads {ans : List String → Option Status} {pa : PairAsked sv} (ht : pa.Trusted ans) :
    (pa.status ans).Reads sv.L c.P sv.v sv.senv sv.coded (pa.k1, pa.k2) := by
  unfold PairAsked.Trusted at ht
  unfold PairAsked.status
  split
  · rename_i h; exact pa.asks.symm.trans h
  split
  · exact fun h => by cases h
  rcases e : pa.qs with _ | ⟨⟨bq, tq⟩, hq⟩
  · exact fun h => by cases h
  · rw [e] at ht
    intro hu
    refine ⟨bq, tq, hq, ?_⟩
    split at hu
    · rename_i hb
      refine .inr ?_
      have := pa.asks.symm.trans hb
      unfold Layout.commuteAsk at this
      split at this
      · assumption
      · cases this
    · exact .inl (ht (statusOf_unsat hu))

theorem pairsRead {ans : List String → Option Status} {pas : List (PairAsked sv)}
    (hp : ∀ p ∈ sv.L.commutePlaces sv.v.event, ∃ pa ∈ pas, (pa.k1, pa.k2) = p) (ht : ∀ pa ∈ pas, pa.Trusted ans) :
    PairsRead sv.L c.P sv.v sv.senv sv.coded (pas.map fun pa => ((pa.k1, pa.k2), pa.status ans)) := by
  intro p hpm
  obtain ⟨pa, hpa, rfl⟩ := hp p hpm
  exact ⟨pa.status ans, List.mem_map.2 ⟨pa, hpa, rfl⟩, PairAsked.reads (ht pa hpa)⟩

/-- One behavior target's dead questions, one per input kind in the kinds' order. A dead question rests on every
kind's step, so the target has them only where every kind's step encodes. -/
structure ShowsAsked (sv : CheckedService c) where
  target : BehaviorTarget
  byQuery : target.byQuery sv.v = false
  asks : List ((inp : SymInput sv.L sv.v (shapes sv.v) sv.senv.nT) × String ×
    {a // stepAsk sv.L c.P sv.v sv.senv sv.coded inp = .ok a})
  inputs : asks.map (·.1) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)

/-- The answer read for the target's dead questions: true where each was unsat. -/
def ShowsAsked.Trusted (sh : ShowsAsked sv) (dead : Bool) : Prop :=
  dead = true → ∀ p ∈ sh.asks, ∀ q, showsAsk sv.L sh.target c.P p.1 p.2.2.1 = some q → Unsat sv.L q

theorem ShowsAsked.showsLine {sh : ShowsAsked sv} {dead : Bool} (ht : sh.Trusted dead) (hd : dead = true) {F : Prop}
    (hb : ∀ inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v),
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
    ∀ inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v), BoundLine sv.L c.P sv.v sv.senv sv.coded F inp := by
  intro inp hinp
  rw [← sh.inputs] at hinp
  obtain ⟨⟨inp', place, a, ha⟩, hp, rfl⟩ := List.mem_map.1 hinp
  exact ⟨a, ha, .inr hF⟩

/-- Every question prove asks of the service, each kind's in the kinds' order. -/
structure ServiceAsked (sv : CheckedService c) where
  kinds : List (KindAsked sv)
  inputs : kinds.map (·.inp) = proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v)
  resps : List (RespKinds sv)
  pairs : List (PairAsked sv)
  places : ∀ p ∈ sv.L.commutePlaces sv.v.event, ∃ pa ∈ pairs, (pa.k1, pa.k2) = p
  shows : List (ShowsAsked sv)

/-- The answers read for the service's questions, by name, and for each dead target, whether its dead questions were
unsat, are Z3's: each unsat one means its question's script has no model. -/
def ServiceAsked.Trusted (sa : ServiceAsked sv) (ans : List String → Option Status)
    (dead : BehaviorTarget → Bool) : Prop :=
  (∀ ka ∈ sa.kinds, ka.Trusted ans) ∧ (∀ rk ∈ sa.resps, ∀ ra ∈ rk.asks, ra.Trusted ans) ∧
    (∀ pa ∈ sa.pairs, pa.Trusted ans) ∧ ∀ sh ∈ sa.shows, sh.Trusted (dead sh.target)

def ServiceAsked.statuses (sa : ServiceAsked sv) (ans : List String → Option Status) :
    List (SymInput sv.L sv.v (shapes sv.v) sv.senv.nT × Option KindStatus) :=
  sa.kinds.map fun ka => (ka.inp, ka.kindStatus ans)

theorem ServiceAsked.read {sa : ServiceAsked sv} {ans : List String → Option Status} {dead : BehaviorTarget → Bool}
    (ht : sa.Trusted ans dead) : StatusesRead sv.L c.P sv.v sv.senv sv.coded (sa.statuses ans) :=
  statusesRead sa.inputs ht.1

/-- Every input kind's bound question is unsat. -/
def ServiceAsked.boundsUnsat (sa : ServiceAsked sv) (ans : List String → Option Status) : Bool :=
  sa.kinds.all fun ka => (ka.kindStatus ans).any (·.bound == .unsat)

theorem ServiceAsked.boundLines {sa : ServiceAsked sv} {ans : List String → Option Status}
    {dead : BehaviorTarget → Bool} (ht : sa.Trusted ans dead) (hb : sa.boundsUnsat ans = true) (F : Prop) :
    ∀ inp ∈ proveInputs sv.v (shapes sv.v) sv.senv.nT (stateWidth sv.v), BoundLine sv.L c.P sv.v sv.senv sv.coded F inp := by
  intro inp hinp
  rw [← sa.inputs] at hinp
  obtain ⟨ka, hka, rfl⟩ := List.mem_map.1 hinp
  have := List.all_eq_true.1 hb ka hka
  cases e : ka.kindStatus ans with
  | none => rw [e] at this; cases this
  | some k =>
    rw [e] at this
    exact KindAsked.boundLine (ht.1 ka hka) e (by simpa using this) F

theorem RespKinds.read {sa : ServiceAsked sv} {ans : List String → Option Status} {dead : BehaviorTarget → Bool}
    (ht : sa.Trusted ans dead) {rk : RespKinds sv} (hrk : rk ∈ sa.resps) :
    RespStatusesRead sv.L c.P sv.v sv.senv sv.coded rk.resp (rk.asks.map fun ra => (ra.inp, ra.status ans)) :=
  respStatusesRead rk.inputs (ht.2.1 rk hrk)

theorem ServiceAsked.pairsRead {sa : ServiceAsked sv} {ans : List String → Option Status}
    {dead : BehaviorTarget → Bool} (ht : sa.Trusted ans dead) :
    PairsRead sv.L c.P sv.v sv.senv sv.coded (sa.pairs.map fun pa => ((pa.k1, pa.k2), pa.status ans)) :=
  Tazuna.Cli.pairsRead sa.places ht.2.2.1

end

/-- What prove read for one service: the questions it asked, the answers by name, and whether each dead target's
questions were all unsat. -/
structure Answered where
  {c : CheckedSpec}
  sv : CheckedService c
  asked : ServiceAsked sv
  ans : List String → Option Status
  dead : BehaviorTarget → Bool

namespace Answered
variable (r : Answered)

def Trusted : Prop := r.asked.Trusted r.ans r.dead

abbrev fits : Bool := inputsFit r.sv.L r.sv.v && initFits r.sv.L r.sv.v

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
  | _ => False

/-- The facts that `faultVerdict_within`, `responseVerdict_within` and `commuteVerdict_within` rest on, for prove's
verdict on the target within the bounds. -/
def ProvesWithin : Target → Prop
  | .fault g => r.InitHolds ∧ ∃ ks fits, StatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded ks ∧
    faultVerdict g fits (ks.map (·.2)) = .withinBounds
  | .response n => r.InitHolds ∧ ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ ∃ ks rs fits,
    StatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded ks ∧
    RespStatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded resp rs ∧
    responseVerdict (rs.map (·.2)) fits (ks.map (·.2)) = .withinBounds
  | .commute .. => r.InitHolds ∧ ∃ mine ps ks, PairsRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded ps ∧
    StatusesRead r.sv.L r.c.P r.sv.v r.sv.senv r.sv.coded ks ∧
    commuteVerdict mine (ps.map (·.2)) (ks.map (·.2)) = .withinBounds
  | _ => False

/-- The facts that `unshown_sound` rests on, for prove's unreachable verdict on the target. -/
def ShowsDead : Target → Prop
  | .behavior g => r.InitHolds ∧ g.byQuery r.sv.v = false ∧ initFits r.sv.L r.sv.v = true ∧
    inputsFit r.sv.L r.sv.v = true ∧ ∀ inp ∈ r.Kinds, ShowsLine r.sv.L g r.c.P r.sv.senv r.sv.coded False inp
  | _ => False

/-- The facts that `unshown_within` rests on, for prove's unreachable verdict on the target within the bounds: each
kind's line wherever the step fits the bounds. -/
def ShowsDeadWithin : Target → Prop
  | .behavior g => r.InitHolds ∧ g.byQuery r.sv.v = false ∧
    ∀ F, F → ∀ inp ∈ r.Kinds, ShowsLine r.sv.L g r.c.P r.sv.senv r.sv.coded F inp
  | _ => False

variable {r}

theorem proves_fault {g : FaultTarget} (h : r.Proves (.fault g)) (f : Fault) (hf : g.covers f = true)
    (firing : List Assumed) (unproved : List Target) (is : List (Input r.sv.v))
    (has : ∀ a ∈ lineAssumes firing unproved (.fault g), a.Holds (Step.State.init r.sv.v) is)
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) (x : Input r.sv.v) (hxb : r.sv.L.written.input x = true) :
    (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x).outcome ≠ .halted (.fault f) :=
  let ⟨hinit, _, hr, hv⟩ := h
  faultVerdict_proved (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) hr hv f hf hinit is
    (lineAssumes_valid has) hib x hxb

theorem proves_response {n : String} (h : r.Proves (.response n)) (firing : List Assumed) (unproved : List Target) :
    ∃ resp ∈ r.sv.v.responses, resp.name = n ∧ ∀ xs,
      (∀ a ∈ lineAssumes firing unproved (.response n), a.Holds (Step.State.init r.sv.v) xs) →
      (∀ y ∈ xs, r.sv.L.written.input y = true) →
      ¬ resp.Violated ((run r.sv.v (Step.State.init r.sv.v) xs).2.map Result.moment) :=
  let ⟨hinit, resp, hm, hn, _, _, hk, hrs, hv⟩ := h
  ⟨resp, hm, hn, fun xs has hib =>
    responseVerdict_proved (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) hk hrs hv hinit xs
      (lineAssumes_valid has) hib⟩

theorem dead_sound {g : BehaviorTarget} (h : r.ShowsDead (.behavior g)) (firing : List Assumed)
    (is : List (Input r.sv.v)) (x : Input r.sv.v)
    (has : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init r.sv.v) (is ++ [x]))
    (hib : ∀ y ∈ is, r.sv.L.written.input y = true) (hxb : r.sv.L.written.input x = true) :
    ¬ Hits r.sv.v g x (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x) :=
  let ⟨hinit, hg, h0, hin, hl⟩ := h
  let ⟨hvalid, hno⟩ := deadAssumes_run has
  unshown_sound (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hg hinit h0 hin hl is hvalid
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

theorem within_commute {a b : OwnName} (h : r.ProvesWithin (.commute a b)) (hL : SortedLayout r.sv.L)
    {xs : List (Input r.sv.v)} (has : ∀ y ∈ lineAssumes [] [] (.commute a b), y.Holds (Step.State.init r.sv.v) xs)
    {x : Input r.sv.v} (hx : x.Valid (run r.sv.v (Step.State.init r.sv.v) xs).1)
    (hW : Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) xs).1)
    (hvals : (inputVals r.sv.L (r.c.checked r.sv.v r.sv.mem).callerData x).isSome)
    (hxb : r.sv.L.written.input x = true)
    (hstep : StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) xs).1 x)
    {a' : Step.Acc r.sv.v} (ha : Step.begins (run r.sv.v (Step.State.init r.sv.v) xs).1 x = some a')
    (hcodes : ∀ p ∈ r.sv.L.commutePlaces r.sv.v.event, CommuteCodesFit r.sv.L r.c.P r.sv.v p.1 p.2)
    (hcasc : CascadeFits r.sv.L a')
    (hfit : ∀ b, Diamond.Reach (Step.ownSys r.sv.v) a' b → Within r.sv.L (shapes r.sv.v) b.state) :
    ∀ fuel {r'}, Diamond.Runs (Step.ownSys r.sv.v) fuel a' r' →
      Diamond.Agree (Step.Same a'.state.fresh a'.state.nextId) r' (Step.settle fuel a') :=
  let ⟨hinit, _, _, _, hp, hr, hv⟩ := h
  commuteVerdict_within r.c r.sv.mem hL r.sv.senv hinit hp hr hv
    (fun a' ha' => has (.run a') (by simpa [lineAssumes] using ha')) hx hW hvals hxb hstep ha hcodes hcasc hfit

theorem dead_within {g : BehaviorTarget} (h : r.ShowsDeadWithin (.behavior g)) (firing : List Assumed)
    (is : List (Input r.sv.v)) (x : Input r.sv.v)
    (has : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init r.sv.v) (is ++ [x]))
    (hfit : StepFits r.sv.L r.c.P r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x)
    (hs : Within r.sv.L (shapes r.sv.v) (run r.sv.v (Step.State.init r.sv.v) is).1)
    (hx : (inputVals r.sv.L (r.c.checked r.sv.v r.sv.mem).callerData x).isSome)
    (hxb : r.sv.L.written.input x = true) :
    ¬ Hits r.sv.v g x (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) is).1 x) :=
  let ⟨hinit, hg, hl⟩ := h
  let ⟨hvalid, hno⟩ := deadAssumes_run has
  unshown_within (r.c.checked r.sv.v r.sv.mem) (r.c.equivariant r.sv.v r.sv.mem) r.sv.senv hg hinit is hvalid x
    (hl _ hfit) hs hx hxb hno

end Answered

end Tazuna.Cli
