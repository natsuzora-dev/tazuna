import Tazuna.Smt.Reached

/-! How `prove` reads the answers to a target's questions into its verdict. Each input kind's questions are its bound
question and one question per target its step names (`questions`); the solver's answer to each, or its absence, is a
`Status`. The verdict of a target a fault breaks reads every kind's bound question and every question about it: no
question with a model and none without an answer, then proved where every bound question is unsat and the inputs and the initial state fit
the slots, else within the bounds (`faultVerdict`). `faultVerdict_lines` says that reading names exactly the
hypotheses `proved_sound` and `fault_sound` take, so `faultVerdict_proved` and `faultVerdict_within` back the verdict
with no step of the reading left to trust beyond each status being its question's answer. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- What a question's answer says: no model (unsat, or a goal false by its terms, which needs no solver), a model,
no answer (unknown, or a limit of the encoding), or not asked, as `--only` leaves it out. -/
inductive Status where
  | unsat
  | sat
  | undecided
  | skipped
deriving DecidableEq, Repr

/-- What one input kind's questions said: its bound question's status and each target question's, by its target. -/
structure KindStatus where
  bound : Status
  about : List (FaultTarget × Status)

/-- The verdict of a target a fault breaks, as `prove`'s answers give it. -/
inductive FaultVerdict where
  | proved
  | withinBounds
  /-- A question about it has a model: a counterexample to induction. -/
  | unproved
  /-- A question about it, a kind's bound question, or a kind's encoding, has no answer. -/
  | undecided
  /-- `--only` left out a question about it. -/
  | skipped
deriving DecidableEq, Repr

/-- The statuses of the questions about targets that meet `g`, over every kind whose questions were built. -/
def meetingStatuses (g : FaultTarget) (ks : List (Option KindStatus)) : List Status :=
  ks.flatMap fun
    | some k => (k.about.filter (·.1 == g)).map (·.2)
    | none => []

/-- Whether a kind's bound question has no answer. -/
def boundUndecided (ks : List (Option KindStatus)) : Bool := ks.any fun k => k.any (·.bound == .undecided)

/-- The verdict of `g` from each input kind's statuses, in the order of `proveInputs`: none for a kind whose encoding
has a gap. `fits` says every input and the initial state fit the slots. A bound question with no answer leaves the
verdict undecided, as a target question's does: unknown whether the steps stay within the bounds, the target is
neither proved nor known to hold within them. -/
def faultVerdict (g : FaultTarget) (fits : Bool) (ks : List (Option KindStatus)) : FaultVerdict :=
  let ss := meetingStatuses g ks
  if ss.contains .sat then .unproved
  else if ks.any Option.isNone || ss.contains .undecided || boundUndecided ks then .undecided
  else if ss.contains .skipped then .skipped
  else if fits && ks.all (fun k => k.any (·.bound == .unsat)) then .proved
  else .withinBounds

section
variable {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

/-- The statuses read one kind's questions: an unsat bound status is its bound question's unsat answer, and each
target question has a status by its target, unsat only where the solver answered unsat or the question is decided. -/
def KindStatus.Reads (L : Layout) (k : KindStatus) (qs : List (Question L v shs n)) : Prop :=
  (k.bound = .unsat → ∀ q ∈ qs, q.target = none → Unsat L q.ask) ∧
    ∀ q ∈ qs, ∀ g, q.target = some g → ∃ st, (g, st) ∈ k.about ∧ (st = .unsat → Unsat L q.ask ∨ q.decided = true)

end

/-- The statuses read the service's questions: one per input kind, in the order of `proveInputs`, and a kind with a
status had its questions built and the status reads them. -/
def StatusesRead (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v) (ks : List (SymInput L v (shapes v) senv.nT × Option KindStatus)) : Prop :=
  ks.map (·.1) = proveInputs v (shapes v) senv.nT (stateWidth v) ∧
    ∀ p ∈ ks, ∀ k, p.2 = some k → ∃ gs qs, questions L T P v senv coded p.1 = .ok (gs, qs) ∧ k.Reads L qs

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}
  {coded : StateCoded L v}

/-- A proved or within-the-bounds verdict reads every kind's encoding as built, its bound question as answered (no
unknown bound reads as within the bounds), and every question about `g` as unsat. -/
theorem faultVerdict_open {g : FaultTarget} {fits : Bool} {ks : List (Option KindStatus)}
    (h : faultVerdict g fits ks = .proved ∨ faultVerdict g fits ks = .withinBounds) :
    (∀ k ∈ ks, k.isSome = true) ∧ boundUndecided ks = false ∧ ∀ st ∈ meetingStatuses g ks, st = .unsat := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hsat hund hskip
  have hbound : boundUndecided ks = false := by simp at hund; exact hund.2
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false, List.contains_eq_any_beq,
    beq_iff_eq] at hsat hund hskip
  refine ⟨fun k hk => ?_, hbound, fun st hst => ?_⟩
  · cases k with
    | none => exact absurd (hund.1.1 none hk) (by decide)
    | some _ => rfl
  · cases st with
    | unsat => rfl
    | sat => exact absurd rfl (hsat _ hst)
    | undecided => exact absurd rfl (hund.1.2 _ hst)
    | skipped => exact absurd rfl (hskip _ hst)

/-- A proved or within-the-bounds verdict reads every kind's questions about targets that meet `g` as unsat or
decided: the target part of `FaultLine`. -/
theorem faultVerdict_lines {g : FaultTarget} {fits : Bool}
    {ks : List (SymInput L v (shapes v) senv.nT × Option KindStatus)} (hr : StatusesRead L T P v senv coded ks)
    (h : faultVerdict g fits (ks.map (·.2)) = .proved ∨ faultVerdict g fits (ks.map (·.2)) = .withinBounds) :
    ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), ∃ k gs qs, (inp, some k) ∈ ks ∧
      questions L T P v senv coded inp = .ok (gs, qs) ∧ k.Reads L qs ∧
      ∀ q ∈ qs, (∃ g', q.target = some g' ∧ g' = g) → Unsat L q.ask ∨ q.decided = true := by
  obtain ⟨hsome, -, hall⟩ := faultVerdict_open h
  intro inp hinp
  rw [← hr.1] at hinp
  obtain ⟨⟨inp', k?⟩, hp, rfl⟩ := List.mem_map.1 hinp
  cases k? with
  | none => exact absurd (hsome _ (List.mem_map_of_mem hp)) (by simp)
  | some k =>
    obtain ⟨gs, qs, hq, hreads⟩ := hr.2 _ hp k rfl
    refine ⟨k, gs, qs, hp, hq, hreads, fun q hq' ⟨g', hg', hm⟩ => ?_⟩
    obtain ⟨st, hst, hun⟩ := hreads.2 q hq' g' hg'
    refine hun (hall st ?_)
    exact List.mem_flatMap.2 ⟨some k, List.mem_map_of_mem hp,
      List.mem_map.2 ⟨(g', st), List.mem_filter.2 ⟨hst, by simp [hm]⟩, rfl⟩⟩

/-- A proved verdict is every kind's lines about `g` reading proved (`FaultLine` with no fit to rest on), with every
input and the initial state fitting the slots. -/
theorem faultVerdict_proved_lines {g : FaultTarget} {fits : Bool}
    {ks : List (SymInput L v (shapes v) senv.nT × Option KindStatus)} (hr : StatusesRead L T P v senv coded ks)
    (h : faultVerdict g fits (ks.map (·.2)) = .proved) :
    fits = true ∧ ∀ inp ∈ proveInputs v (shapes v) senv.nT
    (stateWidth v), FaultLine L T P v senv coded g False inp := by
  have hb : fits = true ∧ (ks.map (·.2)).all (fun k => k.any (·.bound == .unsat)) = true := by
    unfold faultVerdict at h
    simp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i hp; simpa using hp
    · cases h
  refine ⟨hb.1, fun inp hinp => ?_⟩
  obtain ⟨k, gs, qs, hk, hq, hreads, htg⟩ := faultVerdict_lines hr (.inl h) inp hinp
  have hbu : k.bound = .unsat := by
    have := List.all_eq_true.1 hb.2 _ (List.mem_map_of_mem (f := (·.2)) hk)
    simpa using this
  obtain ⟨a, ha, q, hq', hn, e⟩ := questions_bound hq
  exact ⟨⟨gs, qs, hq, htg⟩, a, ha, .inl (e ▸ hreads.1 hbu q hq' hn)⟩

/-- Behind a proved verdict: where `faultVerdict` reads `g` as proved from statuses that read the service's
questions, with `fits` the fit of every input within the written bounds and the initial state, no step of any run on
valid inputs within the written bounds from an initial state whose invariants hold faults with a fault `g` covers
(`proved_sound`). -/
theorem faultVerdict_proved (chk : Checked P T v) (he : v.Equivariant)
    {g : FaultTarget} {ks : List (SymInput L v (shapes v) senv.nT × Option KindStatus)}
    (hr : StatusesRead L T P v senv coded ks) (h : faultVerdict g (inputsFit L v && initFits L v) (ks.map (·.2)) = .proved) (f : Fault) (hf : g.covers f = true)
    (hinit : Step.invariants (Step.State.init v) = []) (is : List (Input v))
    (hvalid : Step.ValidRun T (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true) (x : Input v)
    (hxb : L.written.input x = true) :
    (step T v (run T v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  obtain ⟨hfits, hq⟩ := faultVerdict_proved_lines hr h
  simp only [Bool.and_eq_true] at hfits
  exact proved_sound chk he senv g f hf hinit hfits.2 hfits.1 hq is hvalid hib x hxb

/-- Behind a within-the-bounds verdict: where `faultVerdict` reads `g` as proved or within the bounds, no step of a
run on valid inputs from an initial state whose invariants hold faults with a fault `g` covers, wherever the state it
reached and the input are within the bounds and the step stays within them (`fault_sound`). -/
theorem faultVerdict_within (chk : Checked P T v) (he : v.Equivariant)
    {g : FaultTarget} {fits : Bool} {ks : List (SymInput L v (shapes v) senv.nT × Option KindStatus)}
    (hr : StatusesRead L T P v senv coded ks)
    (h : faultVerdict g fits (ks.map (·.2)) = .proved ∨ faultVerdict g fits (ks.map (·.2)) = .withinBounds) (f : Fault)
    (hf : g.covers f = true) (hinit : Step.invariants (Step.State.init v) = []) (is : List (Input v))
    (hvalid : Step.ValidRun T (Step.State.init v) is) (x : Input v)
    (hfit : StepFits L T P v (run T v (Step.State.init v) is).1 x)
    (hs : Within L (shapes v) (run T v (Step.State.init v) is).1) (hx : (inputVals L chk.callerData x).isSome)
    (hxb : L.written.input x = true) :
    (step T v (run T v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  refine fault_sound chk he senv (coded := coded) g f hf hinit is hvalid x (fun inp hinp => ?_) hs hx hxb
  obtain ⟨_, gs, qs, -, hq, -, htg⟩ := faultVerdict_lines hr h inp hinp
  obtain ⟨a, ha, -⟩ := questions_bound hq
  exact ⟨⟨gs, qs, hq, htg⟩, a, ha, .inr hfit⟩

end

end Tazuna.Smt
