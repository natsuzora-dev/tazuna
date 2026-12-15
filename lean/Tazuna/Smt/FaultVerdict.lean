import Tazuna.Smt.Reached

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

inductive Status where
  | unsat
  | sat
  | undecided
  | skipped
deriving DecidableEq, Repr

structure KindStatus where
  bound : Status
  about : List (FaultTarget × Status)

inductive FaultVerdict where
  | proved
  | withinBounds
  | unproved
  | undecided
  | skipped
deriving DecidableEq, Repr

def meetingStatuses (g : FaultTarget) (ks : List KindStatus) : List Status :=
  ks.flatMap fun k => (k.about.filter (·.1 == g)).map (·.2)

def faultVerdict (g : FaultTarget) (fits : Bool) (ks : List KindStatus) : FaultVerdict :=
  let ss := meetingStatuses g ks
  if ss.contains .sat then .unproved
  else if ss.contains .undecided then .undecided
  else if ss.contains .skipped then .skipped
  else if fits && ks.all (·.bound == .unsat) then .proved
  else .withinBounds

section
variable {v : ServiceV T} {shs : List (PendingShape T v.event)} {n : Nat}

def KindStatus.Reads (L : Layout) (k : KindStatus) (qs : List (Question L v shs n)) : Prop :=
  (k.bound = .unsat → ∀ q ∈ qs, q.target = none → Unsat L q.ask) ∧
    ∀ q ∈ qs, ∀ g, q.target = some g → ∃ st, (g, st) ∈ k.about ∧ (st = .unsat → Unsat L q.ask ∨ q.goalFalse = true)

end

def StatusesRead (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (senv : ServiceEnv L P v (shapes v))
    (coded : StateCoded L v) (ks : List (SymInput L v (shapes v) senv.nT × KindStatus)) : Prop :=
  ks.map (·.1) = proveInputs v (shapes v) senv.nT (stateWidth v) ∧
    ∀ p ∈ ks, ∃ gs qs, questions L P v senv coded p.1 = .ok (gs, qs) ∧ p.2.Reads L qs

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {senv : ServiceEnv L P v (shapes v)}
  {coded : StateCoded L v}

theorem faultVerdict_open {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .proved ∨ faultVerdict g fits ks = .withinBounds) :
    ∀ st ∈ meetingStatuses g ks, st = .unsat := by
  unfold faultVerdict at h
  simp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hsat hund hskip
  simp only [Bool.not_eq_true, List.any_eq_false, List.contains_eq_any_beq, beq_iff_eq] at hsat hund hskip
  intro st hst
  cases st with
  | unsat => rfl
  | sat => exact absurd rfl (hsat _ hst)
  | undecided => exact absurd rfl (hund _ hst)
  | skipped => exact absurd rfl (hskip _ hst)

theorem faultVerdict_obligations {g : FaultTarget} {fits : Bool}
    {ks : List (SymInput L v (shapes v) senv.nT × KindStatus)} (hr : StatusesRead L P v senv coded ks)
    (h : faultVerdict g fits (ks.map (·.2)) = .proved ∨ faultVerdict g fits (ks.map (·.2)) = .withinBounds) :
    ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), ∃ k gs qs, (inp, k) ∈ ks ∧
      questions L P v senv coded inp = .ok (gs, qs) ∧ k.Reads L qs ∧
      ∀ q ∈ qs, (∃ g', q.target = some g' ∧ g' = g) → Unsat L q.ask ∨ q.goalFalse = true := by
  have hall := faultVerdict_open h
  intro inp hinp
  rw [← hr.1] at hinp
  obtain ⟨⟨inp', k⟩, hp, rfl⟩ := List.mem_map.1 hinp
  obtain ⟨gs, qs, hq, hreads⟩ := hr.2 _ hp
  refine ⟨k, gs, qs, hp, hq, hreads, fun q hq' ⟨g', hg', hm⟩ => ?_⟩
  obtain ⟨st, hst, hun⟩ := hreads.2 q hq' g' hg'
  refine hun (hall st ?_)
  exact List.mem_flatMap.2 ⟨k, List.mem_map_of_mem hp,
    List.mem_map.2 ⟨(g', st), List.mem_filter.2 ⟨hst, by simp [hm]⟩, rfl⟩⟩

theorem faultVerdict_proved_obligations {g : FaultTarget} {fits : Bool}
    {ks : List (SymInput L v (shapes v) senv.nT × KindStatus)} (hr : StatusesRead L P v senv coded ks)
    (h : faultVerdict g fits (ks.map (·.2)) = .proved) :
    fits = true ∧ ∀ inp ∈ proveInputs v (shapes v) senv.nT
    (stateWidth v), FaultObligation L P v senv coded g False inp := by
  have hb : fits = true ∧ (ks.map (·.2)).all (·.bound == .unsat) = true := by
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
  obtain ⟨k, gs, qs, hk, hq, hreads, htg⟩ := faultVerdict_obligations hr (.inl h) inp hinp
  have hbu : k.bound = .unsat := by
    have := List.all_eq_true.1 hb.2 _ (List.mem_map_of_mem (f := (·.2)) hk)
    simpa using this
  obtain ⟨a, ha, q, hq', hn, e⟩ := questions_bound hq
  exact ⟨⟨gs, qs, hq, htg⟩, a, ha, .inl (e ▸ hreads.1 hbu q hq' hn)⟩

theorem faultVerdict_proved [Runnable v] (chk : Checked P v) (he : v.Equivariant)
    {g : FaultTarget} {ks : List (SymInput L v (shapes v) senv.nT × KindStatus)}
    (hr : StatusesRead L P v senv coded ks) (h0 : initFits L v = true)
    (h : faultVerdict g (inputsFit L v) (ks.map (·.2)) = .proved) (f : Fault) (hf : g.covers f = true)
    (hinit : Step.invariants (Step.State.init v) = []) (is : List (Input v))
    (hvalid : Step.ValidRun (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true) (x : Input v)
    (hxb : L.written.input x = true) :
    (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  obtain ⟨hfits, hq⟩ := faultVerdict_proved_obligations hr h
  exact proved_sound chk he senv g f hf hinit h0 hfits hq is hvalid hib x hxb

theorem faultVerdict_within [Runnable v] (chk : Checked P v) (he : v.Equivariant)
    {g : FaultTarget} {fits : Bool} {ks : List (SymInput L v (shapes v) senv.nT × KindStatus)}
    (hr : StatusesRead L P v senv coded ks)
    (h : faultVerdict g fits (ks.map (·.2)) = .proved ∨ faultVerdict g fits (ks.map (·.2)) = .withinBounds) (f : Fault)
    (hf : g.covers f = true) (hinit : Step.invariants (Step.State.init v) = []) (is : List (Input v))
    (hvalid : Step.ValidRun (Step.State.init v) is) (x : Input v)
    (hfit : StepFits L P v (run v (Step.State.init v) is).1 x)
    (hs : Within L (shapes v) (run v (Step.State.init v) is).1) (hx : (inputVals L chk.callerStructureFree x).isSome)
    (hxb : L.written.input x = true) :
    (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  refine fault_sound chk he senv (coded := coded) g f hf hinit is hvalid x (fun inp hinp => ?_) hs hx hxb
  obtain ⟨_, gs, qs, -, hq, -, htg⟩ := faultVerdict_obligations hr h inp hinp
  obtain ⟨a, ha, -⟩ := questions_bound hq
  exact ⟨⟨gs, qs, hq, htg⟩, a, ha, .inr hfit⟩

end

end Tazuna.Smt
