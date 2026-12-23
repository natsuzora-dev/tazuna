import Tazuna.Smt.Reached

namespace Tazuna.Smt

variable {T : Ir.Program}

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

theorem faultVerdict_open {g : FaultTarget} {fits : Bool} {ks : List KindStatus}
    (h : faultVerdict g fits ks = .proved ∨ faultVerdict g fits ks = .withinBounds) :
    ∀ k ∈ ks, ∀ p ∈ k.about, p.1 = g → p.2 = .unsat := by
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
  intro k hk p hp hg
  have hst : p.2 ∈ meetingStatuses g ks := List.mem_flatMap.2 ⟨k, hk, List.mem_map_of_mem (List.mem_filter.2 ⟨hp, by simp [hg]⟩)⟩
  generalize p.2 = st at hst
  cases st with
  | unsat => rfl
  | sat => exact absurd rfl (hsat _ hst)
  | undecided => exact absurd rfl (hund _ hst)
  | skipped => exact absurd rfl (hskip _ hst)

theorem faultVerdict_bounds {g : FaultTarget} {fits : Bool} {ks : List KindStatus} (h : faultVerdict g fits ks = .proved) :
    fits = true ∧ ∀ k ∈ ks, k.bound = .unsat := by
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

end Tazuna.Smt
