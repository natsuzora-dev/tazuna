import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.DeadlineStepThm

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

structure DeadlineStatus where
  bound : Status
  target : Status
deriving DecidableEq, Repr

inductive DeadlineVerdict where
  | proved
  | withinBounds
  | unproved
  | undecided
  | skipped
deriving DecidableEq, Repr

def deadlineVerdict (rs : List DeadlineStatus) (fits : Bool) (ks : List KindStatus) : DeadlineVerdict :=
  if rs.any (·.target == .sat) then .unproved
  else if rs.any (·.target == .undecided) then .undecided
  else if rs.any (·.target == .skipped) then .skipped
  else if fits && ks.all (·.bound == .unsat) && rs.all (·.bound == .unsat) then .proved
  else .withinBounds

theorem deadlineVerdict_open {rs : List DeadlineStatus} {fits : Bool} {ks : List KindStatus}
    (h : deadlineVerdict rs fits ks = .proved ∨ deadlineVerdict rs fits ks = .withinBounds) :
    ∀ r ∈ rs, r.target = .unsat := by
  unfold deadlineVerdict at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hsat hund hskip
  simp only [Bool.not_eq_true, List.any_eq_false, beq_iff_eq] at hsat hund hskip
  intro r hr
  have h2 := hund r hr
  have h1 := hsat r hr
  have h3 := hskip r hr
  cases ht : r.target <;> simp_all

theorem deadlineVerdict_bounds {rs : List DeadlineStatus} {fits : Bool} {ks : List KindStatus} (h : deadlineVerdict rs fits ks = .proved) :
    fits = true ∧ (∀ k ∈ ks, k.bound = .unsat) ∧ ∀ r ∈ rs, r.bound = .unsat := by
  unfold deadlineVerdict at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hp; simpa [and_assoc] using hp
  · cases h

end Tazuna.Smt
