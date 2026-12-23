import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.DeadlineStepThm

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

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

section
variable {L : Layout} {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T} {lf : LayoutFacts v}
    {senv : ServiceEnv L P v lf}
  {deadline : DeadlineV T Nat v.data v.event} {coded : StateCoded L lf}

def DeadlineStatus.Reads (L : Layout) (P : List (AnySite T)) {W : NodeRef → Prop} [Runnable v] (chk : Checked P W v)
    (senv : ServiceEnv L P v lf)
    (coded : StateCoded L lf)
    (deadline : DeadlineV T Nat v.data v.event) (inp : SymInput L v lf senv.nT) (r : DeadlineStatus) : Prop :=
  (r.target = .unsat → DeadlineObligation L P chk senv coded deadline inp) ∧
    (r.bound = .unsat → DeadlineBoundUnsat L P chk senv coded deadline inp)

def DeadlineStatusesRead (L : Layout) (P : List (AnySite T)) {W : NodeRef → Prop} (v : ServiceV T) [Runnable v]
    (chk : Checked P W v) {lf : LayoutFacts v}
    (senv : ServiceEnv L P v lf) (coded : StateCoded L lf) (deadline : DeadlineV T Nat v.data v.event)
    (rs : List (SymInput L v lf senv.nT × DeadlineStatus)) : Prop :=
  rs.map (·.1) = proveInputs v lf senv.nT (stateWidth v) ∧ ∀ p ∈ rs, p.2.Reads L P chk senv coded deadline p.1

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

theorem deadlineVerdict_obligations [Runnable v] {chk : Checked P W v}
    {rs : List (SymInput L v lf senv.nT × DeadlineStatus)} {fits : Bool}
    {ks : List KindStatus} (hr : DeadlineStatusesRead L P v chk senv coded deadline rs)
    (h : deadlineVerdict (rs.map (·.2)) fits ks = .proved ∨ deadlineVerdict (rs.map (·.2)) fits ks = .withinBounds) :
    ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), DeadlineObligation L P chk senv coded deadline inp := by
  have hall := deadlineVerdict_open h
  intro inp hinp
  rw [← hr.1] at hinp
  obtain ⟨⟨inp', r⟩, hp, rfl⟩ := List.mem_map.1 hinp
  exact (hr.2 _ hp).1 (hall r (List.mem_map_of_mem hp))

theorem deadlineVerdict_proved_obligations [Runnable v] {chk : Checked P W v}
    {rs : List (SymInput L v lf senv.nT × DeadlineStatus)} {fits : Bool}
    {ks : List (SymInput L v lf senv.nT × KindStatus)} (hk : StatusesRead L P v chk senv coded ks)
    (hr : DeadlineStatusesRead L P v chk senv coded deadline rs) (h : deadlineVerdict (rs.map (·.2)) fits (ks.map
    (·.2)) = .proved) :
    fits = true ∧ (∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), BoundObligation L P v chk senv coded False inp) ∧
      ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), DeadlineBoundUnsat L P chk senv coded deadline inp := by
  have hb : fits = true ∧ (ks.map (·.2)).all (·.bound == .unsat) = true ∧
      (rs.map (·.2)).all (·.bound == .unsat) = true := by
    unfold deadlineVerdict at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i hp; simp only [Bool.and_eq_true] at hp; exact ⟨hp.1.1, hp.1.2, hp.2⟩
    · cases h
  refine ⟨hb.1, fun inp hinp => ?_, fun inp hinp => ?_⟩
  · rw [← hk.1] at hinp
    obtain ⟨⟨inp', k⟩, hp, rfl⟩ := List.mem_map.1 hinp
    have hbu : k.bound = .unsat := by simpa using List.all_eq_true.1 hb.2.1 _ (List.mem_map_of_mem (f := (·.2)) hp)
    obtain ⟨gs, qs, hq, hreads⟩ := hk.2 _ hp
    obtain ⟨q, hq', hn, e⟩ := questions_bound hq
    exact .inl (e ▸ hreads.1 hbu q hq' hn)
  · rw [← hr.1] at hinp
    obtain ⟨⟨inp', r⟩, hp, rfl⟩ := List.mem_map.1 hinp
    have hbu : r.bound = .unsat := by simpa using List.all_eq_true.1 hb.2.2 _ (List.mem_map_of_mem (f := (·.2)) hp)
    exact (hr.2 _ hp).2 hbu

theorem deadlineVerdict_proved [Runnable v] (chk : Checked P W v) (he : v.Equivariant)
    {deadline : DeadlineV T Nat v.data v.event}
    {rs : List (SymInput L v lf senv.nT × DeadlineStatus)}
    {ks : List (SymInput L v lf senv.nT × KindStatus)} (hk : StatusesRead L P v chk senv coded ks)
    (hr : DeadlineStatusesRead L P v chk senv coded deadline rs)
    (h0 : initFits L lf = true) (h : deadlineVerdict (rs.map (·.2)) (inputsFit L lf) (ks.map (·.2)) = .proved)
    (hinit : Step.invariants (Step.State.init v) = []) (xs : List (Input v))
    (hvalid : Step.ValidRun (Step.State.init v) xs) (hib : ∀ y ∈ xs, L.written.input y = true) :
    ¬ deadline.Violated ((run v (Step.State.init v) xs).2.map Stepped.moment) := by
  obtain ⟨hfits, hb, hrb⟩ := deadlineVerdict_proved_obligations hk hr h
  exact deadline_holds chk he senv (deadlineVerdict_obligations hr (.inl h)) hrb hb hinit h0 hfits xs hvalid hib

theorem deadlineVerdict_within [Runnable v] (chk : Checked P W v) (he : v.Equivariant)
    {deadline : DeadlineV T Nat v.data v.event}
    {rs : List (SymInput L v lf senv.nT × DeadlineStatus)} {fits : Bool} {ks : List KindStatus}
    (hr : DeadlineStatusesRead L P v chk senv coded deadline rs)
    (h : deadlineVerdict (rs.map (·.2)) fits ks = .proved ∨ deadlineVerdict (rs.map (·.2)) fits ks = .withinBounds)
    (hinit : Step.invariants (Step.State.init v) = []) (xs : List (Input v))
    (hvalid : Step.ValidRun (Step.State.init v) xs)
    (hscope : Step.EachStep (DeadlineScope L P chk senv coded chk.callerStructureFree deadline) (Step.State.init v) xs) :
    ¬ deadline.Violated ((run v (Step.State.init v) xs).2.map Stepped.moment) :=
  deadline_scoped chk he senv (deadlineVerdict_obligations hr h) hinit xs hvalid hscope

end

end Tazuna.Smt
