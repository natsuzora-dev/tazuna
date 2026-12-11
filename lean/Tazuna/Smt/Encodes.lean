import Tazuna.Smt.Boundary
import Tazuna.Smt.DeadlineStepThm
import Tazuna.Smt.Cube

namespace Tazuna.Smt

open Tazuna.Ir

/-- Where an encoding that prove or search builds has no terms: an input kind's step, a deadline's questions at an
input kind, or search's run of the scope's steps (at an input kind, or from the
initial state). -/
inductive GapAt (L : Layout) (v : ServiceV) (n : Nat) where
  | step (inp : SymInput L v (shapes v) n)
  | deadline (deadline : String) (inp : SymInput L v (shapes v) n)
  | run (inp : Option (SymInput L v (shapes v) n))

section
variable (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L P v (shapes v)) (coded : StateCoded L v)
  (steps : Nat)

/-- Every encoding of the service that prove and search build has terms: each input kind's step (prove's questions,
and search's dead kinds), each deadline's questions at each kind prove asks, and search's run of `steps` steps, which holds every shorter run (`Encodes.runAt`) and every cube of
one (`extendBase_gaps`, `breakAfter_gaps`). -/
structure Encodes : Prop where
  asks : ∀ inp ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L P v senv coded inp = .ok a
  deadlines : ∀ deadline ∈ v.deadlines, ∀ inp ∈ proveInputs (L := L) v (shapes v) senv.nT (stateWidth v), ∀ a,
    stepAsk L P v senv coded inp = .ok a → ∃ p, deadlineQuestions L senv deadline inp a = .ok p
  run : ∃ B, unrollBase L P v senv (List.replicate steps none) = .ok B ∧ B.gaps = []

def kindGaps (inp : SymInput L v (shapes v) senv.nT) : List (GapAt L v senv.nT × EncodeGap) :=
  match stepAsk L P v senv coded inp with
  | .error r => [(.step inp, r)]
  | .ok a =>
    if inp.atFirst then
      v.deadlines.filterMap fun deadline => match deadlineQuestions L senv deadline inp a with
        | .error r => some (.deadline deadline.name inp, r)
        | .ok _ => none
    else []

def runGaps : List (GapAt L v senv.nT × EncodeGap) :=
  match unrollBase L P v senv (List.replicate steps none) with
  | .error r => [(.run none, r)]
  | .ok B => B.gaps.map fun (inp, r) => (.run (some inp), r)

/-- The encodings of `Encodes` that have no terms, each with where it is: none exactly where `Encodes` holds
(`encodes_of_gaps`). -/
def gaps : List (GapAt L v senv.nT × EncodeGap) :=
  (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded) ++
    runGaps L P v senv steps

theorem encodes_of_gaps (h : gaps L P v senv coded steps = []) : Encodes L P v senv coded steps := by
  simp only [gaps, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨hk, hr⟩ := h
  refine ⟨fun inp hinp => ?_, fun deadline hdeadline inp hinp a ha => ?_, ?_⟩
  · have := hk inp hinp
    unfold kindGaps at this
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · have := hk inp (proveInputs_sub hinp)
    unfold kindGaps at this
    rw [ha] at this
    simp only [(Bool.and_eq_true_iff.1 (List.mem_filter.1 hinp).2).1, ite_true, List.filterMap_eq_nil_iff] at this
    have := this deadline hdeadline
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · unfold runGaps at hr
    split at hr
    · cases hr
    · exact ⟨_, by assumption, List.map_eq_nil_iff.1 hr⟩

end

/-- The value of an encoding that `Encodes` shows has one. -/
def okOf {ε α : Type} (x : Except ε α) (h : ∃ a, x = .ok a) : {a // x = .ok a} :=
  match x, h with
  | .ok a, _ => ⟨a, rfl⟩
  | .error _, h => absurd h (by rintro ⟨_, ⟨⟩⟩)

section
variable {L : Layout} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L P v (shapes v)} {coded : StateCoded L v}
  {steps : Nat}

theorem unrollBase_prefix {fs1 fs2 : List (Option (PickKind v))} {B : UnrollBase L v senv.nT}
    (h : unrollBase L P v senv (fs1 ++ fs2) = .ok B) (hg : B.gaps = []) :
    ∃ B1, unrollBase L P v senv fs1 = .ok B1 ∧ B1.gaps = [] := by
  simp only [unrollBase] at h ⊢
  obtain ⟨B0, h0, h⟩ := bind_ok.1 h
  rw [h0]
  simp only [bind, Except.bind]
  simp only [extendBase] at h ⊢
  obtain ⟨vars, hvars, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [unrollSteps_append, UnrollPart.append, List.mapM_append] at hvars
  simp only [List.append_eq_nil_iff] at hg
  rw [unrollSteps_append] at hg
  simp only [UnrollPart.append, List.append_eq_nil_iff] at hg
  generalize e : (unrollSteps L P v senv B0.last (B0.steps.flatMap (·.shows)) B0.steps.length B0.tys.length fs1).tys.mapM
    (fun ty => need (lacks ty) (L.sort? ty)) = r at hvars
  cases r with
  | error _ => cases hvars
  | ok vs =>
    refine ⟨_, rfl, ?_⟩
    simp only [hg.1, hg.2.1, List.append_nil]

/-- Search's run of every length up to the scope's steps encodes with no gap where its longest does. -/
theorem Encodes.runAt (h : Encodes L P v senv coded steps) {d : Nat} (hd : d ≤ steps) :
    ∃ B, unrollBase L P v senv (List.replicate d none) = .ok B ∧ B.gaps = [] := by
  obtain ⟨B, hB, hg⟩ := h.run
  rw [show steps = d + (steps - d) by omega, ← List.replicate_append_replicate] at hB
  exact unrollBase_prefix hB hg

/-- Search's run of every length up to the scope's steps has no gap. -/
theorem Encodes.gaps_at (h : Encodes L P v senv coded steps) {d : Nat} (hd : d ≤ steps) {B : UnrollBase L v senv.nT}
    (hB : unrollBase L P v senv (List.replicate d none) = .ok B) : B.gaps = [] := by
  obtain ⟨B', hB', hg⟩ := h.runAt hd
  rw [hB] at hB'
  cases hB'
  exact hg

end

end Tazuna.Smt
