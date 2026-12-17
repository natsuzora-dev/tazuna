import Tazuna.Smt.Boundary
import Tazuna.Smt.DeadlineStepThm
import Tazuna.Smt.Cube

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
  (steps : Nat)

/-- Search's run of `steps` steps has terms; it holds every shorter run (`Encodes.runAt`) and every cube of one
(`extendBase_gaps`, `breakAfter_gaps`). -/
structure Encodes : Prop where
  run : ∃ B, unrollBase L P v senv (List.replicate steps none) = .ok B

/-- The gap of search's run of `steps` steps, if it has one: none exactly where `Encodes` holds (`encodes_of_gaps`). -/
def gaps : List EncodeGap :=
  match unrollBase L P v senv (List.replicate steps none) with
  | .error r => [r]
  | .ok _ => []

/-- Whether search's run of the service has no gap (`runGaps_free`): it has one only at the selector's sort or a
kind's sorts. -/
def runFree : Bool :=
  (L.sort? .int).isSome && (PickKind.all v).all fun k =>
    (k.inputs (L := L) lf senv.nT true).all fun f => (f 0).tys.all (L.sort? · |>.isSome)

/-- `gaps`, without unrolling the run where `runFree` shows it has none (`gapsFast_eq`). -/
def gapsFast : List EncodeGap :=
  if runFree L P v senv then [] else gaps L P v senv steps

theorem encodes_of_gaps (h : gaps L P v senv steps = []) : Encodes L P v senv steps := by
  unfold gaps at h
  split at h
  · cases h
  · exact ⟨⟨_, by assumption⟩⟩

end

def okOf {ε α : Type} (x : Except ε α) (h : ∃ a, x = .ok a) : {a // x = .ok a} :=
  match x, h with
  | .ok a, _ => ⟨a, rfl⟩
  | .error _, h => absurd h (by rintro ⟨_, ⟨⟩⟩)

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}
  {steps : Nat}

theorem unrollBase_prefix {fs1 fs2 : List (Option (PickKind v))} {B : UnrollBase L v lf senv.nT}
    (h : unrollBase L P v senv (fs1 ++ fs2) = .ok B) : ∃ B1, unrollBase L P v senv fs1 = .ok B1 := by
  simp only [unrollBase, extendBase] at h ⊢
  generalize initBase L P v senv = B0 at *
  obtain ⟨vars, hvars, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [unrollSteps_append, UnrollPart.append, List.mapM_append] at hvars
  generalize e : (unrollSteps L P v senv B0.last (B0.steps.flatMap (·.shows)) B0.steps.length B0.tys.length fs1).tys.mapM
    (fun ty => need (lacks T ty) (L.sort? ty)) = r at hvars
  cases r with
  | error _ => cases hvars
  | ok vs => exact ⟨_, rfl⟩

theorem Encodes.runAt (h : Encodes L P v senv steps) {d : Nat} (hd : d ≤ steps) :
    ∃ B, unrollBase L P v senv (List.replicate d none) = .ok B := by
  obtain ⟨B, hB⟩ := h.run
  rw [show steps = d + (steps - d) by omega, ← List.replicate_append_replicate] at hB
  exact unrollBase_prefix hB

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}
  {steps : Nat}

theorem mapM_need_ok {α : Type} {w : Ty → EncodeGap} {f : Ty → Option α} :
    (tys : List Ty) → (∀ t ∈ tys, (f t).isSome) → ∃ xs, tys.mapM (fun t => need (w t) (f t)) = .ok xs
  | [], _ => ⟨[], rfl⟩
  | t :: tys, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h t List.mem_cons_self)
    obtain ⟨xs, hxs⟩ := mapM_need_ok (w := w) tys fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨x :: xs, ?_⟩
    rw [List.mapM_cons, hxs, hx]
    rfl

/-- Under `runFree`, search's run has no gap: its constants are the selector and the input kinds' terms, whose sorts
`runFree` checks. -/
theorem runGaps_free (hr : runFree L P v senv = true) : gaps L P v senv steps = [] := by
  simp only [runFree, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨hi, hr⟩ := hr
  have hs := unrollSteps_tys_all (senv := senv) (Q := fun t => (L.sort? t).isSome = true) hi
    (fun _ p hp c t ht => by
      obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hp
      rw [SymInput.tys_same (PickKind.inputs_same hf c 0)] at ht
      exact hr k hk f (PickKind.inputs_mono hf) t ht)
    (List.replicate steps none) senv.init.1 [] 0 0
  obtain ⟨vars, hvars⟩ := mapM_need_ok (w := lacks T) _ hs
  unfold gaps unrollBase
  simp only [extendBase, initBase, List.flatMap_nil, List.length_nil]
  rw [hvars]
  rfl

/-- `gaps` is `gapsFast`: the run has none where `gapsFast` leaves it out (`runGaps_free`). -/
theorem gapsFast_eq : gapsFast L P v senv steps = gaps L P v senv steps := by
  unfold gapsFast
  split
  · rename_i h
    rw [runGaps_free h]
  · rfl

end

end Tazuna.Smt
