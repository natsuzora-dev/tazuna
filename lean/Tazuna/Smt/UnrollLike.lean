import Tazuna.Smt.Unroll
import Tazuna.Smt.StepLike

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}

theorem SymInput.tys_same {n : Nat} {inp inp' : SymInput L v lf n}
    (hs : inp.Same inp') : inp.tys = inp'.tys := by
  cases inp <;> cases inp' <;> simp only [SymInput.Same] at hs
  case response.response => obtain ⟨rfl, rfl⟩ := hs; rfl
  case clock.clock => rfl
  all_goals subst hs; rfl

theorem PickKind.inputs_same {n : Nat} {r : Bool} {k : PickKind v}
    {f : Nat → SymInput L v lf n} (hf : f ∈ k.inputs lf n r) (b b' : Nat) : (f b).Same (f b') := by
  cases k <;> simp only [PickKind.inputs, List.mem_singleton] at hf
  case response =>
    split at hf
    · obtain ⟨_, -, hf⟩ := List.mem_flatMap.1 hf
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨rfl, rfl⟩
    · cases hf
  case timer =>
    split at hf
    · rw [List.mem_singleton] at hf; subst hf; exact rfl
    · cases hf
  all_goals subst hf; first | exact rfl | trivial

theorem PickKind.inputs_mono {n : Nat} {r : Bool} {k : PickKind v}
    {f : Nat → SymInput L v lf n} (hf : f ∈ k.inputs lf n r) : f ∈ k.inputs lf n true := by
  cases k <;> simp only [PickKind.inputs] at hf ⊢
  case response =>
    split at hf
    · simpa using hf
    · cases hf
  all_goals exact hf

end

end Tazuna.Smt
