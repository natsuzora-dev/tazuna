import Tazuna.Smt.Sorts
import Tazuna.Smt.Unroll

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

section
variable {L : Layout T} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

theorem placeCases_at : (cs : List (StepCase v n)) → (b : Nat) →
    (placeCases lf cs b).2 = b + ((placeCases lf cs b).1.flatMap SymInput.tys).length ∧
    ∀ x ∈ (placeCases lf cs b).1, x.toStepCase ∈ cs ∧ ∃ j, x.base = b + j ∧
      ∀ i (h : i < x.tys.length), ((placeCases lf cs b).1.flatMap SymInput.tys)[j + i]? = some x.tys[i]
  | [], b => ⟨rfl, fun _ h => by cases h⟩
  | c :: cs, b => by
    obtain ⟨he, hx⟩ := placeCases_at cs (b + (c.kind.tys lf).length)
    simp only [placeCases, List.flatMap_cons, List.length_append, List.mem_cons] at he hx ⊢
    refine ⟨by rw [he, SymInput.tys, Nat.add_assoc], fun x hm => ?_⟩
    rcases hm with rfl | hm
    · refine ⟨.inl rfl, 0, rfl, fun i h => ?_⟩
      rw [Nat.zero_add, List.getElem?_append_left h]
      exact List.getElem?_eq_getElem h
    · obtain ⟨hc, j, ht, hi⟩ := hx _ hm
      refine ⟨.inr hc, (c.kind.tys lf).length + j, by rw [ht, Nat.add_assoc], fun i h => ?_⟩
      rw [Nat.add_assoc, SymInput.tys, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hi i h

end

end Tazuna.Smt
