import Tazuna.Smt.Sorts
import Tazuna.Smt.Unroll

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

theorem unrollKinds_terms {ans : Bool} :
    ∀ p ∈ unrollKinds (L := L) v lf n ans, ∀ c, (p.2 c).tys.length = p.1 ∧
      (p.2 c).terms = (List.range p.1).map (c + ·) := by
  intro p hp c
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, -, j, -, rfl⟩ := hp
      exact ⟨rfl, rfl⟩
    · cases hp
  · exact ⟨rfl, rfl⟩
  · rcases hp with rfl | ⟨j, -, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem unrollKinds_isStructureFree (hc : v.caller.isStructureFree T = true) {ans : Bool} {p : Nat × (Nat → SymInput L v lf n)}
    (hp : p ∈ unrollKinds v lf n ans) (c : Nat) : ∀ t ∈ (p.2 c).tys, t.isStructureFree T = true := by
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact hc
    · exact CommandEntry.payload_isStructureFree _
  · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact hc
    · exact QueryEntry.payload_isStructureFree _
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, hk, j, -, rfl⟩ := hp
      simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl)
      · rfl
      · exact lf.shapes[k].response_isStructureFree
    · cases hp
  · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t rfl; exact SubscriptionV.event_isStructureFree _
  · rcases hp with rfl | ⟨j, -, rfl⟩
    · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro t rfl; rfl
    · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro t rfl; exact MachineV.key_isStructureFree _

theorem unrollKinds_within {ans : Bool} {p : Nat × (Nat → SymInput L v lf n)}
    (hp : p ∈ unrollKinds v lf n ans) (c : Nat) : ∀ t ∈ (p.2 c).tys, t.within T.size = true := by
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact lf.tys.caller
    · exact lf.command_within (List.get_mem _ _)
  · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact lf.tys.caller
    · exact lf.query_within (List.get_mem _ _)
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, hk, j, -, rfl⟩ := hp
      simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl)
      · rfl
      · exact (lf.shapesWithin _ (List.getElem_mem _)).2
    · cases hp
  · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t rfl; exact lf.tys.subscriptions _ (List.get_mem _ _)
  · rcases hp with rfl | ⟨j, -, rfl⟩
    · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro t rfl; rfl
    · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro t rfl; exact (lf.tys.machines _ (List.get_mem _ _)).1

theorem placeKinds_at : (ks : List (Nat × (Nat → SymInput L v lf n))) → (b : Nat) →
    (∀ p ∈ ks, ∀ c, (p.2 c).tys.length = p.1 ∧ (p.2 c).terms = (List.range p.1).map (c + ·)) →
    (placeKinds ks b).2 = b + ((placeKinds ks b).1.flatMap SymInput.tys).length ∧
    ∀ x ∈ (placeKinds ks b).1, (∃ p ∈ ks, ∃ c, x = p.2 c) ∧ ∃ j,
      x.terms = (List.range x.tys.length).map (b + j + ·) ∧
      ∀ i (h : i < x.tys.length), ((placeKinds ks b).1.flatMap SymInput.tys)[j + i]? = some x.tys[i]
  | [], b, _ => ⟨rfl, fun _ h => by cases h⟩
  | (w, f) :: ks, b, hk => by
    have hf := hk (w, f) (by simp) b
    obtain ⟨he, hx⟩ := placeKinds_at ks (b + w) fun p hp => hk p (by simp [hp])
    simp only [placeKinds, List.flatMap_cons, List.length_append, List.mem_cons] at he hx ⊢
    refine ⟨by rw [he, hf.1]; omega, fun x hm => ?_⟩
    rcases hm with rfl | hm
    · refine ⟨⟨(w, f), by simp, b, rfl⟩, 0, by rw [hf.2, hf.1]; simp, fun i h => ?_⟩
      rw [Nat.zero_add, List.getElem?_append_left h]
      exact List.getElem?_eq_getElem h
    · obtain ⟨⟨p, hp, c, rfl⟩, j, ht, hi⟩ := hx _ hm
      refine ⟨⟨p, by simp [hp], c, rfl⟩, w + j, by rw [ht]; simp [Nat.add_assoc], fun i h => ?_⟩
      rw [List.getElem?_append_right (by rw [hf.1]; omega), hf.1, show w + j + i - w = j + i by omega]
      exact hi i h

end

end Tazuna.Smt
