import Tazuna.Semantics.Sites

/-! The bounds a script checks within. `bound(of: table_field(..), at_most:)` bounds the records in one table of the
records at any time, so a table type gets as many slots as the largest `at_most` among the bounds of that type
(`boundSlots`): every table a bound covers fits, and one sort serves every table of the type, which the type-generic
built-in encodings need. The slots are the bounds: a smaller `at_most` of a table whose type has more slots leaves its
table as many slots as the largest, so a verdict within the bounds speaks of every state whose collections fit the
slots. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The bound of the spec a type's slots come from, as a bounds line names it. -/
inductive SlotSource where
  | bounds
  | collectionsAtMost
  | longestLiteral
  | longestCapture

def SlotSource.name : SlotSource → String
  | .bounds => "bounds"
  | .collectionsAtMost => "collectionsAtMost"
  | .longestLiteral => "longestLiteral"
  | .longestCapture => "longestCapture"

/-- The larger of two slot counts with the bound it comes from, the first on a tie. -/
def SlotSource.max (a b : Nat × SlotSource) : Nat × SlotSource := if a.1 < b.1 then b else a

theorem SlotSource.max_fst (a b : Nat × SlotSource) : (SlotSource.max a b).1 = Max.max a.1 b.1 := by
  simp only [SlotSource.max]; split <;> omega

section
variable {r : Ty}

/-- The function that reads a bound's collection off the records. -/
def _root_.Tazuna.Ir.CollectionV.fn : CollectionV r → AnyClosure
  | .table _ _ f => f.any

/-- Whether a bound bounds collections of type `t`. -/
def _root_.Tazuna.Ir.BoundV.bounds (c : BoundV r) (t : Ty) : Bool := (Ty.same c.of.ty t).isSome

/-- The slots of each bag and table type with the bound they come from: a table type the largest `at_most` among its
bounds, and a bag, or a table no bound covers, `collections_at_most`. Literals can give a collection more
(`listSlots`). -/
def boundSlots (b : BoundsV r) : Ty → Nat × SlotSource
  | .table k v => match b.bounds.filter (·.bounds (.table k v)) with
    | [] => (b.collectionsAtMostNat, .collectionsAtMost)
    | cs => (cs.foldl (fun m c => max m c.atMostNat) 0, .bounds)
  | .bag _ => (b.collectionsAtMostNat, .collectionsAtMost)
  | _ => (0, .collectionsAtMost)

end

theorem foldl_max_ge {α : Type} (g : α → Nat) : (xs : List α) → (m : Nat) →
    m ≤ xs.foldl (fun m c => max m (g c)) m ∧ ∀ c ∈ xs, g c ≤ xs.foldl (fun m c => max m (g c)) m
  | [], m => ⟨Nat.le_refl m, by simp⟩
  | c :: xs, m => by
    obtain ⟨h1, h2⟩ := foldl_max_ge g xs (max m (g c))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 c' hc'

/-- Every table a bound covers fits its type's slots. -/
theorem atMost_le_slots {r : Ty} (b : BoundsV r) (c : BoundV r) (hc : c ∈ b.bounds) :
    c.atMostNat ≤ (boundSlots b c.of.ty).1 := by
  obtain ⟨⟨k, w, f⟩, n⟩ := c
  have hm : ⟨.table k w f, n⟩ ∈ b.bounds.filter (·.bounds (.table k w)) :=
    List.mem_filter.2 ⟨hc, by simp [BoundV.bounds, CollectionV.ty, Ty_same_self]⟩
  simp only [boundSlots, CollectionV.ty]
  split
  · rename_i h; rw [h] at hm; nomatch hm
  · exact (foldl_max_ge (fun c : BoundV r => c.atMostNat) _ 0).2 _ hm

end Tazuna.Smt
