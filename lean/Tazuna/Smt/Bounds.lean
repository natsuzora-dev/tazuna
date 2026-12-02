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

/-- The function that reads a bound's collection off the records: none for a machine's table of instances. -/
def _root_.Tazuna.Ir.CollectionV.fn? : CollectionV r → Option AnyClosure
  | .table _ _ f => some f.any
  | .bag _ f => some f.any
  | .list _ f => some f.any
  | .instances .. => none

/-- Whether a bound bounds collections of type `t`. -/
def _root_.Tazuna.Ir.BoundV.bounds (c : BoundV r) (t : Ty) : Bool := (Ty.same c.of.ty t).isSome

/-- The slots the written bounds give collections of type `t`, with the bound they come from: the largest of
`collections_at_most` and every `at_most` of a bound of that type, so every collection of the type fits whether a
bound names it or not. -/
def writtenSlots (b : BoundsV r) (t : Ty) : Nat × SlotSource :=
  b.bounds.foldl (fun m c => if c.bounds t then SlotSource.max (c.atMostNat, .bounds) m else m)
    (b.collectionsAtMostNat, .collectionsAtMost)

/-- The slots of each bag and table type (`writtenSlots`). Literals can give a collection more (`stepSlots`). -/
def boundSlots (b : BoundsV r) : Ty → Nat × SlotSource
  | .table k v => writtenSlots b (.table k v)
  | .bag a => writtenSlots b (.bag a)
  | _ => (0, .collectionsAtMost)

end

theorem writtenSlots_ge {r : Ty} (t : Ty) : (cs : List (BoundV r)) → (m : Nat × SlotSource) →
    m.1 ≤ (cs.foldl (fun m c => if c.bounds t then SlotSource.max (c.atMostNat, .bounds) m else m) m).1 ∧
      ∀ c ∈ cs, c.bounds t = true →
        c.atMostNat ≤ (cs.foldl (fun m c => if c.bounds t then SlotSource.max (c.atMostNat, .bounds) m else m) m).1
  | [], m => ⟨Nat.le_refl _, by simp⟩
  | c :: cs, m => by
    simp only [List.foldl_cons]
    by_cases hc : c.bounds t = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := writtenSlots_ge t cs (SlotSource.max (c.atMostNat, .bounds) m)
      rw [SlotSource.max_fst] at h1
      refine ⟨by omega, fun c' hc' ht => ?_⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · simp only at h1; omega
      · exact h2 c' hc' ht
    · simp only [hc]
      obtain ⟨h1, h2⟩ := writtenSlots_ge t cs m
      refine ⟨h1, fun c' hc' ht => ?_⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact absurd ht hc
      · exact h2 c' hc' ht

/-- Every bound fits the slots its collection's type gets from the written bounds. -/
theorem atMost_le_slots {r : Ty} (b : BoundsV r) (c : BoundV r) (hc : c ∈ b.bounds) :
    c.atMostNat ≤ (writtenSlots b c.of.ty).1 :=
  (writtenSlots_ge c.of.ty b.bounds _).2 c hc (by simp [BoundV.bounds, Ty_same_self])

end Tazuna.Smt
