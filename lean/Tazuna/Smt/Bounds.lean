import Tazuna.Semantics.Sites

/-! The slots the written bounds give a collection type: the largest `at_most` among `collections_at_most` and the
bounds of that type (`writtenSlots`), so one sort serves every collection of the type, which the type-generic built-in
encodings need, and every collection of the type fits whether a bound names it or not. The slots are capacity, not
what a verdict speaks of: the scripts assert each collection's own written bound where it is below its slots
(`Smt.Written`). -/

namespace Tazuna.Smt

open Tazuna.Ir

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

/-- The slots the written bounds give collections of type `t`: the largest of `collections_at_most` and every
`at_most` of a bound of that type. -/
def writtenSlots (b : BoundsV r) (t : Ty) : Nat :=
  b.bounds.foldl (fun m c => if c.bounds t then max c.atMostNat m else m) b.collectionsAtMostNat

/-- The slots of each bag and table type (`writtenSlots`). Literals can give a collection more (`stepSlots`). -/
def boundSlots (b : BoundsV r) : Ty → Nat
  | .table k v => writtenSlots b (.table k v)
  | .bag a => writtenSlots b (.bag a)
  | _ => 0

end

theorem writtenSlots_ge {r : Ty} (t : Ty) : (cs : List (BoundV r)) → (m : Nat) →
    m ≤ cs.foldl (fun m c => if c.bounds t then max c.atMostNat m else m) m ∧
      ∀ c ∈ cs, c.bounds t = true → c.atMostNat ≤ cs.foldl (fun m c => if c.bounds t then max c.atMostNat m else m) m
  | [], m => ⟨Nat.le_refl _, by simp⟩
  | c :: cs, m => by
    simp only [List.foldl_cons]
    by_cases hc : c.bounds t = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := writtenSlots_ge t cs (max c.atMostNat m)
      refine ⟨by omega, fun c' hc' ht => ?_⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · omega
      · exact h2 c' hc' ht
    · simp only [hc]
      obtain ⟨h1, h2⟩ := writtenSlots_ge t cs m
      refine ⟨h1, fun c' hc' ht => ?_⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact absurd ht hc
      · exact h2 c' hc' ht

/-- Every bound fits the slots its collection's type gets from the written bounds. -/
theorem atMost_le_slots {r : Ty} (b : BoundsV r) (c : BoundV r) (hc : c ∈ b.bounds) :
    c.atMostNat ≤ writtenSlots b c.of.ty :=
  (writtenSlots_ge c.of.ty b.bounds _).2 c hc (by simp [BoundV.bounds, Ty_same_self])

end Tazuna.Smt
