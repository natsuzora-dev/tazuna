import Tazuna.Semantics.Sites

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {r : Ty}

def _root_.Tazuna.Ir.CollectionV.fn? : CollectionV r → Option AnyClosure
  | .table _ _ f => some f.any
  | .bag _ f => some f.any
  | .list _ f => some f.any
  | .instances .. => none

def _root_.Tazuna.Ir.BoundV.bounds (c : BoundV r) (t : Ty) : Bool := (Ty.same c.of.ty t).isSome

def writtenSlots (b : BoundsV r) (t : Ty) : Nat :=
  b.except.foldl (fun m c => if c.bounds t then max c.maxItemsNat m else m) b.maxItemsNat

def boundSlots (b : BoundsV r) : Ty → Nat
  | .table k v => writtenSlots b (.table k v)
  | .bag a => writtenSlots b (.bag a)
  | .int | .str | .bool | .list _ | .tuple _ | .fn .. | .adt .. | .param _ | .point _ | .span | .id | .dsl .. => 0

end

theorem writtenSlots_ge {r : Ty} (t : Ty) : (cs : List (BoundV r)) → (m : Nat) →
    m ≤ cs.foldl (fun m c => if c.bounds t then max c.maxItemsNat m else m) m ∧
      ∀ c ∈ cs, c.bounds t = true → c.maxItemsNat ≤ cs.foldl (fun m c => if c.bounds t then max c.maxItemsNat m else m) m
  | [], m => ⟨Nat.le_refl _, by simp⟩
  | c :: cs, m => by
    simp only [List.foldl_cons]
    by_cases hc : c.bounds t = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := writtenSlots_ge t cs (max c.maxItemsNat m)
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

theorem maxItems_le_slots {r : Ty} (b : BoundsV r) (c : BoundV r) (hc : c ∈ b.except) :
    c.maxItemsNat ≤ writtenSlots b c.of.ty :=
  (writtenSlots_ge c.of.ty b.except _).2 c hc (by simp [BoundV.bounds, Ty_same_self])

end Tazuna.Smt
