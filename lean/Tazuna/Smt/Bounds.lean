import Tazuna.Semantics.Sites

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

theorem eq_of_same {a b : Ty} (h : (Ty.same a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e

theorem ty_same_iff (a b : Ty) : (Ty.same a b).isSome = true ↔ a = b :=
  ⟨eq_of_same, fun h => h ▸ Ty_same_self a⟩

section
variable {d : Ty}

def _root_.Tazuna.Ir.BoundV.bounds (c : BoundV T Nat d) (t : Ty) : Bool := (Ty.same c.of.ty t).isSome

def writtenSlots (b : BoundsV T Nat d) (t : Ty) : Nat :=
  b.except.foldl (fun m c => if c.bounds t then max c.maxItems m else m) b.maxItems

def boundSlots (b : BoundsV T Nat d) : Ty → Nat
  | .table k v => writtenSlots b (.table k v)
  | .bag a => writtenSlots b (.bag a)
  | .int | .str | .bool | .list _ | .tuple _ | .fn .. | .adt .. | .param _ | .point _ | .span | .id | .dsl .. => 0

end

theorem writtenSlots_ge {d : Ty} (t : Ty) : (cs : List (BoundV T Nat d)) → (m : Nat) →
    m ≤ cs.foldl (fun m c => if c.bounds t then max c.maxItems m else m) m ∧
      ∀ c ∈ cs, c.bounds t = true → c.maxItems ≤ cs.foldl (fun m c => if c.bounds t then max c.maxItems m else m) m
  | [], m => ⟨Nat.le_refl _, by simp⟩
  | c :: cs, m => by
    simp only [List.foldl_cons]
    by_cases hc : c.bounds t = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := writtenSlots_ge t cs (max c.maxItems m)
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

theorem maxItems_le_slots {d : Ty} (b : BoundsV T Nat d) (c : BoundV T Nat d) (hc : c ∈ b.except) :
    c.maxItems ≤ writtenSlots b c.of.ty :=
  (writtenSlots_ge c.of.ty b.except _).2 c hc (by simp [BoundV.bounds, Ty_same_self])

end Tazuna.Smt
