import Tazuna.Smt.Value
import Std.Data.HashMap.Lemmas

/-! An array and a map in two layers. The lower one is shared and stays as it is, so whoever goes on from it copies
only the upper one. Thousands of questions go on from the graph of what is given. -/

namespace Tazuna.Smt

structure Layers (α : Type) where
  low : Array α := #[]
  high : Array α := #[]

namespace Layers

variable {α β : Type}

def size (xs : Layers α) : Nat := xs.low.size + xs.high.size

def push (xs : Layers α) (a : α) : Layers α := { xs with high := xs.high.push a }

/-- The same, all of it to be shared. -/
def settled (xs : Layers α) : Layers α := if xs.high.isEmpty then xs else ⟨xs.low ++ xs.high, #[]⟩

def foldl (f : β → α → β) (init : β) (xs : Layers α) : β := xs.high.foldl f (xs.low.foldl f init)

instance : GetElem (Layers α) Nat α fun xs i => i < xs.size where
  getElem xs i h := if l : i < xs.low.size then xs.low[i] else
    xs.high[i - xs.low.size]'(by simp only [size] at h; omega)

instance : GetElem? (Layers α) Nat α fun xs i => i < xs.size where
  getElem? xs i := if i < xs.low.size then xs.low[i]? else xs.high[i - xs.low.size]?

theorem getElem?_def (xs : Layers α) (i : Nat) :
    xs[i]? = if i < xs.low.size then xs.low[i]? else xs.high[i - xs.low.size]? := rfl

theorem getElem?_eq_getElem {xs : Layers α} {i : Nat} (h : i < xs.size) : xs[i]? = some xs[i] := by
  simp only [getElem?_def, getElem]
  split
  · exact Array.getElem?_eq_getElem _
  · exact Array.getElem?_eq_getElem _

theorem getElem?_eq_none {xs : Layers α} {i : Nat} (h : ¬ i < xs.size) : xs[i]? = none := by
  simp only [size] at h
  rw [getElem?_def]
  split
  · omega
  · exact Array.getElem?_eq_none (by omega)

theorem getElem?_eq_some_iff {xs : Layers α} {i : Nat} {a : α} : xs[i]? = some a ↔ ∃ h : i < xs.size, xs[i] = a := by
  by_cases h : i < xs.size
  · simp [getElem?_eq_getElem h, h]
  · simp [getElem?_eq_none h, h]

@[simp] theorem size_push (xs : Layers α) (a : α) : (xs.push a).size = xs.size + 1 := by
  simp [size, push, Nat.add_assoc]

theorem getElem?_push {xs : Layers α} {a : α} {i : Nat} : (xs.push a)[i]? = if i = xs.size then some a else xs[i]? := by
  show (if i < xs.low.size then xs.low[i]? else (xs.high.push a)[i - xs.low.size]?) =
    if i = xs.low.size + xs.high.size then some a else if i < xs.low.size then xs.low[i]? else xs.high[i - xs.low.size]?
  by_cases l : i < xs.low.size
  · rw [ite_eq_left l, ite_eq_left l, ite_eq_right (by omega)]
  · rw [ite_eq_right l, ite_eq_right l, Array.getElem?_push]
    by_cases h : i - xs.low.size = xs.high.size
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem size_settled (xs : Layers α) : xs.settled.size = xs.size := by
  unfold settled; split
  · rfl
  · simp [size]

theorem getElem?_settled (xs : Layers α) (i : Nat) : xs.settled[i]? = xs[i]? := by
  unfold settled; split
  · rfl
  · simp only [getElem?_def, Array.size_append]
    by_cases h : i < xs.low.size
    · rw [ite_eq_left (by omega), ite_eq_left h, Array.getElem?_append_left h]
    · rw [ite_eq_right h]
      split
      · exact Array.getElem?_append_right (by omega)
      · rw [Array.getElem?_eq_none (by simp), Array.getElem?_eq_none (by omega)]

end Layers

/-- What the upper layer holds of a key counts. -/
structure LayerMap (α β : Type) [BEq α] [Hashable α] where
  low : Std.HashMap α β := ∅
  high : Std.HashMap α β := ∅

namespace LayerMap

variable {α β : Type} [BEq α] [Hashable α]

def get? (m : LayerMap α β) (a : α) : Option β := match m.high[a]? with
  | some b => some b
  | none => m.low[a]?

def insert (m : LayerMap α β) (a : α) (b : β) : LayerMap α β := { m with high := m.high.insert a b }

theorem get?_insert [EquivBEq α] [LawfulHashable α] {m : LayerMap α β} {a c : α} {b : β} :
    (m.insert a b).get? c = if a == c then some b else m.get? c := by
  simp only [get?, insert, Std.HashMap.getElem?_insert]
  split
  · rename_i h; split at h
    · rename_i g; rw [ite_eq_left g]; exact h.symm
    · rename_i g; rw [ite_eq_right g, h]
  · rename_i h; split at h
    · cases h
    · rename_i g; rw [ite_eq_right g, h]

/-- The same, all of it to be shared. -/
def settled (m : LayerMap α β) : LayerMap α β := if m.high.isEmpty then m else ⟨m.low ∪ m.high, ∅⟩

theorem get?_settled [EquivBEq α] [LawfulHashable α] (m : LayerMap α β) (a : α) : m.settled.get? a = m.get? a := by
  unfold settled; split
  · rfl
  · simp only [get?, Std.HashMap.getElem?_empty, Std.HashMap.getElem?_union]
    cases m.high[a]? <;> rfl

end LayerMap

end Tazuna.Smt
