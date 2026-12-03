import Tazuna.Smt.EncodeExact

/-! Temporary bridge while the machine side still reads slots by width: the width-indexed slots of untyped item terms
that `Slots` had before slot items were typed by their sorts, under `Old`, with `Slot.toOld` from the typed shape.
Deleted with its last caller. -/

namespace Tazuna.Smt.Old

open Tazuna.Ir

/-- A slot's item terms, as many as its width (Mathlib's `List.Vector` precedent: a list with its length in its type),
so reading an item needs no fallback. -/
abbrev SlotItems (w : Nat) := { xs : List Term // xs.length = w }

instance {w : Nat} : GetElem (SlotItems w) Nat Term fun _ i => i < w where
  getElem xs i h := xs.1[i]'(by rw [xs.2]; exact h)

@[simp] theorem SlotItems.getElem_mk {w : Nat} (xs : List Term) (h : xs.length = w) (i : Nat) (hi : i < w) :
    (⟨xs, h⟩ : SlotItems w)[i] = xs[i]'(by rw [h]; exact hi) := rfl

/-- A slot's occupied flag and its item terms. -/
abbrev Slot (w : Nat) := Term × SlotItems w

theorem SlotItems.one (xs : SlotItems 1) : ∃ a, xs = ⟨[a], rfl⟩ := by
  obtain ⟨_ | ⟨a, _ | _⟩, h⟩ := xs <;> simp at h
  exact ⟨a, rfl⟩

theorem SlotItems.two (xs : SlotItems 2) : ∃ a b, xs = ⟨[a, b], rfl⟩ := by
  obtain ⟨_ | ⟨a, _ | ⟨b, _ | _⟩⟩, h⟩ := xs <;> simp at h
  exact ⟨a, b, rfl⟩

/-- The `n` slots of the collection `s`, each with `w` item terms. They select from `s` `n * (w + 1)` times, so `s`
is shared. -/
def slotsOf (d dt n w : Nat) (s : Term) : List (Slot w) :=
  (List.range n).map fun i =>
    let x := Term.sel d 0 i s.share
    (.sel dt 0 0 x, ⟨(List.range w).map fun j => .sel dt 0 (j + 1) x, by simp⟩)

/-! What slots denote: each slot's flag a Bool and its items values; the collection is the items of the occupied
ones. -/

/-- The slot terms denote these flags and items. -/
def SlotsDen {w : Nat} (M : Model) : List (Slot w) → List (Bool × List Val) → Prop
  | [], [] => True
  | (f, xs) :: S, (b, vs) :: sv => f.denote M = .bool b ∧ Term.denotes M xs.1 = vs ∧ SlotsDen M S sv
  | _, _ => False

section
variable {M : Model} {w : Nat}

def countT (S : List (Slot w)) (qs : List Term) : Term :=
  sumT (List.zipWith (fun (f, _) q => .ite (.and f q) (.int 1) (.int 0)) S qs)
section
variable {α : Type} {E : α → List Val → Prop} {P : α → Bool}

end

theorem slotsDen_append : {S : List (Slot w)} → {sv : List (Bool × List Val)} → {T : List (Slot w)} →
    {tv : List (Bool × List Val)} → SlotsDen M S sv → SlotsDen M T tv → SlotsDen M (S ++ T) (sv ++ tv)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hf, hx, h⟩, h' => ⟨hf, hx, slotsDen_append h h'⟩

end

/-- A typed slot read as a width-indexed one: its flag's and items' raw terms. -/
def Slot.toOld {ss : List SmtSort} (sl : Tazuna.Smt.Slot ss) : Slot ss.length :=
  (sl.1.raw, ⟨sl.2.raws, sl.2.length_raws⟩)

theorem slotsDen_toOld {M : Model} {ss : List SmtSort} :
    {S : List (Tazuna.Smt.Slot ss)} → {sv : List (Bool × List Val)} →
    Tazuna.Smt.SlotsDen M S sv → SlotsDen M (S.map Slot.toOld) sv
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hf, hx, h⟩ => ⟨hf, hx, slotsDen_toOld h⟩

theorem slotsOf_toOld {M : Model} {d dt n w : Nat} {ss : List SmtSort} {s : Term} {sv : List (Bool × List Val)}
    (hw : ss.length = w) (h : Tazuna.Smt.SlotsDen M (Tazuna.Smt.slotsOf d dt n ss s) sv) :
    SlotsDen M (slotsOf d dt n w s) sv := by
  subst hw
  have e : (Tazuna.Smt.slotsOf d dt n ss s).map Slot.toOld = slotsOf d dt n ss.length s := by
    simp only [Tazuna.Smt.slotsOf, slotsOf, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Slot.toOld, TTerm.sel, Prod.mk.injEq, true_and]
    exact Subtype.ext (by simp [SlotItems.raws_sels])
  exact e ▸ slotsDen_toOld h

def countEqT (eq : Term → Term → Term) (x : Term) (S : List (Slot 1)) : Term := countT S (S.map fun sl => eq x sl.2[0])

section
variable {M : Model}

theorem singleton_terms {xs : SlotItems 1} {z : Val} (h : Term.denotes M xs.1 = [z]) :
    ∃ x, xs = ⟨[x], rfl⟩ ∧ x.denote M = z := by
  obtain ⟨x, rfl⟩ := xs.one
  exact ⟨x, rfl, by simpa [Term.denotes] using h⟩

end

end Tazuna.Smt.Old
