import Tazuna.Wire.Thm

/-! A value written as wire, so that no two values of a type are written the same. A cache key hashes this text. -/

namespace Tazuna

open Tazuna.Trace

class Image (α : Type) where
  image : α → CanonicalWire
  inj : ∀ {a b : α}, image a = image b → a = b

export Image (image)

namespace Trace.CanonicalWire

theorem num_inj {m n : Int} (h : num m = num n) : m = n := by
  have := congrArg Subtype.val h; simpa [num] using this

theorem str_inj {s t : String} (h : str s = str t) : s = t := by
  have := congrArg Subtype.val h; simpa [str] using this

theorem arr_inj {ws vs : List CanonicalWire} (h : arr ws = arr vs) : ws = vs := by
  have h := congrArg Subtype.val h
  simp only [arr, Wire.arr.injEq] at h
  exact List.map_inj_right (fun _ _ => Subtype.ext) |>.1 h

/-- A constructor's number and what it holds. -/
def node (tag : Nat) (kids : List CanonicalWire) : CanonicalWire := arr (num tag :: kids)

theorem node_inj {m n : Nat} {ws vs : List CanonicalWire} : node m ws = node n vs ↔ m = n ∧ ws = vs :=
  ⟨fun h => by
    have h := List.cons.inj (arr_inj h)
    exact ⟨Int.ofNat.inj (num_inj h.1), h.2⟩, fun ⟨h, h'⟩ => by rw [h, h']⟩

theorem kids_inj {n : Nat} {ws vs : List CanonicalWire} : node n ws = node n vs ↔ ws = vs := node_inj.trans (and_iff_right rfl)

theorem print_inj {a b : CanonicalWire} (h : a.1.print = b.1.print) : a = b := Subtype.ext (Wire.print_inj a.2 b.2 h)

end Trace.CanonicalWire

open CanonicalWire

namespace Image

/-- A value written as another that determines it. -/
@[reducible] def by_ {α β : Type} [Image β] (f : α → β) (h : ∀ a b, f a = f b → a = b) : Image α :=
  ⟨fun a => image (f a), fun e => h _ _ (inj e)⟩

instance : Image Int := ⟨num, num_inj⟩

instance : Image String := ⟨str, str_inj⟩

instance : Image Nat := by_ Int.ofNat fun _ _ h => Int.ofNat.inj h

instance : Image Bool := by_ (fun b => if b then 1 else 0) (β := Nat) (by decide)

instance : Image Unit := by_ (fun _ => 0) (β := Nat) fun _ _ _ => rfl

instance {α : Type} {p : α → Prop} [Image α] : Image {a // p a} := by_ (·.1) fun _ _ => Subtype.ext

theorem map_inj {α : Type} [Image α] {xs ys : List α} (h : xs.map image = ys.map image) : xs = ys :=
  List.map_inj_right (fun _ _ => inj) |>.1 h

instance {α : Type} [Image α] : Image (List α) := ⟨fun xs => arr (xs.map image), fun h => map_inj (arr_inj h)⟩

instance {α : Type} [Image α] : Image (Option α) := by_ Option.toList fun a b h => by cases a <;> cases b <;> simp_all

/-- A pair whose second part's type its first part gives. -/
instance {α : Type} {F : α → Type} [Image α] [∀ a, Image (F a)] : Image ((a : α) × F a) :=
  ⟨fun x => arr [image x.1, image x.2], fun {x y} h => by
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    have h := arr_inj h
    simp only [List.cons.injEq, and_true] at h
    obtain rfl := inj h.1
    rw [inj h.2]⟩

instance {α β : Type} [Image α] [Image β] : Image (α × β) := by_ (fun x => (⟨x.1, x.2⟩ : (_ : α) × β)) fun x y h => by
  cases x; cases y; cases h; rfl

end Image

end Tazuna
