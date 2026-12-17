import Tazuna.Smt.Kept

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- `y` has a value wherever `x` has one, the two related by `R`, and the gap of `x` wherever `x` has one: the encoders'
gaps, and whether they have one, do not depend on the terms they are given, only on the types and the
code. -/
def Fwd {ε α β : Type} (R : α → β → Prop) : Except ε α → Except ε β → Prop
  | .ok a, y => ∃ b, y = .ok b ∧ R a b
  | .error e, y => y = .error e

section
variable {ε α β γ δ : Type}

theorem fwd_ok {R : α → β → Prop} {a : α} {b : β} (h : R a b) : Fwd R (.ok a : Except ε α) (.ok b) := ⟨b, rfl, h⟩

theorem fwd_bind {R : α → β → Prop} {R' : γ → δ → Prop} {x : Except ε α} {y : Except ε β}
    {f : α → Except ε γ} {g : β → Except ε δ} (h : Fwd R x y) (hf : ∀ a b, R a b → Fwd R' (f a) (g b)) :
    Fwd R' (x >>= f) (y >>= g) := by
  cases x with
  | error _ => cases h; rfl
  | ok a => obtain ⟨b, rfl, hab⟩ := h; exact hf a b hab

theorem fwd_same (x : Except ε α) : Fwd Eq x x := by
  cases x with
  | error _ => rfl
  | ok a => exact ⟨a, rfl, rfl⟩

theorem fwd_bind_same {R' : γ → δ → Prop} {x : Except ε α} {f : α → Except ε γ} {g : α → Except ε δ}
    (hf : ∀ a, Fwd R' (f a) (g a)) : Fwd R' (x >>= f) (x >>= g) :=
  fwd_bind (fwd_same x) fun a _ h => h ▸ hf a

theorem fwd_ok_of {R : α → β → Prop} {x : Except ε α} {y : Except ε β} (h : Fwd R x y) {a : α} (hx : x = .ok a) :
    ∃ b, y = .ok b ∧ R a b := by
  subst hx; exact h

end

end Tazuna.Smt
