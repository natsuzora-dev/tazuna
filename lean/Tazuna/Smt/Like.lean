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

theorem fwd_need {R : α → β → Prop} {r : EncodeGap} {o : Option α} {o' : Option β}
    (h : ∀ a, o = some a → ∃ b, o' = some b ∧ R a b) (h' : ∀ b, o' = some b → ∃ a, o = some a) :
    Fwd R (need r o) (need r o') := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some b => obtain ⟨_, ⟨⟩⟩ := h' b rfl
  | some a => obtain ⟨b, hb, hab⟩ := h a rfl; subst hb; exact ⟨b, rfl, hab⟩

theorem fwd_error {R : α → β → Prop} {x : Except ε α} {y : Except ε β} {e : ε} (h : Fwd R x y) (hx : x = .error e) :
    y = .error e := by
  subst hx; exact h

theorem fwd_ok_of {R : α → β → Prop} {x : Except ε α} {y : Except ε β} (h : Fwd R x y) {a : α} (hx : x = .ok a) :
    ∃ b, y = .ok b ∧ R a b := by
  subst hx; exact h

theorem fwd_mapM {R : α → β → Prop} {R' : γ → δ → Prop} {f : α → Except ε γ} {g : β → Except ε δ}
    (hf : ∀ a b, R a b → Fwd R' (f a) (g b)) :
    {xs : List α} → {ys : List β} → Forall2 R xs ys → Fwd (Forall2 R') (xs.mapM f) (ys.mapM g)
  | [], [], _ => fwd_ok trivial
  | _ :: _, [], h | [], _ :: _, h => h.elim
  | x :: xs, y :: ys, ⟨h, hs⟩ => by
    simp only [List.mapM_cons]
    exact fwd_bind (hf x y h) fun a b hab => fwd_bind (fwd_mapM hf hs) fun as bs habs => fwd_ok ⟨hab, habs⟩

end

theorem forall2_refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : (xs : List α) → Forall2 R xs xs
  | [] => trivial
  | _ :: xs => ⟨h _, forall2_refl h xs⟩

theorem forall2_true {α β : Type} : {xs : List α} → {ys : List β} → xs.length = ys.length →
    Forall2 (fun _ _ => True) xs ys
  | [], [], _ => trivial
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, h => ⟨trivial, forall2_true (by simpa using h)⟩

section
variable {L : Layout}

theorem Code.sorted?_of_some : {t : Ty} → {c : Code L t} → {x : Term (L.sort t)} → Code.sorted? t c = some x →
    (c' : Code L t) → ∃ y, Code.sorted? t c' = some y
  | .fn .., _, _, h, _ => by simp [Code.sorted?] at h
  | .dsl k _, _, _, h, _ => by
    cases k <;> first | exact ⟨_, rfl⟩ | simp [Code.sorted?, Dsl.coding, DslCoding.sorted?] at h
  | .list _, _, _, _, _ | .int, _, _, _, _ | .str, _, _, _, _ | .tuple _, _, _, _, _ | .adt .., _, _, _, _
  | .param _, _, _, _, _ | .bag _, _, _, _, _ | .table .., _, _, _, _ | .point _, _, _, _, _
  | .id, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => ⟨_, rfl⟩

theorem fwd_sortedE {t : Ty} {c c' : Code L t} : Fwd (fun _ _ => True) (Code.sortedE t c) (Code.sortedE t c') := by
  simp only [Code.sortedE]
  exact fwd_need (fun _ hx => (Code.sorted?_of_some hx c').imp fun _ h => ⟨h, trivial⟩)
    fun _ hx => Code.sorted?_of_some hx c

theorem fwd_adtCtor (i : Nat) (args : List Ty) (k : Nat) (fs fs' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (adtCtor L T i args k fs) (adtCtor L T i args k fs') := by
  unfold adtCtor
  split
  · exact fwd_ok trivial
  · rfl

theorem fwd_ctorOf (t : Ty) (k : Nat) (fs fs' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (ctorOf L T t k fs) (ctorOf L T t k fs') := by
  cases t <;> first | exact fwd_adtCtor _ _ _ _ _ | rfl

theorem fwd_eqCode {t : Ty} {x x' y y' : Code L t} : Fwd (fun _ _ => True) (eqCode L T t x y) (eqCode L T t x' y') := by
  unfold eqCode
  exact fwd_bind_same fun _ => fwd_bind fwd_sortedE fun _ _ _ => fwd_bind fwd_sortedE fun _ _ _ => fwd_ok trivial

theorem slotsOf_length (d dt n : Nat) (ss : List SmtSort) (x y : Term (.dt d)) :
    (slotsOf d dt n ss x).length = (slotsOf d dt n ss y).length := by
  simp [slotsOf]

end

end Tazuna.Smt
