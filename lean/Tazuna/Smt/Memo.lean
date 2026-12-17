import Tazuna.Linter

namespace Tazuna.Smt

/-- A value computed once and kept, with the expression it equals: a reader takes the value (`.1`) and reasons about it
through its defining equation (`.2`). -/
abbrev Memo {α : Type} (a : α) : Type := {b : α // b = a}

def Memo.of {α : Type} (a : α) : Memo a := ⟨a, rfl⟩

/-- What holds of the expression holds of the kept value. -/
theorem Memo.subst {α : Type} {a : α} (m : Memo a) {p : α → Prop} (h : p a) : p m.1 := by rw [m.2]; exact h

/-- A value of `β x` for each element `x` of a list, in its order. -/
inductive PerItem {α : Type} (β : α → Type) : List α → Type where
  | nil : PerItem β []
  | cons {x : α} {xs : List α} (b : β x) (bs : PerItem β xs) : PerItem β (x :: xs)

namespace PerItem
variable {α : Type} {β : α → Type}

def ofFn (f : (x : α) → β x) : (xs : List α) → PerItem β xs
  | [] => .nil
  | _ :: xs => .cons (f _) (ofFn f xs)

/-- `f` at each element, given its membership. -/
def ofMem : {xs : List α} → ((x : α) → x ∈ xs → β x) → PerItem β xs
  | [], _ => .nil
  | _ :: _, f => .cons (f _ List.mem_cons_self) (ofMem fun y hy => f y (List.mem_cons_of_mem _ hy))

/-- `f` at each element, or the first error. -/
def ofFnM {ε : Type} (f : (x : α) → Except ε (β x)) : (xs : List α) → Except ε (PerItem β xs)
  | [] => pure .nil
  | _ :: xs => do pure (.cons (← f _) (← ofFnM f xs))

def get : {xs : List α} → PerItem β xs → (i : Fin xs.length) → β (xs.get i)
  | _ :: _, .cons b _, ⟨0, _⟩ => b
  | _ :: _, .cons _ bs, ⟨i + 1, h⟩ => bs.get ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- The value at the element `x`, found by its equality with the elements. -/
def find [DecidableEq α] : {xs : List α} → PerItem β xs → (x : α) → x ∈ xs → β x
  | [], .nil, _, h => absurd h List.not_mem_nil
  | y :: _, .cons b bs, x, h => if hx : x = y then hx ▸ b else bs.find x ((List.mem_cons.1 h).resolve_left hx)

def toSigma : {xs : List α} → PerItem β xs → List ((x : α) × β x)
  | _, .nil => []
  | _, .cons b bs => ⟨_, b⟩ :: bs.toSigma

theorem mem_toSigma : {xs : List α} → (p : PerItem β xs) → ∀ y ∈ p.toSigma, y.1 ∈ xs
  | _, .nil, _, h => nomatch h
  | _, .cons _ bs, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_toSigma bs y h)

theorem toSigma_fst : {xs : List α} → (p : PerItem β xs) → p.toSigma.map (·.1) = xs
  | _, .nil => rfl
  | _, .cons _ bs => congrArg _ (toSigma_fst bs)

theorem ofFnM_ok {ε : Type} {xs : List α} {f : (x : α) → Except ε (β x)} (hf : ∀ x ∈ xs, ∃ b, f x = .ok b) :
    ∃ p, ofFnM f xs = .ok p := by
  induction xs with
  | nil => exact ⟨.nil, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := hf x List.mem_cons_self
    obtain ⟨p, hp⟩ := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
    exact ⟨.cons b p, by simp [ofFnM, hb, hp, bind, Except.bind, pure, Except.pure]⟩

end PerItem

end Tazuna.Smt
