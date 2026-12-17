import Tazuna.Linter

namespace Tazuna.Smt

/-- The value `x` computed: its value, with `x`'s equation. A checked definition is one, so its readers need no bind. -/
abbrev Defined {ε α : Type} (x : Except ε α) : Type := {a : α // x = .ok a}

/-- `x`'s value as a `Defined`, or its error as a one-element list. -/
def Defined.of {ε α : Type} : (x : Except ε α) → Except (List ε) (Defined x)
  | .ok a => .ok ⟨a, rfl⟩
  | .error e => .error [e]

/-- `x` computes one value, so two `Defined x` are equal. -/
theorem Defined.eq {ε α : Type} {x : Except ε α} (a b : Defined x) : a = b :=
  Subtype.ext (Except.ok.inj (a.2.symm.trans b.2))

/-- `x`, its error as a one-element list. -/
def single {ε α : Type} (x : Except ε α) : Except (List ε) α := x.mapError ([·])

/-- Both values, or every error of the two: a failed `a` does not hide `b`'s errors. -/
def both {ε α β : Type} : Except (List ε) α → Except (List ε) β → Except (List ε) (α × β)
  | .ok a, .ok b => .ok (a, b)
  | .error e, .ok _ => .error e
  | .ok _, .error e => .error e
  | .error e1, .error e2 => .error (e1 ++ e2)

theorem single_ok {ε α : Type} (a : α) : single (ε := ε) (.ok a) = .ok a := rfl

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

/-- The errors of `x`: none when it has a value. -/
def errorsOf {ε α : Type} : Except (List ε) α → List ε
  | .ok _ => []
  | .error es => es

theorem errorsOf_both {ε α β : Type} (x : Except (List ε) α) (y : Except (List ε) β) :
    errorsOf (both x y) = errorsOf x ++ errorsOf y := by
  cases x <;> cases y <;> simp [both, errorsOf]

theorem errorsOf_map {ε α β : Type} (f : α → β) (x : Except (List ε) α) : errorsOf (f <$> x) = errorsOf x := by
  cases x <;> rfl

theorem errorsOf_bind {ε α β : Type} {x : Except (List ε) α} {f : α → Except (List ε) β} :
    ∀ r ∈ errorsOf (x >>= f), r ∈ errorsOf x ∨ ∃ a, r ∈ errorsOf (f a) := by
  intro r hr
  cases x with
  | error es => exact .inl hr
  | ok a => exact .inr ⟨a, hr⟩

/-- A value of `β x` for each element `x` of a list, in its order. -/
inductive PerItem {α : Type} (β : α → Type) : List α → Type where
  | nil : PerItem β []
  | cons {x : α} {xs : List α} (b : β x) (bs : PerItem β xs) : PerItem β (x :: xs)

namespace PerItem
variable {α : Type} {β : α → Type}

/-- `f` at each element given its membership, or every element's errors. -/
def ofMemAll {ε : Type} : {xs : List α} → ((x : α) → x ∈ xs → Except (List ε) (β x)) → Except (List ε) (PerItem β xs)
  | [], _ => .ok .nil
  | _ :: _, f => (fun p => .cons p.1 p.2) <$>
    both (f _ List.mem_cons_self) (ofMemAll fun y hy => f y (List.mem_cons_of_mem _ hy))

theorem errorsOf_ofMemAll {ε : Type} : {xs : List α} → (f : (x : α) → x ∈ xs → Except (List ε) (β x)) →
    ∀ r ∈ errorsOf (ofMemAll f), ∃ x h, r ∈ errorsOf (f x h)
  | [], _, r, hr => nomatch hr
  | _ :: _, f, r, hr => by
    rw [ofMemAll, errorsOf_map, errorsOf_both, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ⟨_, _, hr⟩
    · obtain ⟨x, h, hr⟩ := errorsOf_ofMemAll _ r hr
      exact ⟨x, _, hr⟩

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

theorem exists_mem_toSigma : {xs : List α} → (p : PerItem β xs) → ∀ x ∈ xs, ∃ b, ⟨x, b⟩ ∈ p.toSigma
  | _, .nil, _, h => nomatch h
  | _, .cons b bs, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, List.mem_cons_self⟩
    · obtain ⟨b', hb'⟩ := exists_mem_toSigma bs x h
      exact ⟨b', List.mem_cons_of_mem _ hb'⟩

theorem toSigma_fst : {xs : List α} → (p : PerItem β xs) → p.toSigma.map (·.1) = xs
  | _, .nil => rfl
  | _, .cons _ bs => congrArg _ (toSigma_fst bs)

end PerItem

end Tazuna.Smt
