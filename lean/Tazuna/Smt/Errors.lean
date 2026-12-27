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

/-- The errors of `x`: none when it has a value. -/
def errorsOf {ε α : Type} : Except (List ε) α → List ε
  | .ok _ => []
  | .error es => es

theorem errorsOf_both {ε α β : Type} (x : Except (List ε) α) (y : Except (List ε) β) :
    errorsOf (both x y) = errorsOf x ++ errorsOf y := by
  cases x <;> cases y <;> simp [both, errorsOf]

theorem errorsOf_map {ε α β : Type} (f : α → β) (x : Except (List ε) α) : errorsOf (f <$> x) = errorsOf x := by
  cases x <;> rfl

/-- A value of `β x` for each element `x` of a list, in its order. -/
inductive PerItem {α : Type} (β : α → Type) : List α → Type where
  | nil : PerItem β []
  | cons {x : α} {xs : List α} (b : β x) (bs : PerItem β xs) : PerItem β (x :: xs)

namespace PerItem
variable {α : Type} {β : α → Type}

def get : {xs : List α} → PerItem β xs → (i : Fin xs.length) → β (xs.get i)
  | _ :: _, .cons b _, ⟨0, _⟩ => b
  | _ :: _, .cons _ bs, ⟨i + 1, h⟩ => bs.get ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- The value at the element `x`, found by its equality with the elements. -/
def find [DecidableEq α] : {xs : List α} → PerItem β xs → (x : α) → x ∈ xs → β x
  | [], .nil, _, h => absurd h List.not_mem_nil
  | y :: _, .cons b bs, x, h => if hx : x = y then hx ▸ b else bs.find x ((List.mem_cons.1 h).resolve_left hx)

def makeA {m : Type → Type} [Applicative m] : (xs : List α) → ((x : α) → x ∈ xs → m (β x)) → m (PerItem β xs)
  | [], _ => pure .nil
  | x :: xs, f => .cons <$> f x List.mem_cons_self <*> makeA xs fun y hy => f y (List.mem_cons_of_mem _ hy)

def mapA {γ : α → Type} {m : Type → Type} [Applicative m] (f : (x : α) → β x → m (γ x)) :
    {xs : List α} → PerItem β xs → m (PerItem γ xs)
  | _, .nil => pure .nil
  | _, .cons b bs => .cons <$> f _ b <*> bs.mapA f

/-- The values each of `ps` has at an element, together. -/
def collect : {xs : List α} → List (PerItem β xs) → PerItem (fun x => List (β x)) xs
  | [], _ => .nil
  | _ :: _, ps => .cons (ps.map fun | .cons b _ => b) (collect (ps.map fun | .cons _ bs => bs))

/-- The values of a list as long as `xs`, each at the element in its place. -/
def ofList {γ : Type} : (xs : List α) → (ys : List γ) → ys.length = xs.length → PerItem (fun _ => γ) xs
  | [], _, _ => .nil
  | _ :: xs, y :: ys, h => .cons y (ofList xs ys (Nat.succ.inj h))

def toSigma : {xs : List α} → PerItem β xs → List ((x : α) × β x)
  | _, .nil => []
  | _, .cons b bs => ⟨_, b⟩ :: bs.toSigma

theorem toSigma_fst : {xs : List α} → (p : PerItem β xs) → p.toSigma.map (·.1) = xs
  | _, .nil => rfl
  | _, .cons _ bs => congrArg _ (toSigma_fst bs)

theorem get_mem : {xs : List α} → (p : PerItem β xs) → (i : Fin xs.length) → ⟨xs.get i, p.get i⟩ ∈ p.toSigma
  | _ :: _, .cons _ _, ⟨0, _⟩ => List.mem_cons_self
  | _ :: _, .cons _ bs, ⟨i + 1, h⟩ => List.mem_cons_of_mem _ (get_mem bs ⟨i, Nat.lt_of_succ_lt_succ h⟩)

theorem mem_get : {xs : List α} → {p : PerItem β xs} → {b : (x : α) × β x} → b ∈ p.toSigma → ∃ i, b = ⟨xs.get i, p.get i⟩
  | [], .nil, _, h => absurd h List.not_mem_nil
  | _ :: _, .cons _ _, _, h => (List.mem_cons.1 h).elim (fun e => ⟨⟨0, Nat.zero_lt_succ _⟩, e⟩) fun h =>
    let ⟨i, e⟩ := mem_get h
    ⟨i.succ, e⟩

theorem find_mem [DecidableEq α] : {xs : List α} → (p : PerItem β xs) → (x : α) → (h : x ∈ xs) →
    ⟨x, p.find x h⟩ ∈ p.toSigma
  | [], .nil, _, h => absurd h List.not_mem_nil
  | y :: _, .cons b bs, x, h => by
    simp only [find, toSigma]
    by_cases hx : x = y
    · subst hx
      simp only [↓reduceDIte]
      exact List.mem_cons_self
    · simp only [hx, ↓reduceDIte]
      exact List.mem_cons_of_mem _ (find_mem bs x _)

end PerItem

end Tazuna.Smt
