import Tazuna.Ask.Shape

/-! **The solver's own equality is the language's `==`, at every type a key may have.**

A table's key is read by handing it to a function symbol, so two keys the language calls equal must
be one value to the solver, and two it calls different must be two. That holds exactly at the types
`Ty.simple` names, and this file proves it: a value of such a type has one solver value, and the two
equalities agree on it. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

mutual

/-- The solver value of a value of a type a solver compares with its own equality. Junk at a value
that does not belong to the type, which a typed term cannot write. -/
def toSVal : Ty → Val → SVal
  | .atom .bool, .b x => .tf x
  | .atom .str, .s s => .txt s
  | .atom .id, .id (.made st l) => .dat 0 [.num st, .txt l]
  | .atom .id, .id (.outside n) => .dat 1 [.num n]
  | .atom _, .n n => .num n
  | .data _ cs, .con k xs => .dat k (toSVals cs k xs)
  | _, _ => default
  termination_by t _ => sizeOf t

def toSVals : Ctors → Nat → List Val → List SVal
  | .nil, _, _ => []
  | .cons _ fs _, 0, xs => toFields fs xs
  | .cons _ _ r, m + 1, xs => toSVals r m xs
  termination_by cs _ _ => sizeOf cs

def toFields : Fields → List Val → List SVal
  | .nil, _ => []
  | .cons _ _ _, [] => []
  | .cons _ t r, x :: xs => toSVal t x :: toFields r xs
  termination_by fs _ => sizeOf fs

end

/-! ## What a value of a type looks like -/

private theorem has_bool {v : Val} (h : Val.Has (.atom .bool) v) : ∃ x, v = .b x := by
  cases v <;> simp_all [Val.Has]

private theorem has_str {v : Val} (h : Val.Has (.atom .str) v) : ∃ s, v = .s s := by
  cases v <;> simp_all [Val.Has]

private theorem has_id {v : Val} (h : Val.Has (.atom .id) v) : ∃ i, v = .id i := by
  cases v <;> simp_all [Val.Has]

private theorem has_num {a : Atom} {v : Val}
    (hA : a = .int ∨ a = .instant ∨ a = .duration ∨ a = .date ∨ a = .fresh) (h : Val.Has (.atom a) v) :
    ∃ n, v = .n n := by
  cases a <;> cases v <;> simp_all [Val.Has]

private theorem has_con {dn : String} {cs : Ctors} {v : Val} (h : Val.Has (.data dn cs) v) :
    ∃ k xs, v = .con k xs := by
  cases v <;> simp_all [Val.Has]

private theorem made_beq (s₁ : Int) (l₁ : Gleam.Str) (s₂ : Int) (l₂ : Gleam.Str) :
    (Ident.made s₁ l₁ == Ident.made s₂ l₂) = (s₁ == s₂ && l₁.1 == l₂.1) := by
  cases hx : (s₁ == s₂) <;> cases hy : (l₁.1 == l₂.1) <;>
    simp_all [Ident.made.injEq, Subtype.ext_iff, beq_eq_false_iff_ne]

private theorem outside_beq (n₁ n₂ : Int) :
    (Ident.outside n₁ == Ident.outside n₂) = (n₁ == n₂) := by
  cases hx : (n₁ == n₂) <;> simp_all [Ident.outside.injEq, beq_eq_false_iff_ne]

/-! ## The two equalities agree -/

mutual

/-- **`==` and the solver's own equality say the same thing**, at every type a table's key may
have. -/
theorem eqv_toSVal : ∀ {t : Ty} {a b : Val}, t.simple = true → Val.Has t a → Val.Has t b →
    Val.eqvAt t a b = SVal.eqv (toSVal t a) (toSVal t b)
  | .atom .bool, _, _, _, ha, hb => by
      obtain ⟨_, rfl⟩ := has_bool ha; obtain ⟨_, rfl⟩ := has_bool hb
      simp [Val.eqvAt, toSVal, SVal.eqv]
  | .atom .str, _, _, _, ha, hb => by
      obtain ⟨_, rfl⟩ := has_str ha; obtain ⟨_, rfl⟩ := has_str hb
      simp [Val.eqvAt, toSVal, SVal.eqv]
  | .atom .int, _, _, _, ha, hb => by
      obtain ⟨_, rfl⟩ := has_num (a := .int) (Or.inl rfl) ha
      obtain ⟨_, rfl⟩ := has_num (a := .int) (Or.inl rfl) hb
      simp [Val.eqvAt, toSVal, SVal.eqv]
  | .atom .instant, _, _, _, ha, hb => by
      obtain ⟨_, rfl⟩ := has_num (a := .instant) (Or.inr (Or.inl rfl)) ha
      obtain ⟨_, rfl⟩ := has_num (a := .instant) (Or.inr (Or.inl rfl)) hb
      simp [Val.eqvAt, toSVal, SVal.eqv]
  | .atom .duration, _, _, _, ha, hb => by
      obtain ⟨_, rfl⟩ := has_num (a := .duration) (Or.inr (Or.inr (Or.inl rfl))) ha
      obtain ⟨_, rfl⟩ := has_num (a := .duration) (Or.inr (Or.inr (Or.inl rfl))) hb
      simp [Val.eqvAt, toSVal, SVal.eqv]
  | .atom .date, _, _, _, ha, hb => by
      obtain ⟨_, rfl⟩ := has_num (a := .date) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ha
      obtain ⟨_, rfl⟩ := has_num (a := .date) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hb
      simp [Val.eqvAt, toSVal, SVal.eqv]
  | .atom .fresh, _, _, _, ha, hb => by
      obtain ⟨_, rfl⟩ := has_num (a := .fresh) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) ha
      obtain ⟨_, rfl⟩ := has_num (a := .fresh) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hb
      simp [Val.eqvAt, toSVal, SVal.eqv]
  | .atom .id, _, _, _, ha, hb => by
      obtain ⟨i, rfl⟩ := has_id ha
      obtain ⟨j, rfl⟩ := has_id hb
      cases i with
      | made s₁ l₁ =>
        cases j with
        | made s₂ l₂ => simp [Val.eqvAt, toSVal, SVal.eqv, SVal.eqvL, made_beq]
        | outside _ => simp [Val.eqvAt, toSVal, SVal.eqv]
      | outside n₁ =>
        cases j with
        | made _ _ => simp [Val.eqvAt, toSVal, SVal.eqv]
        | outside n₂ => simp [Val.eqvAt, toSVal, SVal.eqv, SVal.eqvL, outside_beq]
  | .data dn cs, _, _, hs, ha, hb => by
      obtain ⟨k, xs, rfl⟩ := has_con ha
      obtain ⟨j, ys, rfl⟩ := has_con hb
      have hcs : cs.simple = true := by simpa [Ty.simple] using hs
      have ha₂ : Val.HasCtors cs k xs := by simpa [Val.Has] using ha
      have hb₂ : Val.HasCtors cs j ys := by simpa [Val.Has] using hb
      simp only [Val.eqvAt, toSVal, SVal.eqv]
      by_cases hkj : k = j
      · subst hkj
        simp only [beq_self_eq_true, Bool.true_and]
        exact eqv_toSVals hcs ha₂ hb₂
      · simp [beq_eq_false_iff_ne.mpr hkj]
  | .list _, _, _, hs, _, _ => by simp [Ty.simple] at hs
  | .table _ _, _, _, hs, _, _ => by simp [Ty.simple] at hs
  | .bag _, _, _, hs, _, _ => by simp [Ty.simple] at hs
  termination_by t _ _ _ _ _ => sizeOf t

theorem eqv_toSVals : ∀ {cs : Ctors} {k : Nat} {xs ys : List Val}, cs.simple = true →
    Val.HasCtors cs k xs → Val.HasCtors cs k ys →
    Val.eqvCtors cs k xs ys = SVal.eqvL (toSVals cs k xs) (toSVals cs k ys)
  | .nil, _, _, _, _, ha, _ => by simp [Val.HasCtors] at ha
  | .cons _ fs r, 0, xs, ys, hs, ha, hb => by
      have h₂ : Fields.simple fs = true ∧ Ctors.simple r = true := by
        simpa [Ctors.simple, Bool.and_eq_true] using hs
      have ha₂ : Val.HasFields fs xs := by simpa [Val.HasCtors] using ha
      have hb₂ : Val.HasFields fs ys := by simpa [Val.HasCtors] using hb
      simpa [Val.eqvCtors, toSVals] using eqv_toFields h₂.1 ha₂ hb₂
  | .cons _ fs r, m + 1, xs, ys, hs, ha, hb => by
      have h₂ : Fields.simple fs = true ∧ Ctors.simple r = true := by
        simpa [Ctors.simple, Bool.and_eq_true] using hs
      have ha₂ : Val.HasCtors r m xs := by simpa [Val.HasCtors] using ha
      have hb₂ : Val.HasCtors r m ys := by simpa [Val.HasCtors] using hb
      simpa [Val.eqvCtors, toSVals] using eqv_toSVals h₂.2 ha₂ hb₂
  termination_by cs _ _ _ _ _ _ => sizeOf cs

theorem eqv_toFields : ∀ {fs : Fields} {xs ys : List Val}, fs.simple = true →
    Val.HasFields fs xs → Val.HasFields fs ys →
    Val.eqvFields fs xs ys = SVal.eqvL (toFields fs xs) (toFields fs ys)
  | .nil, [], [], _, _, _ => by simp [Val.eqvFields, toFields, SVal.eqvL]
  | .nil, _ :: _, _, _, ha, _ => by simp [Val.HasFields] at ha
  | .nil, [], _ :: _, _, _, hb => by simp [Val.HasFields] at hb
  | .cons _ _ _, [], _, _, ha, _ => by simp [Val.HasFields] at ha
  | .cons _ _ _, _ :: _, [], _, _, hb => by simp [Val.HasFields] at hb
  | .cons _ t r, x :: xs, y :: ys, hs, ha, hb => by
      have h₂ : Ty.simple t = true ∧ Fields.simple r = true := by
        simpa [Fields.simple, Bool.and_eq_true] using hs
      have ha₂ : Val.Has t x ∧ Val.HasFields r xs := by simpa [Val.HasFields] using ha
      have hb₂ : Val.Has t y ∧ Val.HasFields r ys := by simpa [Val.HasFields] using hb
      simp only [Val.eqvFields, toFields, SVal.eqvL]
      rw [eqv_toSVal h₂.1 ha₂.1 hb₂.1, eqv_toFields h₂.2 ha₂.2 hb₂.2]
  termination_by fs _ _ _ _ _ => sizeOf fs

end

end Tazuna.Ask
