import Tazuna.Linter

/-! First-order unification for type inference, total: each step either decomposes the two types or binds an inference
variable, and binding one leaves fewer unbound variables below a bound every variable in sight stays under. -/

namespace Tazuna.Ir.Unify

/-- What a type applies: a named type, a function (its return type first, then its parameters), a tuple, or a type
variable the function being inferred declares, which stands for one unknown type and unifies only with itself. -/
inductive Head where
  | con (name : String)
  | fn
  | tuple
  | var (name : String)
deriving DecidableEq, Repr, Inhabited

/-- A type during inference: an inference variable, or a head applied to types. -/
inductive ITy where
  | mvar (k : Nat)
  | app (h : Head) (args : List ITy)
deriving Repr, Inhabited

namespace ITy

mutual
def metas : ITy → List Nat
  | .mvar k => [k]
  | .app _ args => metass args
def metass : List ITy → List Nat
  | [] => []
  | t :: ts => metas t ++ metass ts
end

mutual
def subst (i : Nat) (b : ITy) : ITy → ITy
  | .mvar k => if k = i then b else .mvar k
  | .app h args => .app h (substs i b args)
def substs (i : Nat) (b : ITy) : List ITy → List ITy
  | [] => []
  | t :: ts => subst i b t :: substs i b ts
end

-- A variable the substitution does not bind stays itself.
mutual
def apply (σ : List (Nat × ITy)) : ITy → ITy
  | .mvar k => match σ.lookup k with
    | some u => u
    | none => .mvar k
  | .app h args => .app h (applys σ args)
def applys (σ : List (Nat × ITy)) : List ITy → List ITy
  | [] => []
  | t :: ts => apply σ t :: applys σ ts
end

mutual
theorem metas_subst {i : Nat} {b : ITy} : (t : ITy) → ∀ {k}, k ∈ (subst i b t).metas → (k ∈ t.metas ∧ k ≠ i) ∨ k ∈ b.metas
  | .mvar j, k, h => by
    simp only [subst] at h
    split at h
    · exact .inr h
    · rename_i hji; simp only [metas, List.mem_singleton] at h ⊢; subst h; exact .inl ⟨rfl, hji⟩
  | .app _ args, k, h => by
    simp only [subst, metas] at h ⊢; exact metass_substs args h
theorem metass_substs {i : Nat} {b : ITy} : (ts : List ITy) → ∀ {k}, k ∈ metass (substs i b ts) →
    (k ∈ metass ts ∧ k ≠ i) ∨ k ∈ b.metas
  | [], _, h => by simp [substs, metass] at h
  | t :: ts, k, h => by
    simp only [substs, metass, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases metas_subst t h with ⟨h1, h2⟩ | h
      · exact .inl ⟨.inl h1, h2⟩
      · exact .inr h
    · rcases metass_substs ts h with ⟨h1, h2⟩ | h
      · exact .inl ⟨.inr h1, h2⟩
      · exact .inr h
end

theorem mem_of_lookup {σ : List (Nat × ITy)} {j : Nat} {u : ITy} (h : σ.lookup j = some u) : (j, u) ∈ σ := by
  induction σ with
  | nil => simp at h
  | cons p σ ih =>
    obtain ⟨a, v⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hj; cases h; simp at hj; subst hj; simp
    · exact List.mem_cons_of_mem _ (ih h)

mutual
theorem metas_apply {σ : List (Nat × ITy)} : (t : ITy) → ∀ {k}, k ∈ (apply σ t).metas →
    (k ∈ t.metas ∧ σ.lookup k = none) ∨ ∃ p ∈ σ, k ∈ p.2.metas
  | .mvar j, k, h => by
    simp only [apply] at h
    split at h
    · rename_i u hu; exact .inr ⟨(j, u), mem_of_lookup hu, h⟩
    · rename_i hn; simp only [metas, List.mem_singleton] at h ⊢; subst h; exact .inl ⟨rfl, hn⟩
  | .app _ args, k, h => by
    simp only [apply, metas] at h ⊢; exact metass_applys args h
theorem metass_applys {σ : List (Nat × ITy)} : (ts : List ITy) → ∀ {k}, k ∈ metass (applys σ ts) →
    (k ∈ metass ts ∧ σ.lookup k = none) ∨ ∃ p ∈ σ, k ∈ p.2.metas
  | [], _, h => by simp [applys, metass] at h
  | t :: ts, k, h => by
    simp only [applys, metass, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases metas_apply t h with ⟨h1, h2⟩ | h
      · exact .inl ⟨.inl h1, h2⟩
      · exact .inr h
    · rcases metass_applys ts h with ⟨h1, h2⟩ | h
      · exact .inl ⟨.inr h1, h2⟩
      · exact .inr h
end

end ITy

open ITy

theorem lookup_map {σ : List (Nat × ITy)} {f : ITy → ITy} {k : Nat} :
    (σ.map fun p => (p.1, f p.2)).lookup k = (σ.lookup k).map f := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨a, v⟩ := p
    simp only [List.map, List.lookup]
    split <;> simp_all

/-- Bindings of inference variables, kept applied: no right side holds a bound variable, so applying them once
resolves a type fully. -/
structure Subst where
  pairs : List (Nat × ITy)
  idem : ∀ p ∈ pairs, ∀ k ∈ p.2.metas, pairs.lookup k = none

def Subst.empty : Subst := ⟨[], by simp⟩

/-- Every variable in `ks` is unbound. -/
def Subst.Free (s : Subst) (ks : List Nat) : Prop := ∀ k ∈ ks, s.pairs.lookup k = none

/-- Every variable the substitution mentions is below `n`. -/
def Subst.Below (s : Subst) (n : Nat) : Prop := ∀ p ∈ s.pairs, p.1 < n ∧ ∀ k ∈ p.2.metas, k < n

def AllBelow (n : Nat) (ks : List Nat) : Prop := ∀ k ∈ ks, k < n

/-- How many variables below `n` are still unbound: each binding takes one away. -/
def Subst.unbound (s : Subst) (n : Nat) : Nat := ((List.range n).filter fun k => (s.pairs.lookup k).isNone).length

theorem Subst.free_apply (s : Subst) (t : ITy) : s.Free (t.apply s.pairs).metas := by
  intro k hk
  rcases metas_apply t hk with ⟨_, h⟩ | ⟨p, hp, hk⟩
  · exact h
  · exact s.idem p hp k hk

theorem Subst.free_applys (s : Subst) (ts : List ITy) : s.Free (metass (applys s.pairs ts)) := by
  intro k hk
  rcases metass_applys ts hk with ⟨_, h⟩ | ⟨p, hp, hk⟩
  · exact h
  · exact s.idem p hp k hk

theorem Subst.below_applys {s : Subst} {n : Nat} (hs : s.Below n) {ts : List ITy} (h : AllBelow n (metass ts)) :
    AllBelow n (metass (applys s.pairs ts)) := by
  intro k hk
  rcases metass_applys ts hk with ⟨hk, _⟩ | ⟨p, hp, hk⟩
  · exact h k hk
  · exact (hs p hp).2 k hk

theorem length_filter_lt {α : Type} {l : List α} {p q : α → Bool}
    (hle : ∀ x ∈ l, q x = true → p x = true) (hex : ∃ x ∈ l, p x = true ∧ q x = false) :
    (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => obtain ⟨x, hx, -⟩ := hex; simp at hx
  | cons y l ih =>
    have hle' : ∀ x ∈ l, q x = true → p x = true := fun x hx => hle x (List.mem_cons_of_mem _ hx)
    have hmono : (l.filter q).length ≤ (l.filter p).length := by
      clear ih hex hle; induction l with
      | nil => simp
      | cons z l ih' =>
        have := hle' z (by simp)
        simp only [List.filter_cons]
        by_cases hz : q z = true
        · simp [hz, this]; exact ih' fun x hx => hle' x (List.mem_cons_of_mem _ hx)
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
          · simp; have := ih' fun x hx => hle' x (List.mem_cons_of_mem _ hx); omega
          · exact ih' fun x hx => hle' x (List.mem_cons_of_mem _ hx)
    obtain ⟨x, hx, hpx, hqx⟩ := hex
    simp only [List.filter_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hpx, hqx]; omega
    · have := ih hle' ⟨x, hx, hpx, hqx⟩
      by_cases hy : q y = true
      · simp [hy, hle y (by simp) hy]; omega
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]; split <;> simp <;> omega

/-- `s` with `i` bound to `b`, which holds only unbound variables and not `i`. -/
def Subst.bind (s : Subst) (i : Nat) (b : ITy) (hb : s.Free b.metas) (hi : i ∉ b.metas) : Subst where
  pairs := (i, b) :: s.pairs.map fun p => (p.1, subst i b p.2)
  idem := by
    have hlook : ∀ k, k ≠ i → s.pairs.lookup k = none →
        ((i, b) :: s.pairs.map fun p => (p.1, subst i b p.2)).lookup k = none := by
      intro k hk hn
      have hm := lookup_map (σ := s.pairs) (f := fun u => subst i b u) (k := k)
      simp only [hn, Option.map_none] at hm
      have : (k == i) = false := by simpa using hk
      simp only [List.lookup, this]; exact hm
    have hbk : ∀ k ∈ b.metas, ((i, b) :: s.pairs.map fun p => (p.1, subst i b p.2)).lookup k = none :=
      fun k hk => hlook k (fun e => hi (e ▸ hk)) (hb k hk)
    intro p hp k hk
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hbk k hk
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      rcases metas_subst q.2 hk with ⟨hk, hki⟩ | hk
      · exact hlook k hki (s.idem q hq k hk)
      · exact hbk k hk

theorem Subst.bind_below {s : Subst} {n i : Nat} {b : ITy} {hb hi} (hs : s.Below n) (hin : i < n)
    (hbn : AllBelow n b.metas) : (s.bind i b hb hi).Below n := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨hin, hbn⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    refine ⟨(hs q hq).1, fun k hk => ?_⟩
    rcases metas_subst q.2 hk with ⟨hk, _⟩ | hk
    · exact (hs q hq).2 k hk
    · exact hbn k hk

theorem Subst.bind_unbound {s : Subst} {n i : Nat} {b : ITy} {hb hi} (hin : i < n) (hfree : s.pairs.lookup i = none) :
    (s.bind i b hb hi).unbound n < s.unbound n := by
  apply length_filter_lt
  · intro k _ hk
    simp only [Option.isNone_iff_eq_none, Subst.bind, List.lookup] at hk ⊢
    split at hk
    · simp at hk
    · simpa [lookup_map] using hk
  · exact ⟨i, List.mem_range.2 hin, by simp [hfree], by simp [Subst.bind]⟩

/-- A substitution with fewer unbound variables below `n`, still mentioning only variables below `n`. -/
abbrev Shrunk (s : Subst) (n : Nat) := { s' : Subst // s'.Below n ∧ s'.unbound n < s.unbound n }

mutual
/-- Unifies two applied types, binding variables below `n`: `none` when nothing was bound. -/
def unifyApplied (n : Nat) (s : Subst) (hs : s.Below n) :
    (a b : ITy) → s.Free (a.metas ++ b.metas) → AllBelow n (a.metas ++ b.metas) → Except Unit (Option (Shrunk s n))
  | .mvar i, .mvar j, _, _ => if i = j then .ok none else bindVar n s hs i (.mvar j) (by assumption) (by assumption)
  | .mvar i, b, hf, hn => bindVar n s hs i b hf hn
  | a, .mvar j, hf, hn => bindVar n s hs j a
      (fun k hk => hf k (by simp only [metas, List.mem_append] at hk ⊢; rcases hk with h | h <;> simp_all))
      (fun k hk => hn k (by simp only [metas, List.mem_append] at hk ⊢; rcases hk with h | h <;> simp_all))
  | .app h xs, .app g ys, hf, hn =>
    if h = g then unifyAppliedAll n s hs xs ys (by simpa [metas] using hf) (by simpa [metas] using hn)
    else .error ()
termination_by a b => (s.unbound n, sizeOf a + sizeOf b, 1)
decreasing_by all_goals (apply Prod.Lex.right; apply Prod.Lex.left; simp; omega)

def bindVar (n : Nat) (s : Subst) (hs : s.Below n) (i : Nat) (b : ITy) (hf : s.Free ((ITy.mvar i).metas ++ b.metas))
    (hn : AllBelow n ((ITy.mvar i).metas ++ b.metas)) : Except Unit (Option (Shrunk s n)) :=
  if hi : i ∈ b.metas then .error ()
  else
    have hb : s.Free b.metas := fun k hk => hf k (List.mem_append_right _ hk)
    have hin : i < n := hn i (by simp [metas])
    .ok (some ⟨s.bind i b hb hi, Subst.bind_below hs hin fun k hk => hn k (List.mem_append_right _ hk),
      Subst.bind_unbound hin (hf i (by simp [metas]))⟩)

def unifyAppliedAll (n : Nat) (s : Subst) (hs : s.Below n) :
    (xs ys : List ITy) → s.Free (metass xs ++ metass ys) → AllBelow n (metass xs ++ metass ys) →
      Except Unit (Option (Shrunk s n))
  | [], [], _, _ => .ok none
  | x :: xs, y :: ys, hf, hn => do
    let pick {ks : List Nat} (p : ∀ k ∈ ks, k ∈ metass (x :: xs) ++ metass (y :: ys)) : s.Free ks ∧ AllBelow n ks :=
      ⟨fun k hk => hf k (p k hk), fun k hk => hn k (p k hk)⟩
    let hx := pick (ks := x.metas ++ y.metas) fun k hk => by
      simp only [metass, List.mem_append] at hk ⊢; rcases hk with h | h <;> simp_all
    let hrest := pick (ks := metass xs ++ metass ys) fun k hk => by
      simp only [metass, List.mem_append] at hk ⊢; rcases hk with h | h <;> simp_all
    match ← unifyApplied n s hs x y hx.1 hx.2 with
    | none => unifyAppliedAll n s hs xs ys hrest.1 hrest.2
    | some ⟨s1, hs1, hlt⟩ =>
      let xs' := applys s1.pairs xs
      let ys' := applys s1.pairs ys
      have hf' : s1.Free (metass xs' ++ metass ys') := fun k hk => by
        rcases List.mem_append.1 hk with h | h
        · exact s1.free_applys xs k h
        · exact s1.free_applys ys k h
      have hn' : AllBelow n (metass xs' ++ metass ys') := fun k hk => by
        rcases List.mem_append.1 hk with h | h
        · exact Subst.below_applys hs1 (fun k hk => hrest.2 k (List.mem_append_left _ hk)) k h
        · exact Subst.below_applys hs1 (fun k hk => hrest.2 k (List.mem_append_right _ hk)) k h
      match ← unifyAppliedAll n s1 hs1 xs' ys' hf' hn' with
      | none => pure (some ⟨s1, hs1, hlt⟩)
      | some ⟨s2, hs2, hlt2⟩ => pure (some ⟨s2, hs2, Nat.lt_trans hlt2 hlt⟩)
  | _, _, _, _ => .error ()
termination_by xs ys => (s.unbound n, sizeOf xs + sizeOf ys, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp; omega)
end

theorem lt_succ_sum_of_mem {ks : List Nat} {k : Nat} (h : k ∈ ks) : k < ks.sum + 1 := by
  induction ks with
  | nil => simp at h
  | cons x ks ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

def Subst.mentioned (s : Subst) : List Nat := s.pairs.flatMap fun p => p.1 :: p.2.metas

/-- `s` extended so that `a` and `b` become the same type, or `none` when they cannot. -/
def unify (s : Subst) (a b : ITy) : Option Subst :=
  let a' := a.apply s.pairs
  let b' := b.apply s.pairs
  let n := (s.mentioned ++ a'.metas ++ b'.metas).sum + 1
  have hs : s.Below n := fun p hp =>
    have hm : ∀ k ∈ p.1 :: p.2.metas, k < n := fun k hk =>
      lt_succ_sum_of_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hk⟩)))
    ⟨hm _ (List.mem_cons_self ..), fun k hk => hm k (List.mem_cons_of_mem _ hk)⟩
  have hf : s.Free (a'.metas ++ b'.metas) := fun k hk => by
    rcases List.mem_append.1 hk with h | h
    · exact s.free_apply a k h
    · exact s.free_apply b k h
  have hn : AllBelow n (a'.metas ++ b'.metas) := fun k hk => lt_succ_sum_of_mem (by
    rw [List.append_assoc]; exact List.mem_append_right _ hk)
  match unifyApplied n s hs a' b' hf hn with
  | .ok none => some s
  | .ok (some s') => some s'.1
  | .error () => none

end Tazuna.Ir.Unify
