import Tazuna.Ir.Unify

/-! Unification is sound: on success the substitution it returns makes the two types equal and refines the one it
started from, so every equality an earlier substitution made still holds. -/

namespace Tazuna.Ir.Unify

open ITy

/-- `b` refines `a`: applying `a` first changes nothing `b` alone does not. -/
def Ext (a b : Subst) : Prop := ∀ t : ITy, (t.apply a.pairs).apply b.pairs = t.apply b.pairs

mutual
theorem apply_free {σ : List (Nat × ITy)} : (t : ITy) → (∀ k ∈ t.metas, σ.lookup k = none) → t.apply σ = t
  | .mvar k, h => by simp only [apply, h k (by simp [metas])]
  | .app _ args, h => by simp only [apply]; rw [applys_free args (by simpa [metas] using h)]
theorem applys_free {σ : List (Nat × ITy)} : (ts : List ITy) → (∀ k ∈ metass ts, σ.lookup k = none) →
    applys σ ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [applys]
    rw [apply_free t fun k hk => h k (by simp [metass, hk]), applys_free ts fun k hk => h k (by simp [metass, hk])]
end

theorem Subst.apply_apply (s : Subst) (t : ITy) : (t.apply s.pairs).apply s.pairs = t.apply s.pairs :=
  apply_free _ (s.free_apply t)

theorem Ext.refl (s : Subst) : Ext s s := s.apply_apply

theorem Ext.trans {a b c : Subst} (hab : Ext a b) (hbc : Ext b c) : Ext a c := fun t => by
  rw [← hbc (t.apply a.pairs), hab t, hbc t]

/-- An equality `a` makes holds in every refinement. -/
theorem Ext.eq {a b : Subst} (h : Ext a b) {x y : ITy} (e : x.apply a.pairs = y.apply a.pairs) :
    x.apply b.pairs = y.apply b.pairs := by
  rw [← h x, e, h y]

mutual
theorem applys_ext {a b : Subst} (h : Ext a b) : (ts : List ITy) → applys b.pairs (applys a.pairs ts) = applys b.pairs ts
  | [] => rfl
  | t :: ts => by simp only [applys]; rw [h t, applys_ext h ts]
end

mutual
theorem subst_free {i : Nat} {b : ITy} : (t : ITy) → i ∉ t.metas → subst i b t = t
  | .mvar k, h => by simp only [metas, List.mem_singleton] at h; simp [subst, Ne.symm h]
  | .app _ args, h => by simp only [subst]; rw [substs_free args (by simpa [metas] using h)]
theorem substs_free {i : Nat} {b : ITy} : (ts : List ITy) → i ∉ metass ts → substs i b ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [metass, List.mem_append, not_or] at h
    simp only [substs]; rw [subst_free t h.1, substs_free ts h.2]
end

theorem lookup_bind_map {s : Subst} {i : Nat} {b : ITy} (k : Nat) :
    (s.pairs.map fun p => (p.1, subst i b p.2)).lookup k = (s.pairs.lookup k).map (subst i b) :=
  lookup_map

mutual
theorem apply_bind {s : Subst} {i : Nat} {b : ITy} {hb hi} (hfree : s.pairs.lookup i = none) :
    (t : ITy) → t.apply (s.bind i b hb hi).pairs = subst i b (t.apply s.pairs)
  | .mvar k => by
    simp only [apply, Subst.bind, List.lookup]
    by_cases hk : k = i
    · subst hk; simp [hfree, subst]
    · have : (k == i) = false := by simpa using hk
      simp only [this, lookup_bind_map]
      cases h : s.pairs.lookup k <;> simp [subst, hk]
  | .app _ args => by simp only [apply, subst]; rw [applys_bind hfree args]
theorem applys_bind {s : Subst} {i : Nat} {b : ITy} {hb hi} (hfree : s.pairs.lookup i = none) :
    (ts : List ITy) → applys (s.bind i b hb hi).pairs ts = substs i b (applys s.pairs ts)
  | [] => rfl
  | t :: ts => by simp only [applys, substs]; rw [apply_bind hfree t, applys_bind hfree ts]
end

theorem ext_bind {s : Subst} {i : Nat} {b : ITy} {hb hi} (hfree : s.pairs.lookup i = none) :
    Ext s (s.bind i b hb hi) := fun t => by
  rw [apply_bind hfree, apply_bind hfree, s.apply_apply]

/-- What a successful step of unification leaves: the substitution, `s` when nothing was bound. -/
def after {s : Subst} {n : Nat} : Option (Shrunk s n) → Subst
  | none => s
  | some s' => s'.1

mutual
theorem unifyApplied_sound (n : Nat) (s : Subst) (hs : s.Below n) :
    (a b : ITy) → (hf : s.Free (a.metas ++ b.metas)) → (hn : AllBelow n (a.metas ++ b.metas)) →
    ∀ r, unifyApplied n s hs a b hf hn = .ok r → Ext s (after r) ∧ a.apply (after r).pairs = b.apply (after r).pairs
  | .mvar i, .mvar j, hf, hn, r, h => by
    unfold unifyApplied at h
    split at h
    · cases h; rename_i hij; subst hij; exact ⟨Ext.refl s, rfl⟩
    · exact bindVar_sound n s hs i (.mvar j) _ _ r h
  | .mvar i, .app g ys, hf, hn, r, h => by
    unfold unifyApplied at h
    exact bindVar_sound n s hs i _ _ _ r h
  | .app g xs, .mvar j, hf, hn, r, h => by
    unfold unifyApplied at h
    obtain ⟨he, e⟩ := bindVar_sound n s hs j (.app g xs) _ _ r h
    exact ⟨he, e.symm⟩
  | .app h1 xs, .app h2 ys, hf, hn, r, h => by
    unfold unifyApplied at h
    split at h
    · rename_i e; subst e
      obtain ⟨he, e⟩ := unifyAppliedAll_sound n s hs xs ys _ _ r h
      exact ⟨he, by simp only [apply]; rw [e]⟩
    · cases h
termination_by a b => (s.unbound n, sizeOf a + sizeOf b, 1)
decreasing_by all_goals (apply Prod.Lex.right; apply Prod.Lex.left; simp; omega)

theorem bindVar_sound (n : Nat) (s : Subst) (hs : s.Below n) (i : Nat) (b : ITy)
    (hf : s.Free ((ITy.mvar i).metas ++ b.metas)) (hn : AllBelow n ((ITy.mvar i).metas ++ b.metas)) :
    ∀ r, bindVar n s hs i b hf hn = .ok r → Ext s (after r) ∧ (ITy.mvar i).apply (after r).pairs = b.apply (after r).pairs := by
  intro r h
  unfold bindVar at h
  split at h
  · cases h
  · rename_i hi
    cases h
    have hfree : s.pairs.lookup i = none := hf i (by simp [metas])
    have hbf : s.Free b.metas := fun k hk => hf k (List.mem_append_right _ hk)
    refine ⟨ext_bind (hb := hbf) (hi := hi) hfree, ?_⟩
    simp only [after]
    have e1 := apply_bind (s := s) (i := i) (b := b) (hb := hbf) (hi := hi) hfree (.mvar i)
    have e2 := apply_bind (s := s) (i := i) (b := b) (hb := hbf) (hi := hi) hfree b
    have hmid : subst i b ((ITy.mvar i).apply s.pairs) = subst i b (b.apply s.pairs) := by
      rw [apply_free b hbf, subst_free b hi]
      simp [apply, hfree, subst]
    exact e1.trans (hmid.trans e2.symm)

theorem unifyAppliedAll_sound (n : Nat) (s : Subst) (hs : s.Below n) :
    (xs ys : List ITy) → (hf : s.Free (metass xs ++ metass ys)) → (hn : AllBelow n (metass xs ++ metass ys)) →
    ∀ r, unifyAppliedAll n s hs xs ys hf hn = .ok r →
      Ext s (after r) ∧ applys (after r).pairs xs = applys (after r).pairs ys
  | [], [], _, _, r, h => by
    unfold unifyAppliedAll at h; cases h; exact ⟨Ext.refl s, rfl⟩
  | x :: xs, y :: ys, hf, hn, r, h => by
    unfold unifyAppliedAll at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r1 h1
      obtain ⟨he1, e1⟩ := unifyApplied_sound n s hs x y _ _ r1 h1
      cases r1 with
      | none =>
        simp only [after] at he1 e1
        simp only at h
        obtain ⟨he2, e2⟩ := unifyAppliedAll_sound n s hs xs ys _ _ r h
        exact ⟨he2, by simp only [applys]; rw [he2.eq e1, e2]⟩
      | some s1 =>
        obtain ⟨s1, hs1, hlt⟩ := s1
        simp only [after] at he1 e1
        simp only at h
        split at h
        · cases h
        · rename_i r2 h2
          obtain ⟨he2, e2⟩ := unifyAppliedAll_sound n s1 hs1 _ _ _ _ r2 h2
          rw [applys_ext he2, applys_ext he2] at e2
          cases r2 with
          | none =>
            simp only at h; cases h
            simp only [after] at he2 e2 ⊢
            exact ⟨he1, by simp only [applys]; rw [e1, e2]⟩
          | some s2 =>
            obtain ⟨s2, hs2, hlt2⟩ := s2
            simp only at h; cases h
            simp only [after] at he2 e2 ⊢
            exact ⟨he1.trans he2, by simp only [applys]; rw [he2.eq e1, e2]⟩
  | [], _ :: _, _, _, r, h => by unfold unifyAppliedAll at h; cases h
  | _ :: _, [], _, _, r, h => by unfold unifyAppliedAll at h; cases h
termination_by xs ys => (s.unbound n, sizeOf xs + sizeOf ys, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp; omega)
end

/-- Unification is sound: the substitution it returns refines `s` and makes `a` and `b` equal. -/
theorem unify_sound {s s' : Subst} {a b : ITy} (h : unify s a b = some s') :
    Ext s s' ∧ a.apply s'.pairs = b.apply s'.pairs := by
  unfold unify at h
  dsimp only at h
  split at h
  · rename_i heq
    cases h
    obtain ⟨he, e⟩ := unifyApplied_sound _ s _ _ _ _ _ none heq
    simp only [after] at he e
    exact ⟨he, by rw [← s.apply_apply a, e, s.apply_apply]⟩
  · rename_i s1 heq
    cases h
    obtain ⟨he, e⟩ := unifyApplied_sound _ s _ _ _ _ _ (some s1) heq
    simp only [after] at he e
    exact ⟨he, by rw [← he a, e, he b]⟩
  · cases h

end Tazuna.Ir.Unify
