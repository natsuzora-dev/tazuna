import Tazuna.Ir.UnifySound

/-! Unification keeps types well formed: a binding it adds is a part of the two types it unifies, so when they and the
substitution's bindings apply each head as `P` allows, the bindings it returns do too. -/

namespace Tazuna.Ir.Unify

open ITy

mutual
/-- Every head of the type is applied to as many types as `P` allows it. -/
def ITy.Wf (P : Head → Nat → Prop) : ITy → Prop
  | .mvar _ => True
  | .app h args => P h args.length ∧ ITy.Wfs P args
def ITy.Wfs (P : Head → Nat → Prop) : List ITy → Prop
  | [] => True
  | t :: ts => ITy.Wf P t ∧ ITy.Wfs P ts
end

/-- Every binding of the substitution is well formed. -/
def Subst.Wf (P : Head → Nat → Prop) (s : Subst) : Prop := ∀ p ∈ s.pairs, p.2.Wf P

variable {P : Head → Nat → Prop}

theorem ITy.wfs_iff : (ts : List ITy) → Wfs P ts ↔ ∀ t ∈ ts, Wf P t
  | [] => by simp [Wfs]
  | t :: ts => by simp [Wfs, wfs_iff ts]

theorem length_substs {i : Nat} {b : ITy} : (ts : List ITy) → (substs i b ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [substs, length_substs ts]

theorem length_applys {σ : List (Nat × ITy)} : (ts : List ITy) → (applys σ ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [applys, length_applys ts]

mutual
theorem wf_subst {i : Nat} {b : ITy} (hb : b.Wf P) : (t : ITy) → t.Wf P → (subst i b t).Wf P
  | .mvar k, _ => by
    simp only [subst]
    split
    · exact hb
    · trivial
  | .app _ args, ⟨hh, ha⟩ => by
    simp only [subst, Wf]
    exact ⟨length_substs args ▸ hh, wfs_substs hb args ha⟩
theorem wfs_substs {i : Nat} {b : ITy} (hb : b.Wf P) : (ts : List ITy) → Wfs P ts → Wfs P (substs i b ts)
  | [], _ => trivial
  | t :: ts, ⟨ht, hts⟩ => ⟨wf_subst hb t ht, wfs_substs hb ts hts⟩
end

mutual
theorem wf_apply {σ : List (Nat × ITy)} (hσ : ∀ p ∈ σ, p.2.Wf P) : (t : ITy) → t.Wf P → (t.apply σ).Wf P
  | .mvar k, _ => by
    simp only [apply]
    split
    · rename_i u hu; exact hσ (k, u) (mem_of_lookup hu)
    · trivial
  | .app _ args, ⟨hh, ha⟩ => by
    simp only [apply, Wf]
    exact ⟨length_applys args ▸ hh, wfs_applys hσ args ha⟩
theorem wfs_applys {σ : List (Nat × ITy)} (hσ : ∀ p ∈ σ, p.2.Wf P) : (ts : List ITy) → Wfs P ts →
    Wfs P (applys σ ts)
  | [], _ => trivial
  | t :: ts, ⟨ht, hts⟩ => ⟨wf_apply hσ t ht, wfs_applys hσ ts hts⟩
end

theorem Subst.wf_empty : Subst.empty.Wf P := fun _ h => nomatch h

theorem Subst.bind_wf {s : Subst} {i : Nat} {b : ITy} {hb hi} (hs : s.Wf P) (hbw : b.Wf P) :
    (s.bind i b hb hi).Wf P := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hbw
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact wf_subst hbw q.2 (hs q hq)

mutual
theorem unifyApplied_wf (n : Nat) (s : Subst) (hs : s.Below n) :
    (a b : ITy) → (hf : s.Free (a.metas ++ b.metas)) → (hn : AllBelow n (a.metas ++ b.metas)) → s.Wf P →
    a.Wf P → b.Wf P → ∀ r, unifyApplied n s hs a b hf hn = .ok r → (after r).Wf P
  | .mvar i, .mvar j, hf, hn, hsw, _, hb, r, h => by
    unfold unifyApplied at h
    split at h
    · cases h; exact hsw
    · exact bindVar_wf n s hs i (.mvar j) _ _ hsw hb r h
  | .mvar i, .app g ys, hf, hn, hsw, _, hb, r, h => by
    unfold unifyApplied at h
    exact bindVar_wf n s hs i _ _ _ hsw hb r h
  | .app g xs, .mvar j, hf, hn, hsw, ha, _, r, h => by
    unfold unifyApplied at h
    exact bindVar_wf n s hs j (.app g xs) _ _ hsw ha r h
  | .app h1 xs, .app h2 ys, hf, hn, hsw, ⟨_, ha⟩, ⟨_, hb⟩, r, h => by
    unfold unifyApplied at h
    split at h
    · rename_i e; subst e
      exact unifyAppliedAll_wf n s hs xs ys _ _ hsw ha hb r h
    · cases h
termination_by a b => (s.unbound n, sizeOf a + sizeOf b, 1)
decreasing_by all_goals (apply Prod.Lex.right; apply Prod.Lex.left; simp; omega)

theorem bindVar_wf (n : Nat) (s : Subst) (hs : s.Below n) (i : Nat) (b : ITy)
    (hf : s.Free ((ITy.mvar i).metas ++ b.metas)) (hn : AllBelow n ((ITy.mvar i).metas ++ b.metas)) (hsw : s.Wf P)
    (hb : b.Wf P) : ∀ r, bindVar n s hs i b hf hn = .ok r → (after r).Wf P := by
  intro r h
  unfold bindVar at h
  split at h
  · cases h
  · rename_i hi
    cases h
    exact Subst.bind_wf (hb := fun k hk => hf k (List.mem_append_right _ hk)) (hi := hi) hsw hb

theorem unifyAppliedAll_wf (n : Nat) (s : Subst) (hs : s.Below n) :
    (xs ys : List ITy) → (hf : s.Free (metass xs ++ metass ys)) → (hn : AllBelow n (metass xs ++ metass ys)) →
    s.Wf P → Wfs P xs → Wfs P ys → ∀ r, unifyAppliedAll n s hs xs ys hf hn = .ok r → (after r).Wf P
  | [], [], _, _, hsw, _, _, r, h => by
    unfold unifyAppliedAll at h; cases h; exact hsw
  | x :: xs, y :: ys, hf, hn, hsw, ⟨hx, hxs⟩, ⟨hy, hys⟩, r, h => by
    unfold unifyAppliedAll at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r1 h1
      have hw1 := unifyApplied_wf n s hs x y _ _ hsw hx hy r1 h1
      cases r1 with
      | none =>
        simp only at h
        exact unifyAppliedAll_wf n s hs xs ys _ _ hsw hxs hys r h
      | some s1 =>
        obtain ⟨s1, hs1, hlt⟩ := s1
        simp only [after] at hw1
        simp only at h
        split at h
        · cases h
        · rename_i r2 h2
          have hw2 := unifyAppliedAll_wf n s1 hs1 _ _ _ _ hw1 (wfs_applys hw1 xs hxs) (wfs_applys hw1 ys hys) r2 h2
          cases r2 with
          | none => simp only at h; cases h; exact hw1
          | some s2 =>
            obtain ⟨s2, hs2, hlt2⟩ := s2
            simp only at h; cases h
            exact hw2
  | [], _ :: _, _, _, _, _, _, r, h => by unfold unifyAppliedAll at h; cases h
  | _ :: _, [], _, _, _, _, _, r, h => by unfold unifyAppliedAll at h; cases h
termination_by xs ys => (s.unbound n, sizeOf xs + sizeOf ys, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp; omega)
end

/-- Unification keeps the substitution well formed when the two types it unifies are. -/
theorem unify_wf {s s' : Subst} {a b : ITy} (h : unify s a b = some s') (hs : s.Wf P) (ha : a.Wf P) (hb : b.Wf P) :
    s'.Wf P := by
  unfold unify at h
  dsimp only at h
  split at h
  · cases h; exact hs
  · rename_i s1 heq
    cases h
    exact unifyApplied_wf _ s _ _ _ _ _ hs (wf_apply hs a ha) (wf_apply hs b hb) (some s1) heq
  · cases h

end Tazuna.Ir.Unify
