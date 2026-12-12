import Tazuna.Smt.Encode
import Tazuna.Smt.EncodeExact

namespace Tazuna.Smt

open Tazuna.Ir

namespace Layout

structure Le (L L' : Layout) : Prop where
  externals : L'.externals = L.externals
  owns : L'.owns = L.owns
  types : ∃ more, L'.types = L.types ++ more

theorem Le.refl (L : Layout) : Le L L := ⟨rfl, rfl, ⟨[], by simp⟩⟩

theorem Le.trans {L₁ L₂ L₃ : Layout} (a : Le L₁ L₂) (b : Le L₂ L₃) : Le L₁ L₃ := by
  obtain ⟨e1, o1, m1, h1⟩ := a
  obtain ⟨e2, o2, m2, h2⟩ := b
  exact ⟨e2.trans e1, o2.trans o1, m1 ++ m2, by rw [h2, h1, List.append_assoc]⟩

theorem find?_le {L L' : Layout} (h : Le L L') {t : Ty} {x : Nat × Nat} (hx : L.find? t = some x) :
    L'.find? t = some x := by
  obtain ⟨-, -, more, hm⟩ := h
  simp only [find?_eq, hm, List.zipIdx_append, List.find?_append] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  simp [hy]

theorem requestFields_le {L L' : Layout} (h : Le L L') (e : Ty) : L'.requestFields e = L.requestFields e := by
  simp [requestFields, externalsOf, ownsOf, h.externals, h.owns]

theorem push_le (L : Layout) (t : Ty) (n : Nat) : Le L (L.push t n) := by
  unfold push
  split
  · exact Le.refl L
  · exact ⟨rfl, rfl, [(t, n)], rfl⟩

theorem find?_push (L : Layout) (t : Ty) (n : Nat) : (L.push t n |>.find? t).isSome = true := by
  unfold push
  split
  · assumption
  · rename_i h
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp only [find?_eq, List.zipIdx_append, List.find?_append] at h ⊢
    rw [Option.map_eq_none_iff.1 h]
    simp [List.zipIdx, Ty_same_self]

section
variable (L : Layout) (D : Dsl → List Ty → Prop)

mutual
def HasWith : Ty → Prop
  | .tuple ts => HasWiths ts ∧ (L.find? (.tuple ts)).isSome
  | .adt i a vs => HasWithss vs ∧ (L.find? (.adt i a vs)).isSome
  | .id => (L.find? .id).isSome
  | .list t => HasWith t ∧ (L.find? (.tuple [Ty.bool, t])).isSome ∧ (L.find? (.list t)).isSome
  | .bag t => HasWith t ∧ (L.find? (.tuple [Ty.bool, t])).isSome ∧ (L.find? (.bag t)).isSome
  | .table k v => HasWith k ∧ HasWith v ∧ (L.find? (.tuple [Ty.bool, k, v])).isSome ∧ (L.find? (.table k v)).isSome
  | .fn ps r => HasWiths ps ∧ HasWith r
  | .dsl k a => D k a
  | .int | .str | .point _ | .param _ | .span | .bool => True
def HasWiths : List Ty → Prop
  | [] => True
  | t :: ts => HasWith t ∧ HasWiths ts
def HasWithss : List (Alt Ty) → Prop
  | [] => True
  | ⟨_, ts⟩ :: vs => HasWithFields ts ∧ HasWithss vs
def HasWithFields : List (Field Ty) → Prop
  | [] => True
  | ⟨_, t⟩ :: ts => HasWith t ∧ HasWithFields ts
end

theorem HasWithFields_iff : (fs : List (Field Ty)) → (HasWithFields L D fs ↔ HasWiths L D (fs.map Field.ty))
  | [] => Iff.rfl
  | ⟨_, _⟩ :: fs => and_congr Iff.rfl (HasWithFields_iff fs)

end

def HasDsl (L : Layout) : Dsl → List Ty → Prop
  | .request, [e] => (∀ fs ∈ L.requestFields e, HasWiths L (fun _ _ => True) fs) ∧ (L.find? (.dsl .request [e])).isSome
  | _, _ => True

abbrev Has (L : Layout) (t : Ty) : Prop := HasWith L (HasDsl L) t

section
variable {L : Layout} {D : Dsl → List Ty → Prop} [∀ k a, Decidable (D k a)]

mutual
instance decHasWith : (t : Ty) → Decidable (HasWith L D t)
  | .tuple ts => have := decHasWiths ts; by unfold HasWith; infer_instance
  | .adt i a vs => have := decHasWithss vs; by unfold HasWith; infer_instance
  | .id => by unfold HasWith; infer_instance
  | .list t => have := decHasWith t; by unfold HasWith; infer_instance
  | .bag t => have := decHasWith t; by unfold HasWith; infer_instance
  | .table k v => have := decHasWith k; have := decHasWith v; by unfold HasWith; infer_instance
  | .fn ps r => have := decHasWiths ps; have := decHasWith r; by unfold HasWith; infer_instance
  | .dsl k a => by unfold HasWith; infer_instance
  | .int | .str | .point _ | .param _ | .span | .bool => by unfold HasWith; infer_instance
instance decHasWiths : (ts : List Ty) → Decidable (HasWiths L D ts)
  | [] => by unfold HasWiths; infer_instance
  | t :: ts => have := decHasWith t; have := decHasWiths ts; by unfold HasWiths; infer_instance
instance decHasWithss : (vs : List (Alt Ty)) → Decidable (HasWithss L D vs)
  | [] => by unfold HasWithss; infer_instance
  | ⟨_, fs⟩ :: vs => have := decHasWithFields fs; have := decHasWithss vs; by unfold HasWithss; infer_instance
instance decHasWithFields : (fs : List (Field Ty)) → Decidable (HasWithFields L D fs)
  | [] => by unfold HasWithFields; infer_instance
  | ⟨_, t⟩ :: fs => have := decHasWith t; have := decHasWithFields fs; by unfold HasWithFields; infer_instance
end

end

instance decHasDsl (L : Layout) : (k : Dsl) → (a : List Ty) → Decidable (HasDsl L k a)
  | .request, [e] => by unfold HasDsl; infer_instance
  | k, a => by unfold HasDsl; split <;> infer_instance

mutual
theorem HasWith.mono {L L' : Layout} (h : Le L L') {D D' : Dsl → List Ty → Prop} (hD : ∀ k a, D k a → D' k a) : (t : Ty) → HasWith L D t → HasWith L' D' t
  | .tuple ts, ⟨a, b⟩ => ⟨HasWiths.mono h hD ts a, by obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 b; simp [find?_le h hx]⟩
  | .adt i a vs, ⟨hs, hf⟩ => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
    exact ⟨HasWithss.mono h hD vs hs, by simp [find?_le h hx]⟩
  | .id, hf => by obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf; simp [HasWith, find?_le h hx]
  | .list t, ⟨a, b, c⟩ => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 b
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 c
    exact ⟨HasWith.mono h hD t a, by simp [find?_le h hx], by simp [find?_le h hy]⟩
  | .bag t, ⟨a, b, c⟩ => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 b
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 c
    exact ⟨HasWith.mono h hD t a, by simp [find?_le h hx], by simp [find?_le h hy]⟩
  | .table k v, ⟨a, a', b, c⟩ => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 b
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 c
    exact ⟨HasWith.mono h hD k a, HasWith.mono h hD v a', by simp [find?_le h hx], by simp [find?_le h hy]⟩
  | .fn ps r, ⟨a, b⟩ => ⟨HasWiths.mono h hD ps a, HasWith.mono h hD r b⟩
  | .dsl k a, hk => hD k a hk
  | .int, _ | .str, _ | .point _, _ | .param _, _ | .span, _ | .bool, _ => trivial
theorem HasWiths.mono {L L' : Layout} (h : Le L L') {D D' : Dsl → List Ty → Prop} (hD : ∀ k a, D k a → D' k a) : (ts : List Ty) → HasWiths L D ts → HasWiths L' D' ts
  | [], _ => trivial
  | t :: ts, ⟨a, b⟩ => ⟨HasWith.mono h hD t a, HasWiths.mono h hD ts b⟩
theorem HasWithss.mono {L L' : Layout} (h : Le L L') {D D' : Dsl → List Ty → Prop} (hD : ∀ k a, D k a → D' k a) : (vs : List (Alt Ty)) → HasWithss L D vs → HasWithss L' D' vs
  | [], _ => trivial
  | ⟨_, ts⟩ :: vs, ⟨a, b⟩ => ⟨HasWithFields.mono h hD ts a, HasWithss.mono h hD vs b⟩
theorem HasWithFields.mono {L L' : Layout} (h : Le L L') {D D' : Dsl → List Ty → Prop} (hD : ∀ k a, D k a → D' k a) : (ts : List (Field Ty)) → HasWithFields L D ts → HasWithFields L' D' ts
  | [], _ => trivial
  | ⟨_, t⟩ :: ts, ⟨a, b⟩ => ⟨HasWith.mono h hD t a, HasWithFields.mono h hD ts b⟩
end

theorem HasDsl.mono {L L' : Layout} (h : Le L L') (k : Dsl) (a : List Ty) (hk : HasDsl L k a) : HasDsl L' k a := by
  unfold HasDsl at hk ⊢
  split at hk
  · obtain ⟨hs, hf⟩ := hk
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
    exact ⟨by rw [requestFields_le h]; exact fun fs hfs => HasWiths.mono h (fun _ _ _ => trivial) fs (hs fs hfs),
      by simp [find?_le h hx]⟩
  · trivial

theorem isSome_le {L L' : Layout} (h : Le L L') {t : Ty} (hf : (L.find? t).isSome = true) : (L'.find? t).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf; simp [find?_le h hx]

section
variable {slots : Ty → Nat} {dsl : Layout → Dsl → List Ty → Layout}

mutual
theorem addTyWith_le (hd : ∀ L k a, Le L (dsl L k a)) : (L : Layout) → (t : Ty) → Le L (addTyWith slots dsl L t)
  | L, .tuple ts => (addTysWith_le hd L ts).trans (push_le _ _ _)
  | L, .adt _ _ vs => (addTyssWith_le hd L vs).trans (push_le _ _ _)
  | _, .id => push_le _ _ _
  | L, .list t => ((addTyWith_le hd L t).trans (push_le _ _ _)).trans (push_le _ _ _)
  | L, .bag t => ((addTyWith_le hd L t).trans (push_le _ _ _)).trans (push_le _ _ _)
  | L, .table k v =>
    (((addTyWith_le hd L k).trans (addTyWith_le hd _ v)).trans (push_le _ _ _)).trans (push_le _ _ _)
  | L, .fn ps r => (addTysWith_le hd L ps).trans (addTyWith_le hd _ r)
  | L, .dsl k a => hd L k a
  | L, .int | L, .str | L, .point _ | L, .param _ | L, .span | L, .bool => Le.refl L
theorem addTysWith_le (hd : ∀ L k a, Le L (dsl L k a)) : (L : Layout) → (ts : List Ty) →
    Le L (addTysWith slots dsl L ts)
  | L, [] => Le.refl L
  | L, t :: ts => (addTyWith_le hd L t).trans (addTysWith_le hd _ ts)
theorem addTyssWith_le (hd : ∀ L k a, Le L (dsl L k a)) : (L : Layout) → (vs : List (Alt Ty)) →
    Le L (addTyssWith slots dsl L vs)
  | L, [] => Le.refl L
  | L, ⟨_, ts⟩ :: vs => (addFieldsWith_le hd L ts).trans (addTyssWith_le hd _ vs)
theorem addFieldsWith_le (hd : ∀ L k a, Le L (dsl L k a)) : (L : Layout) → (ts : List (Field Ty)) →
    Le L (addFieldsWith slots dsl L ts)
  | L, [] => Le.refl L
  | L, ⟨_, t⟩ :: ts => (addTyWith_le hd L t).trans (addFieldsWith_le hd _ ts)
end

variable {D : Layout → Dsl → List Ty → Prop}

mutual
theorem addTyWith_has (hd : ∀ L k a, Le L (dsl L k a)) (hDm : ∀ L L', Le L L' → ∀ k a, D L k a → D L' k a)
    (hD : ∀ L k a, D (dsl L k a) k a) : (L : Layout) → (t : Ty) →
    HasWith (addTyWith slots dsl L t) (D (addTyWith slots dsl L t)) t
  | L, .tuple ts =>
    ⟨HasWiths.mono (push_le _ _ _) (hDm _ _ (push_le _ _ _)) ts (addTysWith_has hd hDm hD L ts), find?_push _ _ _⟩
  | L, .adt _ _ vs =>
    ⟨HasWithss.mono (push_le _ _ _) (hDm _ _ (push_le _ _ _)) vs (addTyssWith_has hd hDm hD L vs), find?_push _ _ _⟩
  | _, .id => find?_push _ _ _
  | L, .list t =>
    have h2 := (push_le _ _ _).trans (push_le _ _ _)
    ⟨HasWith.mono h2 (hDm _ _ h2) t (addTyWith_has hd hDm hD L t), isSome_le (push_le _ _ _) (find?_push _ _ _),
      find?_push _ _ _⟩
  | L, .bag t =>
    have h2 := (push_le _ _ _).trans (push_le _ _ _)
    ⟨HasWith.mono h2 (hDm _ _ h2) t (addTyWith_has hd hDm hD L t), isSome_le (push_le _ _ _) (find?_push _ _ _),
      find?_push _ _ _⟩
  | L, .table k v =>
    have h2 := (push_le _ _ _).trans (push_le _ _ _)
    have h3 := (addTyWith_le hd _ v).trans h2
    ⟨HasWith.mono h3 (hDm _ _ h3) k (addTyWith_has hd hDm hD L k),
      HasWith.mono h2 (hDm _ _ h2) v (addTyWith_has hd hDm hD _ v),
      isSome_le (push_le _ _ _) (find?_push _ _ _), find?_push _ _ _⟩
  | L, .fn ps r =>
    have h1 := addTyWith_le hd (addTysWith slots dsl L ps) r
    ⟨HasWiths.mono h1 (hDm _ _ h1) ps (addTysWith_has hd hDm hD L ps), addTyWith_has hd hDm hD _ r⟩
  | L, .dsl k a => hD L k a
  | _, .int | _, .str | _, .point _ | _, .param _ | _, .span | _, .bool => trivial
theorem addTysWith_has (hd : ∀ L k a, Le L (dsl L k a)) (hDm : ∀ L L', Le L L' → ∀ k a, D L k a → D L' k a)
    (hD : ∀ L k a, D (dsl L k a) k a) : (L : Layout) → (ts : List Ty) →
    HasWiths (addTysWith slots dsl L ts) (D (addTysWith slots dsl L ts)) ts
  | _, [] => trivial
  | L, t :: ts =>
    have h1 := addTysWith_le hd (addTyWith slots dsl L t) ts
    ⟨HasWith.mono h1 (hDm _ _ h1) t (addTyWith_has hd hDm hD L t), addTysWith_has hd hDm hD _ ts⟩
theorem addTyssWith_has (hd : ∀ L k a, Le L (dsl L k a)) (hDm : ∀ L L', Le L L' → ∀ k a, D L k a → D L' k a)
    (hD : ∀ L k a, D (dsl L k a) k a) : (L : Layout) → (vs : List (Alt Ty)) →
    HasWithss (addTyssWith slots dsl L vs) (D (addTyssWith slots dsl L vs)) vs
  | _, [] => trivial
  | L, ⟨_, ts⟩ :: vs =>
    have h1 := addTyssWith_le hd (addFieldsWith slots dsl L ts) vs
    ⟨HasWithFields.mono h1 (hDm _ _ h1) ts (addFieldsWith_has hd hDm hD L ts), addTyssWith_has hd hDm hD _ vs⟩
theorem addFieldsWith_has (hd : ∀ L k a, Le L (dsl L k a)) (hDm : ∀ L L', Le L L' → ∀ k a, D L k a → D L' k a)
    (hD : ∀ L k a, D (dsl L k a) k a) : (L : Layout) → (ts : List (Field Ty)) →
    HasWithFields (addFieldsWith slots dsl L ts) (D (addFieldsWith slots dsl L ts)) ts
  | _, [] => trivial
  | L, ⟨_, t⟩ :: ts =>
    have h1 := addFieldsWith_le hd (addTyWith slots dsl L t) ts
    ⟨HasWith.mono h1 (hDm _ _ h1) t (addTyWith_has hd hDm hD L t), addFieldsWith_has hd hDm hD _ ts⟩
end

end

theorem fold_le (slots : Ty → Nat) : (fss : List (List Ty)) → (L : Layout) →
    Le L (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) L fs) L)
  | [], L => Le.refl L
  | fs :: fss, L => (addTysWith_le (fun L _ _ => Le.refl L) L fs).trans (fold_le slots fss _)

theorem fold_has (slots : Ty → Nat) : (fss : List (List Ty)) → (L : Layout) →
    ∀ fs ∈ fss, HasWiths (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) L fs) L) (fun _ _ => True) fs
  | [], _, _, h => nomatch h
  | fs :: fss, L, fs', h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact HasWiths.mono (fold_le slots fss _) (fun _ _ _ => trivial) fs'
        (addTysWith_has (D := fun _ _ _ => True) (fun L _ _ => Le.refl L) (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ => trivial) L fs')
    · exact fold_has slots fss _ fs' h

theorem addRequest_le (slots : Ty → Nat) (L : Layout) (e : Ty) : Le L (addRequest slots L e) :=
  (fold_le slots _ L).trans (push_le _ _ _)

theorem addRequest_has (slots : Ty → Nat) (L : Layout) (e : Ty) : HasDsl (addRequest slots L e) .request [e] := by
  refine ⟨?_, find?_push _ _ _⟩
  rw [requestFields_le (addRequest_le slots L e)]
  exact fun fs h =>
    HasWiths.mono (push_le _ _ _) (fun _ _ _ => trivial) fs (fold_has slots _ L fs h)

theorem addTys_has (slots : Ty → Nat) (L : Layout) (ts : List Ty) : HasWiths (addTys slots L ts) (HasDsl (addTys slots L ts)) ts := by
  unfold addTys
  refine addTysWith_has (D := HasDsl) ?_ (fun _ _ h => HasDsl.mono h) ?_ L ts
  · intro L k a
    split
    · exact addRequest_le _ L _
    · exact Le.refl L
  · intro L k a
    split
    · exact addRequest_has _ L _
    · unfold HasDsl; split <;> simp_all

end Layout


section
variable {L : Layout} {D : Dsl → List Ty → Prop} {W : AtomCheck}

mutual
theorem atomsT_isSome : (t : Ty) → Layout.HasWith L D t → t.embeddable = true → (W.keyed = true → t.keysKeyable = true) →
    (x : Term (L.sort t)) → (atomsT L W t x).isSome = true
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => rfl
  | .id, hh, _, _, _ => by simp only [atomsT, Option.isSome_map]; exact hh
  | .dsl k a, _, he, _, x => by
    simp only [Ty.embeddable_dsl, beq_iff_eq] at he; subst he; rfl
  | .adt i a vs, ⟨hvs, hf⟩, he, hk, x => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    simp only [Ty.embeddable, Ty.keysKeyable] at he hk
    simp only [atomsT, hd, Option.bind_some]
    exact atomsAlts_isSome _ 0 vs hvs he hk x
  | .tuple ts, ⟨hts, hf⟩, he, hk, x => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    simp only [Ty.embeddable, Ty.keysKeyable] at he hk
    simp only [atomsT, hd, Option.bind_some]
    exact atomsFields_isSome _ 0 ts hts he hk x 0
  | .bag t, ⟨ht, hf1, hf2⟩, he, hk, x => by
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
    simp only [Ty.embeddable, Ty.keysKeyable] at he hk
    simp only [atomsT, Layout.coll?_of hd hdt, Option.isSome_map]
    exact (mapM_isSome_iff _ _).2 fun sl _ => by rw [Option.isSome_map]; exact atomsT_isSome t ht he hk _
  | .list t, ⟨ht, hf1, hf2⟩, he, hk, x => by
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
    simp only [Ty.embeddable, Ty.keysKeyable] at he hk
    simp only [atomsT, Layout.coll?_of hd hdt, Option.isSome_map]
    exact (mapM_isSome_iff _ _).2 fun sl _ => by rw [Option.isSome_map]; exact atomsT_isSome t ht he hk _
  | .table k w, ⟨hk', hw, hf1, hf2⟩, he, hk, x => by
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
    simp only [Ty.embeddable_table, Ty.keysKeyable, Bool.and_eq_true] at he hk
    have hq : (k.eqable || !W.keyed) = true := by
      cases hW : W.keyed
      · simp
      · simp [eqable_of_isKeyable k he.1 (hk hW).1]
    simp only [atomsT, Layout.coll?_of hd hdt, hq, ↓reduceIte, Option.isSome_map]
    refine (mapM_isSome_iff _ _).2 fun sl _ => ?_
    rw [Option.isSome_map]
    obtain ⟨ck, hck⟩ := Option.isSome_iff_exists.1
      (atomsT_isSome k hk' he.1 (fun h => keysKeyable_of_isKeyable k (hk h).1) sl.2.1)
    obtain ⟨cw, hcw⟩ := Option.isSome_iff_exists.1 (atomsT_isSome w hw he.2 (fun h => (hk h).2) sl.2.2.1)
    simp [hck, hcw]
  | .fn .., _, he, _, _ | .param _, _, he, _, _ => by simp [Ty.embeddable, Ty.sorted] at he
theorem atomsFields_isSome (d k : Nat) : (ts : List Ty) → Layout.HasWiths L D ts → Ty.embeddables ts = true →
    (W.keyed = true → Ty.keysKeyables ts = true) → (x : Term (.dt d)) → (j : Nat) → (atomsFields L W d k ts x j).isSome = true
  | [], _, _, _, _, _ => rfl
  | t :: ts, ⟨ht, hts⟩, he, hk, x, j => by
    simp only [Ty.embeddables_cons, Ty.keysKeyables, Bool.and_eq_true] at he hk
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (atomsT_isSome t ht he.1 (fun h => (hk h).1) (.sel d k j x))
    simp only [atomsFields, hc, Option.bind_some, Option.isSome_map]
    exact atomsFields_isSome d k ts hts he.2 (fun h => (hk h).2) x (j + 1)
theorem atomsAlts_isSome (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → Layout.HasWithss L D vs →
    Ty.embeddabless vs = true → (W.keyed = true → Ty.keysKeyabless vs = true) → (x : Term (.dt d)) →
    (atomsAlts L W d k vs x).isSome = true
  | _, [], _, _, _, _ => rfl
  | k, ⟨_, fs⟩ :: vs, ⟨hfs, hvs⟩, he, hk, x => by
    simp only [Ty.embeddabless_cons, Ty.keysKeyabless, Bool.and_eq_true] at he hk
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (atomsVariant_isSome d k fs hfs he.1 (fun h => (hk h).1) x 0)
    simp only [atomsAlts, hc, Option.bind_some, Option.isSome_map]
    exact atomsAlts_isSome d (k + 1) vs hvs he.2 (fun h => (hk h).2) x
theorem atomsVariant_isSome (d k : Nat) : (ts : List (Field Ty)) → Layout.HasWithFields L D ts → Ty.embeddableFields ts = true →
    (W.keyed = true → Ty.keysKeyableFields ts = true) → (x : Term (.dt d)) → (j : Nat) → (atomsVariant L W d k ts x j).isSome = true
  | [], _, _, _, _, _ => rfl
  | ⟨_, t⟩ :: ts, ⟨ht, hts⟩, he, hk, x, j => by
    simp only [Ty.embeddableFields_cons, Ty.keysKeyableFields, Bool.and_eq_true] at he hk
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (atomsT_isSome t ht he.1 (fun h => (hk h).1) (.sel d k j x))
    simp only [atomsVariant, hc, Option.bind_some, Option.isSome_map]
    exact atomsVariant_isSome d k ts hts he.2 (fun h => (hk h).2) x (j + 1)
end

end

end Tazuna.Smt
