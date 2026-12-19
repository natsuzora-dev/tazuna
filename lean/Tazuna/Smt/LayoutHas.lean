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
variable (L : Layout) (D : Dsl → List Ty → Prop) (T : TypeTable)

/-- Every compound type a value of the type holds has a datatype in `L`, and every `tazuna` type passes `D`. -/
def HasWith : Ty → Prop
  | .tuple ts => (∀ t ∈ ts, HasWith t) ∧ (L.find? (.tuple ts)).isSome
  | .adt i a => (∀ v ∈ TypeDecl.altsAt T i a, ∀ t ∈ v.tys, HasWith t) ∧ (L.find? (.adt i a)).isSome
  | .id => (L.find? .id).isSome
  | .list t => HasWith t ∧ (L.find? (.tuple [Ty.bool, t])).isSome ∧ (L.find? (.list t)).isSome
  | .bag t => HasWith t ∧ (L.find? (.tuple [Ty.bool, t])).isSome ∧ (L.find? (.bag t)).isSome
  | .table k v => HasWith k ∧ HasWith v ∧ (L.find? (.tuple [Ty.bool, k, v])).isSome ∧ (L.find? (.table k v)).isSome
  | .fn ps r => (∀ t ∈ ps, HasWith t) ∧ HasWith r
  | .dsl k a => D k a
  | .int | .str | .point _ | .param _ | .span | .bool => True
termination_by t => t.size T

/-- `HasWith` of every type of the list. -/
abbrev HasWiths (ts : List Ty) : Prop := ∀ t ∈ ts, HasWith L D T t

/-- `HasWith` of every field type of every variant. -/
abbrev HasWithss (vs : List (Alt Ty)) : Prop := ∀ v ∈ vs, ∀ t ∈ v.tys, HasWith L D T t

end

/-! One step of `HasWith` per former (it is well-founded, so it unfolds only by its equations). -/
section HasStep
variable {L : Layout} {D : Dsl → List Ty → Prop} {T : TypeTable}
theorem HasWith_tuple {ts : List Ty} :
    HasWith L D T (.tuple ts) ↔ HasWiths L D T ts ∧ (L.find? (.tuple ts)).isSome := by simp only [HasWith]
theorem HasWith_adt {i : Nat} {a : List Ty} :
    HasWith L D T (.adt i a) ↔ HasWithss L D T (TypeDecl.altsAt T i a) ∧ (L.find? (.adt i a)).isSome := by
  simp only [HasWith]
theorem HasWith_id : HasWith L D T .id ↔ (L.find? .id).isSome := by simp only [HasWith]
theorem HasWith_list {t : Ty} : HasWith L D T (.list t) ↔
    HasWith L D T t ∧ (L.find? (.tuple [Ty.bool, t])).isSome ∧ (L.find? (.list t)).isSome := by simp only [HasWith]
theorem HasWith_bag {t : Ty} : HasWith L D T (.bag t) ↔
    HasWith L D T t ∧ (L.find? (.tuple [Ty.bool, t])).isSome ∧ (L.find? (.bag t)).isSome := by simp only [HasWith]
theorem HasWith_table {k v : Ty} : HasWith L D T (.table k v) ↔ HasWith L D T k ∧ HasWith L D T v ∧
    (L.find? (.tuple [Ty.bool, k, v])).isSome ∧ (L.find? (.table k v)).isSome := by simp only [HasWith]
theorem HasWith_fn {ps : List Ty} {r : Ty} : HasWith L D T (.fn ps r) ↔ HasWiths L D T ps ∧ HasWith L D T r := by
  simp only [HasWith]
theorem HasWith_dsl {k : Dsl} {a : List Ty} : HasWith L D T (.dsl k a) ↔ D k a := by simp only [HasWith]
end HasStep

/-- `∀ x ∈ l, p x` is decidable when `p x` is for each member: what a well-founded instance that recurses on members
needs. -/
def decAllMem {α : Type} {p : α → Prop} : (l : List α) → (∀ x ∈ l, Decidable (p x)) → Decidable (∀ x ∈ l, p x)
  | [], _ => isTrue nofun
  | x :: l, h =>
    have := h x List.mem_cons_self
    have := decAllMem l fun y hy => h y (List.mem_cons_of_mem _ hy)
    decidable_of_iff (p x ∧ ∀ y ∈ l, p y) List.forall_mem_cons.symm

instance decHasWith {L : Layout} {D : Dsl → List Ty → Prop} [∀ k a, Decidable (D k a)] {T : TypeTable} :
    (t : Ty) → Decidable (HasWith L D T t)
  | .tuple ts =>
    have := decAllMem (p := HasWith L D T) ts fun t _ => decHasWith (L := L) (D := D) (T := T) t
    decidable_of_iff _ HasWith_tuple.symm
  | .adt i a =>
    have := decAllMem (p := fun v : Alt Ty => ∀ t ∈ v.tys, HasWith L D T t) (TypeDecl.altsAt T i a) fun v _ =>
      decAllMem (p := HasWith L D T) v.tys fun t _ => decHasWith (L := L) (D := D) (T := T) t
    decidable_of_iff _ HasWith_adt.symm
  | .list t => have := decHasWith (L := L) (D := D) (T := T) t; decidable_of_iff _ HasWith_list.symm
  | .bag t => have := decHasWith (L := L) (D := D) (T := T) t; decidable_of_iff _ HasWith_bag.symm
  | .table k v =>
    have := decHasWith (L := L) (D := D) (T := T) k
    have := decHasWith (L := L) (D := D) (T := T) v
    decidable_of_iff _ HasWith_table.symm
  | .fn ps r =>
    have := decAllMem (p := HasWith L D T) ps fun t _ => decHasWith (L := L) (D := D) (T := T) t
    have := decHasWith (L := L) (D := D) (T := T) r
    decidable_of_iff _ HasWith_fn.symm
  | .id => decidable_of_iff _ HasWith_id.symm
  | .dsl k a => decidable_of_iff _ HasWith_dsl.symm
  | .int | .str | .point _ | .param _ | .span | .bool => isTrue (by simp only [HasWith])
termination_by t => t.size T

/-- Weakening: pushing a declaration keeps `HasWith` of a type within the table before it. -/
theorem HasWith_push {L : Layout} {D : Dsl → List Ty → Prop} {T : TypeTable} (d : CheckedDecl T.size) :
    (t : Ty) → t.within T.size = true → (HasWith L D (T.push d) t ↔ HasWith L D T t)
  | .tuple ts, h => by
    have hw := Ty.within_tuple.1 h
    rw [HasWith_tuple, HasWith_tuple]
    exact and_congr_left' (forall₂_congr fun t ht => HasWith_push d t (hw t ht))
  | .adt i a, h => by
    rw [HasWith_adt, HasWith_adt, TypeDecl.altsAt_push d (Ty.within_adt.1 h).1 a]
    exact and_congr_left' (forall₂_congr fun v hv => forall₂_congr fun t ht =>
      HasWith_push d t (TypeDecl.altsAt_within h v hv t ht))
  | .list t, h => by
    rw [HasWith_list, HasWith_list, HasWith_push d t (by simpa using h)]
  | .bag t, h => by
    rw [HasWith_bag, HasWith_bag, HasWith_push d t (by simpa using h)]
  | .table k v, h => by
    have hw := Ty.within_table.1 h
    rw [HasWith_table, HasWith_table, HasWith_push d k hw.1, HasWith_push d v hw.2]
  | .fn ps r, h => by
    have hw := Ty.within_fn.1 h
    rw [HasWith_fn, HasWith_fn, HasWith_push d r hw.2]
    exact and_congr_left' (forall₂_congr fun t ht => HasWith_push d t (hw.1 t ht))
  | .id, _ => by rw [HasWith_id, HasWith_id]
  | .dsl k a, _ => by rw [HasWith_dsl, HasWith_dsl]
  | .int, _ | .str, _ | .point _, _ | .param _, _ | .span, _ | .bool, _ => by simp only [HasWith]
termination_by t => t.size T

/-- Restriction: `HasWith` of any type after a push holds before it (the pushed index has no variants before it). -/
theorem HasWith_pull {L : Layout} {D : Dsl → List Ty → Prop} {T : TypeTable} (d : CheckedDecl T.size) :
    (t : Ty) → HasWith L D (T.push d) t → HasWith L D T t
  | .tuple ts, h => by
    obtain ⟨h1, h2⟩ := HasWith_tuple.1 h
    exact HasWith_tuple.2 ⟨fun t ht => HasWith_pull d t (h1 t ht), h2⟩
  | .adt i a, h => by
    obtain ⟨h1, h2⟩ := HasWith_adt.1 h
    exact HasWith_adt.2 ⟨fun v hv t ht => HasWith_pull d t (h1 v (TypeDecl.mem_altsAt_pull d hv) t ht), h2⟩
  | .list t, h => by
    obtain ⟨h1, h2⟩ := HasWith_list.1 h; exact HasWith_list.2 ⟨HasWith_pull d t h1, h2⟩
  | .bag t, h => by
    obtain ⟨h1, h2⟩ := HasWith_bag.1 h; exact HasWith_bag.2 ⟨HasWith_pull d t h1, h2⟩
  | .table k v, h => by
    obtain ⟨h1, h2, h3⟩ := HasWith_table.1 h; exact HasWith_table.2 ⟨HasWith_pull d k h1, HasWith_pull d v h2, h3⟩
  | .fn ps r, h => by
    obtain ⟨h1, h2⟩ := HasWith_fn.1 h
    exact HasWith_fn.2 ⟨fun t ht => HasWith_pull d t (h1 t ht), HasWith_pull d r h2⟩
  | .id, h => HasWith_id.2 (HasWith_id.1 h)
  | .dsl _ _, h => HasWith_dsl.2 (HasWith_dsl.1 h)
  | .int, _ | .str, _ | .point _, _ | .param _, _ | .span, _ | .bool, _ => by simp only [HasWith]
termination_by t => t.size T

def HasDsl (L : Layout) (T : TypeTable) : Dsl → List Ty → Prop
  | .request, [e] => (∀ fs ∈ L.requestFields e, HasWiths L (fun _ _ => True) T fs) ∧ (L.find? (.dsl .request [e])).isSome
  | _, _ => True

instance decHasDsl (L : Layout) (T : TypeTable) : (k : Dsl) → (a : List Ty) → Decidable (HasDsl L T k a)
  | .request, [e] => by unfold HasDsl; infer_instance
  | k, a => by unfold HasDsl; split <;> infer_instance

abbrev Has (L : Layout) (T : TypeTable) (t : Ty) : Prop := HasWith L (HasDsl L T) T t

theorem HasDsl_pull {L : Layout} {T : TypeTable} (d : CheckedDecl T.size) :
    (k : Dsl) → (a : List Ty) → HasDsl L (T.push d) k a → HasDsl L T k a
  | .request, [_], h => ⟨fun fs hfs t ht => HasWith_pull d t (h.1 fs hfs t ht), h.2⟩
  | .request, [], _ | .request, _ :: _ :: _, _ => trivial
  | .spec, _, _ | .service, _, _ | .command, _, _ | .query, _, _ | .ownCommand, _, _ | .ownQuery, _, _
  | .callers, _, _ | .machine, _, _ | .lateness, _, _ | .reaction, _, _ | .external, _, _ | .externalCommand, _, _
  | .externalQuery, _, _ | .topic, _, _ | .declared, _, _ | .subscription, _, _ | .model, _, _ | .scope, _, _
  | .values, _, _ | .valuesFor, _, _ | .budgets, _, _ | .bounds, _, _ | .bound, _, _ | .deadline, _, _ | .fresh, _, _
  | .closure, _, _ | .requestClosure, _, _ | .anyService, _, _ | .timers, _, _ | .inputKind, _, _ | .explore, _, _
  | .search, _, _ | .rule, _, _ => trivial

theorem isSome_le {L L' : Layout} (h : Le L L') {t : Ty} (hf : (L.find? t).isSome = true) : (L'.find? t).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf; simp [find?_le h hx]

theorem HasWith.mono {T : TypeTable} {L L' : Layout} (h : Le L L') {D D' : Dsl → List Ty → Prop}
    (hD : ∀ k a, D k a → D' k a) : (t : Ty) → HasWith L D T t → HasWith L' D' T t
  | .tuple ts, hh => by
    obtain ⟨a, b⟩ := HasWith_tuple.1 hh
    exact HasWith_tuple.2 ⟨fun t ht => HasWith.mono h hD t (a t ht), isSome_le h b⟩
  | .adt i as, hh => by
    obtain ⟨a, b⟩ := HasWith_adt.1 hh
    exact HasWith_adt.2 ⟨fun v hv t ht => HasWith.mono h hD t (a v hv t ht), isSome_le h b⟩
  | .id, hh => HasWith_id.2 (isSome_le h (HasWith_id.1 hh))
  | .list t, hh => by
    obtain ⟨a, b, c⟩ := HasWith_list.1 hh
    exact HasWith_list.2 ⟨HasWith.mono h hD t a, isSome_le h b, isSome_le h c⟩
  | .bag t, hh => by
    obtain ⟨a, b, c⟩ := HasWith_bag.1 hh
    exact HasWith_bag.2 ⟨HasWith.mono h hD t a, isSome_le h b, isSome_le h c⟩
  | .table k v, hh => by
    obtain ⟨a, a', b, c⟩ := HasWith_table.1 hh
    exact HasWith_table.2 ⟨HasWith.mono h hD k a, HasWith.mono h hD v a', isSome_le h b, isSome_le h c⟩
  | .fn ps r, hh => by
    obtain ⟨a, b⟩ := HasWith_fn.1 hh
    exact HasWith_fn.2 ⟨fun t ht => HasWith.mono h hD t (a t ht), HasWith.mono h hD r b⟩
  | .dsl k a, hk => HasWith_dsl.2 (hD k a (HasWith_dsl.1 hk))
  | .int, _ | .str, _ | .point _, _ | .param _, _ | .span, _ | .bool, _ => by simp only [HasWith]
termination_by t => t.size T

/-- Restriction of `Has`: what the layout holds of a type under a pushed table, it holds under the table before. -/
theorem Has_pull {L : Layout} {T : TypeTable} (d : CheckedDecl T.size) {t : Ty} (h : L.Has (T.push d) t) : L.Has T t :=
  HasWith.mono (Le.refl L) (HasDsl_pull d) t (HasWith_pull d t h)

theorem HasWiths.mono {T : TypeTable} {L L' : Layout} (h : Le L L') {D D' : Dsl → List Ty → Prop}
    (hD : ∀ k a, D k a → D' k a) (ts : List Ty) (hh : HasWiths L D T ts) : HasWiths L' D' T ts :=
  fun t ht => HasWith.mono h hD t (hh t ht)

theorem HasDsl.mono {T : TypeTable} {L L' : Layout} (h : Le L L') (k : Dsl) (a : List Ty) (hk : HasDsl L T k a) :
    HasDsl L' T k a := by
  unfold HasDsl at hk ⊢
  split at hk
  · obtain ⟨hs, hf⟩ := hk
    exact ⟨by rw [requestFields_le h]; exact fun fs hfs => HasWiths.mono h (fun _ _ _ => trivial) fs (hs fs hfs),
      isSome_le h hf⟩
  · trivial

theorem foldlMem_le {α : Type} : (xs : List α) → (f : (x : α) → x ∈ xs → Layout → Layout) →
    (∀ x (h : x ∈ xs) L, Le L (f x h L)) → (L : Layout) → Le L (foldlMem xs L f)
  | [], _, _, L => Le.refl L
  | _ :: xs, _, hf, L => (hf _ _ L).trans (foldlMem_le xs _ (fun y _ L => hf y _ L) _)

section
variable {slots : Ty → Nat} {dsl : Layout → Dsl → List Ty → Layout} {T : TypeTable}

theorem addTyWith_le (hd : ∀ L k a, Le L (dsl L k a)) : (L : Layout) → (t : Ty) → Le L (addTyWith slots dsl T L t)
  | L, .tuple ts => by
    rw [addTyWith_tuple]
    exact (foldlMem_le ts _ (fun u _ L => addTyWith_le hd L u) L).trans (push_le _ _ _)
  | L, .adt i a => by
    rw [addTyWith_adt]
    exact (foldlMem_le _ _ (fun (v : Alt Ty) _ L => foldlMem_le v.tys _ (fun u _ L => addTyWith_le hd L u) L) L).trans
      (push_le _ _ _)
  | L, .id => by rw [addTyWith]; exact push_le _ _ _
  | L, .list t => by
    rw [addTyWith]; exact ((addTyWith_le hd L t).trans (push_le _ _ _)).trans (push_le _ _ _)
  | L, .bag t => by
    rw [addTyWith]; exact ((addTyWith_le hd L t).trans (push_le _ _ _)).trans (push_le _ _ _)
  | L, .table k v => by
    rw [addTyWith]
    exact (((addTyWith_le hd L k).trans (addTyWith_le hd _ v)).trans (push_le _ _ _)).trans (push_le _ _ _)
  | L, .fn ps r => by
    rw [addTyWith_fn]
    exact (foldlMem_le ps _ (fun u _ L => addTyWith_le hd L u) L).trans (addTyWith_le hd _ r)
  | L, .dsl k a => by rw [addTyWith]; exact hd L k a
  | L, .int | L, .str | L, .point _ | L, .param _ | L, .span | L, .bool => by rw [addTyWith]; exact Le.refl L
termination_by _ t => t.size T

theorem addTysWith_le (hd : ∀ L k a, Le L (dsl L k a)) (L : Layout) (ts : List Ty) :
    Le L (addTysWith slots dsl T L ts) :=
  foldlMem_le ts _ (fun u _ L => addTyWith_le hd L u) L

theorem addTyssWith_le (hd : ∀ L k a, Le L (dsl L k a)) (L : Layout) (vs : List (Alt Ty)) :
    Le L (addTyssWith slots dsl T L vs) :=
  foldlMem_le vs _ (fun v _ L => addTysWith_le hd L v.tys) L

variable {D : Layout → Dsl → List Ty → Prop}

/-- Adding the types in turn, each one's `HasWith` survives the later ones. -/
theorem addTysWith_hasMem (hd : ∀ L k a, Le L (dsl L k a)) (hDm : ∀ L L', Le L L' → ∀ k a, D L k a → D L' k a) :
    (ts : List Ty) → (∀ t ∈ ts, ∀ L, HasWith (addTyWith slots dsl T L t) (D (addTyWith slots dsl T L t)) T t) →
    (L : Layout) → HasWiths (addTysWith slots dsl T L ts) (D (addTysWith slots dsl T L ts)) T ts
  | [], _, _ => nofun
  | t :: ts, ih, L => by
    have h1 := addTysWith_le (slots := slots) (T := T) hd (addTyWith slots dsl T L t) ts
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact HasWith.mono h1 (hDm _ _ h1) u (ih u List.mem_cons_self L)
    · exact addTysWith_hasMem hd hDm ts (fun t' h => ih t' (List.mem_cons_of_mem _ h)) _ u hu

theorem addTyssWith_hasMem (hd : ∀ L k a, Le L (dsl L k a)) (hDm : ∀ L L', Le L L' → ∀ k a, D L k a → D L' k a) :
    (vs : List (Alt Ty)) →
    (∀ v ∈ vs, ∀ t ∈ v.tys, ∀ L, HasWith (addTyWith slots dsl T L t) (D (addTyWith slots dsl T L t)) T t) →
    (L : Layout) → HasWithss (addTyssWith slots dsl T L vs) (D (addTyssWith slots dsl T L vs)) T vs
  | [], _, _ => nofun
  | v :: vs, ih, L => by
    have h1 := addTyssWith_le (slots := slots) (T := T) hd (addTysWith slots dsl T L v.tys) vs
    intro w hw u hu
    rcases List.mem_cons.1 hw with rfl | hw
    · exact HasWith.mono h1 (hDm _ _ h1) u
        (addTysWith_hasMem hd hDm _ (fun t ht => ih w List.mem_cons_self t ht) L u hu)
    · exact addTyssWith_hasMem hd hDm vs (fun v' h => ih v' (List.mem_cons_of_mem _ h)) _ w hw u hu

theorem addTyWith_has (hd : ∀ L k a, Le L (dsl L k a)) (hDm : ∀ L L', Le L L' → ∀ k a, D L k a → D L' k a)
    (hD : ∀ L k a, D (dsl L k a) k a) : (L : Layout) → (t : Ty) →
    HasWith (addTyWith slots dsl T L t) (D (addTyWith slots dsl T L t)) T t
  | L, .tuple ts => by
    rw [addTyWith_tuple]
    exact HasWith_tuple.2 ⟨HasWiths.mono (push_le _ _ _) (hDm _ _ (push_le _ _ _)) ts
      (addTysWith_hasMem hd hDm ts (fun t _ L => addTyWith_has hd hDm hD L t) L), find?_push _ _ _⟩
  | L, .adt i a => by
    rw [addTyWith_adt]
    exact HasWith_adt.2 ⟨fun v hv t ht => HasWith.mono (push_le _ _ _) (hDm _ _ (push_le _ _ _)) t
      (addTyssWith_hasMem hd hDm _ (fun _ _ t _ L => addTyWith_has hd hDm hD L t) L v hv t ht), find?_push _ _ _⟩
  | L, .id => by rw [addTyWith]; exact HasWith_id.2 (find?_push _ _ _)
  | L, .list t => by
    rw [addTyWith]
    have h2 := (push_le (addTyWith slots dsl T L t) (.tuple [Ty.bool, t]) 0).trans (push_le _ (.list t) (slots (.list t)))
    exact HasWith_list.2 ⟨HasWith.mono h2 (hDm _ _ h2) t (addTyWith_has hd hDm hD L t),
      isSome_le (push_le _ _ _) (find?_push _ _ _), find?_push _ _ _⟩
  | L, .bag t => by
    rw [addTyWith]
    have h2 := (push_le (addTyWith slots dsl T L t) (.tuple [Ty.bool, t]) 0).trans (push_le _ (.bag t) (slots (.bag t)))
    exact HasWith_bag.2 ⟨HasWith.mono h2 (hDm _ _ h2) t (addTyWith_has hd hDm hD L t),
      isSome_le (push_le _ _ _) (find?_push _ _ _), find?_push _ _ _⟩
  | L, .table k v => by
    rw [addTyWith]
    have h2 := (push_le (addTyWith slots dsl T (addTyWith slots dsl T L k) v) (.tuple [Ty.bool, k, v]) 0).trans
      (push_le _ (.table k v) (slots (.table k v)))
    have h3 := (addTyWith_le hd _ v).trans h2
    exact HasWith_table.2 ⟨HasWith.mono h3 (hDm _ _ h3) k (addTyWith_has hd hDm hD L k),
      HasWith.mono h2 (hDm _ _ h2) v (addTyWith_has hd hDm hD _ v),
      isSome_le (push_le _ _ _) (find?_push _ _ _), find?_push _ _ _⟩
  | L, .fn ps r => by
    rw [addTyWith_fn]
    have h1 := addTyWith_le (slots := slots) (T := T) hd (addTysWith slots dsl T L ps) r
    exact HasWith_fn.2 ⟨HasWiths.mono h1 (hDm _ _ h1) ps
      (addTysWith_hasMem hd hDm ps (fun t _ L => addTyWith_has hd hDm hD L t) L), addTyWith_has hd hDm hD _ r⟩
  | L, .dsl k a => by rw [addTyWith]; exact HasWith_dsl.2 (hD L k a)
  | L, .int | L, .str | L, .point _ | L, .param _ | L, .span | L, .bool => by rw [addTyWith]; simp only [HasWith]
termination_by _ t => t.size T

theorem addTysWith_has (hd : ∀ L k a, Le L (dsl L k a)) (hDm : ∀ L L', Le L L' → ∀ k a, D L k a → D L' k a)
    (hD : ∀ L k a, D (dsl L k a) k a) (L : Layout) (ts : List Ty) :
    HasWiths (addTysWith slots dsl T L ts) (D (addTysWith slots dsl T L ts)) T ts :=
  addTysWith_hasMem hd hDm ts (fun t _ L => addTyWith_has hd hDm hD L t) L

end

theorem fold_le (slots : Ty → Nat) (T : TypeTable) : (fss : List (List Ty)) → (L : Layout) →
    Le L (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) T L fs) L)
  | [], L => Le.refl L
  | fs :: fss, L => (addTysWith_le (fun L _ _ => Le.refl L) L fs).trans (fold_le slots T fss _)

theorem fold_has (slots : Ty → Nat) (T : TypeTable) : (fss : List (List Ty)) → (L : Layout) →
    ∀ fs ∈ fss, HasWiths (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) T L fs) L) (fun _ _ => True) T fs
  | [], _, _, h => nomatch h
  | fs :: fss, L, fs', h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact HasWiths.mono (fold_le slots T fss _) (fun _ _ _ => trivial) fs'
        (addTysWith_has (D := fun _ _ _ => True) (fun L _ _ => Le.refl L) (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ => trivial) L fs')
    · exact fold_has slots T fss _ fs' h

theorem addRequest_le (slots : Ty → Nat) (T : TypeTable) (L : Layout) (e : Ty) : Le L (addRequest slots T L e) :=
  (fold_le slots T _ L).trans (push_le _ _ _)

theorem addRequest_has (slots : Ty → Nat) (T : TypeTable) (L : Layout) (e : Ty) :
    HasDsl (addRequest slots T L e) T .request [e] := by
  refine ⟨?_, find?_push _ _ _⟩
  rw [requestFields_le (addRequest_le slots T L e)]
  exact fun fs h =>
    HasWiths.mono (push_le _ _ _) (fun _ _ _ => trivial) fs (fold_has slots T _ L fs h)

theorem addTys_has (slots : Ty → Nat) (T : TypeTable) (L : Layout) (ts : List Ty) :
    HasWiths (addTys slots T L ts) (HasDsl (addTys slots T L ts) T) T ts := by
  unfold addTys
  refine addTysWith_has (D := fun L => HasDsl L T) ?_ (fun _ _ h => HasDsl.mono h) ?_ L ts
  · intro L k a
    split
    · exact addRequest_le _ _ L _
    · exact Le.refl L
  · intro L k a
    split
    · exact addRequest_has _ _ L _
    · unfold HasDsl; split <;> simp_all

theorem sort?_of_find {T : TypeTable} {L : Layout} : (t : Ty) → t.sorted T = true → (L.find? t).isSome = true → (L.sort? t).isSome = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .dsl .fresh _, _, _ => rfl
  | .tuple _, _, hf | .adt _ _, _, hf | .id, _, hf | .list _, _, hf | .bag _, _, hf | .table _ _, _, hf
  | .fn _ _, _, hf | .param _, _, hf => by simpa only [sort?, Option.isSome_map] using hf
  | .dsl k a, _, hf => by cases k <;> first | rfl | simpa only [sort?, Option.isSome_map] using hf

end Layout


section
variable {L : Layout} {D : Dsl → List Ty → Prop} {W : AtomCheck} {T : TypeTable}

theorem atomsFieldsMem_total (d k : Nat) : (ts : List Ty) → (x : Tm (.dt d)) → (j : Nat) →
    (f : (t : Ty) → t ∈ ts → B (Tm (L.sort t)) → OptionT B (Tm .bool)) →
    (∀ t (h : t ∈ ts) y, OTotal (f t h y)) → OTotal (atomsFieldsMem L d k ts x j f)
  | [], _, _, _, _ => OTotal.lift _
  | t :: ts, x, j, f, hf => by
    simp only [atomsFieldsMem]
    exact OTotal.bind (hf t _ _) fun _ => OTotal.bind (atomsFieldsMem_total d k ts x (j + 1) _ fun u h y => hf u _ y)
      fun _ => OTotal.lift _

theorem atomsAltsMem_total (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Tm (.dt d)) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → B (Tm (L.sort t)) → OptionT B (Tm .bool)) →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) y, OTotal (f a ha t ht y)) → OTotal (atomsAltsMem L W d k vs x f)
  | _, [], _, _, _ => OTotal.lift _
  | k, a :: vs, x, f, hf => by
    simp only [atomsAltsMem]
    exact OTotal.bind (atomsFieldsMem_total d k a.tys x 0 _ (hf a List.mem_cons_self)) fun _ =>
      OTotal.bind (atomsAltsMem_total d (k + 1) vs x _ fun b h => hf b _) fun _ =>
        OTotal.bind (OTotal.lift _) fun _ => OTotal.lift _

/-- A type the layout holds, with SMT values and (for a keyed check) keyable keys, has an atoms check on every value. -/
theorem atomsT_total : (t : Ty) → Layout.HasWith L D T t → t.embeddable T = true →
    (W.keyed = true → t.keysKeyable T = true) → (x : B (Tm (L.sort t))) → OTotal (atomsT L W T t x)
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => by
    simp only [atomsT]; exact OTotal.lift _
  | .id, hh, _, _, _ => by
    simp only [atomsT]
    refine OTotal.bind (OTotal.mk_some (Layout.HasWith_id.1 hh)) fun _ => ?_
    otot
  | .dsl k a, _, he, _, x => by
    simp only [Ty.embeddable_dsl, beq_iff_eq] at he; subst he; simp only [atomsT]; otot
  | .adt i a, hh, he, hk, x => by
    obtain ⟨hvs, hf⟩ := Layout.HasWith_adt.1 hh
    have he := Ty.embeddable_adt.1 he
    simp only [Ty.keysKeyable_adt, List.all_eq_true] at hk
    simp only [atomsT]
    refine OTotal.bind (OTotal.mk_some hf) fun _ => OTotal.bind (OTotal.lift _) fun _ => ?_
    exact atomsAltsMem_total _ 0 _ _ _ fun v hv t ht y =>
      atomsT_total t (hvs v hv t ht) (he v hv t ht) (fun h => hk h v hv t ht) y
  | .tuple ts, hh, he, hk, x => by
    obtain ⟨hts, hf⟩ := Layout.HasWith_tuple.1 hh
    have he := Ty.embeddable_tuple.1 he
    simp only [Ty.keysKeyable_tuple, Ty.keysKeyables_iff] at hk
    simp only [atomsT]
    refine OTotal.bind (OTotal.mk_some hf) fun _ => OTotal.bind (OTotal.lift _) fun _ => ?_
    exact atomsFieldsMem_total _ 0 ts _ 0 _ fun t ht y => atomsT_total t (hts t ht) (he t ht) (fun h => hk h t ht) y
  | .bag t, hh, he, hk, x => by
    obtain ⟨ht, hf1, hf2⟩ := Layout.HasWith_bag.1 hh
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
    simp only [Ty.embeddable, Ty.sorted_bag, Ty.isStructureFree_bag, Ty.keysKeyable_bag] at he hk
    simp only [atomsT, Layout.coll?_of hd hdt]
    refine OTotal.bind (OTotal.lift _) fun _ => OTotal.bind (OTotal.lift _) fun _ => OTotal.bind
      (OTotal.mapM (fun sl => OTotal.bind (OTotal.lift _) fun _ => OTotal.bind
        (atomsT_total t ht (by simpa [Ty.embeddable] using he) hk _) fun _ => OTotal.lift _) _) fun _ => OTotal.lift _
  | .list t, hh, he, hk, x => by
    obtain ⟨ht, hf1, hf2⟩ := Layout.HasWith_list.1 hh
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
    simp only [Ty.embeddable, Ty.sorted_list, Ty.isStructureFree_list, Ty.keysKeyable_list] at he hk
    simp only [atomsT, Layout.coll?_of hd hdt]
    refine OTotal.bind (OTotal.lift _) fun _ => OTotal.bind (OTotal.lift _) fun _ => OTotal.bind
      (OTotal.mapM (fun sl => OTotal.bind (OTotal.lift _) fun _ => OTotal.bind
        (atomsT_total t ht (by simpa [Ty.embeddable] using he) hk _) fun _ => OTotal.lift _) _) fun _ => OTotal.lift _
  | .table k w, hh, he, hk, x => by
    obtain ⟨hk', hw, hf1, hf2⟩ := Layout.HasWith_table.1 hh
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
    simp only [Ty.embeddable_table, Bool.and_eq_true] at he
    simp only [Ty.keysKeyable_table, Bool.and_eq_true] at hk
    have hq : (k.eqable T || !W.keyed) = true := by
      cases hW : W.keyed
      · simp
      · simp [eqable_of_isKeyable k he.1 (hk hW).1]
    simp only [atomsT, Layout.coll?_of hd hdt, hq, ↓reduceIte]
    refine OTotal.bind (OTotal.lift _) fun _ => OTotal.bind (OTotal.lift _) fun _ => OTotal.bind
      (OTotal.mapM (fun sl => OTotal.bind
        (atomsT_total k hk' he.1 (fun h => keysKeyable_of_isKeyable k (hk h).1) _) fun _ => OTotal.bind
        (atomsT_total w hw he.2 (fun h => (hk h).2) _) fun _ => OTotal.bind (OTotal.lift _) fun _ =>
          OTotal.bind (OTotal.lift _) fun _ => OTotal.lift _) _) fun _ => ?_
    split
    · exact OTotal.bind (OTotal.lift _) fun _ => OTotal.bind (OTotal.lift _) fun _ => OTotal.lift _
    · exact OTotal.lift _
  | .fn .., _, he, _, _ | .param _, _, he, _, _ => by simp [Ty.embeddable] at he
termination_by t => t.size T


theorem sort?_of_has : (t : Ty) → L.Has T t → t.sorted T = true → (L.sort? t).isSome = true
  | .tuple _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_tuple.1 h).2
  | .adt _ _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_adt.1 h).2
  | .id, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_id.1 h)
  | .list _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_list.1 h).2.2
  | .bag _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_bag.1 h).2.2
  | .table _ _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_table.1 h).2.2.2
  | .int, _, _ | .str, _, _ | .point _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .fn _ _, _, hs | .param _, _, hs => by simp at hs
  | .dsl k a, hh, hs => by
    replace hh := Layout.HasWith_dsl.1 hh
    by_cases hk : ∃ e, k = .request ∧ a = [e]
    · obtain ⟨e, rfl, rfl⟩ := hk
      exact Layout.sort?_of_find _ hs hh.2
    · rw [Ty.sorted_dsl fun e he ha => hk ⟨e, he, ha⟩] at hs
      cases k <;> first | rfl | simp at hs

end

end Tazuna.Smt
