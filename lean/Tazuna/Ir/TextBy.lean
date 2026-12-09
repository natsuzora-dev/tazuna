import Tazuna.Ir.Builtin
import Tazuna.Ir.TyWithin

namespace Tazuna.Ir

theorem mapM_isSome_of {α β : Type} {f : α → Option β} : (xs : List α) → (∀ x ∈ xs, (f x).isSome = true) →
    (xs.mapM f).isSome = true
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 (mapM_isSome_of xs fun x' hx' => h x' (by simp [hx']))
    simp [List.mapM_cons, hy, hys]

theorem within_head {n : Nat} : {t : Ty} → t.within n = true → ∀ u ∈ t.head.parts, u.within n = true
  | .point .day, _, _, hu | .point .ms, _, _, hu | .int, _, _, hu | .str, _, _, hu | .bool, _, _, hu | .span, _, _, hu
  | .id, _, _, hu | .param _, _, _, hu => by simp [Ty.head, TyHead.parts] at hu
  | .list _, h, _, hu | .bag _, h, _, hu => by simp [Ty.head, TyHead.parts] at hu; subst hu; simpa using h
  | .table _ _, h, _, hu => by
    simp [Ty.head, TyHead.parts] at hu
    rcases hu with rfl | rfl
    · exact (Ty.within_table.1 h).1
    · exact (Ty.within_table.1 h).2
  | .tuple _, h, u, hu => by simp only [Ty.head, TyHead.parts] at hu; exact Ty.within_tuple.1 h u hu
  | .dsl _ _, h, u, hu => by simp only [Ty.head, TyHead.parts] at hu; exact Ty.within_dsl.1 h u hu
  | .adt _ _ _, h, u, hu => by simp only [Ty.head, TyHead.parts] at hu; exact (Ty.within_adt.1 h).2.1 u hu
  | .fn _ _, h, u, hu => by
    simp only [Ty.head, TyHead.parts, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact (Ty.within_fn.1 h).2
    · exact (Ty.within_fn.1 h).1 u hu

theorem decl_lt {n i : Nat} {args : List Ty} : {t : Ty} → t.head = .decl i args → t.within n = true → i < n
  | .adt _ _ _, hh, h => by simp only [Ty.head, TyHead.decl.injEq] at hh; obtain ⟨rfl, -⟩ := hh; exact (Ty.within_adt.1 h).1
  | .point .day, hh, _ | .point .ms, hh, _ | .int, hh, _ | .str, hh, _ | .bool, hh, _ | .span, hh, _ | .id, hh, _
  | .param _, hh, _ | .list _, hh, _ | .bag _, hh, _ | .table _ _, hh, _ | .tuple _, hh, _ | .dsl _ _, hh, _
  | .fn _ _, hh, _ => by simp [Ty.head] at hh

theorem paramsBelow_head {n : Nat} : {t : Ty} → t.paramsBelow n = true → ∀ u ∈ t.head.parts, u.paramsBelow n = true
  | .point .day, _, _, hu | .point .ms, _, _, hu | .int, _, _, hu | .str, _, _, hu | .bool, _, _, hu | .span, _, _, hu
  | .id, _, _, hu | .param _, _, _, hu => by simp [Ty.head, TyHead.parts] at hu
  | .list _, h, _, hu | .bag _, h, _, hu => by
    simp [Ty.head, TyHead.parts] at hu; subst hu; simpa [Ty.paramsBelow] using h
  | .table _ _, h, _, hu => by
    simp [Ty.head, TyHead.parts] at hu
    simp only [Ty.paramsBelow, Bool.and_eq_true] at h
    rcases hu with rfl | rfl
    · exact h.1
    · exact h.2
  | .tuple _, h, u, hu | .dsl _ _, h, u, hu => by
    simp only [Ty.head, TyHead.parts] at hu; simp only [Ty.paramsBelow, Ty.paramsBelows_iff] at h; exact h u hu
  | .adt _ _ _, h, u, hu => by
    simp only [Ty.head, TyHead.parts] at hu
    simp only [Ty.paramsBelow, Bool.and_eq_true, Ty.paramsBelows_iff] at h; exact h.1 u hu
  | .fn _ _, h, u, hu => by
    simp only [Ty.head, TyHead.parts, List.mem_cons] at hu
    simp only [Ty.paramsBelow, Bool.and_eq_true, Ty.paramsBelows_iff] at h
    rcases hu with rfl | hu
    · exact h.2
    · exact h.1 u hu

theorem param_lt {n k : Nat} : {t : Ty} → t.head = .param k → t.paramsBelow n = true → k < n
  | .param _, hh, h => by simp only [Ty.head, TyHead.param.injEq] at hh; subst hh; simpa [Ty.paramsBelow] using h
  | .point .day, hh, _ | .point .ms, hh, _ | .int, hh, _ | .str, hh, _ | .bool, hh, _ | .span, hh, _ | .id, hh, _
  | .adt _ _ _, hh, _ | .list _, hh, _ | .bag _, hh, _ | .table _ _, hh, _ | .tuple _, hh, _ | .dsl _ _, hh, _
  | .fn _ _, hh, _ => by simp [Ty.head] at hh

/-- A type within a table names only declared types `name` finds, so it has a text. -/
theorem Ty.textBy_isSome {name : Nat → Option String} {n : Nat} (hname : ∀ i, i < n → (name i).isSome = true) :
    (k : Nat) → (t : Ty) → sizeOf t < k → t.within n = true → (t.textBy name).isSome = true
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, t, hk, h => by
    have ih : ∀ u ∈ t.head.parts, (u.textBy name).isSome = true := fun u hu =>
      Ty.textBy_isSome hname k u (by have := Ty.sizeOf_head t u hu; omega) (within_head h u hu)
    rw [Ty.textBy]
    split
    · rename_i i args hh
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hname i (decl_lt hh h))
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mapM_isSome_of (f := fun x : {u // u ∈ args} => Ty.textBy name x.1)
        args.attach fun x _ => ih x.1 (by rw [hh]; exact x.2))
      simp [ha, hb]
    · rename_i nm args hh
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mapM_isSome_of (f := fun x : {u // u ∈ args} => Ty.textBy name x.1)
        args.attach fun x _ => ih x.1 (by rw [hh]; exact x.2))
      simp [hb]
    · rename_i ts hh
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mapM_isSome_of (f := fun x : {u // u ∈ ts} => Ty.textBy name x.1)
        ts.attach fun x _ => ih x.1 (by rw [hh]; exact x.2))
      simp [hb]
    · rename_i ps r hh
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mapM_isSome_of (f := fun x : {u // u ∈ ps} => Ty.textBy name x.1)
        ps.attach fun x _ => ih x.1 (by rw [hh]; exact List.mem_cons_of_mem _ x.2))
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (ih r (by rw [hh]; exact List.mem_cons_self))
      simp [hb, hc]
    · rfl

end Tazuna.Ir
