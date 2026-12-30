import Next.Ask.Den
import Next.Ask.Sound
import Std.Data.String.ToNat

/-! The signature a question is read under declares the datatype of every type, and there is one such
signature: `Ty.key` gives two types two texts, so no two declarations meet under one name. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-! ## One text for one type -/

/-- Text that says where it ends. -/
private theorem digits_inj : ∀ {xs ys : List Char} {r s : List Char},
    (∀ c, c ∈ xs → c ≠ ':') → (∀ c, c ∈ ys → c ≠ ':') → xs ++ ':' :: r = ys ++ ':' :: s →
    xs = ys ∧ r = s
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: _, _, _, _, hy, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (hy y (by simp))
  | x :: _, [], _, _, hx, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (hx x (by simp))
  | x :: xs, y :: ys, _, _, hx, hy, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, g⟩ := digits_inj (fun c hc => hx c (by simp [hc]))
        (fun c hc => hy c (by simp [hc])) h
      exact ⟨rfl, g⟩

theorem digit_of_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit = true := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, String.toList_ofList] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem toString_inj {m n : Nat} (h : (toString m).toList = (toString n).toList) : m = n :=
  Nat.repr_inj.1 (String.toList_inj.1 h)

private theorem lengthed_inj {a b : String} {r s : List Char}
    (h : (lengthed a).toList ++ r = (lengthed b).toList ++ s) : a = b ∧ r = s := by
  have colon : ∀ {n : Nat} c, c ∈ (toString n).toList → c ≠ ':' := fun c hc he => by
    have := digit_of_repr hc
    rw [he] at this
    exact absurd this (by decide)
  have col : ":".toList = [':'] := rfl
  simp only [lengthed, String.toList_append, col, List.append_assoc, List.cons_append,
    List.nil_append] at h
  obtain ⟨hl, h⟩ := digits_inj colon colon h
  have hl := toString_inj hl
  have := List.append_inj h (by simpa only [String.length_toList] using hl)
  exact ⟨String.toList_inj.1 this.1, this.2⟩

mutual

theorem Ty.key_app : ∀ {t u : Ty} {r s : List Char},
    t.key.toList ++ r = u.key.toList ++ s → t = u ∧ r = s
  | .atom a, .atom b, _, _, h => by
      cases a <;> cases b <;> simp_all [Ty.key, Atom.name]
  | .data n cs, .data m ds, _, _, h => by
      simp only [Ty.key, String.toList_append, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := lengthed_inj (List.append_cancel_left h)
      obtain ⟨rfl, h2⟩ := Ctors.key_app h1
      exact ⟨rfl, h2⟩
  | .list a, .list b, _, _, h => by
      simp only [Ty.key, String.toList_append, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := Ty.key_app (List.append_cancel_left h)
      exact ⟨rfl, h1⟩
  | .bag a, .bag b, _, _, h => by
      simp only [Ty.key, String.toList_append, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := Ty.key_app (List.append_cancel_left h)
      exact ⟨rfl, h1⟩
  | .table k v, .table k' v', _, _, h => by
      simp only [Ty.key, String.toList_append, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := Ty.key_app (List.append_cancel_left h)
      obtain ⟨rfl, h2⟩ := Ty.key_app h1
      exact ⟨rfl, h2⟩
  | .atom a, .data .., _, _, h | .atom a, .list _, _, _, h | .atom a, .table .., _, _, h
  | .atom a, .bag _, _, _, h => by cases a <;> simp [Ty.key, Atom.name] at h
  | .data .., .atom a, _, _, h | .list _, .atom a, _, _, h | .table .., .atom a, _, _, h
  | .bag _, .atom a, _, _, h => by cases a <;> simp [Ty.key, Atom.name] at h
  | .data .., .list _, _, _, h | .data .., .table .., _, _, h | .data .., .bag _, _, _, h
  | .list _, .data .., _, _, h | .list _, .table .., _, _, h | .list _, .bag _, _, _, h
  | .table .., .data .., _, _, h | .table .., .list _, _, _, h | .table .., .bag _, _, _, h
  | .bag _, .data .., _, _, h | .bag _, .list _, _, _, h | .bag _, .table .., _, _, h => by
      simp [Ty.key] at h

theorem Ctors.key_app : ∀ {t u : Ctors} {r s : List Char},
    t.key.toList ++ r = u.key.toList ++ s → t = u ∧ r = s
  | .nil, .nil, _, _, h => by simpa [Ctors.key] using h
  | .cons n fs cs, .cons m gs ds, _, _, h => by
      simp only [Ctors.key, String.toList_append, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := lengthed_inj (List.append_cancel_left h)
      obtain ⟨rfl, h2⟩ := Fields.key_app h1
      obtain ⟨rfl, h3⟩ := Ctors.key_app h2
      exact ⟨rfl, h3⟩
  | .nil, .cons .., _, _, h | .cons .., .nil, _, _, h => by simp [Ctors.key] at h

theorem Fields.key_app : ∀ {t u : Fields} {r s : List Char},
    t.key.toList ++ r = u.key.toList ++ s → t = u ∧ r = s
  | .nil, .nil, _, _, h => by simpa [Fields.key] using h
  | .cons none t fs, .cons none u gs, _, _, h => by
      simp only [Fields.key, String.toList_append, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := Ty.key_app (List.append_cancel_left h)
      obtain ⟨rfl, h2⟩ := Fields.key_app h1
      exact ⟨rfl, h2⟩
  | .cons (some _) t fs, .cons (some _) u gs, _, _, h => by
      simp only [Fields.key, String.toList_append, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := lengthed_inj (List.append_cancel_left h)
      obtain ⟨rfl, h2⟩ := Ty.key_app h1
      obtain ⟨rfl, h3⟩ := Fields.key_app h2
      exact ⟨rfl, h3⟩
  | .nil, .cons none .., _, _, h | .nil, .cons (some _) .., _, _, h
  | .cons none .., .nil, _, _, h | .cons (some _) .., .nil, _, _, h
  | .cons none .., .cons (some _) .., _, _, h | .cons (some _) .., .cons none .., _, _, h => by
      simp [Fields.key] at h

end

/-- **Two types with one text are one type.** -/
theorem Ty.key_inj {t u : Ty} (h : t.key = u.key) : t = u :=
  (Ty.key_app (r := []) (s := []) (by rw [h])).1

theorem dtName_inj {t u : Ty} (h : dtName t = dtName u) : t = u := by
  refine Ty.key_inj (String.toList_inj.1 ?_)
  have := congrArg String.toList h
  simpa [dtName, String.toList_append] using this

/-! ## The signature -/

/-- The signature gives the datatype of an id, and of every custom type a solver compares with its
own equality, the constructors they have. -/
structure Declared (sig : Sig) : Prop where
  id : sig idName = [[.int, .str], [.int]]
  data : ∀ dn cs, (Ty.data dn cs).simple = true → sig (dtName (.data dn cs)) = ctorSrts cs

open Classical in
/-- The one signature that declares every type. -/
noncomputable def sigOf : Sig := fun name =>
  if name = idName then [[.int, .str], [.int]]
  else if h : ∃ dn cs, name = dtName (.data dn cs) then ctorSrts h.choose_spec.choose else []

theorem declared_sigOf : Declared sigOf where
  id := by simp [sigOf]
  data dn cs _ := by
    have hid : dtName (.data dn cs) ≠ idName := fun h => by cases dtName_inj h
    have h : ∃ dn' cs', dtName (.data dn cs) = dtName (.data dn' cs') := ⟨dn, cs, rfl⟩
    have hc := dtName_inj h.choose_spec.choose_spec
    simp only [Ty.data.injEq] at hc
    rw [sigOf, ite_eq_right hid, dite_eq_left h]
    exact congrArg ctorSrts hc.2.symm

mutual

/-- What a value of a type is to the solver belongs to the type's sort. -/
theorem toSVal_has {sig : Sig} (hd : Declared sig) : ∀ {t : Ty} {v : Val}, t.simple = true →
    Val.Has t v → SVal.Has sig (toSVal t v) (srtOf t)
  | .atom a, v, _, h => by
      cases a <;> cases v <;> simp only [Val.Has] at h <;>
        try (simp only [toSVal, srtOf, SVal.Has])
      rename_i i
      cases i
      · rw [toSVal]
        show _ ∧ _
        exact ⟨rfl, _, by rw [hd.id]; rfl, by simp [SVal.HasL, SVal.Has]⟩
      · rw [toSVal]
        show _ ∧ _
        exact ⟨rfl, _, by rw [hd.id]; rfl, by simp [SVal.HasL, SVal.Has]⟩
  | .data dn cs, .con k xs, hs, h => by
      rw [Val.Has] at h
      obtain ⟨ss, hk, hss⟩ := toSVals_has hd (dataSimple hs) h
      rw [toSVal]
      exact ⟨rfl, ss, by rw [hd.data dn cs hs]; exact hk, hss⟩
  | .data _ _, .b _, _, h | .data _ _, .n _, _, h | .data _ _, .s _, _, h | .data _ _, .id _, _, h
  | .data _ _, .lst _, _, h | .data _ _, .tbl _, _, h | .data _ _, .bag _, _, h => by
      simp [Val.Has] at h
  | .list a, _, hs, _ => absurd hs (simple_list a)
  | .table k v, _, hs, _ => absurd hs (simple_table k v)
  | .bag a, _, hs, _ => absurd hs (simple_bag a)

theorem toSVals_has {sig : Sig} (hd : Declared sig) : ∀ {cs : Ctors} {k : Nat} {xs : List Val},
    cs.simple = true → Val.HasCtors cs k xs →
    ∃ ss, (ctorSrts cs)[k]? = some ss ∧ SVal.HasL sig (toSVals cs k xs) ss
  | .nil, _, _, _, h => by simp [Val.HasCtors] at h
  | .cons _ fs _, 0, _, hs, h => by
      rw [Val.HasCtors] at h
      rw [toSVals]
      exact ⟨fieldSrts fs, rfl, toFields_has hd (headSimple hs) h⟩
  | .cons _ _ _, _ + 1, _, hs, h => by
      rw [Val.HasCtors] at h
      rw [toSVals]
      exact toSVals_has hd (tailSimple hs) h

theorem toFields_has {sig : Sig} (hd : Declared sig) : ∀ {fs : Fields} {xs : List Val},
    fs.simple = true → Val.HasFields fs xs → SVal.HasL sig (toFields fs xs) (fieldSrts fs)
  | .nil, [], _, _ => by rw [toFields, fieldSrts]; trivial
  | .nil, _ :: _, _, h => by simp [Val.HasFields] at h
  | .cons _ _ _, [], _, h => by simp [Val.HasFields] at h
  | .cons _ _ _, _ :: _, hs, h => by
      rw [Val.HasFields] at h
      rw [toFields, fieldSrts]
      exact ⟨toSVal_has hd (fieldSimple hs) h.1, toFields_has hd (restSimple hs) h.2⟩

end

end Tazuna.Ask
