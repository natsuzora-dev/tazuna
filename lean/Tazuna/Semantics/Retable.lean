import Tazuna.Semantics.Rename

/-! A value of a type within a table means the same under a larger table (`Ty.semWith_le`): `Ty.pullV` reads it under the larger,
`Ty.pushV` under the smaller. -/

namespace Tazuna.Ir

section
variable {T T' : TypeTable} {D : Dsl → List Ty → Carrier} (hT : T.Le T')

def Ty.pullV {t : Ty} (h : t.within T.has = true) (y : (Ty.semWith D T t).1) : (Ty.semWith D T' t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_le hT h)).symm y

def Ty.pushV {t : Ty} (h : t.within T.has = true) (x : (Ty.semWith D T' t).1) : (Ty.semWith D T t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_le hT h)) x

def Ty.pullAlts {vs : List (Alt Ty)} (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.has = true)
    (y : (Ty.semAltsWith D T vs).1) : (Ty.semAltsWith D T' vs).1 :=
  cast (congrArg Sigma.fst (Ty.semAltsWith_le hT h)).symm y

@[simp] theorem Ty.pushV_pullV {t : Ty} (h : t.within T.has = true) (y : (Ty.semWith D T t).1) :
    Ty.pushV hT h (Ty.pullV hT h y) = y := by simp [Ty.pushV, Ty.pullV]

theorem Ty.map_pushV_pullV {t : Ty} (h : t.within T.has = true) (ys : List (Ty.semWith D T t).1) :
    (ys.map (Ty.pullV hT h)).map (Ty.pushV hT h) = ys := by
  simp [List.map_map, Function.comp_def]

@[simp] theorem Ty.pullV_pushV {t : Ty} (h : t.within T.has = true) (x : (Ty.semWith D T' t).1) :
    Ty.pullV hT h (Ty.pushV hT h x) = x := by simp [Ty.pushV, Ty.pullV]

theorem Ty.pullV_tuple {t : Ty} {ts : List Ty} (h : (Ty.tuple (t :: ts)).within T.has = true)
    (ht : t.within T.has = true) (hts : (Ty.tuple ts).within T.has = true) (y : (Ty.semWith D T (.tuple (t :: ts))).1) :
    Ty.pullV hT h y = ((Ty.pullV hT ht y.1, Ty.pullV hT hts y.2) : (Ty.semWith D T' (.tuple (t :: ts))).1) := by
  obtain ⟨a, b⟩ := y
  unfold Ty.pullV; exact cast_prod _ _ _ a b

theorem Ty.pullV_list {t : Ty} (h : (Ty.list t).within T.has = true) (ht : t.within T.has = true)
    (ys : (Ty.semWith D T (.list t)).1) : Ty.pullV hT h ys = ys.map (Ty.pullV hT ht) := by
  unfold Ty.pullV; exact cast_list _ _ ys

theorem Ty.pullV_bag {t : Ty} (h : (Ty.bag t).within T.has = true) (ht : t.within T.has = true)
    (ys : (Ty.semWith D T (.bag t)).1) : Ty.pullV hT h ys = ys.map (Ty.pullV hT ht) := by
  unfold Ty.pullV; exact cast_list _ _ ys

theorem Ty.pullV_table {k w : Ty} (h : (Ty.table k w).within T.has = true) (hk : k.within T.has = true)
    (hw : w.within T.has = true) (y : (Ty.semWith D T (.table k w)).1) :
    (Ty.pullV hT h y).1 = y.1.map fun p => (Ty.pullV hT hk p.1, Ty.pullV hT hw p.2) := by
  unfold Ty.pullV
  exact cast_table_val _ _ _ _ (Ty.semWith_le hT hk).symm (Ty.semWith_le hT hw).symm _ y

theorem Ty.pullAlts_inl (a : Alt Ty) (vs : List (Alt Ty)) (h : ∀ b ∈ a :: vs, ∀ u ∈ b.tys, u.within T.has = true)
    (ha : (Ty.tuple a.tys).within T.has = true) (y : (Ty.semsWith D T a.tys).1) :
    Ty.pullAlts hT h (.inl y) = .inl (Ty.pullV hT ha y) := by
  unfold Ty.pullAlts Ty.pullV
  exact cast_sumL _ (congrArg Sigma.fst (Ty.semAltsWith_le hT fun b hb => h b (List.mem_cons_of_mem _ hb))).symm _ y

theorem Ty.pullAlts_inr (a : Alt Ty) (vs : List (Alt Ty)) (h : ∀ b ∈ a :: vs, ∀ u ∈ b.tys, u.within T.has = true)
    (hvs : ∀ b ∈ vs, ∀ u ∈ b.tys, u.within T.has = true) (y : (Ty.semAltsWith D T vs).1) :
    Ty.pullAlts hT h (.inr y) = .inr (Ty.pullAlts hT hvs y) := by
  unfold Ty.pullAlts
  exact cast_sumR (congrArg Sigma.fst (Ty.semWith_le (D := D) hT (t := .tuple a.tys)
    (Ty.within_tuple.2 (h a List.mem_cons_self)))).symm _ _ y

theorem Ty.pullV_adt {n : TypeName} {args : List Ty} (h : (Ty.adt n args).within T.has = true)
    (y : (Ty.semWith D T (.adt n args)).1) :
    Adt.toAlts (Ty.pullV hT h y) =
      cast (congrArg (fun vs => (Ty.semAltsWith D T' vs).1)
        (TypeDecl.altsAt_le hT (Ty.within_adt.1 h).1 args).symm)
        (Ty.pullAlts hT (TypeDecl.altsAt_within (Ty.within_adt.1 h).2) (Adt.toAlts y)) := by
  simp only [Adt.toAlts, Ty.pullV, Ty.pullAlts, cast_cast]

end

end Tazuna.Ir
