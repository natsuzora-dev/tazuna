import Tazuna.Semantics.Rename

/-! A value of a type within a table means the same under a larger table (`Ty.semWith_le`): `Ty.pullV` reads it under the larger,
`Ty.pushV` under the smaller, and relations of values do not see which. -/

namespace Tazuna.Ir

section
variable {T T' : TypeTable} {D : Dsl → List Ty → Carrier} (hT : T.Le T')

/-- A value read under `T` as the same value read under `T'`. -/
def Ty.pullV {t : Ty} (h : t.within T.has = true) (y : (Ty.semWith D T t).1) : (Ty.semWith D T' t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_le hT h)).symm y

/-- A value read under `T'` as the same value read under `T`. -/
def Ty.pushV {t : Ty} (h : t.within T.has = true) (x : (Ty.semWith D T' t).1) : (Ty.semWith D T t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_le hT h)) x

def Ty.pullAlts {vs : List (Alt Ty)} (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.has = true)
    (y : (Ty.semAltsWith D T vs).1) : (Ty.semAltsWith D T' vs).1 :=
  cast (congrArg Sigma.fst (Ty.semAltsWith_le hT h)).symm y

@[simp] theorem Ty.pushV_pullV {t : Ty} (h : t.within T.has = true) (y : (Ty.semWith D T t).1) :
    Ty.pushV hT h (Ty.pullV hT h y) = y := by simp [Ty.pushV, Ty.pullV]

/-- Reading values under the smaller table keeps whether they are equal. -/
theorem Ty.pushV_beq {t : Ty} (h : t.within T.has = true) (x y : (Ty.semWith D T' t).1) :
    (Ty.semWith D T t).2 (Ty.pushV hT h x) (Ty.pushV hT h y) = (Ty.semWith D T' t).2 x y := cast_sem _ _ (Ty.semWith_le hT h) x y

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

/-- A declared type's value pulled to `T'` is its variants' value pulled, read at the same variants. -/
theorem Ty.pullV_adt {n : TypeName} {args : List Ty} (h : (Ty.adt n args).within T.has = true)
    (y : (Ty.semWith D T (.adt n args)).1) :
    Adt.toAlts (Ty.pullV hT h y) =
      cast (congrArg (fun vs => (Ty.semAltsWith D T' vs).1)
        (TypeDecl.altsAt_le hT (Ty.within_adt.1 h).1 args).symm)
        (Ty.pullAlts hT (TypeDecl.altsAt_within (Ty.within_adt.1 h).2) (Adt.toAlts y)) := by
  simp only [Adt.toAlts, Ty.pullV, Ty.pullAlts, cast_cast]

end

section
variable {T T' : TypeTable} (hT : T.Le T') {T'' : TypeTable} {D D' : Dsl → List Ty → Carrier}

theorem Dens.rel2_pull : {ts : List Ty} → {r : (t : Ty) → t ∈ ts → (Ty.semWith D T' t).1 → (Ty.semWith D' T'' t).1 → Prop} →
    {r' : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D' T'' t).1 → Prop} →
    (∀ t m (h : t.within T.has = true) y z, r t m (Ty.pullV hT h y) z ↔ r' t m y z) → (h : (Ty.tuple ts).within T.has = true) →
    (y : (Ty.semsWith D T ts).1) → (z : (Ty.semsWith D' T'' ts).1) →
    (Dens.Rel2 (T := T') ts r (Ty.pullV (t := .tuple ts) hT h y) z ↔ Dens.Rel2 (T := T) ts r' y z)
  | [], _, _, _, _, (), () => Iff.rfl
  | t :: ts, _, _, hr, h, y, z => by
    have h' := Ty.within_tuple.1 h
    have ht := h' t List.mem_cons_self
    have hts : (Ty.tuple ts).within T.has = true := Ty.within_tuple.2 fun u hu => h' u (List.mem_cons_of_mem _ hu)
    rw [Ty.pullV_tuple hT h ht hts y]
    exact and_congr (hr t _ ht y.1 z.1) (Dens.rel2_pull (fun u m => hr u (List.mem_cons_of_mem _ m)) hts y.2 z.2)

theorem Alts.rel2_pull : {vs : List (Alt Ty)} →
    {r : (v : Fin vs.length) → (Ty.semsWith D T' (vs.get v).tys).1 → (Ty.semsWith D' T'' (vs.get v).tys).1 → Prop} →
    {r' : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semsWith D' T'' (vs.get v).tys).1 → Prop} →
    (∀ v (h : (Ty.tuple (vs.get v).tys).within T.has = true) y z, r v (Ty.pullV (t := .tuple _) hT h y) z ↔ r' v y z) →
    (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.has = true) → (y : (Ty.semAltsWith D T vs).1) → (z : (Ty.semAltsWith D' T'' vs).1) →
    (Alts.Rel2 r (Ty.pullAlts hT h y) z ↔ Alts.Rel2 r' y z)
  | [], _, _, _, _, y, _ => nomatch y
  | a :: vs, _, _, hr, h, y, z => by
    have ha : (Ty.tuple a.tys).within T.has = true := Ty.within_tuple.2 (h a List.mem_cons_self)
    have hvs := fun b hb => h b (List.mem_cons_of_mem a hb)
    match y, z with
    | .inl y, .inl z => rw [Ty.pullAlts_inl hT a vs h ha y]; exact hr ⟨0, by simp⟩ ha y z
    | .inr y, .inr z => rw [Ty.pullAlts_inr hT a vs h hvs y]; exact Alts.rel2_pull (fun v => hr v.succ) hvs y z
    | .inl y, .inr z => rw [Ty.pullAlts_inl hT a vs h ha y]; exact Iff.rfl
    | .inr y, .inl z => rw [Ty.pullAlts_inr hT a vs h hvs y]; exact Iff.rfl

theorem Ty.relWith_pull {RD : (k : Dsl) → (a : List Ty) → (D k a).1 → (D' k a).1 → Prop} {R : ValRen} : (t : Ty) →
    (h : t.within T.has = true) → (y : (Ty.semWith D T t).1) → (z : (Ty.semWith D' T'' t).1) →
    (Ty.relWith (T := T') RD R t (Ty.pullV hT h y) z ↔ Ty.relWith (T := T) RD R t y z)
  | .int, _, _, _ | .str, _, _, _ | .span, _, _, _ | .bool, _, _, _ | .point _, _, _, _ | .id, _, _, _ | .param _, _, _, _
  | .dsl .., _, _, _ => by simp only [Ty.relWith] <;> exact Iff.rfl
  | .list t, h, ys, zs => by
    have ht : t.within T.has = true := by simpa using h
    refine Ty.relWith_list.trans (Iff.trans ?_ Ty.relWith_list.symm)
    rw [Ty.pullV_list hT h ht]
    exact forall2_map_left_iff.trans (forall2_congr fun y z => Ty.relWith_pull t ht y z)
  | .bag t, h, ys, zs => by
    have ht : t.within T.has = true := by simpa using h
    refine Ty.relWith_bag.trans (Iff.trans ?_ Ty.relWith_bag.symm)
    rw [Ty.pullV_bag hT h ht]
    exact Multi.map_left_iff.trans (Multi.congr fun y z => Ty.relWith_pull t ht y z)
  | .table k w, h, y, z => by
    have hk := (Ty.within_table.1 h).1
    have hw := (Ty.within_table.1 h).2
    rw [Ty.relWith_table, Ty.relWith_table, Ty.pullV_table hT h hk hw]
    exact Multi.map_left_iff.trans (Multi.congr fun _ _ => and_congr (Ty.relWith_pull k hk _ _) (Ty.relWith_pull w hw _ _))
  | .tuple ts, h, y, z => by
    rw [Ty.relWith_tuple, Ty.relWith_tuple]
    exact Dens.rel2_pull hT (fun t _ ht y z => Ty.relWith_pull t ht y z) h y z
  | .fn ps r, h, f, g => by
    have hps : (Ty.tuple ps).within T.has = true := Ty.within_tuple.2 (Ty.within_fn.1 h).1
    have hr := (Ty.within_fn.1 h).2
    have app (xs : (Ty.semsWith D T ps).1) :
        (Ty.pullV hT h f : (Ty.semWith D T' (.fn ps r)).1) (Ty.pullV (t := .tuple ps) hT hps xs) = Ty.pullV hT hr (f xs) := by
      unfold Ty.pullV; exact cast_fn _ _ _ f xs
    rw [Ty.relWith_fn, Ty.relWith_fn]
    constructor
    · intro H xs zs hx
      have := H (Ty.pullV (t := .tuple ps) hT hps xs) zs ((Dens.rel2_pull hT (fun t _ ht y z => Ty.relWith_pull t ht y z) hps xs zs).2 hx)
      rw [app] at this
      exact (Ty.relWith_pull r hr _ _).1 this
    · intro H xs zs hx
      obtain ⟨xs, rfl⟩ : ∃ ys, xs = Ty.pullV (t := .tuple ps) hT hps ys := ⟨_, (Ty.pullV_pushV (t := .tuple ps) hT hps xs).symm⟩
      erw [app]
      exact (Ty.relWith_pull r hr _ _).2 (H _ zs ((Dens.rel2_pull hT (fun t _ ht y z => Ty.relWith_pull t ht y z) hps _ zs).1 hx))
  | .adt n args, h, y, z => by
    have e := TypeDecl.altsAt_le hT (Ty.within_adt.1 h).1 args
    have hw := TypeDecl.altsAt_within (T := T) (n := n) (Ty.within_adt.1 h).2
    have step (h' : TypeDecl.altsAt T'' n args = TypeDecl.altsAt T n args) :
        Ty.relWith (T := T') RD R (.adt n args) (Ty.pullV hT h y) z ↔ Ty.relWith (T := T) RD R (.adt n args) y z := by
      rw [Ty.relWith_adt_of e h', Ty.relWith_adt_of rfl h', Ty.pullV_adt, cast_cast, cast_eq]
      exact Alts.rel2_pull hT (fun _ ht y z => Dens.rel2_pull hT (fun t _ ht y z => Ty.relWith_pull t ht y z) ht y z) hw _ _
    constructor <;> intro hr
    · have hr' := hr
      rw [Ty.relWith] at hr'
      exact (step (hr'.1.trans e)).1 hr
    · have hr' := hr
      rw [Ty.relWith] at hr'
      exact (step hr'.1).2 hr
termination_by t => t.size T

theorem Ty.rel0_push_left {R : ValRen} {t : Ty} (h : t.within T.has = true) {x : t.den0 T'} {z : t.den0 T''} :
    Ty.rel0 R t (Ty.pushV hT h x) z ↔ Ty.rel0 R t x z := by
  rw [← Ty.pullV_pushV hT h x, Ty.pushV_pullV]; exact (Ty.relWith_pull hT t h _ z).symm

theorem Ty.rel0_push_right {R : ValRen} {t : Ty} (h : t.within T.has = true) {x : t.den0 T'} {z : t.den0 T''} :
    Ty.rel0 R t z (Ty.pushV hT h x) ↔ Ty.rel0 R t z x :=
  Ty.rel0_inv.trans ((Ty.rel0_push_left hT h).trans Ty.rel0_inv.symm)

end

end Tazuna.Ir
