import Tazuna.Image
import Tazuna.Semantics.Retable

/-! A structure-free value written so that no two values of its type are written the same. -/

namespace Tazuna.Ir

open Tazuna.Trace CanonicalWire

instance : Image IdV where
  image
    | .fresh s i => node 0 [image s, image i]
    | .named n => node 1 [image n]
  inj {a b} h := by
    cases a <;> cases b <;> simp only [node_inj, List.cons.injEq, and_true, true_and, Nat.reduceEqDiff, false_and] at h
    · rw [Image.inj h.1, Image.inj h.2]
    · rw [Image.inj h]

section
variable {T : TypeTable}

/-- A function has no text, so all are written alike: no value a program names holds one (`Ty.holdsFn`). -/
def Ty.valueImage : (t : Ty) → t.den0 T → CanonicalWire
  | .int, n | .span, n | .point _, n => image (show Int from n)
  | .bool, b => image (show Bool from b)
  | .str, s => image (show Str from s)
  | .id, i => image (show IdV from i)
  | .list t, xs | .bag t, xs => arr ((show List (t.den0 T) from xs).map (Ty.valueImage t))
  | .tuple ts, x => arr (Dens.mapMem ts x fun t _ y => Ty.valueImage t y)
  | .adt _ _, x =>
    let y := Alts.view (Adt.toAlts x)
    node y.1.val (Dens.mapMem _ y.2 fun t _ z => Ty.valueImage t z)
  | .table k v, x => arr (x.1.map fun e => arr [Ty.valueImage k e.1, Ty.valueImage v e.2])
  | .dsl .fresh _, n => image (show Nat from n)
  | .param _, _ | .fn .., _ | .dsl .., _ => node 0 []
termination_by t => t.size T

theorem Dens.mapMem_inj {D : Dsl → List Ty → Carrier} {β : Type} : (ts : List Ty) → (f : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → β) →
    (∀ t (m : t ∈ ts) x y, f t m x = f t m y → x = y) → {x y : (Ty.semsWith D T ts).1} → mapMem ts x f = mapMem ts y f → x = y
  | [], _, _, (), (), _ => rfl
  | t :: ts, f, h, (x, xs), (y, ys), e => by
    simp only [mapMem_cons, List.cons.injEq] at e
    rw [h t List.mem_cons_self x y e.1, mapMem_inj ts _ (fun t' m => h t' (List.mem_cons_of_mem _ m)) e.2]

theorem Alts.view_injective {D : Dsl → List Ty → Carrier} : {vs : List (Alt Ty)} → {x y : (Ty.semAltsWith D T vs).1} → view x = view y → x = y
  | [], x, _, _ => nomatch x
  | _ :: _, .inl x, .inl y, h => by cases h; rfl
  | _ :: _, .inr x, .inr y, h => by
    simp only [view, Sigma.mk.injEq] at h
    have h1 := Fin.succ_inj.1 h.1
    refine congrArg Sum.inr (view_injective ?_)
    revert h
    generalize view x = a, view y = b at h1
    obtain ⟨a, x⟩ := a
    obtain ⟨b, y⟩ := b
    cases h1
    rintro ⟨-, h⟩
    cases h; rfl
  | _ :: _, .inl _, .inr _, h => absurd (congrArg (fun z => z.1.val) h) (by simp [view])
  | _ :: _, .inr _, .inl _, h => absurd (congrArg (fun z => z.1.val) h) (by simp [view])

theorem Ty.valueImage_inj : (t : Ty) → t.holdsFn T = false → (x y : t.den0 T) → t.valueImage x = t.valueImage y → x = y
  | .int, _, _, _, h | .span, _, _, _, h | .point _, _, _, _, h => by simp only [Ty.valueImage] at h; exact Image.inj (α := Int) h
  | .bool, _, _, _, h => by simp only [Ty.valueImage] at h; exact Image.inj (α := Bool) h
  | .str, _, _, _, h => by simp only [Ty.valueImage] at h; exact Image.inj (α := Str) h
  | .id, _, _, _, h => by simp only [Ty.valueImage] at h; exact Image.inj (α := IdV) h
  | .list t, hf, xs, ys, h | .bag t, hf, xs, ys, h => by
    simp only [Ty.valueImage] at h
    exact List.map_inj_right (fun _ _ => Ty.valueImage_inj t hf _ _) |>.1 (arr_inj h)
  | .tuple ts, hf, x, y, h => by
    simp only [Ty.valueImage] at h
    exact Dens.mapMem_inj ts _ (fun t m => Ty.valueImage_inj t (Ty.holdsFns_eq_false.1 hf t m)) (arr_inj h)
  | .adt n args, hf, x, y, h => by
    simp only [Ty.valueImage, node_inj] at h
    have hv : ∀ a ∈ TypeDecl.altsAt T n args, ∀ t ∈ a.tys, t.holdsFn T = false := fun a ha t ht => by
      rw [Ty.holdsFn_adt, List.any_eq_false] at hf
      have := hf a ha
      rw [Bool.not_eq_true, List.any_eq_false] at this
      simpa using this t ht
    rw [← Adt.ofAlts_toAlts x, ← Adt.ofAlts_toAlts y]
    refine congrArg Adt.ofAlts (Alts.view_injective ?_)
    revert h
    generalize Alts.view (Adt.toAlts x) = a, Alts.view (Adt.toAlts y) = b
    obtain ⟨a, x⟩ := a
    obtain ⟨b, y⟩ := b
    rintro ⟨h1, h2⟩
    obtain rfl : a = b := Fin.ext h1
    exact congrArg (Sigma.mk a) (Dens.mapMem_inj _ _ (fun t m => Ty.valueImage_inj t (hv _ (List.get_mem _ _) t m)) h2)
  | .table k v, hf, x, y, h => by
    simp only [Ty.holdsFn_table, Bool.or_eq_false_iff] at hf
    simp only [Ty.valueImage] at h
    refine Subtype.ext (List.map_inj_right (fun a b h => ?_) |>.1 (arr_inj h))
    have h := arr_inj h
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext (Ty.valueImage_inj k hf.1 _ _ h.1) (Ty.valueImage_inj v hf.2 _ _ h.2)
  | .dsl k _, _, _, _, h => by
    cases k <;> first
      | rfl
      | (simp only [Ty.valueImage] at h; exact Image.inj (α := Nat) h)
  | .param _, _, _, _, _ => rfl
termination_by t => t.size T

end

section
variable {T T' : TypeTable} (hT : T.Le T')

theorem Dens.mapMem_go_pull {D : Dsl → List Ty → Carrier} {β : Type} {ts : List Ty} {f : (t : Ty) → t ∈ ts → (Ty.semWith D T' t).1 → β}
    {f' : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → β}
    (hf : ∀ t m (h : t.within T.has = true) y, f t m (Ty.pullV hT h y) = f' t m y) : (us : List Ty) → (m : ∀ t ∈ us, t ∈ ts) →
    (h : (Ty.tuple us).within T.has = true) → (y : (Ty.semsWith D T us).1) →
    Dens.mapMem.go ts f us m (Ty.pullV (t := .tuple us) hT h y) = Dens.mapMem.go ts f' us m y
  | [], _, _, () => rfl
  | u :: us, m, h, y => by
    have h' := Ty.within_tuple.1 h
    have hu := h' u List.mem_cons_self
    have hus : (Ty.tuple us).within T.has = true := Ty.within_tuple.2 fun w hw => h' w (List.mem_cons_of_mem _ hw)
    rw [Ty.pullV_tuple hT h hu hus y]
    exact congr (congrArg List.cons (hf u _ hu y.1)) (mapMem_go_pull hf us _ hus y.2)

/-- What a function reads a declared type's values as, by the variant's number and its fields, it reads the same over the larger table. -/
theorem Alts.view_pull {D : Dsl → List Ty → Carrier} {β : Type} {f : (t : Ty) → (Ty.semWith D T' t).1 → β} {f' : (t : Ty) → (Ty.semWith D T t).1 → β} :
    {vs : List (Alt Ty)} → (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.has = true) →
    (∀ a ∈ vs, ∀ t ∈ a.tys, ∀ (hw : t.within T.has = true) (y : (Ty.semWith D T t).1), f t (Ty.pullV hT hw y) = f' t y) →
    (y : (Ty.semAltsWith D T vs).1) →
    (Alts.view (Ty.pullAlts hT h y)).1.val = (Alts.view y).1.val ∧
      Dens.mapMem _ (Alts.view (Ty.pullAlts hT h y)).2 (fun t _ z => f t z) = Dens.mapMem _ (Alts.view y).2 (fun t _ z => f' t z)
  | [], _, _, y => nomatch y
  | a :: vs, h, hs, y => by
    have ha : (Ty.tuple a.tys).within T.has = true := Ty.within_tuple.2 (h a List.mem_cons_self)
    have hvs := fun b hb => h b (List.mem_cons_of_mem a hb)
    match y with
    | .inl y => rw [Ty.pullAlts_inl hT a vs h ha y]; exact ⟨rfl, Dens.mapMem_go_pull hT (hs a List.mem_cons_self) _ _ ha y⟩
    | .inr y =>
      rw [Ty.pullAlts_inr hT a vs h hvs y]
      have := view_pull hvs (fun b hb => hs b (List.mem_cons_of_mem _ hb)) y
      exact ⟨congrArg (· + 1) this.1, this.2⟩

theorem Alts.view_cast {D : Dsl → List Ty → Carrier} {β : Type} {f : (t : Ty) → (Ty.semWith D T t).1 → β} {vs vs' : List (Alt Ty)} (e : vs = vs')
    (x : (Ty.semAltsWith D T vs).1) :
    (Alts.view (cast (congrArg (fun vs => (Ty.semAltsWith D T vs).1) e) x)).1.val = (Alts.view x).1.val ∧
      Dens.mapMem _ (Alts.view (cast (congrArg (fun vs => (Ty.semAltsWith D T vs).1) e) x)).2 (fun t _ z => f t z) =
        Dens.mapMem _ (Alts.view x).2 (fun t _ z => f t z) := by
  subst e; exact ⟨rfl, rfl⟩

theorem Ty.valueImage_list {t : Ty} (xs : (Ty.list t).den0 T) :
    Ty.valueImage (.list t) xs = arr ((show List (t.den0 T) from xs).map (Ty.valueImage t)) := by rw [Ty.valueImage]

theorem Ty.valueImage_bag {t : Ty} (xs : (Ty.bag t).den0 T) :
    Ty.valueImage (.bag t) xs = arr ((show List (t.den0 T) from xs).map (Ty.valueImage t)) := by rw [Ty.valueImage]

theorem Ty.valueImage_pull : (t : Ty) → (h : t.within T.has = true) → (y : t.den0 T) → Ty.valueImage t (Ty.pullV hT h y) = Ty.valueImage t y
  | .int, _, _ | .str, _, _ | .bool, _, _ | .param _, _, _ | .point _, _, _ | .span, _, _ | .id, _, _ => by simp only [Ty.valueImage] <;> rfl
  | .fn .., _, _ => by simp only [Ty.valueImage]
  | .dsl k _, _, _ => by cases k <;> simp only [Ty.valueImage]; rfl
  | .list t, h, y => by
    have ht : t.within T.has = true := by simpa using h
    rw [Ty.pullV_list hT h ht]
    refine (Ty.valueImage_list _).trans (Eq.trans ?_ (Ty.valueImage_list y).symm)
    exact congrArg arr ((List.map_map ..).trans (congrArg (List.map · y) (funext fun z => Ty.valueImage_pull t ht z)))
  | .bag t, h, y => by
    have ht : t.within T.has = true := by simpa using h
    rw [Ty.pullV_bag hT h ht]
    refine (Ty.valueImage_bag _).trans (Eq.trans ?_ (Ty.valueImage_bag y).symm)
    exact congrArg arr ((List.map_map ..).trans (congrArg (List.map · y) (funext fun z => Ty.valueImage_pull t ht z)))
  | .table k w, h, y => by
    have hk := (Ty.within_table.1 h).1
    have hw := (Ty.within_table.1 h).2
    simp only [Ty.valueImage, Ty.pullV_table hT h hk hw, List.map_map]
    exact congrArg arr (congrArg (List.map · y.1) (funext fun z =>
      congrArg arr (congr (congrArg List.cons (Ty.valueImage_pull k hk _)) (congrArg (fun w => [w]) (Ty.valueImage_pull w hw _)))))
  | .tuple ts, h, y => by
    rw [Ty.valueImage, Ty.valueImage]
    exact congrArg arr (Dens.mapMem_go_pull hT (fun t _ ht y => Ty.valueImage_pull t ht y) _ _ h y)
  | .adt n a, h, y => by
    rw [Ty.valueImage, Ty.valueImage, Ty.pullV_adt hT h y]
    have h1 := Alts.view_cast (f := fun t (z : t.den0 T') => Ty.valueImage t z) (TypeDecl.altsAt_le hT (Ty.within_adt.1 h).1 a).symm
      (Ty.pullAlts hT (TypeDecl.altsAt_within (Ty.within_adt.1 h).2) (Adt.toAlts y))
    have h2 := Alts.view_pull hT (f := fun t (z : t.den0 T') => Ty.valueImage t z) (f' := fun t (z : t.den0 T) => Ty.valueImage t z)
      (TypeDecl.altsAt_within (Ty.within_adt.1 h).2) (fun _ _ t _ hw z => Ty.valueImage_pull t hw z) (Adt.toAlts y)
    exact node_inj.2 ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
termination_by t => t.size T

theorem Ty.valueImage_push {t : Ty} (h : t.within T.has = true) (y : t.den0 T') : Ty.valueImage t (Ty.pushV hT h y) = Ty.valueImage t y := by
  rw [← Ty.valueImage_pull hT t h, Ty.pullV_pushV]

end

end Tazuna.Ir
