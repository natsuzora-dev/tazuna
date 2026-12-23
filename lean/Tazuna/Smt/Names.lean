import Tazuna.Smt.State
import Tazuna.Smt.CodeInjective
import Tazuna.Semantics.Run

/-! The check that a state's names stay below its counter. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

section
variable {M : SolverModel} {L : Layout T} {N : Nat}

theorem multi_self_iff {α : Type} {r : α → α → Prop} (hs : ∀ a b, r a b → r a a) {xs : List α} :
    Multi r xs xs ↔ ∀ y ∈ xs, r y y :=
  ⟨fun ⟨_, h, _⟩ y hy => let ⟨_, _, hz⟩ := forall2_mem_left h y hy; hs _ _ hz,
    fun h => Multi.of_forall2 (forall2_refl_of h)⟩

theorem relV_self_below {t : Ty} (hc : t.comparable T = true) {x y : t.den T} (h : Ty.relV (PartialBijection.below N) t x y) :
    Ty.relV (PartialBijection.below N) t x x := by
  have hd := Ty.isStructureFree_of_comparable t hc
  have h0 := Ty.self_of_below (PartialBijection.below_fixes N) t hc (Ty.rel0_down hd hd h)
  have h1 := Ty.relV_up_of (T := T) hd hd h0
  rwa [Ty.up_down] at h1

end

section
variable {L : Layout T}
open TermTable

/-- What the names check of a value of type `t` claims at `X`: in every model it holds exactly where the value `w`
relates to one whose fresh ids are below the counter `n`. -/
def NamesClaim {b : TermTable} (n : TmIn b .int) (t : Ty) (w : SolverModel → Val) (X : TermTable) (c : Tm .bool) : Prop :=
  ∀ M {v : t.den T}, RelV L t v (w M) → (X.Holds M c ↔ Ty.relV (PartialBijection.below (n.bound M)) t v v)

theorem namesFields_keeps {b : TermTable} {n : TmIn b .int} (d k : Nat) : (ts : List Ty) →
    {f : (t : Ty) → t ∈ ts → Option (Check b (L.sort t))} →
    {g : Nat → {u : TermTable} → b.Le u → TmIn u (.dt d) → Build u (TmIn · .bool)} → atomsFieldsMem L d k ts f = some g →
    (∀ t (ht : t ∈ ts) p, f t ht = some p → ∀ {u : TermTable} (h : b.Le u) {y : Read u (L.sort t)} {w},
      y.Gives w → (p h y).Keeps fun X c => NamesClaim (L := L) (T := T) n t w X c.tm) →
    (j : Nat) → {u : TermTable} → (h : b.Le u) → (x : TmIn u (.dt d)) →
    (g j h x).Keeps fun X c => ∀ M vs, X.den M x.id = .ctor d k vs → ∀ {v : Ty.dens T ts}, RelVs L ts v (vs.drop j) →
      (X.Holds M c.tm ↔ Ty.relsV (PartialBijection.below (n.bound M)) ts v v)
  | [], f, g, hg, _, _, _, _, _ => by
    simp only [atomsFieldsMem, Option.some.injEq] at hg; subst hg
    exact (G.lit_holds true).mono fun X _ hc M _ _ _ _ => iff_of_true ((hc M).2 rfl) trivial
  | t :: ts, f, g, hg, hf, j, _, h, x => by
    simp only [atomsFieldsMem, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨p, hp, q, hq, rfl⟩ := hg
    refine Build.Keeps.bind (hf t List.mem_cons_self p hp h ((Read.gives_of x).sel k j)) fun h1 a ha => ?_
    refine Build.Keeps.bind (namesFields_keeps d k ts hq (fun u hu => hf u (List.mem_cons_of_mem _ hu)) (j + 1)
      (by le_chain) (x.lift h1)) fun h2 as has => ?_
    refine (G.and_holds _ _).mono fun X hX hr M vs hxv v hv => ?_
    have l2 := (G.and _ _).le.trans hX
    obtain ⟨v1, vr⟩ := v
    obtain ⟨w, ws, hd, hw, hws⟩ := hv
    have hj : vs[j]? = some w := by
      have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
    have hsel : M.sel d k j (x.den M) = w := by
      rw [← x.den_at (h1.trans (h2.trans l2)) M, hxv]; simp [hj]
    rw [hr M, TmIn.lift_tm, ha X (by le_chain) M (by show RelV L t _ (M.sel d k j (x.den M)); rw [hsel]; exact hw),
      has X l2 M vs hxv (hj1 ▸ hws)]
    rfl

theorem namesAlts_keeps {b : TermTable} {n : TmIn b .int} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    {f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Option (Check b (L.sort t))} →
    {g : {u : TermTable} → b.Le u → TmIn u (.dt d) → Build u (TmIn · .bool)} →
    atomsAltsMem L (.names n) d k vs f = some @g →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) p, f a ha t ht = some p → ∀ {u : TermTable} (h : b.Le u)
      {y : Read u (L.sort t)} {w}, y.Gives w → (p h y).Keeps fun X c => NamesClaim (L := L) (T := T) n t w X c.tm) →
    {u : TermTable} → (h : b.Le u) → (x : TmIn u (.dt d)) →
    (g h x).Keeps fun X c => ∀ M {v : Ty.alts T vs}, RelAlts L d k vs v (X.den M x.id) →
      (X.Holds M c.tm ↔ Alts.Rel2 (fun _ x y => Ty.relsV (PartialBijection.below (n.bound M)) _ x y) v v)
  | _, [], f, g, hg, _, _, _, _ => by
    simp only [atomsAltsMem, Option.some.injEq] at hg; subst hg
    exact fun _ _ _ v => nomatch v
  | k, a :: vs, f, g, hg, hf, _, h, x => by
    simp only [atomsAltsMem, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨p, hp, q, hq, rfl⟩ := hg
    refine Build.Keeps.bind (namesFields_keeps d k a.tys hp (hf a List.mem_cons_self) 0 h x) fun h1 c hc => ?_
    refine Build.Keeps.bind (namesAlts_keeps d (k + 1) vs hq (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (by le_chain) (x.lift h1)) fun h2 r hr => ?_
    refine Build.Keeps.bind (G.is_keeps _) fun h3 i hi => ?_
    refine (G.ite_holds _ _ _).mono fun X hX ho M v hv => ?_
    have l3 := (G.ite _ _ _).le.trans hX
    have hiM : X.Holds M i.tm ↔ (X.den M x.id).is d k = true := by
      rw [Holds, show X.den M i.tm.id = _ from hi X l3 M]; rfl
    rw [ho M, hiM, TmIn.lift_tm, TmIn.lift_tm]
    cases v with
    | inl v =>
      obtain ⟨vals, hxv, hvs⟩ := hv
      have e := hc X (by le_chain) M vals hxv (by rw [List.drop_zero]; exact hvs)
      simp only [hxv, Val.is, beq_self_eq_true, Bool.and_self, forall_const, not_true_eq_false, false_imp_iff, and_true]
      exact e
    | inr v =>
      obtain ⟨j, _, hxv, hj⟩ := relAlts_index d (k + 1) vs v _ hv
      have e := hr X (by le_chain) M hv
      simp only [hxv, Val.is, beq_self_eq_true, Bool.true_and, beq_iff_eq, show j ≠ k by omega, false_imp_iff,
        not_false_eq_true, true_and, forall_const]
      exact e

private theorem head_of_item {α : Type} {E : α → Val → Prop} (y : α) (vs : List Val) : (∃ z, vs = [z] ∧ E y z) →
    ∀ z ∈ vs.head?, E y z := fun ⟨_, h, hr⟩ _ hz => by subst h; cases hz; exact hr

theorem namesT_keeps {b : TermTable} {n : TmIn b .int} : (t : Ty) → t.comparable T = true →
    ∀ f, atomsT L (.names n) T t = some f → ∀ {u : TermTable} (h : b.Le u) {x : Read u (L.sort t)}
      {w : SolverModel → Val}, x.Gives w → (f h x).Keeps fun X c => NamesClaim (L := L) (T := T) n t w X c.tm
  | .int, _, g, hg, _, _, _, _, _ => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact (G.lit_holds true).mono fun _ _ hc M _ _ => iff_of_true ((hc M).2 rfl) (Ty.relWith_int.2 rfl)
  | .str, _, g, hg, _, _, _, _, _ => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact (G.lit_holds true).mono fun _ _ hc M _ _ => iff_of_true ((hc M).2 rfl) (Ty.relWith_str.2 rfl)
  | .span, _, g, hg, _, _, _, _, _ => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact (G.lit_holds true).mono fun _ _ hc M _ _ => iff_of_true ((hc M).2 rfl) (Ty.relWith_span.2 rfl)
  | .bool, _, g, hg, _, _, _, _, _ => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact (G.lit_holds true).mono fun _ _ hc M _ _ => iff_of_true ((hc M).2 rfl) (Ty.relWith_bool.2 rfl)
  | .point _, _, g, hg, _, _, _, _, _ => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact (G.lit_holds true).mono fun _ _ hc M _ _ => iff_of_true ((hc M).2 rfl)
      (Ty.relWith_point.2 (PartialBijection.point_of_eq rfl))
  | .dsl k _, hc, g, hg, _, h, x, w, hx => by
    cases k <;> simp at hc
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    refine Build.Keeps.bind (hx _) fun h1 y hy => ?_
    refine (namesAtom_keeps n _ y).mono fun X hX hc' M v hv => ?_
    have hv' := (RelWith_dsl L).1 hv
    change _ = Val.int (Int.ofNat v) at hv'
    rw [hc' M v (by rw [hy X ((Build.le _).trans hX) M trivial]; exact hv'), Ty.relV, Ty.relWith_dsl]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | .id, _, g, hg, _, h, x, w, hx => by
    simp only [atomsT, Option.map_eq_some_iff] at hg
    obtain ⟨dn, hf, rfl⟩ := hg
    refine Build.Keeps.bind (hx _) fun h1 y hy => ?_
    refine Build.Keeps.bind (G.is_keeps _) fun h2 i hi => ?_
    refine Build.Keeps.bind (G.not_holds _) fun h3 nn hnn => ?_
    refine Build.Keeps.bind (G.sel_keeps _) fun h4 e he => ?_
    refine Build.Keeps.bind (namesAtom_keeps n _ e) fun h5 a ha => ?_
    refine (G.or_holds _ _).mono fun X hX hc M v hv => ?_
    have l5 := (G.or _ _).le.trans hX
    have hyv := hy X (by le_chain) M trivial
    have hiM : X.Holds M i.tm ↔ (w M).is (L.dtOf .id) 0 = true := by
      rw [Holds, show X.den M i.tm.id = _ from hi X (by le_chain) M, hyv]; rfl
    have hev : X.den M e.id = M.sel (L.dtOf .id) 0 0 (w M) := by rw [he X (by le_chain) M, TmIn.lift_id, hyv]
    obtain ⟨d, _, hf', hxv⟩ := (RelWith_id L).1 hv
    rw [hf] at hf'; cases hf'
    have hd := LayoutTypes.dtOf_eq hf
    rw [hc M, TmIn.lift_tm, hnn X (by le_chain) M, hiM, Ty.relV, Ty.relWith_id]
    cases v with
    | named s =>
      refine iff_of_true (.inl ?_) (.inl ⟨s, rfl, rfl⟩)
      simp [hxv, idVal, Val.is]
    | fresh c0 i =>
      rw [ha X l5 M c0 (by rw [hev, hxv, hd]; simp [idVal, SolverModel.sel])]
      have hw : (w M).is (L.dtOf .id) 0 = true := by simp [hxv, idVal, Val.is, hd]
      simp only [hw, not_true_eq_false, false_or]
      constructor
      · intro h; exact .inr ⟨c0, c0, i, ⟨rfl, h⟩, rfl, rfl⟩
      · rintro (⟨_, h, -⟩ | ⟨c', c'', i', ⟨rfl, h⟩, e, -⟩)
        · cases h
        · cases e; exact h
  | .adt i as, hc, g, hg, _, h, x, w, hx => by
    simp only [atomsT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨dn, hf, p, hp, rfl⟩ := hg
    have ho := Ty.comparable_adt_iff.1 hc
    refine Build.Keeps.bind (hx _) fun h1 y hy => ?_
    refine (namesAlts_keeps (L := L) (T := T) _ 0 (TypeDecl.altsAt T i as) hp
      (fun a ha t ht p' hp' _ h' _ _ hy' => namesT_keeps (n := n) t (ho a ha t ht) p' hp' h' hy') _ y).mono
      fun X hX hr M v hv => ?_
    obtain ⟨d, _, hf', hv⟩ := (RelWith_adt L).1 hv
    rw [hf] at hf'; cases hf'
    rw [Ty.relV, Ty.relWith_adt]
    exact hr M (by rw [hy X ((Build.le _).trans hX) M trivial, LayoutTypes.dtOf_eq hf]; exact hv)
  | .tuple ts, hc, g, hg, _, h, x, w, hx => by
    simp only [atomsT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨dn, hf, p, hp, rfl⟩ := hg
    refine Build.Keeps.bind (hx _) fun h1 y hy => ?_
    refine (namesFields_keeps (L := L) (T := T) _ 0 ts hp (fun t ht p' hp' _ h' _ _ hy' =>
      namesT_keeps (n := n) t (Ty.comparables_iff.1 hc t ht) p' hp' h' hy') 0 _ y).mono fun X hX hr M v hv => ?_
    obtain ⟨d, _, vals, hf', hw, hvs⟩ := (RelWith_tuple L).1 hv
    rw [hf] at hf'; cases hf'
    rw [Ty.relV, Ty.relWith_tuple]
    exact hr M vals (by rw [hy X ((Build.le _).trans hX) M trivial, hw, LayoutTypes.dtOf_eq hf]) (by simpa using hvs)
  | .bag t, hc, g, hg, _, h, x, w, hx => by
    simp only [Ty.comparable_bag] at hc
    rw [atomsT] at hg
    split at hg
    case h_2 => cases hg
    rename_i d m dt p hco hi
    simp only [Option.some.injEq] at hg; subst hg
    refine (itemsCheck_keeps (α := t.den T) (E := RelV L t)
      (R := fun M v => Ty.relV (PartialBijection.below (n.bound M)) t v v) h hx fun h' y =>
      (namesT_keeps t hc p hi h' (Read.gives_of y)).mono fun X hX hr M v hv =>
        hr M (by rw [← y.den_at ((Build.le _).trans hX) M]; exact hv)).mono fun X _ hr M v hv => ?_
    obtain ⟨d', m', dt', sv, hco', hm', hw, hl, ys, hp, hh⟩ := (RelWith_bag L).1 hv
    rw [hco] at hco'; cases hco'
    rw [Ty.relV, Ty.relWith_bag, hr M sv ys (by rw [hw, LayoutTypes.dtOf_eq (LayoutTypes.coll?_eq.1 hco).1]) hm' hl
      (forall2_imp head_of_item hh)]
    refine Iff.trans ?_ (multi_self_iff (r := Ty.relV (PartialBijection.below (n.bound M)) t)
      (fun _ _ h => relV_self_below (t := t) hc h) (xs := v)).symm
    exact ⟨fun h y hy => h y (hp.mem_iff.2 hy), fun h y hy => h y (hp.mem_iff.1 hy)⟩
  | .list t, hc, g, hg, _, h, x, w, hx => by
    simp only [Ty.comparable_list] at hc
    rw [atomsT] at hg
    split at hg
    case h_2 => cases hg
    rename_i d m dt p hco hi
    simp only [Option.some.injEq] at hg; subst hg
    refine (itemsCheck_keeps (α := t.den T) (E := RelV L t)
      (R := fun M v => Ty.relV (PartialBijection.below (n.bound M)) t v v) h hx fun h' y =>
      (namesT_keeps t hc p hi h' (Read.gives_of y)).mono fun X hX hr M v hv =>
        hr M (by rw [← y.den_at ((Build.le _).trans hX) M]; exact hv)).mono fun X _ hr M v hv => ?_
    obtain ⟨d', m', dt', sv, hco', hm', hw, hl, hh⟩ := (RelWith_list L).1 hv
    rw [hco] at hco'; cases hco'
    rw [Ty.relV, Ty.relWith_list, hr M sv v (by rw [hw, LayoutTypes.dtOf_eq (LayoutTypes.coll?_eq.1 hco).1]) hm' hl
      (forall2_imp head_of_item hh)]
    exact ⟨forall2_refl_of, forall2_self⟩
  | .table k v, hc, g, hg, _, h, x, w, hx => by
    simp only [Ty.comparable_table, Bool.and_eq_true] at hc
    rw [atomsT] at hg
    split at hg
    case h_2 => cases hg
    rename_i d m dt pk pv hco hik hiv
    simp only [AtomCheck.names, Bool.not_false, Bool.or_true, ↓reduceIte, Option.some.injEq] at hg
    subst hg
    refine (entriesCheck_keeps (α := k.den T × v.den T) (E1 := fun e => RelV L k e.1) (E2 := fun e => RelV L v e.2)
      (R1 := fun M e => Ty.relV (PartialBijection.below (n.bound M)) k e.1 e.1)
      (R2 := fun M e => Ty.relV (PartialBijection.below (n.bound M)) v e.2 e.2) h hx
      (fun h' y => (namesT_keeps k hc.1 pk hik h' (Read.gives_of y)).mono fun X hX hr M e he =>
        hr M (by rw [← y.den_at ((Build.le _).trans hX) M]; exact he))
      (fun h' y => (namesT_keeps v hc.2 pv hiv h' (Read.gives_of y)).mono fun X hX hr M e he =>
        hr M (by rw [← y.den_at ((Build.le _).trans hX) M]; exact he))).mono fun X _ hr M e he => ?_
    obtain ⟨d', m', dt', sv, hco', hm', hw, hl, ys, hp, hh⟩ := (RelWith_table L).1 he
    rw [hco] at hco'; cases hco'
    rw [Ty.relV, Ty.relWith_table, hr M sv ys (by rw [hw, LayoutTypes.dtOf_eq (LayoutTypes.coll?_eq.1 hco).1]) hm' hl hh]
    refine Iff.trans ?_ (multi_self_iff
      (r := fun (e e' : k.den T × v.den T) => Ty.relV (PartialBijection.below (n.bound M)) k e.1 e'.1 ∧
        Ty.relV (PartialBijection.below (n.bound M)) v e.2 e'.2)
      (fun _ _ h => ⟨relV_self_below (t := k) hc.1 h.1, relV_self_below (t := v) hc.2 h.2⟩) (xs := e.1)).symm
    exact ⟨fun h y hy => h.1 y (hp.mem_iff.2 hy), fun h => ⟨fun y hy => h y (hp.mem_iff.1 hy), nofun⟩⟩
  | .fn .., hc, _, _, _, _, _, _, _ => by simp at hc
  | .param _, _, g, hg, _, _, _, _, _ => by simp [atomsT] at hg
termination_by t => t.size T

theorem names_rel0 {b : TermTable} {n : TmIn b .int} {t : Ty} (hc : t.comparable T = true) {w : SolverModel → Val}
    {X : TermTable} {c : Tm .bool} (h : NamesClaim (L := L) (T := T) n t w X c) {M : SolverModel} {v : t.den0 T}
    (hv : RelV (T := T) L t (Ty.up t (Ty.isStructureFree_of_comparable t hc) v) (w M)) :
    X.Holds M c ↔ Ty.rel0 (PartialBijection.below (n.bound M)) t v v :=
  (h M hv).trans (Ty.relV_up t _ _ v v)

end

section
variable (L : Layout T)

def namesStateT {v : ServiceV T} {t : TermTable} (S : StateIn L v t) : Option (Build t (TmIn · .bool)) := do
  let f ← atomsT L (.names S.fresh) T v.data
  let r ← atomsMachinesT L (.names S.fresh) v.machines
  pure ((f (.refl t) (.of S.data)).bind fun h1 c =>
    (r h1 (S.tables.lift h1)).bind fun h2 m =>
    G.and (c.lift h2) m)

end

section
variable {M : SolverModel} {L : Layout T} {N : Nat} {d e : Ty}

theorem instance_self {m : MachineV T d e} (hk : m.key.comparable T = true) (hs : m.state.comparable T = true)
    {i j : Step.Instance m} (h : Step.Instance.Rel (PartialBijection.below N) i j) : Step.Instance.Rel (PartialBijection.below N) i i := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨Ty.self_of_below (PartialBijection.below_fixes N) _ hk h1, Ty.self_of_below (PartialBijection.below_fixes N) _ hs h2⟩

theorem table_self {m : MachineV T d e} (hk : m.key.comparable T = true) (hs : m.state.comparable T = true)
    (tbl : m.table.den0 T) (h : Step.Instances.Rel (PartialBijection.below N) (instancesIn m tbl) (instancesIn m tbl)) :
    Ty.rel0 (PartialBijection.below N) m.table tbl tbl := by
  have hi := (multi_self_iff (fun _ _ h => instance_self hk hs h)).1 h
  refine Ty.relWith_table.2 (Multi.of_forall2 (forall2_refl_of fun e he => ?_))
  obtain ⟨h1, h2⟩ := hi (instOf m e.1 e.2) (List.mem_mergeSort.2 (List.mem_map_of_mem he))
  exact ⟨h1, h2⟩

open TermTable

theorem machines_names {b : TermTable} {n : TmIn b .int} {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    (∀ m ∈ ms, m.key.comparable T = true ∧ m.state.comparable T = true) → ∀ f, atomsMachinesT L (.names n) ms = some f →
    ∀ {u : TermTable} (h : b.Le u) (xs : TablesIn L ms u), (f h xs).Keeps fun X c => ∀ M sms,
      MachinesRel X M L ms xs.val sms → Step.Machines.Rel (PartialBijection.below (n.bound M)) sms sms → X.Holds M c.tm
  | [], _, f, hf, _, _, _ => by
    simp only [atomsMachinesT, Option.some.injEq] at hf; subst hf
    exact (G.lit_holds true).mono fun _ _ hc M _ _ _ => (hc M).2 rfl
  | m :: ms, hc, g, hg, _, h, ⟨.cons x xs, hxs⟩ => by
    simp only [atomsMachinesT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨f, hf, r, hr, rfl⟩ := hg
    have hm := hc m List.mem_cons_self
    have htc : m.table.comparable T = true := by
      simp only [MachineV.table, Ty.comparable_table, Bool.and_eq_true]
      exact ⟨hm.1, hm.2⟩
    refine Build.Keeps.bind (namesT_keeps m.table htc f hf h (Read.gives_of _)) fun h1 c hc1 => ?_
    refine Build.Keeps.bind (machines_names ms (fun m' hm' => hc m' (List.mem_cons_of_mem _ hm')) r hr _ _)
      fun h2 cs hcs => ?_
    refine (G.and_holds _ _).mono fun X hX ha M sms hR hrel => ?_
    have l2 := (G.and _ _).le.trans hX
    match sms, hR, hrel with
    | .cons insts sms, ⟨⟨tbl, ht, hi⟩, hr⟩, ⟨hrel1, hrels⟩ =>
      subst hi
      exact (ha M).2 ⟨(names_rel0 htc (hc1 X (by le_chain))
        (by rw [← TmIn.den_at _ (h1.trans (h2.trans l2)) M]; exact ht)).2 (table_self hm.1 hm.2 tbl hrel1),
        hcs X l2 M sms hr hrels⟩

end

theorem stateBelowCounter_names {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} {S : StateIn L v t}
    (hrc : v.data.comparable T = true)
    (hms : ∀ m ∈ v.machines, m.key.comparable T = true ∧ m.state.comparable T = true) {b : Build t (TmIn · .bool)}
    (hb : namesStateT L S = some b) : b.Keeps fun X c => ∀ M (s : State v), StateRel X M L lf S.val s →
      Step.StateBelowCounter s → X.Holds M c.tm := by
  simp only [namesStateT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
  obtain ⟨f, hf, r, hr, rfl⟩ := hb
  refine Build.Keeps.bind (namesT_keeps v.data hrc f hf _ (Read.gives_of _)) fun h1 c hc => ?_
  refine Build.Keeps.bind (machines_names v.machines hms r hr _ _) fun h2 cs hcs => ?_
  refine (G.and_holds _ _).mono fun X hX ha M s hR hs => ?_
  obtain ⟨hr, hm, -⟩ := hs (PartialBijection.below s.fresh) (PartialBijection.below_fixes _)
  have l2 := (G.and _ _).le.trans hX
  have hN : S.fresh.bound M = s.fresh := S.fresh.bound_eq (by le_chain) hR.fresh
  exact (ha M).2 ⟨(names_rel0 hrc (hc X (by le_chain))
    (by rw [← TmIn.den_at _ (h1.trans (h2.trans l2)) M]; exact hR.data)).2 (hN ▸ hr),
    hcs X l2 M _ hR.machines (hN ▸ hm)⟩

end Tazuna.Smt
