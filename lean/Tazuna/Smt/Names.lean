import Tazuna.Smt.State
import Tazuna.Smt.CodeInjective
import Tazuna.Semantics.Run

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def AtomCheck.names (n : Tm .int) : AtomCheck := ⟨(B.lt · n), B.lit true, false⟩

section
variable {M : SolverModel} {L : Layout} {N : Nat}

theorem multi_self_iff {α : Type} {r : α → α → Prop} (hs : ∀ a b, r a b → r a a) {xs : List α} :
    Multi r xs xs ↔ ∀ y ∈ xs, r y y :=
  ⟨fun ⟨_, h, _⟩ y hy => let ⟨_, _, hz⟩ := forall2_mem_left h y hy; hs _ _ hz,
    fun h => Multi.of_forall2 (forall2_refl_of h)⟩

theorem relV_self_below {t : Ty} (hc : t.comparable T = true) {x y : t.den T} (h : Ty.relV (PartialBijection.below N) t x y) :
    Ty.relV (PartialBijection.below N) t x x := by
  have hd := Ty.isStructureFree_of_comparable t hc
  have h0 := Ty.self_of_below (PartialBijection.below_fixes N) t hc (Ty.rel0_down hd h)
  have h1 := Ty.relV_up_of (T := T) hd h0
  rwa [Ty.up_down] at h1

end

section
variable {L : Layout}
open TermTable

theorem slots_names {α : Type} {ss : List SmtSort} {X : TermTable} {M : SolverModel} {E : α → List Val → Prop}
    {R : α → Prop} : (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen X M S sv → (ys : List α) →
    Holds2 E ys sv → (cs : List (Tm .bool)) → Forall2 (fun sl c => ∀ b, X.den M sl.1.id = .bool b →
      (b = false → X.Holds M c) ∧ ∀ y, b = true → E y (sl.2.dens X M) → (X.Holds M c ↔ R y)) S cs →
    ((∀ c ∈ cs, X.Holds M c) ↔ ∀ y ∈ ys, R y)
  | [], [], _, ys, hy, [], _ => by
    cases ys with
    | nil => simp
    | cons => exact hy.elim
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, ys, hy, c :: cs, ⟨hc, hcs⟩ => by
    obtain ⟨h0, h1⟩ := hc b hf
    cases b with
    | false =>
      rw [List.forall_mem_cons, slots_names S sv hS ys (by simpa [Holds2, occupied] using hy) cs hcs]
      simp [h0 rfl]
    | true =>
      have hy' : Forall2 E ys (vs :: occupied sv) := by simpa [Holds2, occupied] using hy
      match ys, hy' with
      | y :: ys, ⟨hy1, hy2⟩ =>
        rw [List.forall_mem_cons, List.forall_mem_cons, slots_names S sv hS ys hy2 cs hcs,
          h1 y rfl (by rw [hxs]; exact hy1)]
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim
  | [], [], _, _, _, _ :: _, h | _ :: _, _ :: _, _, _, _, [], h => h.elim

theorem holds_lt {X : TermTable} {M : SolverModel} {r : Tm .bool} {x n : Tm .int} {N a : Nat}
    (h : X.den M r.id = .bool (decide ((X.den M x.id).toInt < (X.den M n.id).toInt)))
    (hn : X.den M n.id = .int (N : Int)) (hx : X.den M x.id = .int (a : Int)) : X.Holds M r ↔ a < N := by
  simp [Holds, h, hn, hx, Val.toBool, Val.toInt]

/-- What the names check of a value of type `t` claims at `X`: built there, and in every model where `n` is the
counter `N`, it holds exactly where the value `w` relates to one whose fresh ids are below `N`. -/
def NamesClaim (n : Tm .int) (t : Ty) (w : SolverModel → Val) (X : TermTable) (c : Tm .bool) : Prop :=
  c.Valid X ∧ ∀ M (N : Nat), X.den M n.id = .int (N : Int) → ∀ {v : t.den T}, RelV L t v (w M) →
    (X.Holds M c ↔ Ty.relV (PartialBijection.below N) t v v)

theorem namesFields_made {n : Tm .int} (d k : Nat) : (ts : List Ty) →
    {f : (t : Ty) → t ∈ ts → Option (B (Tm (L.sort t)) → B (Tm .bool))} → {g : Tm (.dt d) → Nat → B (Tm .bool)} →
    atomsFieldsMem L d k ts f = some g → (x : Tm (.dt d)) → (j : Nat) → {st : TermTable} →
    (∀ t (ht : t ∈ ts) p, f t ht = some p → ∀ (y : B (Tm (L.sort t))) w st', st.Le st' → BuildsVal st' y w →
      Made st' (p y st') (NamesClaim (L := L) (T := T) n t w)) → x.Valid st →
    Made st (g x j st) fun X c => c.Valid X ∧ ∀ M (N : Nat),
      X.den M n.id = .int (N : Int) → ∀ vs, X.den M x.id = .ctor d k vs → ∀ {v : Ty.dens T ts},
      RelVs L ts v (vs.drop j) → (X.Holds M c ↔ Ty.relsV (PartialBijection.below N) ts v v)
  | [], f, g, hg, x, j, st, _, hx => by
    simp only [atomsFieldsMem, Option.some.injEq] at hg; subst hg
    exact ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M _ _ _ _ _ _ =>
      iff_of_true (by simp [Holds, h.2 M, Val.toBool]) trivial⟩)
  | t :: ts, f, g, hg, x, j, st, hf, hx => by
    simp only [atomsFieldsMem, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨p, hp, q, hq, rfl⟩ := hg
    refine Made.bind' (hf t List.mem_cons_self p hp _ _ st (Le.refl _) (buildsVal_sel hx)) fun c st1 h1 hc => ?_
    refine Made.bind' (namesFields_made d k ts hq x (j + 1) (fun u hu p' hp' y w st' h' hy =>
      hf u (List.mem_cons_of_mem _ hu) p' hp' y w st' (h1.trans h') hy) (hx.le h1)) fun r st2 h2 hr => ?_
    have hm := B.and_made ((hc _ h2).1) (hr _ (Le.refl _)).1
    refine (hm.mono fun X a hX ha => ⟨ha.1, fun M N hn vs hxv v hv => ?_⟩)
    have l2X := hm.le.trans hX
    obtain ⟨v1, vr⟩ := v
    obtain ⟨w, ws, hd, hw, hws⟩ := hv
    have hj : vs[j]? = some w := by
      have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
    have hsel : M.sel d k j (st.den M x.id) = w := by
      rw [← den_le (h1.trans (h2.trans l2X)) M hx.1, hxv]; simp [hj]
    rw [holds_and (ha.2 M), (hc X (h2.trans l2X)).2 M N hn (by dsimp only; rw [hsel]; exact hw),
      (hr X l2X).2 M N hn vs hxv (hj1 ▸ hws)]
    rfl

theorem namesAlts_made {n : Tm .int} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    {f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Option (B (Tm (L.sort t)) → B (Tm .bool))} →
    {g : Tm (.dt d) → B (Tm .bool)} → atomsAltsMem L (.names n) d k vs f = some g → (x : Tm (.dt d)) →
    {st : TermTable} → (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) p, f a ha t ht = some p → ∀ (y : B (Tm (L.sort t))) w st',
      st.Le st' → BuildsVal st' y w → Made st' (p y st') (NamesClaim (L := L) (T := T) n t w)) → x.Valid st →
    Made st (g x st) fun X c => c.Valid X ∧ ∀ M (N : Nat),
      X.den M n.id = .int (N : Int) → ∀ {v : Ty.alts T vs}, RelAlts L d k vs v (X.den M x.id) →
      (X.Holds M c ↔ Alts.Rel2 (fun _ x y => Ty.relsV (PartialBijection.below N) _ x y) v v)
  | _, [], f, g, hg, x, st, _, hx => by
    simp only [atomsAltsMem, Option.some.injEq] at hg; subst hg
    simp only [AtomCheck.names]
    exact ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun _ _ _ v _ => nomatch v⟩)
  | k, a :: vs, f, g, hg, x, st, hf, hx => by
    simp only [atomsAltsMem, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨p, hp, q, hq, rfl⟩ := hg
    refine Made.bind' (namesFields_made d k a.tys hp x 0 (hf a List.mem_cons_self) hx) fun c st1 h1 hc => ?_
    refine Made.bind' (namesAlts_made d (k + 1) vs hq x (fun b hb t ht p' hp' y w st' h' hy =>
      hf b (List.mem_cons_of_mem _ hb) t ht p' hp' y w st' (h1.trans h') hy) (hx.le h1)) fun r st2 h2 hr => ?_
    refine Made.bind' (B.is_made (k := k) (hx.le (h1.trans h2))) fun g st3 h3 hg => ?_
    have hm := B.ite_made (hg _ (Le.refl _)).1 ((hc _ (h2.trans h3)).1) ((hr _ h3).1)
    refine (hm.mono fun X a' hX ha => ⟨ha.1, fun M N hn v hv => ?_⟩)
    have l3X := hm.le.trans hX
    have l2X := h3.trans l3X
    have hite := ha.2 M
    rw [(hg X l3X).2 M] at hite
    cases v with
    | inl v =>
      obtain ⟨vals, hxv, hvs⟩ := hv
      have hl : X.Holds M a' ↔ X.Holds M c := by simp [Holds, hite, hxv, Val.is]
      rw [hl]
      exact (hc X (h2.trans l2X)).2 M N hn vals hxv (by rw [List.drop_zero]; exact hvs)
    | inr v =>
      obtain ⟨j, _, hxv, hj⟩ := relAlts_index d (k + 1) vs v _ hv
      have hl : X.Holds M a' ↔ X.Holds M r := by
        simp [Holds, hite, hxv, Val.is, show j ≠ k by omega]
      rw [hl]
      exact (hr X l2X).2 M N hn hv

/-- The names checks of a one-item collection's slots: exact for every item's fresh ids being below the counter. -/
theorem names_slots1 {n : Tm .int} {t : Ty} {D dt m : Nat} {st : TermTable} {y : Tm (.dt D)} (hy : y.Valid st)
    (hn : n.Valid st) {f : B (Tm (L.sort t)) → B (Tm .bool)}
    (hrec : ∀ {st' : TermTable} {y' : B (Tm (L.sort t))} {w' : SolverModel → Val}, BuildsVal st' y' w' →
      n.Valid st' → Made st' (f y' st') (NamesClaim (L := L) (T := T) n t w')) :
    Made st ((do
        let S ← slotsOf D dt m [L.sort t] y
        B.allT (← B.mapL (fun sl => do B.or (← B.not sl.1) (← f (pure sl.2.1))) S) : B (Tm .bool)) st) fun X c => c.Valid X ∧ ∀ M (N : Nat), X.den M n.id = .int (N : Int) →
        ∀ sv, X.den M y.id = slotsVal D dt sv → sv.length = m → (∀ p ∈ sv, p.2.length = 1) →
        ∀ {ys : List (t.den T)}, Holds2 (fun y vs => ∃ z, vs = [z] ∧ RelV L t y z) ys sv →
        (X.Holds M c ↔ ∀ y ∈ ys, Ty.relV (PartialBijection.below N) t y y) := by
  refine Made.bind' (slotsOf_made (ss := [L.sort t]) (n := m) (dt := dt) hy) fun S st1 h1 hS => ?_
  have hS1 := hS _ (Le.refl _)
  have hn1 := hn.le h1
  have hmap := B.mapL_made (st0 := st1) (P := fun (sl : Slot [L.sort t]) X c => c.Valid X ∧ ∀ M (N : Nat),
      X.den M n.id = .int (N : Int) → ∀ b, X.den M sl.1.id = .bool b → (b = false → X.Holds M c) ∧
      ∀ y : t.den T, b = true → RelV L t y (X.den M sl.2.1.id) →
        (X.Holds M c ↔ Ty.relV (PartialBijection.below N) t y y))
    (f := fun sl => do B.or (← B.not sl.1) (← f (pure sl.2.1))) (Le.refl _) S fun sl hsl st' h' => by
      have hv := hS1.1 sl hsl
      refine Made.bind' (B.not_made (hv.1.le h')) fun nn st2 h2 hnn => ?_
      refine Made.bind' (hrec ((buildsVal_pure hv.2.1).le (h'.trans h2)) (hn1.le (h'.trans h2))) fun a st3 h3 ha => ?_
      have vo := B.or_made ((hnn _ h3).1) (ha _ (Le.refl _)).1
      refine (vo.mono fun X c hX hc => ⟨hc.1, fun M N hN b hb => ?_⟩)
      have l3 := vo.le.trans hX
      have e := den_le (h'.trans (h2.trans (h3.trans l3))) M hv.2.1.1
      have eo : X.den M c.id = .bool (!(X.den M sl.1.id).toBool || (X.den M a.id).toBool) := by
        rw [hc.2 M, (hnn X (h3.trans l3)).2 M]; rfl
      rw [holds_or_not eo hb]
      refine ⟨fun hb0 => by simp [hb0], fun y hbt hyv => ?_⟩
      subst hbt
      simp only [forall_const]
      exact (ha X l3).2 M N hN (by dsimp only; rw [← e]; exact hyv)
  refine Made.bind' hmap fun cs st2 h2 hcs => ?_
  have va := B.allT_made (st := st2) (as := cs) fun c hc => by
    obtain ⟨sl, -, h⟩ := forall2_mem_right (hcs _ (Le.refl _)) c hc
    exact h.1
  refine (va.mono fun X c hX hc => ⟨hc.1, fun M N hN sv hyv hm hl ys hh => ?_⟩)
  have l2 := va.le.trans hX
  have hSD : SlotsDen X M S sv := (hS X (h2.trans l2)).2.2 M sv hyv hm hl
  rw [hc.2 M]
  refine slots_names S sv hSD ys hh cs (forall2_imp (fun sl c h b hb => ?_) (hcs X l2))
  obtain ⟨f, a, ⟨⟩⟩ := sl
  refine ⟨(h.2 M N hN b hb).1, fun y hbt ⟨z, hz, hyz⟩ => ?_⟩
  simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
  exact (h.2 M N hN b hb).2 y hbt (hz ▸ hyz)

theorem namesT_made {n : Tm .int} : (t : Ty) → t.comparable T = true → {st : TermTable} → {x : B (Tm (L.sort t))} →
    {w : SolverModel → Val} → BuildsVal st x w → n.Valid st →
    ∀ f, atomsT L (.names n) T t = some f → Made st (f x st) (NamesClaim (L := L) (T := T) n t w)
  | .int, _, _, _, _, _, _, g, hg => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M _ _ _ _ =>
      iff_of_true (by simp [Holds, h.2 M, Val.toBool]) (Ty.relWith_int.2 rfl)⟩)
  | .str, _, _, _, _, _, _, g, hg => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M _ _ _ _ =>
      iff_of_true (by simp [Holds, h.2 M, Val.toBool]) (Ty.relWith_str.2 rfl)⟩)
  | .span, _, _, _, _, _, _, g, hg => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M _ _ _ _ =>
      iff_of_true (by simp [Holds, h.2 M, Val.toBool]) (Ty.relWith_span.2 rfl)⟩)
  | .bool, _, _, _, _, _, _, g, hg => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M _ _ _ _ =>
      iff_of_true (by simp [Holds, h.2 M, Val.toBool]) (Ty.relWith_bool.2 rfl)⟩)
  | .point _, _, _, _, _, _, _, g, hg => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    exact ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M _ _ _ _ =>
      iff_of_true (by simp [Holds, h.2 M, Val.toBool]) (Ty.relWith_point.2 (PartialBijection.point_of_eq rfl))⟩)
  | .dsl k _, hc, st, x, w, hx, hn, g, hg => by
    cases k <;> simp at hc
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
    have vl := B.lt_made (hy _ (Le.refl _)).1 (hn.le h1)
    refine (vl.mono fun X c hX hc' => ⟨hc'.1, fun M N hN v hv => ?_⟩)
    have hv' := (RelWith_dsl L).1 hv
    change _ = Val.int (Int.ofNat v) at hv'
    rw [holds_lt (a := v) (hc'.2 M) hN (by rw [(hy X (vl.le.trans hX)).2 M]; exact hv'), Ty.relV, Ty.relWith_dsl]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | .id, _, st, x, w, hx, hn, g, hg => by
    simp only [atomsT, Option.map_eq_some_iff] at hg
    obtain ⟨dn, hf, rfl⟩ := hg
    refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
    refine Made.bind' (B.is_made (k := 0) (hy _ (Le.refl _)).1) fun i st2 h2 hi => ?_
    refine Made.bind' (B.not_made (hi _ (Le.refl _)).1) fun nn st3 h3 hnn => ?_
    refine Made.bind' (B.sel_made (s := .int) (k := 0) (j := 0) ((hy _ (h2.trans h3)).1))
      fun e st4 h4 he => ?_
    refine Made.bind' (B.lt_made (he _ (Le.refl _)).1 (hn.le (h1.trans (h2.trans (h3.trans h4)))))
      fun a st6 h6 ha => ?_
    have vo := B.or_made ((hnn _ (h4.trans h6)).1) (ha _ (Le.refl _)).1
    refine (vo.mono fun X c hX hc => ⟨hc.1, fun M N hN v hv => ?_⟩)
    have l6 := vo.le.trans hX
    have l3 := h4.trans (h6.trans l6)
    have l2 := h3.trans l3
    have hyv := (hy X (h2.trans l2)).2 M
    obtain ⟨d, _, hf', hxv⟩ := (RelWith_id L).1 hv
    rw [hf] at hf'; cases hf'
    have hd := Layout.dtOf_eq hf
    have e1 : X.den M c.id = .bool (!((w M).is (L.dtOf .id) 0) ||
        decide ((M.sel (L.dtOf .id) 0 0 (w M)).toInt < (X.den M n.id).toInt)) := by
      rw [hc.2 M, (hnn X l3).2 M, (hi X l2).2 M, (ha X l6).2 M, (he X (h6.trans l6)).2 M, hyv]
      simp [Val.toBool, Val.toInt]
    rw [Ty.relV, Ty.relWith_id]
    cases v with
    | named s =>
      refine iff_of_true ?_ (.inl ⟨s, rfl, rfl⟩)
      simp [Holds, e1, hxv, idVal, Val.toBool, Val.is, hd]
    | fresh c0 i =>
      have hl : X.Holds M c ↔ c0 < N := by
        simp [Holds, e1, hxv, idVal, Val.toBool, Val.is, hd, SolverModel.sel, hN, Val.toInt]
      rw [hl]
      constructor
      · intro h; exact .inr ⟨c0, c0, i, ⟨rfl, h⟩, rfl, rfl⟩
      · rintro (⟨_, h, -⟩ | ⟨c', c'', i', ⟨rfl, h⟩, e, -⟩)
        · cases h
        · cases e; exact h
  | .adt i as, hc, st, x, w, hx, hn, g, hg => by
    simp only [atomsT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨dn, hf, p, hp, rfl⟩ := hg
    refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
    have ho := Ty.comparable_adt_iff.1 hc
    have hm := namesAlts_made (L := L) (T := T) (n := n) _ 0 (TypeDecl.altsAt T i as) hp y
      (fun a ha t ht p' hp' y' w' st' h' hy' => namesT_made t (ho a ha t ht) hy' (hn.le (h1.trans h')) p' hp')
      (hy _ (Le.refl _)).1
    refine hm.mono fun X c hX h => ⟨h.1, fun M N hN v hv => ?_⟩
    have hyv := (hy X (hm.le.trans hX)).2 M
    obtain ⟨d, _, hf', hv⟩ := (RelWith_adt L).1 hv
    rw [hf] at hf'; cases hf'
    rw [Ty.relV, Ty.relWith_adt]
    exact h.2 M N hN (by rw [hyv, Layout.dtOf_eq hf]; exact hv)
  | .tuple ts, hc, st, x, w, hx, hn, g, hg => by
    simp only [atomsT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨dn, hf, p, hp, rfl⟩ := hg
    refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
    have hm := namesFields_made (L := L) (T := T) (n := n) _ 0 ts hp y 0
      (fun t ht p' hp' y' w' st' h' hy' => namesT_made t (Ty.comparables_iff.1 hc t ht) hy' (hn.le (h1.trans h')) p' hp')
      (hy _ (Le.refl _)).1
    refine hm.mono fun X c hX h => ⟨h.1, fun M N hN v hv => ?_⟩
    have hyv := (hy X (hm.le.trans hX)).2 M
    obtain ⟨d, _, vals, hf', hw, hvs⟩ := (RelWith_tuple L).1 hv
    rw [hf] at hf'; cases hf'
    rw [Ty.relV, Ty.relWith_tuple]
    exact h.2 M N hN vals (by rw [hyv, hw, Layout.dtOf_eq hf]) (by simpa using hvs)
  | .bag t, hc, st, x, w, hx, hn, g, hg => by
    simp only [Ty.comparable_bag] at hc
    rw [atomsT] at hg
    rcases hco : L.coll? (.bag t) [t] with _ | ⟨d, m, dt⟩ <;> rcases hi : atomsT L (.names n) T t with _ | p <;>
      simp only [hco, hi, reduceCtorEq, Option.some.injEq] at hg
    subst hg
    refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
    have hm := names_slots1 (n := n) (m := m) (dt := dt) (hy _ (Le.refl _)).1 (hn.le h1)
      fun hy' hn' => namesT_made t hc hy' hn' p hi
    refine hm.mono fun X c hX h => ⟨h.1, fun M N hN v hv => ?_⟩
    have hyv := (hy X (hm.le.trans hX)).2 M
    obtain ⟨d', m', dt', sv, hco', hm', hw, hl, ys, hp, hh⟩ := (RelWith_bag L).1 hv
    rw [hco] at hco'; cases hco'
    rw [Ty.relV, Ty.relWith_bag, h.2 M N hN sv (by rw [hyv, hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hm' hl hh]
    refine Iff.trans ?_ (multi_self_iff (r := Ty.relV (PartialBijection.below N) t)
      (fun _ _ h => relV_self_below (t := t) hc h) (xs := v)).symm
    exact ⟨fun h y hy => h y (hp.mem_iff.2 hy), fun h y hy => h y (hp.mem_iff.1 hy)⟩
  | .list t, hc, st, x, w, hx, hn, g, hg => by
    simp only [Ty.comparable_list] at hc
    rw [atomsT] at hg
    rcases hco : L.coll? (.list t) [t] with _ | ⟨d, m, dt⟩ <;> rcases hi : atomsT L (.names n) T t with _ | p <;>
      simp only [hco, hi, reduceCtorEq, Option.some.injEq] at hg
    subst hg
    refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
    have hm := names_slots1 (n := n) (m := m) (dt := dt) (hy _ (Le.refl _)).1 (hn.le h1)
      fun hy' hn' => namesT_made t hc hy' hn' p hi
    refine hm.mono fun X c hX h => ⟨h.1, fun M N hN v hv => ?_⟩
    have hyv := (hy X (hm.le.trans hX)).2 M
    obtain ⟨d', m', dt', sv, hco', hm', hw, hl, hh⟩ := (RelWith_list L).1 hv
    rw [hco] at hco'; cases hco'
    rw [Ty.relV, Ty.relWith_list, h.2 M N hN sv (by rw [hyv, hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hm' hl hh]
    exact ⟨forall2_refl_of, forall2_self⟩
  | .table k v, hc, st, x, w, hx, hn, g, hg => by
    simp only [Ty.comparable_table, Bool.and_eq_true] at hc
    rw [atomsT] at hg
    rcases hco : L.coll? (.table k v) [k, v] with _ | ⟨d, m, dt⟩ <;> rcases hik : atomsT L (.names n) T k with _ | pk <;>
      rcases hiv : atomsT L (.names n) T v with _ | pv <;> simp only [hco, hik, hiv, reduceCtorEq] at hg
    simp only [AtomCheck.names, Bool.not_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hg
    subst hg
    refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
    refine Made.bind' (slotsOf_made (ss := [L.sort k, L.sort v]) (n := m) (dt := dt)
      (hy _ (Le.refl _)).1) fun S st2 h2 hS => ?_
    have hS2 := hS _ (Le.refl _)
    have hn2 := hn.le (h1.trans h2)
    have hmap := B.mapL_made (st0 := st2) (P := fun (sl : Slot [L.sort k, L.sort v]) X c => c.Valid X ∧ ∀ M (N : Nat),
        X.den M n.id = .int (N : Int) → ∀ b, X.den M sl.1.id = .bool b → (b = false → X.Holds M c) ∧
        ∀ (e : k.den T × v.den T), b = true → RelV L k e.1 (X.den M sl.2.1.id) → RelV L v e.2 (X.den M sl.2.2.1.id) →
        (X.Holds M c ↔ Ty.relV (PartialBijection.below N) k e.1 e.1 ∧ Ty.relV (PartialBijection.below N) v e.2 e.2))
      (f := fun sl => do
        let ck ← pk (pure sl.2.1)
        let cw ← pv (pure sl.2.2.1)
        B.or (← B.not sl.1) (← B.and ck cw)) (Le.refl _) S fun sl hsl st' h' => by
        have hv := hS2.1 sl hsl
        refine Made.bind' (namesT_made k hc.1 ((buildsVal_pure hv.2.1).le h') (hn2.le h') pk hik) fun ck st3 h3 hck => ?_
        refine Made.bind' (namesT_made v hc.2 ((buildsVal_pure hv.2.2.1).le (h'.trans h3)) (hn2.le (h'.trans h3)) pv hiv)
          fun cw st4 h4 hcw => ?_
        refine Made.bind' (B.not_made (hv.1.le (h'.trans (h3.trans h4)))) fun nn st5 h5 hnn => ?_
        refine Made.bind' (B.and_made ((hck _ (h4.trans h5)).1) ((hcw _ h5).1)) fun a st6 h6 ha => ?_
        have vo := B.or_made ((hnn _ h6).1) (ha _ (Le.refl _)).1
        refine (vo.mono fun X c hX hc' => ⟨hc'.1, fun M N hN b hb => ?_⟩)
        have l6 := vo.le.trans hX
        have l2X : st2.Le X := h'.trans (h3.trans (h4.trans (h5.trans (h6.trans l6))))
        have e1 := den_le l2X M hv.2.1.1
        have e2 := den_le l2X M hv.2.2.1.1
        have eo : X.den M c.id = .bool (!(X.den M sl.1.id).toBool || (X.den M a.id).toBool) := by
          rw [hc'.2 M, (hnn X (h6.trans l6)).2 M]; rfl
        rw [holds_or_not eo hb]
        refine ⟨fun hb0 => by simp [hb0], fun e hbt hk hw => ?_⟩
        subst hbt
        simp only [forall_const]
        rw [holds_and ((ha X l6).2 M), (hck X (h4.trans (h5.trans (h6.trans l6)))).2 M N hN (by dsimp only; rw [← e1]; exact hk),
          (hcw X (h5.trans (h6.trans l6))).2 M N hN (by dsimp only; rw [← e2]; exact hw)]
    refine Made.bind' hmap fun cs st3 h3 hcs => ?_
    have va := B.allT_made (st := st3) (as := cs) fun c hc' => by
      obtain ⟨sl, -, h⟩ := forall2_mem_right (hcs _ (Le.refl _)) c hc'
      exact h.1
    refine (va.mono fun X c hX hc' => ⟨hc'.1, fun M N hN e he => ?_⟩)
    have l3 := va.le.trans hX
    have hyv := (hy X (h2.trans (h3.trans l3))).2 M
    obtain ⟨d', m', dt', sv, hco', hm', hw, hl, ys, hp, hh⟩ := (RelWith_table L).1 he
    rw [hco] at hco'; cases hco'
    have hSD : SlotsDen X M S sv :=
      (hS X (h3.trans l3)).2.2 M sv (by rw [hyv, hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hm' hl
    rw [Ty.relV, Ty.relWith_table, hc'.2 M, slots_names (R := fun e => Ty.relV (PartialBijection.below N) k e.1 e.1 ∧
        Ty.relV (PartialBijection.below N) v e.2 e.2) S sv hSD ys hh cs
      (forall2_imp (fun sl c h b hb => ?_) (hcs X l3))]
    · refine Iff.trans ?_ (multi_self_iff
        (r := fun (e e' : k.den T × v.den T) => Ty.relV (PartialBijection.below N) k e.1 e'.1 ∧
          Ty.relV (PartialBijection.below N) v e.2 e'.2)
        (fun _ _ h => ⟨relV_self_below (t := k) hc.1 h.1, relV_self_below (t := v) hc.2 h.2⟩) (xs := e.1)).symm
      exact ⟨fun h y hy => h y (hp.mem_iff.2 hy), fun h y hy => h y (hp.mem_iff.1 hy)⟩
    · obtain ⟨f, a1, a2, ⟨⟩⟩ := sl
      refine ⟨(h.2 M N hN b hb).1, fun y hbt ⟨zk, zv, hz, hk, hv⟩ => ?_⟩
      simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact (h.2 M N hN b hb).2 y hbt hk hv
  | .fn .., hc, _, _, _, _, _, _, _ => by simp at hc
  | .param _, _, _, _, _, _, _, g, hg => by simp [atomsT] at hg
termination_by t => t.size T

theorem names_rel0 {n : Tm .int} {t : Ty} (hc : t.comparable T = true) {w : SolverModel → Val} {X : TermTable}
    {c : Tm .bool} (h : NamesClaim (L := L) (T := T) n t w X c) {M : SolverModel} {N : Nat}
    (hn : X.den M n.id = .int (N : Int)) {v : t.den0 T}
    (hv : RelV (T := T) L t (Ty.up t (Ty.isStructureFree_of_comparable t hc) v) (w M)) :
    X.Holds M c ↔ Ty.rel0 (PartialBijection.below N) t v v :=
  (h.2 M N hn hv).trans (Ty.relV_up t _ v v)

end

section
variable (L : Layout)

def namesStateT {v : ServiceV T} (S : SymState L v) : Option (B (Tm .bool)) := do
  let f ← atomsT L (.names S.fresh) T v.data
  let r ← atomsMachinesT L (.names S.fresh) v.machines S.machines
  pure do
    let c ← f (pure S.data)
    B.and c (← r)

end

section
variable {M : SolverModel} {L : Layout} {N : Nat} {d e : Ty}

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

theorem machines_names {n : Tm .int} {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    (∀ m ∈ ms, m.key.comparable T = true ∧ m.state.comparable T = true) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → {st : TermTable} → (∀ p ∈ xs.toSigma, p.2.Valid st) →
    n.Valid st → ∀ b, atomsMachinesT L (.names n) ms xs = some b →
    Made st (b st) fun X c => c.Valid X ∧ ∀ M (N : Nat),
      X.den M n.id = .int (N : Int) → ∀ sms, MachinesRel X M L ms xs sms →
      Step.Machines.Rel (PartialBijection.below N) sms sms → X.Holds M c
  | [], _, .nil, st, _, _, b, hb => by
    simp only [atomsMachinesT, Option.some.injEq] at hb; subst hb
    exact ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M _ _ _ _ _ => by simp [Holds, h.2 M, Val.toBool]⟩)
  | m :: ms, hc, .cons x xs, st, hxs, hn, b, hb => by
    simp only [atomsMachinesT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨f, hf, r, hr, rfl⟩ := hb
    have hm := hc m List.mem_cons_self
    have htc : m.table.comparable T = true := by
      simp only [MachineV.table, Ty.comparable_table, Bool.and_eq_true]
      exact ⟨hm.1, hm.2⟩
    have hx : x.Valid st := hxs _ List.mem_cons_self
    refine Made.bind' (namesT_made m.table htc (buildsVal_pure hx) hn f hf) fun c1 st1 h1 hc1 => ?_
    refine Made.bind' (machines_names ms (fun m' hm' => hc m' (List.mem_cons_of_mem _ hm')) xs
      (fun p hp => (hxs p (List.mem_cons_of_mem _ hp)).le h1) (hn.le h1) r hr) fun c2 st2 h2 hc2 => ?_
    have va := B.and_made ((hc1 _ h2).1) (hc2 _ (Le.refl _)).1
    refine (va.mono fun X c hX h => ⟨h.1, fun M N hN sms hR hrel => ?_⟩)
    have l := va.le.trans hX
    match sms, hR, hrel with
    | .cons insts sms, ⟨⟨tbl, ht, hi⟩, hr⟩, ⟨hrel1, hrels⟩ =>
      subst hi
      rw [holds_and (h.2 M)]
      exact ⟨(names_rel0 htc (hc1 X (h2.trans l)) hN
        (by rw [← den_le (h1.trans (h2.trans l)) M hx.1]; exact ht)).2 (table_self hm.1 hm.2 tbl hrel1),
        (hc2 X l).2 M N hN sms hr hrels⟩

end

theorem stateBelowCounter_names {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {S : SymState L v}
    {st : TermTable} (hS : S.Valid st) (hrc : v.data.comparable T = true)
    (hms : ∀ m ∈ v.machines, m.key.comparable T = true ∧ m.state.comparable T = true) {b : B (Tm .bool)}
    (hb : namesStateT L S = some b) : Made st (b st) fun X c => c.Valid X ∧ ∀ M (s : State v), StateRel X M L lf S s →
      Step.StateBelowCounter s → X.Holds M c := by
  simp only [namesStateT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
  obtain ⟨f, hf, r, hr, rfl⟩ := hb
  refine Made.bind' (namesT_made v.data hrc (buildsVal_pure hS.1) hS.2.2.1 f hf) fun c1 st1 h1 hc1 => ?_
  refine Made.bind' (machines_names v.machines hms S.machines
    (fun p hp => (hS.2.2.2.2.2 p hp).le h1) (hS.2.2.1.le h1) r hr) fun c2 st2 h2 hc2 => ?_
  have va := B.and_made ((hc1 _ h2).1) (hc2 _ (TermTable.Le.refl _)).1
  refine (va.mono fun X c hX h => ⟨h.1, fun M s hR hs => ?_⟩)
  obtain ⟨hr, hm, -⟩ := hs (PartialBijection.below s.fresh) (PartialBijection.below_fixes _)
  have l := va.le.trans hX
  rw [holds_and (h.2 M)]
  exact ⟨(names_rel0 hrc (hc1 X (h2.trans l)) hR.fresh
    (by rw [← TermTable.den_le (h1.trans (h2.trans l)) M hS.1.1]; exact hR.data)).2 hr,
    (hc2 X l).2 M s.fresh hR.fresh _ hR.machines hm⟩

end Tazuna.Smt
