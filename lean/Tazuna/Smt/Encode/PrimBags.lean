import Tazuna.Smt.Encode.Picks

/-! The claims of the built-ins on bags. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable}

/-- Whether a function fits every item of a bag. -/
def bagFits {a r : Ty} (xs : (Ty.bag a).den T) (ψ : Fitting T (.fn [a] r)) : Prop := allFit xs fun x : a.den T => (ψ (x, ()) (Fitting.dflt _, ())).1

theorem bagOver_ok {r o : Ty} {ho : o.termCoded = true} {X : TermTable} {a : Ty} {f : (Ty.fn [.bag a, .fn [a] r] o).den T} {φ : Fitting T (.fn [.bag a, .fn [a] r] o)}
    (hφ : ∀ x g φs, (φ (x, g, ()) φs).1 ↔ bagFits x φs.2.1)
    {use : Nat → {u : TermTable} → SlotsIn u [L.sort a] → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))}
    (huse : ∀ {u} (xs : (Ty.bag a).den T) (g : (Ty.fn [a] r).den T) d dt (S : SlotsIn u [L.sort a]) (qs : TmsIn (L.sort r) u),
      collD L T (.bag a) [a] = .ok (d, S.val.length, dt) →
      (use dt S qs).Keeps fun X x => ∀ sv ys, (∀ p ∈ sv, p.2.length = 1) → ys.Perm xs →
        AlignedV X M (EBag L a) (fun y v => RelV L r (g (y, ())) v) S.val qs.val sv ys → RelV L o (f (xs, g, ())) (X.den M x.id)) :
    Rel M L X (.fn [.bag a, .fn [a] r] o) f (closed (fun xs => bagOver T a r o use xs ho) (t := t)).val ∧
      FRel M L X (.fn [.bag a, .fn [a] r] o) f φ (closed (fun xs => bagOver T a r o use xs ho) (t := t)).val :=
  rel_closed (ps := [.bag a, .fn [a] r]) (Ty.notFn_of_termCoded ho) fun xs (x, g, _) ⟨hx, hg, _⟩ =>
    onBag_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS =>
      (overSlots_keeps (ps := [a]) (α := a.den T) (fun y => (y, ())) (Fitting.dflt _, ()) eBag_rels (Rel.le h1 hg) hS
        fun h2 qs => huse x g d dt _ qs hc).mono fun _ _ _ h =>
          ⟨h.1, fun φs hs => (h.2 φs.2.1 (FRel.le h1 hs.2.1)).trans (hφ x g φs).symm⟩

theorem bagSize_ok : PrimOk T M L .bagSize := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (x, _) ⟨hx, _⟩ => onBag_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS => one_keeps ((sizeT_keeps _).mono fun X hX h => ?_)
  obtain ⟨sv, ys, hSd, -, hp, hh⟩ := hS X ((Build.le _).trans hX)
  exact (RelWith_int L).2 ((h M sv hSd).trans (by rw [← holds2_length hh, hp.length_eq]; rfl))

theorem bagCount_ok : PrimOk T M L .bagCount := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .bool) (o := .int) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => (countT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (RelWith_int L).2 ((h M sv ys (aligned_pred hA)).trans (by rw [(hp.filter _).length_eq]; rfl))

theorem bagAny_ok : PrimOk T M L .bagAny := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .bool) (o := .bool) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => (anySlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (relV_bool _ _).2 ((h M sv ys (aligned_pred hA)).trans (by rw [hp.any_eq]; exact congrArg Val.bool (toBool_ofBool (T := T) _).symm))

theorem bagAll_ok : PrimOk T M L .bagAll := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .bool) (o := .bool) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => (allSlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (relV_bool _ _).2 ((h M sv ys (aligned_pred hA)).trans (by rw [hp.all_eq]; exact congrArg Val.bool (toBool_ofBool (T := T) _).symm))

theorem bagSum_ok : PrimOk T M L .bagSum := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .int) (o := .int) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => (sumSlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (RelWith_int L).2 ((h M sv ys (alignedV_mono (V' := fun y v => v = .int (g (y, ()))) (fun _ _ h => (RelWith_int L).1 h) hA)).trans (by
      simp only [Prim.den, Builtin.sumBy, foldl_add, Int.zero_add]; exact congrArg Val.int (sum_perm (hp.map fun y => g (y, ())))))

theorem bagFilter_ok : PrimOk T M L .bagFilter := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .bool) (o := (.bag (argOf args 0))) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => keptT_keeps.mono fun X hX h sv ys hw hp hA =>
    let ⟨sv', e, hl, hh, hs⟩ := h sv ys (aligned_pred hA)
    CollAt.bag ⟨d, _, dt, sv', _, hc, e, hl, map_snd_widths hs hw, hp.filter _, hh⟩

theorem bagMap_ok : PrimOk T M L .bagMap := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  exact fun xs (x, g, _) ⟨hx, hg, _⟩ => onBag_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS =>
    .mono (mapOver_keeps (ps := [argOf args 0]) (r := argOf args 1) (α := (argOf args 0).den T) (hN := by exact fun _ hq => ⟨hq, trivial⟩) (E' := EBag L (argOf args 1)) (out := Prim.den T .bagMap pl args hp (x, g, ()))
      (fun y => (y, ())) (Fitting.dflt _, ()) eBag_rels (Rel.le h1 hg) hS (fun y => g (y, ())) (fun X y xs q _ hq => by exact ⟨_, rfl, hq⟩)
      fun v => CollAt.bag) fun _ _ _ h => ⟨h.1, fun φs hs => h.2 φs.2.1 (FRel.le h1 hs.2.1)⟩

theorem bagMinBy_ok : PrimOk T M L .bagMinBy := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  exact fun xs (x, g, _) ⟨hx, hg, _⟩ => (pickCode_keeps (fun a b => decide (a < b)) (fun a b => lt_keeps a b) (by simp) (by simp; omega) (by simp; omega)
    (Rel.here (c := xs.hd) hx) (sf := xs.tl.hd) hg).mono fun _ _ _ h => ⟨h.1, fun φs hs => h.2 φs.2.1 hs.2.1⟩

theorem bagMaxBy_ok : PrimOk T M L .bagMaxBy := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  exact fun xs (x, g, _) ⟨hx, hg, _⟩ => (pickCode_keeps (fun a b => decide (a > b)) (fun a b => lt_keeps b a) (by simp) (by simp; omega) (by simp; omega)
    (Rel.here (c := xs.hd) hx) (sf := xs.tl.hd) hg).mono fun _ _ _ h => ⟨h.1, fun φs hs => h.2 φs.2.1 hs.2.1⟩

theorem bagInsert_ok : PrimOk T M L .bagInsert := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  refine fun xs (b, x, _) ⟨hb, hx, _⟩ => termOf_keeps (T := T) (M := M) fun xt _ hxt => .bind (.ofG (lit_keeps true)) fun h1 tr htr =>
    onBag_keeps (Rel.here (c := xs.hd.up h1) (Rel.le h1 hb)) fun h2 d dt S hc hS => .ofG ?_
  refine .bind (insertSlots_keeps _ _ _ _) fun h3 r hr => .bind (slotsTerm_keeps _) fun h4 b hb => .bind (not_keeps _) fun h5 c hc' X hX => ?_
  obtain ⟨sv, ys, hSd, hw, hp, hh⟩ := hS X (by le_chain)
  obtain ⟨hSd', hpb⟩ := (hr X (by le_chain)).2 M sv true (htr X (by le_chain) M) hSd
  replace hpb : X.den M r.2.id = .bool (insertVals [X.den M xt.id] true sv).2 := hpb
  have hn : sv.length = S.val.length := (slotsDen_length hSd).symm
  have hcd : X.Holds M c.tm ↔ (insertVals [X.den M xt.id] true sv).2 = false := by
    have e : X.den M c.id = .bool (!(insertVals [X.den M xt.id] true sv).2) := (hc' X hX M).trans (by rw [TmIn.lift_id, hpb]; rfl)
    exact (iff_of_eq (congrArg (fun v => Val.toBool v = true) e)).trans (iff_of_eq (Bool.not_eq_true' _))
  have hey : EBag L (argOf args 0) x [X.den M xt.id] := ⟨_, rfl, hxt X (by le_chain) x (Rel.le (by le_chain) hx)⟩
  refine ⟨fun h => ?_, fun φs _ => ?_⟩
  · obtain ⟨ys', hl', hw', hp', hh'⟩ := insertVals_rel hw hh rfl hey (hcd.1 h)
    exact (rel_ofTerm (h := rfl) hX).2 (CollAt.bag ⟨d, _, dt, _, ys', hc, hb X (by le_chain) M _ hSd', hl'.trans hn, hw', hp'.trans (hp.cons x), hh'⟩)
  · refine hcd.trans ?_
    rw [insert_exact, ← holds2_length hh, hp.length_eq, hn, ← collD_count hc]; exact Iff.rfl

theorem bagContains_ok : PrimOk T M L .bagContains := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (b, x, _) ⟨hb, hx, _⟩ => .bind (eqFn_keeps (M := M) _) fun h1 eq heq => termOf_keeps (T := T) (M := M) fun xt _ hxt =>
    onBag_keeps (Rel.here (c := xs.hd.up h1) (Rel.le h1 hb)) fun h2 d dt S hc hS => one_keeps ?_
  refine .bind (hitQs_keeps (eq := eq.lift h2) (E := EBag L (argOf args 0)) (heq _ (.refl _)).2 _ S id ebag_first) fun h3 qs hqs =>
    (anySlotT_keeps _).mono fun X hX hr => ?_
  obtain ⟨sv, ys, hSd, -, hp, hh⟩ := hS X (h3.trans ((Build.le _).trans hX))
  have ha := (hqs X ((Build.le _).trans hX)).2 x sv ys (hxt X (h2.trans (h3.trans ((Build.le _).trans hX))) x (Rel.le (h1.trans (h2.trans (h3.trans ((Build.le _).trans hX)))) hx)) hSd hh
  refine (relV_bool _ _).2 ((hr M sv ys ha).trans ?_)
  rw [hp.any_eq]
  simp only [Prim.den, Ty.eqV_eq]
  exact congrArg Val.bool (toBool_ofBool (T := T) _).symm

theorem bagFromList_ok : PrimOk T M L .bagFromList := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  refine fun xs (x, _) ⟨hx, _⟩ => .look fun (d, n, dt) hc => .bind (.ofG (slotsOf_keeps _)) fun h1 S hS =>
    .bind (collOf_keeps (M := M) (EBag (T := T) L (argOf args 0)) _) fun h2 b hb X hX _ e => ?_
  cases e
  obtain ⟨sv, e, hl, hw, hh⟩ := list_val (Rel.here (c := xs.hd) hx) hc
  have hSd := (hS X (h2.trans hX)).2 M sv ((TmIn.den_at _ (h1.trans (h2.trans hX)) M).trans e) hl hw
  have hb := hb X hX
  refine ⟨fun h => ?_, fun φs _ => (hb.2 sv hSd hw).trans (by rw [← holds2_length hh]; exact Iff.rfl)⟩
  obtain ⟨d, n, dt, sv2, ys2, r1, r2, r3, r4, r5, r6⟩ := hb.1 sv x hSd hw hh h
  exact (rel_ofTerm (h := rfl) hX).2 (CollAt.bag ⟨d, n, dt, sv2, ys2, r1, r2, r3, r4, r5, r6⟩)

end Tazuna.Smt
