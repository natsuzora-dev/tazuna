import Tazuna.Smt.Encode.PrimSlots

/-! The claims of the built-ins over tables. -/

namespace Tazuna.Smt

open Tazuna.Ir GrownE G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable}

/-- The slots of an empty table hold nothing. -/
theorem tabAt_empty {k w : Ty} {X : TermTable} {S : List (Slot [L.sort k, L.sort w])} {n : Nat}
    (h : ∃ vs : List Val, vs.length = 2 ∧ SlotsDen X M S (List.replicate n (false, vs))) :
    TabAt (T := T) M L X S (Builtin.tableEmpty : (Ty.table k w).den T) := by
  obtain ⟨vs, hl, hSd⟩ := h
  refine ⟨_, [], hSd, fun p hp => ?_, .refl _, by simp [Holds2, occupied_empty, Forall2]⟩
  rw [List.mem_replicate] at hp; rw [hp.2]; exact hl

/-- A table's slots, made into its term, stand for it. -/
theorem TabAt.rel {k w : Ty} {X : TermTable} {S : List (Slot [L.sort k, L.sort w])} {x : (Ty.table k w).den T} (h : TabAt M L X S x)
    {d n dt : Nat} (hc : collD L T (.table k w) [k, w] = .ok (d, n, dt)) (hl : S.length = n) {v : Val}
    (hv : ∀ sv, SlotsDen X M S sv → v = slotsVal (L.dtOf (.table k w)) dt sv) : RelV L (.table k w) x v :=
  let ⟨sv, ys, hSd, hw, hp, hh⟩ := h
  CollAt.table ⟨d, n, dt, sv, ys, hc, hv sv hSd, (slotsDen_length hSd).symm.trans hl, hw, hp, hh⟩

theorem tableNew_ok : PrimOk T M L .tableNew := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs a _ => .look fun (d, n, dt) hc => .bind (emptySlots_keeps _ n) fun h1 S hS => one_keeps ((slotsTerm_keeps _).mono fun X hX h => ?_)
  have hS := hS X ((Grown.le _).trans hX)
  exact TabAt.rel (tabAt_empty (hS.2 M)) hc hS.1 (h M)

theorem tableRemove_ok : PrimOk T M L .tableRemove := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (x, k, _) ⟨hx, hk, _⟩ => .look fun _ _ => .bind (eqFn_keeps (M := M) _) fun h1 eq heq => termOf_keeps (T := T) (M := M) fun kt _ hkt =>
    onTable_keeps (Rel.here (c := xs.hd.up h1) (Rel.le h1 hx)) fun h2 d dt S hc hS => one_keeps ?_
  refine .bind (keepQs_keeps (eq := eq.lift h2) (E := ETab L (argOf args 0) (argOf args 1)) (heq _ (.refl _)).2 _ S Prod.fst etab_first) fun h3 qs hqs =>
    .bind (filterSlots_keeps _ _ _ _) fun h4 S' hS' => (slotsTerm_keeps _).mono fun X hX hr => ?_
  have hX := (Grown.le _).trans hX
  obtain ⟨sv, ys, hSd, hw, hp, hh⟩ := hS X (by le_chain)
  have ha := (hqs X (by le_chain)).2 k sv ys (hkt X (by le_chain) k (Rel.le (by le_chain) hk)) hSd hh
  obtain ⟨sv', h1', h2', h3'⟩ := (hS' X hX).2 M sv ys ha
  have hl : sv'.length = S.val.length := (by simpa using congrArg List.length h3' : sv'.length = sv.length).trans (slotsDen_length hSd).symm
  exact CollAt.table (k := argOf args 0) (w := argOf args 1) ⟨d, _, dt, sv', _, hc, hr M sv' h1', hl, map_snd_widths h3' hw, hp.filter _,
    by simpa only [Builtin.sameKey, Ty.eqV_eq] using h2'⟩

theorem tableInsert_ok : PrimOk T M L .tableInsert := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  refine fun xs (x, k, v, _) ⟨hx, hk, hv, _⟩ => .look fun _ _ => .bind (eqFn_keeps (M := M) _) fun h1 eq heq =>
    termOf_keeps (T := T) (M := M) fun kt _ hkt => termOf_keeps (T := T) (M := M) fun vt _ hvt =>
    onTable_keeps (Rel.here (c := xs.hd.up h1) (Rel.le h1 hx)) fun h2 d dt S hc hS => .ofG ?_
  refine .bind (putSlots_keeps (eq := eq.lift h2) (heq _ (.refl _)).2 _ _ _) fun h3 r hr => .bind (slotsTerm_keeps _) fun h4 y hy X hX => ?_
  obtain ⟨sv, ys, hSd, hw, hp, hh⟩ := hS X (by le_chain)
  obtain ⟨-, hput, hfit⟩ := hr X (by le_chain)
  have hkr := hkt X (by le_chain) k (Rel.le (by le_chain) hk)
  have hn : sv.length = S.val.length := (slotsDen_length hSd).symm
  refine ⟨fun h => ?_, fun φs _ => (hfit x sv ys k hSd hp hh hkr v).trans ?_⟩
  · obtain ⟨sv', ys', hSd', hl', hw', hp', hh'⟩ := hput x sv ys k v hSd hw hp hh hkr (hvt X (by le_chain) v (Rel.le (by le_chain) hv)) h
    exact (rel_ofTerm (h := rfl) hX).2 (CollAt.table (k := argOf args 0) (w := argOf args 1)
      ⟨d, _, dt, sv', ys', hc, hy X hX M sv' hSd', hl'.trans hn, hw', hp', hh'⟩)
  · rw [hn, ← collD_count hc]; exact Iff.rfl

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

theorem tableFromList_ok : PrimOk T M L .tableFromList := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  refine fun xs (x, _) ⟨hx, _⟩ => .look fun (d, n, dt) hc => .look fun (dl, nl, dtl) hcl => .bind (eqFn_keeps (M := M) _) fun h1 eq heq =>
    .look fun dp hdp => .bind (emptySlots_keeps _ n) fun h2 S0 hS0 => .ofG ?_
  refine .bind (slotsOf_keeps _) fun h3 P hP => .bind (putFrom_keeps d dt dp (tupleD_ok hdp) (eq := eq.lift (h2.trans h3)) (heq _ (.refl _)).2 _ _ _)
    fun h4 r hr => .bind (slotsTerm_keeps _) fun h5 y hy X hX => ?_
  obtain ⟨sv, e, hl, hw, hh⟩ := list_val (Rel.here (c := xs.hd) hx) hcl
  have hPd := (hP X (by le_chain)).2 M sv ((TmIn.den_at (xs.hd.term rfl) (show _ from (by le_chain : TermTable.Le _ X)) M).trans e) hl hw
  have hS0 := hS0 X (by le_chain)
  obtain ⟨hrl, hr⟩ := hr X (by le_chain)
  have hr := hr sv x Builtin.tableEmpty hPd hh (tabAt_empty (hS0.2 M))
  refine ⟨fun h => (rel_ofTerm (h := rfl) hX).2 (TabAt.rel (k := argOf args 0) (w := argOf args 1) (hr.2 h) hc (hrl.trans hS0.1) (hy X hX M)),
    fun φs _ => hr.1.trans ?_⟩
  rw [show (S0.lift h3).val.length = _ from hS0.1, ← collD_count hc]; exact Iff.rfl
end Tazuna.Smt
