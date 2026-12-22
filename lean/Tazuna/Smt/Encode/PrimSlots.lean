import Tazuna.Smt.Encode.PrimColls

/-! The claims of the built-ins that build a collection. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable}

theorem bagMap_ok : PrimOk T M L .bagMap := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  exact fun xs (x, g, _) ⟨hx, hg, _⟩ => onBag_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS =>
    .mono (mapOver_keeps (ps := [argOf args 0]) (r := argOf args 1) (α := (argOf args 0).den T) (hN := by exact fun _ hq => ⟨hq, trivial⟩) (E' := EBag L (argOf args 1)) (out := Prim.den T .bagMap pl args hp (x, g, ()))
      (fun y => (y, ())) (Fitting.dflt _, ()) eBag_rels (Rel.le h1 hg) hS (fun y => g (y, ())) (fun X y xs q _ hq => by exact ⟨_, rfl, hq⟩)
      fun v => CollAt.bag) fun _ _ _ h => ⟨h.1, fun φs hs => h.2 φs.2.1 (FRel.le h1 hs.2.1)⟩

theorem tableMap_ok : PrimOk T M L .tableMap := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  exact fun xs (x, g, _) ⟨hx, hg, _⟩ => onTable_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS =>
    .mono (mapOver_keeps (ps := [argOf args 0, argOf args 1]) (r := argOf args 2) (α := (argOf args 0).den T × (argOf args 1).den T)
      (hN := by exact fun hx hq => ⟨hx.1, hq, trivial⟩) (E' := ETab L (argOf args 0) (argOf args 2)) (out := Prim.den T .tableMap pl args hp (x, g, ()))
      (fun e => (e.1, e.2, ())) (Fitting.dflt _, Fitting.dflt _, ()) eTab_rels (Rel.le h1 hg) hS (fun e => (e.1, g (e.1, e.2, ())))
      (fun X y xs q he hq => by
        obtain ⟨a, b, _⟩ := xs; obtain ⟨zk, zv, e, hk, -⟩ := he
        simp only [SlotItems.dens, List.cons.injEq] at e
        exact ⟨zk, X.den M q.id, congrArg (fun v => [v, X.den M q.id]) e.1, hk, hq⟩)
      fun v h => CollAt.table (k := argOf args 0) (w := argOf args 2) h) fun _ _ _ h => ⟨h.1, fun φs hs => h.2 φs.2.1 (FRel.le h1 hs.2.1)⟩

theorem tableKeys_ok : PrimOk T M L .tableKeys := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  exact fun xs (x, _) ⟨hx, _⟩ => onTable_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS =>
    .mono (viewOver_keeps (hN := by exact fun hx => ⟨hx.1, trivial⟩) (E' := EBag L (argOf args 0)) (out := Prim.den T .tableKeys pl args hp (x, ())) hS Prod.fst
      (fun X y xs he => by
        obtain ⟨a, b, _⟩ := xs; obtain ⟨zk, zv, e, hk, -⟩ := he
        simp only [SlotItems.dens, List.cons.injEq] at e
        exact ⟨zk, congrArg (fun v => [v]) e.1, hk⟩) fun v => CollAt.bag)
      fun _ _ _ h => ⟨h.1, fun _ _ => h.2⟩

theorem tableValues_ok : PrimOk T M L .tableValues := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  exact fun xs (x, _) ⟨hx, _⟩ => onTable_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS =>
    .mono (viewOver_keeps (hN := by exact fun hx => ⟨hx.2.1, trivial⟩) (E' := EBag L (argOf args 1)) (out := Prim.den T .tableValues pl args hp (x, ())) hS Prod.snd
      (fun X y xs he => by
        obtain ⟨a, b, _⟩ := xs; obtain ⟨zk, zv, e, -, hv⟩ := he
        simp only [SlotItems.dens, List.cons.injEq] at e
        exact ⟨zv, congrArg (fun v => [v]) e.2.1, hv⟩) fun v => CollAt.bag)
      fun _ _ _ h => ⟨h.1, fun _ _ => h.2⟩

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
end Tazuna.Smt
