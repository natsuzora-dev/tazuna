import Tazuna.Smt.Encode.Picks

/-! The claims of the built-ins on tables. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Signatures} {M : SolverModel} {L : Layout T} {t : TermTable}

def tableFits {k w r : Ty} (x : (Ty.table k w).den T) (ψ : Fitting T (.fn [k, w] r)) : Prop :=
  allFit x.1 fun e : k.den T × w.den T => (ψ (e.1, e.2, ()) (Fitting.dflt _, Fitting.dflt _, ())).1

theorem tableOver_ok {r o : Ty} {ho : o.termCoded = true} {X : TermTable} {k w : Ty} {f : (Ty.fn [.table k w, .fn [k, w] r] o).den T} {φ : Fitting T (.fn [.table k w, .fn [k, w] r] o)}
    (hφ : ∀ x g φs, (φ (x, g, ()) φs).1 ↔ tableFits x φs.2.1)
    {use : Nat → {u : TermTable} → SlotsIn u [L.sort k, L.sort w] → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))}
    (huse : ∀ {u} (x : (Ty.table k w).den T) (g : (Ty.fn [k, w] r).den T) d dt (S : SlotsIn u [L.sort k, L.sort w]) (qs : TmsIn (L.sort r) u),
      collD L T (.table k w) [k, w] = .ok (d, S.val.length, dt) →
      (use dt S qs).Keeps fun X c => ∀ sv ys, (∀ p ∈ sv, p.2.length = 2) → ys.Perm x.1 →
        AlignedV X M (ETab L k w) (fun e v => RelV L r (g (e.1, e.2, ())) v) S.val qs.val sv ys → RelV L o (f (x, g, ())) (X.den M c.id)) :
    Rel M L X (.fn [.table k w, .fn [k, w] r] o) f (closed (fun xs => tableOver T k w r o use xs ho) (t := t)).val ∧
      FRel M L X (.fn [.table k w, .fn [k, w] r] o) f φ (closed (fun xs => tableOver T k w r o use xs ho) (t := t)).val :=
  rel_closed (ps := [.table k w, .fn [k, w] r]) (Ty.notFn_of_termCoded ho) fun xs (x, g, _) ⟨hx, hg, _⟩ =>
    onTable_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS =>
      (overSlots_keeps (ps := [k, w]) (α := k.den T × w.den T) (fun e => (e.1, e.2, ())) (Fitting.dflt _, Fitting.dflt _, ()) eTab_rels
        (Rel.le h1 hg) hS fun h2 qs => huse x g d dt _ qs hc).mono fun _ _ _ h =>
          ⟨h.1, fun φs hs => (h.2 φs.2.1 (FRel.le h1 hs.2.1)).trans (hφ x g φs).symm⟩

theorem tableSize_ok : PrimOk T M L .tableSize := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (x, _) ⟨hx, _⟩ => onTable_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS => one_keeps ((sizeT_keeps _).mono fun X hX h => ?_)
  obtain ⟨sv, ys, hSd, -, hp, hh⟩ := hS X ((Build.le _).trans hX)
  exact (RelWith_int L).2 ((h M sv hSd).trans (by rw [← holds2_length hh, hp.length_eq]; rfl))

theorem tableCount_ok : PrimOk T M L .tableCount := by
  intro pl args hp t s h X; cases h
  refine tableOver_ok (k := argOf args 0) (w := argOf args 1) (r := .bool) (o := .int) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun x g d dt S qs hc => (countT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (RelWith_int L).2 ((h M sv ys (aligned_pred hA)).trans (by rw [(hp.filter _).length_eq]; rfl))

theorem tableAny_ok : PrimOk T M L .tableAny := by
  intro pl args hp t s h X; cases h
  refine tableOver_ok (k := argOf args 0) (w := argOf args 1) (r := .bool) (o := .bool) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun x g d dt S qs hc => (anySlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (relV_bool _ _).2 ((h M sv ys (aligned_pred hA)).trans (by rw [hp.any_eq]; exact congrArg Val.bool (toBool_ofBool (T := T) _).symm))

theorem tableAll_ok : PrimOk T M L .tableAll := by
  intro pl args hp t s h X; cases h
  refine tableOver_ok (k := argOf args 0) (w := argOf args 1) (r := .bool) (o := .bool) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun x g d dt S qs hc => (allSlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (relV_bool _ _).2 ((h M sv ys (aligned_pred hA)).trans (by rw [hp.all_eq]; exact congrArg Val.bool (toBool_ofBool (T := T) _).symm))

theorem tableFilter_ok : PrimOk T M L .tableFilter := by
  intro pl args hp t s h X; cases h
  refine tableOver_ok (k := argOf args 0) (w := argOf args 1) (r := .bool) (o := (.table (argOf args 0) (argOf args 1))) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun x g d dt S qs hc => keptT_keeps.mono fun X hX h sv ys hw hp hA =>
    let ⟨sv', e, hl, hh, hs⟩ := h sv ys (aligned_pred hA)
    CollAt.table ⟨d, _, dt, sv', _, hc, e, hl, map_snd_widths hs hw, hp.filter _, hh⟩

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
  have hS := hS X ((Build.le _).trans hX)
  exact TabAt.rel (tabAt_empty (hS.2 M)) hc hS.1 (h M)

theorem tableRemove_ok : PrimOk T M L .tableRemove := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (x, k, _) ⟨hx, hk, _⟩ => .look fun _ _ => .bind (eqFn_keeps (M := M) _) fun h1 eq heq => termOf_keeps (T := T) (M := M) fun kt _ hkt =>
    onTable_keeps (Rel.here (c := xs.hd.up h1) (Rel.le h1 hx)) fun h2 d dt S hc hS => one_keeps ?_
  refine .bind (keepQs_keeps (eq := eq.lift h2) (E := ETab L (argOf args 0) (argOf args 1)) (heq _ (.refl _)).2 _ S Prod.fst etab_first) fun h3 qs hqs =>
    .bind (filterSlots_keeps _ _ _ _) fun h4 S' hS' => (slotsTerm_keeps _).mono fun X hX hr => ?_
  have hX := (Build.le _).trans hX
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

theorem tableGet_ok : PrimOk T M L .tableGet := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (x, k, _) ⟨hx, hk, _⟩ => termOf_keeps (T := T) (M := M) fun kt _ hkt => .bind (lookupCode_keeps (T := T) (M := M) _ _) fun h1 r hr =>
    .bind (adt_keeps M (n := .prelude .result) (args := [argOf args 1, Ty.nil]) ⟨0, by simp⟩) fun h2 ok hok =>
    .bind (adt_keeps M (n := .prelude .nil) (args := []) ⟨0, by simp⟩) fun h3 nil hnil =>
    .bind (adt_keeps M (n := .prelude .result) (args := [argOf args 1, Ty.nil]) ⟨1, by simp⟩) fun h4 err herr => one_keeps ((ite_keeps _ _ _).mono fun X hX h => ?_)
  have hX := (Build.le _).trans hX
  obtain ⟨hhit, hval⟩ := hr X (by le_chain) x k (Rel.term (c := xs.hd) hx rfl (by le_chain)) (hkt X (by le_chain) k (Rel.le (by le_chain) hk))
  rw [h M]
  simp only [Prim.den, Ty.eqV_eq, TmIn.lift_id, hhit]
  change RelV L (Ty.result _ _) (match lookupBy (Ty.deq T _) k x.1 with
    | some v => Ty.ok v
    | none => Ty.error (e := Ty.nil) (.inl ())) _
  cases hl : lookupBy (Ty.deq T _) k x.1 with
  | none => exact herr X hX (.inl (), ()) ⟨_, _, rfl, hnil X (by le_chain) () rfl, rfl⟩
  | some v => exact hok X (by le_chain) (v, ()) ⟨_, _, rfl, hval v hl, rfl⟩

theorem tableLookup_ok : PrimOk T M L .tableLookup := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  refine fun xs (x, k, e, n, _) ⟨hx, hk, he, hn, _⟩ => termOf_keeps (T := T) (M := M) fun kt _ hkt =>
    .bind (lookupCode_keeps (T := T) (M := M) _ _) fun h1 r hr => .needs fun hv1 =>
    .bind (CodeIn.item_keeps hv1 (Rel.le h1 hn) r.2) fun h2 v hv =>
    termOf_keeps (T := T) (M := M) fun rj _ hrj => .bind (adt_keeps M (n := .prelude .result) (args := [argOf args 2, argOf args 3]) ⟨1, by simp⟩) fun h3 err herr =>
    .ofG <| .mono (choose_keeps (T := T) (M := M) (lookupBy (Ty.deq T _) k x.1).isSome) fun X hX h => ?_
  have hX := (Build.le _).trans hX
  have hX2 := h2.trans (h3.trans hX)
  have hk := hkt X (h1.trans hX2) k (Rel.le (h1.trans hX2) hk)
  have hx := Rel.term (c := xs.hd) hx rfl (h1.trans hX2)
  obtain ⟨hhit, hval⟩ := hr X hX2 x k hx hk
  obtain ⟨hex, hrel⟩ := h hhit
  have hv := hv X (by le_chain)
  have he := hrj X (h3.trans hX) e (Rel.le (h1.trans (h2.trans (h3.trans hX))) he)
  refine ⟨fun h => hrel _ ?_, fun φs hs => hex.trans ?_⟩
  · simp only [Prim.den, Ty.eqV_eq]
    change RelV L (Ty.result _ _) (match lookupBy (Ty.deq T _) k x.1 with
      | some v => n (v, ())
      | none => Ty.error e) _
    cases hl : lookupBy (Ty.deq T _) k x.1 with
    | none => exact herr X hX (e, ()) ⟨_, _, rfl, he, rfl⟩
    | some w =>
      rw [hl] at hex
      exact (rel_term (c := v.1) rfl _ (h3.trans hX)).1 ((hv w (hval w hl)).1 (hex.1 h))
  · show _ ↔ (match lookupBy (Ty.deq T _) k x.1 with
      | some v => (φs.2.2.2.1 (v, ()) (Fitting.dflt _, ())).1
      | none => True)
    cases hl : lookupBy (Ty.deq T _) k x.1 with
    | none => exact Iff.rfl
    | some w => exact (hv w (hval w hl)).2 φs.2.2.2.1 (FRel.le h1 hs.2.2.2.1)

end Tazuna.Smt
