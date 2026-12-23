import Tazuna.Smt.Encode.Colls

/-! What `eqFn` and the collection builders mean. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {T : Signatures} {M : SolverModel} {L : Layout T} {t : TermTable}
open BuildE

theorem EqFns.build_keeps : {t : TermTable} → {ts : List Ty} →
    {f : {u : TermTable} → (a : Ty) → a ∈ ts → BuildE u (EqIn (L.sort a))} →
    (∀ {u} a (ha : a ∈ ts), KeepsOk (f (u := u) a ha) fun _ g => a.comparable T = true ∧ EqMeans (T := T) M L a g.val) →
    KeepsOk (EqFns.build (t := t) ts f) fun _ fs => (∀ a ∈ ts, a.comparable T = true) ∧ EqFns.Means T M L ts fs.val
  | _, [], _, _ => fun _ _ _ h => by cases h; exact ⟨(fun _ h => nomatch h), trivial⟩
  | _, a :: ts, f, hf => .bind (hf a _) fun _ g hg => .bind (EqFns.build_keeps fun b hb => hf b _)
      fun h2 gs hgs X hX _ h => by
        cases h
        obtain ⟨hc, he⟩ := hg X (by le_chain)
        obtain ⟨hcs, hes⟩ := hgs X hX
        exact ⟨List.forall_mem_cons.2 ⟨hc, hcs⟩, he, hes⟩

theorem EqFnss.build_keeps : {t : TermTable} → {vs : List (Alt Ty)} →
    {f : {u : TermTable} → (a : Alt Ty) → a ∈ vs → BuildE u (In (EqFns.Valid (L := L) (ts := a.tys)))} →
    (∀ {u} a (ha : a ∈ vs), KeepsOk (f (u := u) a ha) fun _ g =>
      (∀ b ∈ a.tys, b.comparable T = true) ∧ EqFns.Means T M L a.tys g.val) →
    KeepsOk (EqFnss.build (t := t) vs f) fun _ fs =>
      (∀ a ∈ vs, ∀ b ∈ a.tys, b.comparable T = true) ∧ EqFnss.Means T M L vs fs.val
  | _, [], _, _ => fun _ _ _ h => by cases h; exact ⟨(fun _ h => nomatch h), trivial⟩
  | _, a :: vs, f, hf => .bind (hf a _) fun _ g hg => .bind (EqFnss.build_keeps fun b hb => hf b _)
      fun h2 gs hgs X hX _ h => by
        cases h
        obtain ⟨hc, he⟩ := hg X (by le_chain)
        obtain ⟨hcs, hes⟩ := hgs X hX
        exact ⟨List.forall_mem_cons.2 ⟨hc, hcs⟩, he, hes⟩

/-- A related bag's value: its slots, holding a permutation of its items. -/
theorem bag_val {a : Ty} {xs : (Ty.bag a).den T} {v : Val} (h : RelV L (.bag a) xs v) {d n dt : Nat}
    (hc : collD L T (.bag a) [a] = .ok (d, n, dt)) :
    ∃ sv ys, v = slotsVal (L.dtOf (.bag a)) dt sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 1) ∧ ys.Perm xs ∧
      Holds2 (EBag L a) ys sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, ys, hp, hh⟩ := (RelWith_bag L).1 h
  rw [collD_coll hc] at hc'; cases hc'
  obtain rfl := collD_dtOf hc
  exact ⟨sv, ys, hv, hl, hw, hp, hh⟩

theorem table_val {k w : Ty} {x : (Ty.table k w).den T} {v : Val} (h : RelV L (.table k w) x v) {d n dt : Nat}
    (hc : collD L T (.table k w) [k, w] = .ok (d, n, dt)) :
    ∃ sv ys, v = slotsVal (L.dtOf (.table k w)) dt sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 2) ∧ ys.Perm x.1 ∧
      Holds2 (ETab L k w) ys sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, ys, hp, hh⟩ := (RelWith_table L).1 h
  rw [collD_coll hc] at hc'; cases hc'
  obtain rfl := collD_dtOf hc
  exact ⟨sv, ys, hv, hl, hw, hp, hh⟩

theorem table_rel {k w : Ty} {x : (Ty.table k w).den T} {v : Val} {d n dt : Nat} (hc : collD L T (.table k w) [k, w] = .ok (d, n, dt))
    {sv : List (Bool × List Val)} (hS : v = slotsVal (L.dtOf (.table k w)) dt sv) (hl : sv.length = n)
    (hw : ∀ p ∈ sv, p.2.length = 2) {ys : List (k.den T × w.den T)} (hp : ys.Perm x.1) (hh : Holds2 (ETab L k w) ys sv) :
    RelV L (.table k w) x v :=
  (RelWith_table L).2 ⟨d, n, dt, sv, collD_coll hc, hl, collD_dtOf hc ▸ hS, hw, ys, hp, hh⟩

theorem list_val {a : Ty} {xs : (Ty.list a).den T} {v : Val} (h : RelV L (.list a) xs v) {d n dt : Nat}
    (hc : collD L T (.list a) [a] = .ok (d, n, dt)) :
    ∃ sv, v = slotsVal (L.dtOf (.list a)) dt sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 1) ∧ Holds2 (EBag L a) xs sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, hh⟩ := (RelWith_list L).1 h
  rw [collD_coll hc] at hc'; cases hc'
  obtain rfl := collD_dtOf hc
  exact ⟨sv, hv, hl, hw, hh⟩

namespace G
theorem eqMeans_eq {a : Ty} (he : a.eqable T = true) :
    EqMeans (T := T) M L a (FnIn.made (t := t) (A := fun t => TmIn t (L.sort a) × TmIn t (L.sort a)) fun _ p => G.eq p.1 p.2).val :=
  fun _ x y => (eq_keeps x y).mono fun X _ h a b ha hb => by
    rw [h M]; exact congrArg Val.bool (relV_beq _ he a b _ _ ha hb)

theorem bagsEqT_keeps {a : Ty} {eq : EqIn (L.sort a) t} (heq : EqMeans (T := T) M L a eq.val) {d n dt : Nat}
    (hc : collD L T (.bag a) [a] = .ok (d, n, dt)) (x y : TmIn t (.dt (L.dtOf (.bag a)))) :
    (bagsEqT dt n eq x y).Keeps fun X r => ∀ vx vy : (Ty.bag a).den T, RelV L (.bag a) vx (X.den M x.id) →
      RelV L (.bag a) vy (X.den M y.id) → X.den M r.id = .bool (Ty.deq T (.bag a) vx vy) := by
  refine .bind (slotsOf_keeps _) fun h1 A hA => .bind (slotsOf_keeps _) fun h2 B' hB =>
    (bagEqT_keeps (eq := eq.lift (h1.trans h2)) heq _ _).mono fun X hX h vx vy hx hy => ?_
  have h3 := (Build.le _).trans hX
  obtain ⟨svA, ysA, eA, hlA, hwA, hpA, hhA⟩ := bag_val hx hc
  obtain ⟨svB, ysB, eB, hlB, hwB, hpB, hhB⟩ := bag_val hy hc
  rw [h svA ysA svB ysB ((hA X (by le_chain)).2 M svA eA hlA hwA) hhA ((hB X h3).2 M svB eB hlB hwB) hhB]
  show _ = Val.bool (bagBeq (Ty.deq T a) vx vy)
  rw [← bagBeq_perm _ hpA hpB]

theorem tablesEqT_keeps {k v : Ty} {keq : EqIn (L.sort k) t} {eq : EqIn (L.sort v) t}
    (hkeq : EqMeans (T := T) M L k keq.val) (hck : k.comparable T = true) (heq : EqMeans (T := T) M L v eq.val) {d n dt : Nat}
    (hc : collD L T (.table k v) [k, v] = .ok (d, n, dt)) (dv : TmIn t (L.sort v)) (x y : TmIn t (.dt (L.dtOf (.table k v)))) :
    (tablesEqT dt n keq eq dv x y).Keeps fun X r => ∀ vx vy : (Ty.table k v).den T, RelV L (.table k v) vx (X.den M x.id) →
      RelV L (.table k v) vy (X.den M y.id) → X.den M r.id = .bool (Ty.deq T (.table k v) vx vy) := by
  refine .bind (slotsOf_keeps _) fun h1 A hA => .bind (slotsOf_keeps _) fun h2 B' hB =>
    (tableEqT_keeps (keq := keq.lift (h1.trans h2)) (eq := eq.lift (h1.trans h2)) hkeq hck heq _ _ _).mono
      fun X hX h vx vy hx hy => ?_
  have h3 := (Build.le _).trans hX
  obtain ⟨svA, ysA, eA, hlA, hwA, hpA, hhA⟩ := table_val hx hc
  obtain ⟨svB, ysB, eB, hlB, hwB, hpB, hhB⟩ := table_val hy hc
  rw [h vy svA ysA svB ysB ((hA X (by le_chain)).2 M svA eA hlA hwA) hhA ((hB X h3).2 M svB eB hlB hwB) hpB hhB]
  show _ = Val.bool (tableBeq (Ty.deq T k) (Ty.deq T v) vx.1 vy.1)
  simp only [tableBeq, hpA.length_eq, hpB.length_eq, hpA.all_eq]
  congr 2
  refine congrArg _ (funext fun e => ?_)
  obtain ⟨a, b⟩ := e
  simp only [entryIn]
  cases lookupBy (Ty.deq T k) a vy.1 <;> rfl

theorem listsEqT_keeps {a : Ty} {eq : EqIn (L.sort a) t} (heq : EqMeans (T := T) M L a eq.val) {d n dt : Nat}
    (hc : collD L T (.list a) [a] = .ok (d, n, dt)) (dv : TmIn t (L.sort a)) (x y : TmIn t (.dt (L.dtOf (.list a)))) :
    (listsEqT dt n eq dv x y).Keeps fun X r => ∀ vx vy : (Ty.list a).den T, RelV L (.list a) vx (X.den M x.id) →
      RelV L (.list a) vy (X.den M y.id) → X.den M r.id = .bool (Ty.deq T (.list a) vx vy) := by
  refine .bind (slotsOf_keeps _) fun h1 A hA => .bind (slotsOf_keeps _) fun h2 B' hB =>
    (listEqT_keeps (eq := eq.lift (h1.trans h2)) heq _ _ _).mono fun X hX h vx vy hx hy => ?_
  have h3 := (Build.le _).trans hX
  obtain ⟨svA, eA, hlA, hwA, hhA⟩ := list_val hx hc
  obtain ⟨svB, eB, hlB, hwB, hhB⟩ := list_val hy hc
  exact h svA vx svB vy ((hA X (by le_chain)).2 M svA eA hlA hwA) hhA ((hB X h3).2 M svB eB hlB hwB) hhB

theorem eqFn_keeps : (a : Ty) → {t : TermTable} →
    KeepsOk (eqFn L T a (t := t)) fun _ f => a.comparable T = true ∧ EqMeans (T := T) M L a f.val
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => by
    rw [eqFn]; exact fun _ _ _ h => by cases h; exact ⟨rfl, eqMeans_eq (by simp)⟩
  | .dsl k a, _ => by
    rw [eqFn]
    split
    · rename_i hk; simp only [beq_iff_eq] at hk; subst hk
      exact fun _ _ _ h => by cases h; exact ⟨rfl, eqMeans_eq (by simp)⟩
    · exact fun _ _ _ h => nomatch h
  | .fn .., _ | .param _, _ => by rw [eqFn]; exact fun _ _ _ h => nomatch h
  | .tuple ts, _ => by
    rw [eqFn]
    split
    · rename_i he
      have he' : (Ty.tuple ts).eqable T = true := by rw [Ty.eqable_tuple]; exact he
      exact fun _ _ _ h => by cases h; exact ⟨eqable_comparable _ he', eqMeans_eq he'⟩
    · refine .look fun F _ => .bind (EqFns.build_keeps fun u hu => eqFn_keeps u) fun _ fs hfs X hX _ h => ?_
      cases h
      obtain ⟨hc, hes⟩ := hfs X hX
      refine ⟨by rw [Ty.comparable_tuple, Ty.comparables_iff]; exact hc, fun h a b =>
        (fieldsEqT_keeps F.d 0 0 ts fs.val _ hes (F.viewT a) (F.viewT b)).mono fun X' _ h x y hx hy => ?_⟩
      obtain ⟨d1, n1, va, hf1, ea, hx⟩ := (RelWith_tuple L).1 hx
      obtain ⟨d2, n2, vb, hf2, eb, hy⟩ := (RelWith_tuple L).1 hy
      obtain rfl := find_det F.h hf1
      obtain rfl := find_det F.h hf2
      exact h x y [] [] va vb ea eb rfl rfl hx hy
  | .adt i a, _ => by
    rw [eqFn]
    split
    · rename_i he; exact fun _ _ _ h => by cases h; exact ⟨eqable_comparable _ he, eqMeans_eq he⟩
    · refine .look fun F _ => .bind (EqFnss.build_keeps fun v hv => EqFns.build_keeps fun u hu => eqFn_keeps u)
        fun _ fss hfss X hX _ h => ?_
      cases h
      obtain ⟨hc, hes⟩ := hfss X hX
      refine ⟨Ty.comparable_adt_iff.2 hc, fun h ta tb =>
        (altsEqT_keeps F.d 0 _ fss.val _ hes (F.viewT ta) (F.viewT tb)).mono fun X' _ h x y hx hy => ?_⟩
      obtain ⟨d1, n1, hf1, hx⟩ := (RelWith_adt L).1 hx
      obtain ⟨d2, n2, hf2, hy⟩ := (RelWith_adt L).1 hy
      obtain rfl := find_det F.h hf1
      obtain rfl := find_det F.h hf2
      show _ = Val.bool ((Ty.semWith (Dsl.val T) T (.adt i a)).2 x y)
      rw [Adt.beq_toAlts]
      exact h.2 _ _ (by simpa [RelAlts, Found.viewT, TmIn.cast] using hx) (by simpa [RelAlts, Found.viewT, TmIn.cast] using hy)
  | .bag a, _ => by
    rw [eqFn]
    refine .look fun p hp => .bind (eqFn_keeps a) fun _ f hf X hX _ h => ?_
    cases h
    obtain ⟨hc, he⟩ := hf X hX
    exact ⟨by rw [Ty.comparable_bag]; exact hc, fun h x y => bagsEqT_keeps (eq := f.lift h) he hp x y⟩
  | .table k v, _ => by
    rw [eqFn]
    refine .look fun p hp => .bind .trivial fun _ dv _ => .bind (eqFn_keeps k) fun h3 kf hkf =>
      .bind (eqFn_keeps v) fun h4 f hf X hX _ h => ?_
    cases h
    obtain ⟨hck, hek⟩ := hkf X (by le_chain)
    obtain ⟨hcv, hev⟩ := hf X hX
    exact ⟨by simp only [Ty.comparable_table, hck, hcv, Bool.and_self], fun h x y =>
      tablesEqT_keeps (keq := kf.lift (by le_chain)) (eq := f.lift h) hek hck hev hp _ x y⟩
  | .list a, _ => by
    rw [eqFn]
    refine .look fun p hp => .bind .trivial fun _ dv _ => .bind (eqFn_keeps a) fun h3 f hf X hX _ h => ?_
    cases h
    obtain ⟨hc, he⟩ := hf X hX
    exact ⟨by rw [Ty.comparable_list]; exact hc, fun h x y => listsEqT_keeps (eq := f.lift h) he hp _ x y⟩
termination_by a => a.size T
end G
end
end Tazuna.Smt
