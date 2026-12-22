import Tazuna.Smt.EncodeRel
import Tazuna.Semantics.Equivariance

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {M : SolverModel} {L : Layout}

theorem relAlts_inj (d : Nat) : (k : Nat) → {vs : List (Alt Ty)} → (v : Fin vs.length) → (y : Ty.dens T (vs.get v).tys) →
    (vals : List Val) → RelVs L (vs.get v).tys y vals → RelAlts L d k vs (Alts.inj v y) (.ctor d (k + v.val) vals)
  | k, ⟨_, fs⟩ :: _, ⟨0, _⟩, y, vals, h => ⟨_, rfl, h⟩
  | k, _ :: _, ⟨j + 1, hj⟩, y, vals, h => by
    have := relAlts_inj d (k + 1) (vs := _) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ y vals h
    simp only [Alts.inj, RelAlts, RelWithAlts]
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

theorem relAlts_view (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) → (w : Val) →
    RelAlts L d k vs x w →
    ∃ vals, w = .ctor d (k + (Alts.view x).1.val) vals ∧ RelVs L (vs.get (Alts.view x).1).tys (Alts.view x).2 vals
  | k, _ :: _, .inl _, _, ⟨vals, e, h⟩ => ⟨vals, by simpa [Alts.view] using e, h⟩
  | k, _ :: vs, .inr y, w, h => by
    obtain ⟨vals, e, hv⟩ := relAlts_view d (k + 1) vs y w h
    refine ⟨vals, ?_, ?_⟩
    · rcases hvy : Alts.view y with ⟨⟨j, hj⟩, z⟩
      rw [hvy] at e
      simp only [Alts.view, hvy]; rw [e]; congr 1; simp only [Fin.val_succ] at *; omega
    · simp only [Alts.view]; exact hv

theorem relAlts_proj (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) → (w : Val) →
    RelAlts L d k vs x w → (v : Fin vs.length) →
    ∃ j vals, w = .ctor d j vals ∧ (j = k + v.val ↔ (Alts.proj x v).isSome) ∧
      ∀ y, Alts.proj x v = some y → RelVs L (vs.get v).tys y vals
  | k, _ :: _, .inl _, _, ⟨vals, e, h⟩, ⟨0, _⟩ =>
    ⟨k, vals, e, iff_of_true (by simp) rfl, fun y hy => by cases hy; exact h⟩
  | k, _ :: _, .inl _, _, ⟨vals, e, _⟩, ⟨j + 1, _⟩ =>
    ⟨k, vals, e, iff_of_false (by simp) (fun hh => nomatch hh), fun y hy => nomatch hy⟩
  | k, _ :: vs, .inr y, w, h, ⟨0, _⟩ => by
    obtain ⟨vals, e, _⟩ := relAlts_view d (k + 1) vs y w h
    exact ⟨_, vals, e, iff_of_false (by simp; omega) (fun hh => nomatch hh), fun y hy => nomatch hy⟩
  | k, _ :: vs, .inr y, w, h, ⟨j + 1, hj⟩ => by
    obtain ⟨i, vals, e, hi, hv⟩ := relAlts_proj d (k + 1) vs y w h ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    refine ⟨i, vals, e, ?_, fun z hz => hv z hz⟩
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact hi

theorem selItems_ctor {ts : List Ty} {d k : Nat} {x : Tm (.dt d)} {X : TermTable} {r : SlotItems (ts.map L.sort)}
    (hr : ∀ M, r.dens X M = (List.range' 0 ts.length).map fun i => M.sel d k i (X.den M x.id))
    {vals : List Val} (hx : X.den M x.id = .ctor d k vals) (hl : ts.length = vals.length) : r.dens X M = vals := by
  rw [hr M, hx, sels_ctor M 0 ts.length (by omega), List.drop_zero]

theorem adtView_den {i : Nat} {args : List Ty} (v : Fin (TypeDecl.altsAt T i args).length) (F : Found L (.adt i args))
    {X : TermTable} (s : Tm (L.sort (.adt i args))) (x : (Ty.adt i args).den T)
    (hx : RelV L (.adt i args) x (X.den M s.id)) :
    (X.den M s.id).is F.d v = (Alts.proj (Adt.toAlts x) v).isSome ∧
      ∀ y, Alts.proj (Adt.toAlts x) v = some y → ∃ vals, X.den M s.id = .ctor F.d v vals ∧
        RelVs L ((TypeDecl.altsAt T i args).get v).tys y vals := by
  obtain ⟨d, n, hf, hr⟩ := (RelWith_adt L).1 hx
  obtain ⟨d', n', hF⟩ := F
  obtain ⟨rfl, rfl⟩ : d = d' ∧ n = n' := by simpa using hf.symm.trans hF
  obtain ⟨j, vals, e, hiff, hv⟩ := relAlts_proj d 0 _ (Adt.toAlts x) _ hr v
  rw [Nat.zero_add] at hiff
  refine ⟨?_, fun y hy => ?_⟩
  · rw [e]
    cases hp : (Alts.proj (Adt.toAlts x) v).isSome
    · have : j ≠ v.val := fun hj => by rw [hiff.1 hj] at hp; cases hp
      simpa [Val.is] using this
    · simpa [Val.is] using hiff.2 hp
  · have hj : j = v.val := hiff.2 (by simp [hy])
    subst hj
    exact ⟨vals, e, hv y hy⟩

theorem relVs_length : {ts : List Ty} → (y : Ty.dens T ts) → (vals : List Val) → RelVs L ts y vals →
    vals.length = ts.length
  | [], _, _, h => by simp only [RelVs, RelWiths, RelsMem] at h; simp [h]
  | _ :: _, (_, _), _, ⟨_, _, e, _, h⟩ => by subst e; simp [relVs_length _ _ h]

theorem relVs_field : {ts : List Ty} → {t : Ty} → (y : Ty.dens T ts) → (vals : List Val) → RelVs L ts y vals →
    (k : Nat) → (h : ts[k]? = some t) → ∃ w, vals[k]? = some w ∧ RelV L t (Dens.field y k h) w
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, _, (_, _), _, ⟨v, _, e, h1, _⟩, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h e; exact ⟨v, rfl, h1⟩
  | _ :: _, _, (_, _), _, ⟨_, _, e, _, h2⟩, k + 1, h => by
    subst e
    obtain ⟨w, hw, hr⟩ := relVs_field _ _ h2 k (by simpa using h)
    exact ⟨w, by simpa using hw, hr⟩

theorem relVs_get : {ts : List Ty} → (y : Ty.dens T ts) → (vals : List Val) → RelVs L ts y vals →
    (k : Fin ts.length) → ∃ w, vals[k.val]? = some w ∧ RelV L (ts.get k) (Dens.get y k) w
  | _ :: _, (_, _), _, ⟨v, _, e, h1, _⟩, ⟨0, _⟩ => by subst e; exact ⟨v, rfl, h1⟩
  | _ :: _, (_, _), _, ⟨_, _, e, _, h2⟩, ⟨k + 1, hk⟩ => by
    subst e
    obtain ⟨w, hw, hr⟩ := relVs_get _ _ h2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    exact ⟨w, by simpa using hw, hr⟩

open TermTable in
theorem found_view_valid {t : Ty} (F : Found L t) {X : TermTable} {s : Tm (L.sort t)}
    {hs : L.sort t = .dt (L.dtOf t)} (h : s.Valid X) : (F.view s hs).Valid X :=
  Tm.Valid.cast _ h

open TermTable

theorem altsRelMem_index {D : Dsl → List Ty → Carrier} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    (x : (Ty.semAltsWith D T vs).1) → (w : Val) →
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D T t).1 → Val → Prop) →
    AltsRelMem d k vs x w r → ∃ j vals, w = .ctor d j vals ∧ k ≤ j
  | k, _ :: _, .inl _, _, _, ⟨vals, e, _⟩ => ⟨k, vals, e, Nat.le_refl k⟩
  | k, _ :: vs, .inr y, w, r, h => by
    obtain ⟨j, vals, e, hj⟩ := altsRelMem_index d (k + 1) vs y w _ h
    exact ⟨j, vals, e, by omega⟩

theorem relAlts_index (d : Nat) (k : Nat) (vs : List (Alt Ty)) (x : Ty.alts T vs) (w : Val)
    (h : RelAlts L d k vs x w) : ∃ j vals, w = .ctor d j vals ∧ k ≤ j :=
  altsRelMem_index d k vs x w _ h

theorem ofNat_beq (x y : Nat) : (Int.ofNat x == Int.ofNat y) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨Int.ofNat.inj, congrArg _⟩

/-- Two tuples related item by item to value lists: the lists are `==` exactly when the tuples are, given it per
item. -/
theorem relsMem_beq {D : Dsl → List Ty → Carrier} : (ts : List Ty) →
    (r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Val → Prop) →
    (∀ t (h : t ∈ ts) x y vx vy, r t h x vx → r t h y vy → Val.beq vx vy = (Ty.semWith D T t).2 x y) →
    (x y : (Ty.semsWith D T ts).1) → (vx vy : List Val) → RelsMem ts x vx r → RelsMem ts y vy r →
    Val.beqs vx vy = (Ty.semsWith D T ts).2 x y
  | [], _, _, _, _, _, _, hx, hy => by simp only [RelsMem] at hx hy; subst hx hy; rfl
  | t :: ts, r, ih, (x, xs), (y, ys), _, _, ⟨v, vs, ex, hx, hxs⟩, ⟨w, ws, ey, hy, hys⟩ => by
    subst ex ey
    show (Val.beq v w && Val.beqs vs ws) = _
    rw [ih t _ x y v w hx hy, relsMem_beq ts _ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) xs ys vs ws hxs hys]
    rfl

/-- Two variants' values related to constructor values: `==` on the values is `==` on the variants, given it per
field. -/
theorem altsRelMem_beq {D : Dsl → List Ty → Carrier} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D T t).1 → Val → Prop) →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) x y vx vy, r a ha t ht x vx → r a ha t ht y vy →
      Val.beq vx vy = (Ty.semWith D T t).2 x y) →
    (x y : (Ty.semAltsWith D T vs).1) → (vx vy : Val) → AltsRelMem d k vs x vx r → AltsRelMem d k vs y vy r →
    Val.beq vx vy = (Ty.semAltsWith D T vs).2 x y
  | k, a :: _, r, ih, .inl x, .inl y, _, _, ⟨va, ex, hx⟩, ⟨vb, ey, hy⟩ => by
    subst ex ey
    simp only [Val.beq, BEq.rfl, Bool.true_and]
    exact relsMem_beq a.tys _ (ih a List.mem_cons_self) x y va vb hx hy
  | k, _ :: vs, r, ih, .inr x, .inr y, vx, vy, hx, hy =>
    altsRelMem_beq d (k + 1) vs _ (fun b hb => ih b (List.mem_cons_of_mem _ hb)) x y vx vy hx hy
  | k, _ :: vs, r, _, .inl _, .inr y, _, vy, ⟨a, ex, _⟩, hy => by
    obtain ⟨j, b, ey, hj⟩ := altsRelMem_index d (k + 1) vs y vy _ hy
    subst ex ey
    have : (k == j) = false := by simp; omega
    simp [Val.beq, this, Ty.semAltsWith_cons, Carrier.sum]
  | k, _ :: vs, r, _, .inr x, .inl _, vx, _, hx, ⟨b, ey, _⟩ => by
    obtain ⟨j, a, ex, hj⟩ := altsRelMem_index d (k + 1) vs x vx _ hx
    subst ex ey
    have : (j == k) = false := by simp; omega
    simp [Val.beq, this, Ty.semAltsWith_cons, Carrier.sum]

theorem toBool_ofBool (b : Bool) : Ty.toBool (Ty.ofBool (T := T) b) = b := by cases b <;> rfl

theorem find_det {t : Ty} {d n d' n' : Nat} (h : L.find? t = some (d, n)) (h' : L.find? t = some (d', n')) :
    d = d' := by rw [h] at h'; cases h'; rfl

theorem tupleD_ok {ts : List Ty} {d : Nat} (h : tupleD L T ts = .ok d) : ∃ n, L.find? (.tuple ts) = some (d, n) := by
  unfold tupleD at h
  split at h
  · cases h; exact ⟨_, by assumption⟩
  · cases h

end

section
variable {M : SolverModel} {L : Layout}

def EBag (L : Layout) (t : Ty) : t.den T → List Val → Prop := fun y vs => ∃ z, vs = [z] ∧ RelV L t y z
def ETab (L : Layout) (k w : Ty) : k.den T × w.den T → List Val → Prop :=
  fun e vs => ∃ zk zv, vs = [zk, zv] ∧ RelV L k e.1 zk ∧ RelV L w e.2 zv

theorem need_ok {α : Type} {r : EncodeGap} {o : Option α} {a : α} : need r o = .ok a ↔ o = some a := by
  cases o <;> simp [need]

theorem collD_coll {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L T c item = .ok (d, n, dt)) :
    L.coll? c item = some (d, n, dt) := need_ok.1 h

theorem collD_ok {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L T c item = .ok (d, n, dt)) :
    L.find? c = some (d, n) ∧ ∃ m, L.find? (.tuple (Ty.bool :: item)) = some (dt, m) :=
  Layout.coll?_eq.1 (collD_coll h)

theorem collD_dtOf {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L T c item = .ok (d, n, dt)) : L.dtOf c = d :=
  Layout.dtOf_eq (collD_ok h).1

theorem collD_count {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L T c item = .ok (d, n, dt)) : L.count c = n := by
  obtain ⟨hf, -⟩ := collD_ok h
  simp [Layout.count, hf]

theorem foldl_add (acc : Int) (l : List Int) : l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, List.sum_cons]; omega

theorem sum_perm {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem relV_bool (x : Ty.bool.den T) (v : Val) : RelV L Ty.bool x v ↔ v = .bool (Ty.toBool x) := RelWith_bool L

theorem allFit_perm {α : Type} {P : α → Prop} {ys xs : List α} (hp : ys.Perm xs) :
    (∀ y ∈ ys, P y) ↔ allFit xs P :=
  ⟨fun h x hx => h x (hp.mem_iff.2 hx), fun h y hy => h y (hp.mem_iff.1 hy)⟩

/-- Every occupied slot's guard holds exactly when every item satisfies `P`, given each guard's exactness on its
occupied slot's items. -/
theorem guards_exact {α : Type} {E : α → List Val → Prop} {P : α → Prop} {ss : List SmtSort} {s : SmtSort}
    {X : TermTable} (G : Slot ss → Tm s × Tm .bool → Prop)
    (hG : ∀ sl r y, G sl r → X.den M sl.1.id = .bool true → E y (sl.2.dens X M) → (X.Holds M r.2 ↔ P y)) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → {R : List (Tm s × Tm .bool)} →
    SlotsDen X M S sv → Holds2 E ys sv → Forall2 G S R → (GuardsHold X M S (R.map (·.2)) ↔ ∀ y ∈ ys, P y)
  | [], [], [], [], _, _, _ => by simp [GuardsHold]
  | [], [], _ :: _, [], _, h, _ => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, r :: R, ⟨hf, hx, h⟩, he, ⟨_, hR⟩ => by
    have ih := guards_exact G hG h (by simpa [Holds2, occupied] using he) hR
    rw [← ih]
    simp [GuardsHold, hf, Val.toBool]
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, r :: R, ⟨hf, hx, h⟩, he, ⟨hr, hR⟩ => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at he
    have ih := guards_exact G hG h he.2 hR
    have hy := hG _ r y hr hf (by rw [hx]; exact he.1)
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [← ih, ← hy]
    simp [GuardsHold, TermTable.Holds, hf, Val.toBool]
  | (_, _) :: _, (true, _) :: _, [], _, _, he, _ => by simp [Holds2, occupied, Forall2] at he

theorem guards_forall2 {ss : List SmtSort} {T : TermTable} {M : SolverModel} : {S : List (Slot ss)} → {cs : List (Tm .bool)} →
    {os : List (Tm .bool)} →
    Forall2 (fun p o => T.Holds M o ↔ (T.Holds M p.1 → T.Holds M p.2))
      (List.zipWith (fun (f, _) c => (f, c)) S cs) os →
    ((∀ o ∈ os, T.Holds M o) ↔ GuardsHold T M S cs)
  | [], _, [], _ => by simp [GuardsHold]
  | _ :: _, [], [], _ => by simp [GuardsHold]
  | (f, xs) :: S, c :: cs, o :: os, ⟨h, hs⟩ => by
    have ih := guards_forall2 hs
    have h' : T.Holds M o ↔ (T.Holds M f → T.Holds M c) := h
    show (∀ o' ∈ o :: os, T.Holds M o') ↔
      (((T.den M f.id).toBool = true → (T.den M c.id).toBool = true) ∧ GuardsHold T M S cs)
    rw [List.forall_mem_cons, ← ih, h']
    exact Iff.rfl

theorem occupied_lt_iff : (sv : List (Bool × List Val)) → ((occupied sv).length < sv.length ↔ sv.all (·.1) = false)
  | [] => by simp [occupied]
  | (b, vs) :: sv => by
    have ih := occupied_lt_iff sv
    have := occupied_length_le sv
    cases b <;> (simp [occupied] at ih this ⊢; try omega)

/-- An occupied insertion finds a free slot exactly when one is free. -/
theorem insert_exact (xv : List Val) (sv : List (Bool × List Val)) :
    (insertVals xv true sv).2 = false ↔ (occupied sv).length < sv.length := by
  rw [occupied_lt_iff, (insertVals_occupied xv true sv).2]; simp

/-- An occupied insertion that found a free slot: the new slot values keep the widths and hold the item too. -/
theorem insertVals_rel {α : Type} {E : α → List Val → Prop} {w : Nat} {sv : List (Bool × List Val)} {ys : List α}
    (hw : ∀ p ∈ sv, p.2.length = w) (hy : Holds2 E ys sv) {xv : List Val} (hxl : xv.length = w) {y : α}
    (hey : E y xv) (hfit : (insertVals xv true sv).2 = false) :
    ∃ ys', (insertVals xv true sv).1.length = sv.length ∧ (∀ p ∈ (insertVals xv true sv).1, p.2.length = w) ∧
      ys'.Perm (y :: ys) ∧ Holds2 E ys' (insertVals xv true sv).1 := by
  obtain ⟨hocc, -⟩ := insertVals_occupied xv true sv
  obtain ⟨hl, hw'⟩ := insertVals_length xv w hxl true sv hw
  rw [hfit] at hocc
  simp only [and_self, ite_true, List.singleton_append] at hocc
  obtain ⟨ys', hperm, hh⟩ := forall2_perm hocc.symm (as := y :: ys) ⟨hey, hy⟩
  exact ⟨ys', hl, hw', hperm, hh⟩

theorem eBag_rels {t : Ty} (y : t.den T) (vs : List Val) (h : EBag L t y vs) : RelVs L [t] (y, ()) vs := by
  obtain ⟨z, rfl, hz⟩ := h; exact ⟨z, [], rfl, hz, rfl⟩

theorem eTab_rels {k w : Ty} (e : k.den T × w.den T) (vs : List Val) (h : ETab L k w e vs) :
    RelVs L [k, w] (e.1, e.2, ()) vs := by
  obtain ⟨zk, zv, rfl, hk, hv⟩ := h; exact ⟨zk, [zv], rfl, hk, zv, [], rfl, hv, rfl⟩

end

section
variable {M : SolverModel} {L : Layout}

mutual
theorem Val.beq_refl : (a : Val) → Val.beq a a = true
  | .int _ | .bool _ | .str _ => by simp [Val.beq]
  | .ctor _ _ as => by simp [Val.beq, Val.beqs_refl as]
theorem Val.beqs_refl : (as : List Val) → Val.beqs as as = true
  | [] => rfl
  | a :: as => by simp [Val.beqs, Val.beq_refl a, Val.beqs_refl as]

end

mutual
theorem Val.eq_of_beq : (a b : Val) → Val.beq a b = true → a = b
  | .int _, .int _, h | .bool _, .bool _, h => by simp [Val.beq] at h; rw [h]
  | .str _, .str _, h => by simp [Val.beq] at h; rw [Subtype.ext h]
  | .ctor d k as, .ctor d' k' bs, h => by
    simp only [Val.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, Val.eq_of_beqs as bs h.2]
  | .int _, .bool _, h | .int _, .str _, h | .int _, .ctor .., h | .bool _, .int _, h | .bool _, .str _, h
  | .bool _, .ctor .., h | .str _, .int _, h | .str _, .bool _, h | .str _, .ctor .., h | .ctor .., .int _, h
  | .ctor .., .bool _, h | .ctor .., .str _, h => by simp [Val.beq] at h
theorem Val.eq_of_beqs : (as bs : List Val) → Val.beqs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Val.beqs, Bool.and_eq_true] at h; rw [Val.eq_of_beq a b h.1, Val.eq_of_beqs as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqs] at h

end

theorem lookupBy_find {κ ν : Type} (f : κ → κ → Bool) (k : κ) : (xs : List (κ × ν)) →
    lookupBy f k xs = (xs.find? fun e => f k e.1).map (·.2)
  | [] => rfl
  | (k', v) :: rest => by
    cases h : f k k' <;> simp [lookupBy, h, lookupBy_find f k rest]

theorem find_unique {α : Type} {P : α → Bool} : {xs : List α} → xs.Pairwise (fun a b => ¬(P a = true ∧ P b = true)) →
    {a : α} → a ∈ xs → P a = true → xs.find? P = some a
  | b :: rest, hu, a, ha, hp => by
    rw [List.pairwise_cons] at hu
    rw [List.find?_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp [hp]
    · by_cases hb : P b = true
      · exact absurd ⟨hb, hp⟩ (hu.1 a ha')
      · simp only [hb]; exact find_unique hu.2 ha' hp

theorem find_perm {α : Type} {P : α → Bool} {xs ys : List α} (hp : xs.Perm ys)
    (hu : xs.Pairwise (fun a b => ¬(P a = true ∧ P b = true))) : xs.find? P = ys.find? P := by
  have hu' := hp.pairwise hu (fun h e => h ⟨e.2, e.1⟩)
  by_cases h : ∃ a ∈ xs, P a = true
  · obtain ⟨a, ha, hpa⟩ := h
    rw [find_unique hu ha hpa, find_unique hu' (hp.mem_iff.1 ha) hpa]
  · have h1 : xs.find? P = none := List.find?_eq_none.2 fun a ha hpa => h ⟨a, ha, hpa⟩
    have h2 : ys.find? P = none := List.find?_eq_none.2 fun a ha hpa => h ⟨a, hp.mem_iff.2 ha, hpa⟩
    rw [h1, h2]

theorem natCast_beq (m n : Nat) : ((m : Int) == (n : Int)) = (m == n) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega

theorem listBeq_iff {α : Type} {f : α → α → Bool} : {xs ys : List α} →
    listBeq f xs ys = true ↔ ∃ h : xs.length = ys.length, ∀ k (hk : k < xs.length), f xs[k] (ys[k]'(h ▸ hk)) = true
  | [], [] => by simp [listBeq]
  | [], _ :: _ | _ :: _, [] => by simp [listBeq]
  | x :: xs, y :: ys => by
    simp only [listBeq, Bool.and_eq_true, listBeq_iff, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h1, h, h2⟩
      exact ⟨h, fun k hk => by cases k with
        | zero => exact h1
        | succ k => exact h2 k (by omega)⟩
    · rintro ⟨h, h2⟩
      exact ⟨h2 0 (by omega), h, fun k hk => h2 (k + 1) (by omega)⟩

theorem eqable_comparable : (t : Ty) → t.eqable T = true → t.comparable T = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .dsl k _, h => by cases k <;> first | rfl | exact absurd h (by simp)
  | .tuple ts, h => by
    simp only [Ty.eqable_tuple, Ty.eqables_iff] at h
    rw [Ty.comparable_tuple, Ty.comparables_iff]
    exact fun t ht => eqable_comparable t (h t ht)
  | .adt i a, h => by
    simp only [Ty.eqable_adt, List.all_eq_true] at h
    exact Ty.comparable_adt_iff.2 fun v hv t ht => eqable_comparable t (h v hv t ht)
  | .list _, h | .fn .., h | .param _, h | .bag _, h | .table .., h => by simp at h
termination_by t => t.size T

end

theorem onFirst_of {α β : Type} {P : β → Prop} {d : β} : {xs : List α} → {f : (x : α) → x ∈ xs → β} →
    P d → (∀ x hx, P (f x hx)) → P (onFirst d xs f)
  | [], _, h, _ => h
  | _ :: _, _, _, h => h _ _

section
variable {T : TypeTable} {M : SolverModel} {L : Layout}

theorem relV_beq : (t : Ty) → t.eqable T = true → (x y : t.den T) → (vx vy : Val) → RelV L t x vx → RelV L t y vy →
    Val.beq vx vy = t.deq T x y
  | .int, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_int] at hx hy; subst hx hy; rfl
  | .span, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_span] at hx hy; subst hx hy; rfl
  | .bool, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_bool] at hx hy; subst hx hy; rfl
  | .str, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_str] at hx hy; subst hx hy; rfl
  | .point _, _, x, y, _, _, hx, hy => by
    rw [RelV, RelWith_point] at hx hy; subst hx hy; rfl
  | .dsl k a, he, x, y, _, _, hx, hy => by
    cases k
    case fresh =>
      rw [RelV, RelWith_dsl] at hx hy
      change _ = Val.int (Int.ofNat x) at hx
      change _ = Val.int (Int.ofNat y) at hy
      subst hx hy
      change (Int.ofNat x == Int.ofNat y) = (Dsl.base .fresh a).2 x y
      exact ofNat_beq x y
    all_goals (simp at he)
  | .list _, he, _, _, _, _, _, _ | .fn _ _, he, _, _, _, _, _, _ | .param _, he, _, _, _, _, _, _
  | .bag _, he, _, _, _, _, _, _ | .table _ _, he, _, _, _, _, _, _ => by
    simp at he
  | .id, _, x, y, _, _, hx, hy => by
    obtain ⟨d, n, hf, ex⟩ := (RelWith_id L).1 hx
    obtain ⟨d', n', hf', ey⟩ := (RelWith_id L).1 hy
    obtain rfl := find_det hf hf'
    subst ex ey
    have hid : ∀ a b : IdV, (Ty.semWith (Dsl.val T) T .id).2 a b = decide (a = b) := fun _ _ => rfl
    cases x <;> cases y <;> simp [idVal, Val.beq, Val.beqs, hid]
    · rename_i a i b j
      by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij, Int.natCast_inj]
      exact fun h => hij (Subtype.ext h)
    · rename_i a b
      by_cases hab : a = b <;> simp [hab]
      exact fun h => hab (Subtype.ext h)
  | .adt i args, he, x, y, _, _, hx, hy => by
    obtain ⟨d, n, hf, hx⟩ := (RelWith_adt L).1 hx
    obtain ⟨d', n', hf', hy⟩ := (RelWith_adt L).1 hy
    obtain rfl := find_det hf hf'
    simp only [Ty.eqable_adt, List.all_eq_true] at he
    show _ = (Ty.semWith (Dsl.val T) T (.adt i args)).2 x y; rw [Adt.beq_toAlts]
    exact altsRelMem_beq d 0 _ _
      (fun a ha t ht x' y' vx' vy' hx' hy' => relV_beq t (he a ha t ht) x' y' vx' vy' hx' hy') _ _ _ _ hx hy
  | .tuple ts, he, x, y, _, _, hx, hy => by
    obtain ⟨d, n, vals, hf, ex, hxs⟩ := (RelWith_tuple L).1 hx
    obtain ⟨d', n', vals', hf', ey, hys⟩ := (RelWith_tuple L).1 hy
    obtain rfl := find_det hf hf'
    subst ex ey
    simp only [Val.beq, BEq.rfl, Bool.true_and]
    simp only [Ty.eqable_tuple, Ty.eqables_iff] at he
    exact relsMem_beq ts _ (fun t ht x' y' vx' vy' hx' hy' => relV_beq t (he t ht) x' y' vx' vy' hx' hy') x y _ _ hxs hys
termination_by t => t.size T

/-- Each slot's term, related as `G` says to the slot, is what `V` says of an occupied slot's item. -/
theorem aligned_forall2 {α : Type} {E : α → List Val → Prop} {ss : List SmtSort} {s : SmtSort}
    {V : α → Val → Prop} {X : TermTable} (G : Slot ss → Tm s → Prop)
    (hG : ∀ sl q y, G sl q → X.den M sl.1.id = .bool true → E y (sl.2.dens X M) → V y (X.den M q.id)) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → {qs : List (Tm s)} →
    SlotsDen X M S sv → Holds2 E ys sv → Forall2 G S qs → AlignedV X M E V S qs sv ys
  | [], [], [], [], _, _, _ => trivial
  | [], [], _ :: _, [], _, h, _ => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, q :: qs, ⟨hf, hx, h⟩, he, ⟨_, hR⟩ =>
    ⟨hf, hx, aligned_forall2 G hG h (by simpa [Holds2, occupied] using he) hR⟩
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, q :: qs, ⟨hf, hx, h⟩, he, ⟨hq, hR⟩ => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Ir.Forall2] at he
    exact ⟨hf, hx, he.1, hG _ q y hq hf (by rw [hx]; exact he.1), aligned_forall2 G hG h he.2 hR⟩
  | (_, _) :: _, (true, _) :: _, [], _ :: _, _, he, _ => by simp [Holds2, occupied, Ir.Forall2] at he
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, _, [], _, _, h | [], [], _, _ :: _, _, _, h => h.elim

end

section
variable {T : TypeTable} {M : SolverModel} {L : Layout}

/-- Whether a table entry's key is found in `y` with an equal value. -/
abbrev entryIn {k v : Ty} (y : (Ty.table k v).den T) (e : k.den T × v.den T) : Bool :=
  match lookupBy (Ty.deq T k) e.1 y.1 with
  | some w => Ty.deq T v e.2 w
  | none => false

theorem items_den {X : TermTable} {s : SmtSort} {tr : Tm .bool} (htr : X.den M tr.id = .bool true) :
    (ts : List (Tm s)) → SlotsDen X M (ts.map ((tr, ·, ())) : List (Slot [s])) (ts.map fun tm => (true, [X.den M tm.id]))
  | [] => trivial
  | _ :: ts => ⟨htr, rfl, items_den htr ts⟩

theorem items_ebag {X : TermTable} {t : Ty} : {xs : List (t.den T)} → {ts : List (Tm (L.sort t))} →
    Forall2 (fun x tm => RelV L t x (X.den M tm.id)) xs ts →
    Forall2 (EBag L t) xs (ts.map fun tm => [X.den M tm.id])
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨⟨_, rfl, h⟩, items_ebag hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

end
section
variable {M : SolverModel} {L : Layout}

theorem two_le_length {β : Type} {l : List β} {a b : β} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  match l with
  | [] => simp at ha
  | [c] => simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _ => simp

section Pick
variable {α : Type} (wins : Int → Int → Bool) (key : α → Int)

def winsAll (l : List α) (y : α) : Bool := (l.filter fun z => !wins (key y) (key z)).length == 1

variable (hirr : ∀ a, wins a a = false) (htrans : ∀ a b c, wins a b = true → wins b c = true → wins a c = true)
include hirr htrans

omit htrans in
include htrans in
theorem pick_best (htot : ∀ a b, a ≠ b → wins a b = true ∨ wins b a = true) : (rest : List α) → (m : Int) →
    let r := rest.foldl (fun m y => if wins (key y) m then key y else m) m
    (r = m ∨ ∃ z ∈ rest, key z = r) ∧ wins m r = false ∧ ∀ z ∈ rest, wins (key z) r = false
  | [], m => ⟨.inl rfl, hirr m, by simp⟩
  | y :: rest, m => by
    obtain ⟨h1, h2, h3⟩ := pick_best htot rest (if wins (key y) m then key y else m)
    simp only [List.foldl_cons]
    generalize List.foldl _ _ rest = r at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h | ⟨z, hz, e⟩
      · by_cases hw : wins (key y) m = true
        · simp only [hw, ite_true] at h; exact .inr ⟨y, by simp, h.symm⟩
        · simp only [hw, Bool.false_eq_true, ite_false] at h; exact .inl h
      · exact .inr ⟨z, by simp [hz], e⟩
    · by_cases hw : wins (key y) m = true
      · simp only [hw, ite_true] at h2
        cases e : wins m r
        · rfl
        · exact absurd (htrans _ _ _ hw e) (by simp [h2])
      · simp only [hw, Bool.false_eq_true, ite_false] at h2; exact h2
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · by_cases hw : wins (key z) m = true
        · simp only [hw, ite_true] at h2; exact h2
        · simp only [hw, Bool.false_eq_true, ite_false] at h2
          cases e : wins (key z) r
          · rfl
          · exfalso
            by_cases hrm : r = m
            · rw [hrm] at e; exact hw e
            · rcases htot r m hrm with h | h
              · exact hw (htrans _ _ _ e h)
              · rw [h2] at h; cases h
      · exact h3 z hz

theorem pick_eq (htot : ∀ a b, a ≠ b → wins a b = true ∨ wins b a = true) (l : List α) :
    Builtin.pick wins key l = match l.find? (winsAll wins key l) with
      | some w => .ok w
      | none => .error (if l.isEmpty then .empty else .tie) := by
  match l with
  | [] => rfl
  | x :: rest =>
    obtain ⟨h1, h2, h3⟩ := pick_best wins key hirr htrans htot rest (key x)
    generalize hb : rest.foldl (fun m y => if wins (key y) m then key y else m) (key x) = best at h1 h2 h3
    have B1 : ∃ z ∈ x :: rest, key z = best := by
      rcases h1 with h | ⟨z, hz, e⟩
      · exact ⟨x, by simp, h.symm⟩
      · exact ⟨z, by simp [hz], e⟩
    have B2 : ∀ z ∈ x :: rest, wins (key z) best = false := by
      intro z hz; rcases List.mem_cons.1 hz with rfl | hz
      · exact h2
      · exact h3 z hz
    let F := (x :: rest).filter (key · == best)
    have hA : ∀ y ∈ x :: rest, winsAll wins key (x :: rest) y = true → key y = best := by
      intro y hy hw
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨z, hz, ez⟩ := B1
      have : 2 ≤ ((x :: rest).filter fun z => !wins (key y) (key z)).length :=
        two_le_length (List.mem_filter.2 ⟨hy, by simp [hirr]⟩) (List.mem_filter.2 ⟨hz, by simp [ez, B2 y hy]⟩)
          (fun e => hne (e ▸ ez))
      simp only [winsAll, beq_iff_eq] at hw; omega
    have hB : ∀ y, key y = best → ((x :: rest).filter fun z => !wins (key y) (key z)) = F := by
      intro y ey
      refine List.filter_congr fun z hz => ?_
      rw [ey]
      by_cases e : key z = best
      · simp [e, hirr]
      · have := B2 z hz
        rcases htot best (key z) (Ne.symm e) with h | h
        · simp [h, e]
        · rw [this] at h; cases h
    have hW : ∀ y ∈ x :: rest, winsAll wins key (x :: rest) y = true ↔ key y = best ∧ F.length = 1 := by
      intro y hy
      constructor
      · intro hw
        have ey := hA y hy hw
        refine ⟨ey, ?_⟩
        simp only [winsAll, beq_iff_eq, hB y ey] at hw; exact hw
      · intro ⟨ey, hl⟩
        simp only [winsAll, beq_iff_eq, hB y ey]; exact hl
    simp only [Builtin.pick]
    rw [hb]
    split
    · rename_i w hF
      have hw : w ∈ F := by show w ∈ List.filter _ _; rw [hF]; simp
      obtain ⟨hwl, ew⟩ := List.mem_filter.1 hw
      simp only [beq_iff_eq] at ew
      cases hf : (x :: rest).find? (winsAll wins key (x :: rest)) with
      | none =>
        exact absurd ((hW w hwl).2 ⟨ew, by simp [F, hF]⟩) (by simp [List.find?_eq_none.1 hf w hwl])
      | some y =>
        have hyl := List.mem_of_find?_eq_some hf
        have ey := ((hW y hyl).1 (List.find?_some hf)).1
        have : y ∈ List.filter (key · == best) (x :: rest) := List.mem_filter.2 ⟨hyl, by simp [ey]⟩
        rw [hF] at this
        simp at this; subst this; rfl
    · rename_i hF
      have hl : F.length ≠ 1 := by
        intro h1
        match hF' : F, h1 with
        | [w], _ => exact hF w hF'
      have hf : (x :: rest).find? (winsAll wins key (x :: rest)) = none :=
        List.find?_eq_none.2 fun y hy hw => hl ((hW y hy).1 hw).2
      rw [hf]; rfl

theorem winners_unique (l : List α) : l.Pairwise fun a b => ¬(winsAll wins key l a = true ∧ winsAll wins key l b = true) := by
  refine List.pairwise_iff_forall_sublist.2 fun {a b} hs ⟨ha, hb⟩ => ?_
  have beat : ∀ u v, [u, v].Sublist l → winsAll wins key l u = true → wins (key u) (key v) = true := by
    intro u v huv hu
    cases e : wins (key u) (key v)
    · have := (huv.filter fun z => !wins (key u) (key z)).length_le
      simp only [List.filter_cons, hirr, e, Bool.not_false, ite_true, List.filter_nil, List.length_cons, List.length_nil] at this
      simp only [winsAll, beq_iff_eq] at hu; omega
    · rfl
  have hab := beat a b hs ha
  have hba : wins (key b) (key a) = true := by
    cases e : wins (key b) (key a)
    · have := (hs.filter fun z => !wins (key b) (key z)).length_le
      simp only [List.filter_cons, hirr, e, Bool.not_false, ite_true, List.filter_nil, List.length_cons, List.length_nil] at this
      simp only [winsAll, beq_iff_eq] at hb; omega
    · rfl
  have := htrans _ _ _ hab hba
  rw [hirr] at this; cases this

end Pick

theorem needLazy_ok {α : Type} {r : Unit → EncodeGap} {o : Option α} {a : α} : needLazy r o = .ok a ↔ o = some a := by
  cases o <;> simp [needLazy]

/-- An aligned query list carried to another one related term by term. -/
theorem alignedV_forall2q {ss : List SmtSort} {α : Type} {E : α → List Val → Prop} {s s' : SmtSort}
    {V V' : α → Val → Prop} {X : TermTable} (G : Tm s → Tm s' → Prop)
    (hG : ∀ y q q', G q q' → V y (X.den M q.id) → V' y (X.den M q'.id)) :
    {S : List (Slot ss)} → {qs : List (Tm s)} → {qs' : List (Tm s')} → {sv : List (Bool × List Val)} → {ys : List α} →
    Forall2 G qs qs' → AlignedV X M E V S qs sv ys → AlignedV X M E V' S qs' sv ys
  | [], [], [], [], [], _, _ => trivial
  | (_, _) :: _, _ :: _, _ :: _, (false, _) :: _, _, ⟨_, hG'⟩, ⟨hf, hx, ha⟩ =>
    ⟨hf, hx, alignedV_forall2q G hG hG' ha⟩
  | (_, _) :: _, _ :: _, _ :: _, (true, _) :: _, _ :: _, ⟨hq, hG'⟩, ⟨hf, hx, he, hv, ha⟩ =>
    ⟨hf, hx, he, hG _ _ _ hq hv, alignedV_forall2q G hG hG' ha⟩
  | [], [], _ :: _, _, _, h, _ | [], _ :: _, [], _, _, h, _ | _ :: _, [], _ :: _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, h, _ => h.elim
  | [], [], [], _ :: _, _, _, h | [], _ :: _, _ :: _, _, _, _, h | _ :: _, [], [], _, _, _, h => h.elim
  | (_, _) :: _, _ :: _, _ :: _, [], _, _, h => h.elim
  | (_, _) :: _, _ :: _, _ :: _, (true, _) :: _, [], _, h => h.elim

end

section
variable {M : SolverModel} {L : Layout}

/-- A record update's value, when its one variant `fs` stands for the alternatives `vs`, relates to the constructor of
the updated fields `ys`. -/
theorem relAlts_single {d : Nat} {fs : Alt Ty} : {vs : List (Alt Ty)} → (hfs : vs = [fs]) → (y : Ty.alts T vs) →
    (w : Val) → RelAlts L d 0 vs y w → (f : Ty.dens T fs.tys → Ty.dens T fs.tys) → (ys : List Val) →
    (∀ vals, w = .ctor d 0 vals → RelVs L fs.tys (Alts.only (cast (congrArg (Ty.alts T) hfs) y)) vals →
      RelVs L fs.tys (f (Alts.only (cast (congrArg (Ty.alts T) hfs) y))) ys) →
    RelAlts L d 0 vs (cast (congrArg (Ty.alts T) hfs).symm
      (Alts.inj ⟨0, by simp⟩ (f (Alts.only (cast (congrArg (Ty.alts T) hfs) y))))) (.ctor d 0 ys)
  | _, rfl, .inl y, _, ⟨vals, ev, hv⟩, _, _, hk => by
    simpa using relAlts_inj d 0 (vs := [fs]) ⟨0, by simp⟩ _ _ (hk vals (by simpa using ev) hv)
  | _, rfl, .inr e, _, _, _, _, _ => nomatch e

end

section
variable {M : SolverModel} {L : Layout}

variable {G : List Ty} (D : Defs T G) (look : {t : Ty} → Var G t → t.den T)
  (gf : {t : Ty} → Var G t → Prop × Fitting T t)

theorem clauses_eval_some {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} {Δ : List Ty} (p : Pat T t Δ) (body : Expr T G (Δ ++ Γ) r)
    (rest : Clauses T G Γ t r sh ne) (ρ : Ty.dens T Γ) (x : t.den T) (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x)
    {δ : Ty.dens T Δ} (hm : p.match x = some δ) :
    ClausesAt.eval D look (.cons p body rest) ρ x h = ExprAt.eval D look body (Dens.append δ ρ) := by
  simp only [ClausesAt.eval]; split <;> simp_all

theorem clauses_eval_none {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} {Δ : List Ty} (p : Pat T t Δ) (body : Expr T G (Δ ++ Γ) r)
    (rest : Clauses T G Γ t r sh ne) (ρ : Ty.dens T Γ) (x : t.den T) (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x)
    (hm : p.match x = none) :
    ClausesAt.eval D look (.cons p body rest) ρ x h = ClausesAt.eval D look rest ρ x (ClausesAt.skip hm h) := by
  simp only [ClausesAt.eval]; split <;> simp_all

theorem clauses_fits_some {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} {Δ : List Ty} (p : Pat T t Δ)
    (body : Expr T G (Δ ++ Γ) r) (rest : Clauses T G Γ t r sh ne) (ρ : Ty.dens T Γ) (φ : Fittings T Γ) (x : t.den T) (fx : Fitting T t)
    (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x) {δ : Ty.dens T Δ} (hm : p.match x = some δ) :
    ClausesAt.fits L.count D look gf (.cons p body rest) ρ φ x fx h =
      ExprAt.fits L.count D look gf body (Dens.append δ ρ) (Fittings.append (p.fts fx) φ) := by
  simp only [ClausesAt.fits]; split <;> simp_all

theorem clauses_fits_none {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} {Δ : List Ty} (p : Pat T t Δ)
    (body : Expr T G (Δ ++ Γ) r) (rest : Clauses T G Γ t r sh ne) (ρ : Ty.dens T Γ) (φ : Fittings T Γ) (x : t.den T) (fx : Fitting T t)
    (h : ∃ s ∈ p.shape :: sh, Shape.Matches t s x) (hm : p.match x = none) :
    ClausesAt.fits L.count D look gf (.cons p body rest) ρ φ x fx h =
      ClausesAt.fits L.count D look gf rest ρ φ x fx (ClausesAt.skip hm h) := by
  simp only [ClausesAt.fits]; split <;> simp_all

end

theorem drop_eq_cons {α : Type} {l vs : List α} {v : α} {j : Nat} (h : l.drop j = v :: vs) :
    l[j]? = some v ∧ l.drop (j + 1) = vs := by
  refine ⟨by rw [← List.head?_drop, h]; rfl, ?_⟩
  rw [← List.drop_drop, h]; rfl

end Tazuna.Smt
