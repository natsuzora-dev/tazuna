import Tazuna.Smt.Encode.SlotOps

/-! Equality, lookups and puts on typed handles. -/

namespace Tazuna.Smt

open Tazuna.Ir


/-- A test of two terms of one sort. -/
abbrev EqT (s : SmtSort) := Fn (fun t => TmIn t s × TmIn t s) (TmIn · .bool)

namespace G
variable {T : TypeTable} {L : Layout} {ss : List SmtSort} {t : TermTable} {s : SmtSort}

/-- Of each slot, whether its first item equals `key`. -/
def hitQs (eq : EqIn s t) (key : TmIn t s) (S : SlotsIn t (s :: ss)) : Grown t (TmsIn .bool) :=
  mapT TmIn.plain S.val fun h sl hsl => (eq.lift h).app (key.lift h, firstT sl (Stays.le (V := SlotOf _) (S.valid sl hsl) h))

/-- Of each slot, whether its first item differs from `key`, read both ways. -/
def keepQs (eq : EqIn s t) (key : TmIn t s) (S : SlotsIn t (s :: ss)) : Grown t (TmsIn .bool) :=
  mapT TmIn.plain S.val fun h sl hsl =>
    let x := firstT sl (Stays.le (V := SlotOf _) (S.valid sl hsl) h)
    ((eq.lift h).app (key.lift h, x)).bind fun h1 a =>
    ((eq.lift (h.trans h1)).app (x.lift h1, key.lift (h.trans h1))).bind fun h2 b =>
    (or (a.lift h2) b).bind fun _ o => not o

end G

section
variable {T : TypeTable} (M : SolverModel) (L : Layout)

/-- `eq` tells related values' equality. -/
def EqMeans (t : Ty) (eq : EqT (L.sort t)) : Prop := ∀ {u : TermTable} (h : eq.ok u) (a b : TmIn u (L.sort t)),
  (eq.run h (a, b)).Keeps fun X r => ∀ (x y : t.den T), RelV L t x (X.den M a.id) → RelV L t y (X.den M b.id) →
    X.den M r.id = .bool (Ty.deq T t x y)
end

namespace G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {ss : List SmtSort} {t : TermTable} {s : SmtSort} {α : Type}

theorem hitQs_keeps {k : Ty} {eq : EqIn (L.sort k) t} (heq : EqMeans (T := T) M L k eq.val) (key : TmIn t (L.sort k))
    (S : SlotsIn t (L.sort k :: ss)) {E : α → List Val → Prop} (π : α → k.den T)
    (hE : ∀ y vs, E y vs → ∃ z rest, vs = z :: rest ∧ RelV L k (π y) z) :
    (hitQs eq key S).Keeps fun X qs => qs.val.length = S.val.length ∧ ∀ x sv ys, RelV L k x (X.den M key.id) → SlotsDen X M S.val sv → Holds2 E ys sv →
      Aligned X M E (fun y => k.deq T x (π y)) S.val qs.val sv ys :=
  (mapT_keeps (R := fun sl X q => ∀ x y, RelV L k x (X.den M key.id) → E y (sl.2.dens X M) →
      X.den M q.id = .bool (k.deq T x (π y))) _ _ fun sl hsl _ h => (heq _ _ _).mono fun X _ hq x y hx he => by
        obtain ⟨z, r, hz, hzr⟩ := hE y _ he
        obtain ⟨f, a, rest⟩ := sl
        simp only [SlotItems.dens, List.cons.injEq] at hz
        exact hq x (π y) hx (hz.1 ▸ hzr)).mono fun X _ h => ⟨(forall2_length h).symm, fun x sv ys hx hS hy =>
    aligned_forall2 _ (fun _ _ y hq _ he => hq x y hx he) hS hy h⟩

theorem keepQs_keeps {k : Ty} {eq : EqIn (L.sort k) t} (heq : EqMeans (T := T) M L k eq.val) (key : TmIn t (L.sort k))
    (S : SlotsIn t (L.sort k :: ss)) {E : α → List Val → Prop} (π : α → k.den T)
    (hE : ∀ y vs, E y vs → ∃ z rest, vs = z :: rest ∧ RelV L k (π y) z) :
    (keepQs eq key S).Keeps fun X qs => qs.val.length = S.val.length ∧ ∀ x sv ys, RelV L k x (X.den M key.id) → SlotsDen X M S.val sv → Holds2 E ys sv →
      Aligned X M E (fun y => !(k.deq T x (π y) || k.deq T (π y) x)) S.val qs.val sv ys :=
  (mapT_keeps (R := fun sl X q => ∀ x y, RelV L k x (X.den M key.id) → E y (sl.2.dens X M) →
      X.den M q.id = .bool !(k.deq T x (π y) || k.deq T (π y) x)) _ _ fun sl hsl _ h =>
      .bind (heq _ _ _) fun h1 a ha => .bind (heq _ _ _) fun h2 b hb => .bind (or_keeps _ _) fun h3 o ho X hX x y hx he => by
        obtain ⟨z, r, hz, hzr⟩ := hE y _ he
        obtain ⟨f, c, rest⟩ := sl
        simp only [SlotItems.dens, List.cons.injEq] at hz
        have h4 := (Grown.le _).trans hX
        refine (not_keeps _ X hX M).trans ?_
        rw [ho X h4 M]
        rw [TmIn.lift_id, ha X (by le_chain) x (π y) hx (hz.1 ▸ hzr), hb X (by le_chain) (π y) x (hz.1 ▸ hzr) hx]; rfl).mono
    fun X _ h => ⟨(forall2_length h).symm, fun x sv ys hx hS hy => aligned_forall2 _ (fun _ _ y hq _ he => hq x y hx he) hS hy h⟩

/-- Whether `key` is a key of the table `S`, and its value there, else `dv`. -/
def lookupT {sk sv : SmtSort} (eq : EqIn sk t) (key : TmIn t sk) (dv : TmIn t sv) (S : SlotsIn t [sk, sv]) :
    Grown t fun u => TmIn u .bool × TmIn u sv :=
  (hitQs eq key S).bind fun h1 qs =>
  (anySlotT (S.lift h1) qs).bind fun h2 a =>
  (pickT secondT (dv.lift (by le_chain)) S.val (S.valid.le (by le_chain)) qs.val (qs.lift h2).valid).bind fun h3 r =>
  .pure (a.lift h3, r)

theorem etab_first {k w : Ty} (y : k.den T × w.den T) (vs : List Val) (h : ETab L k w y vs) :
    ∃ z rest, vs = z :: rest ∧ RelV L k y.1 z :=
  let ⟨zk, zv, h, hk, _⟩ := h; ⟨zk, [zv], h, hk⟩

theorem lookupT_keeps {k w : Ty} {eq : EqIn (L.sort k) t} (heq : EqMeans (T := T) M L k eq.val)
    (hc : k.comparable T = true) (key : TmIn t (L.sort k)) (dv : TmIn t (L.sort w)) (S : SlotsIn t [L.sort k, L.sort w]) :
    (lookupT eq key dv S).Keeps fun X r => ∀ (x : (Ty.table k w).den T) kv sv ys,
      SlotsDen X M S.val sv → ys.Perm x.1 → Holds2 (ETab L k w) ys sv → RelV L k kv (X.den M key.id) →
      X.den M r.1.id = .bool (lookupBy (Ty.deq T k) kv x.1).isSome ∧
        ∀ val, lookupBy (Ty.deq T k) kv x.1 = some val → RelV L w val (X.den M r.2.id) := by
  refine .bind (hitQs_keeps (ss := [L.sort w]) (E := ETab L k w) heq key S Prod.fst etab_first) fun h1 qs hqs => ?_
  intro X hX x kv sv ys hSd hperm hh hk
  let Pk : k.den T × w.den T → Bool := fun e => k.deq T kv e.1
  have hX3 := (Grown.le (pickT ..)).trans hX
  have hal := (hqs X ((Grown.le _).trans hX3)).2 kv sv ys hk hSd hh
  have ha := anySlotT_keeps (S := S.lift h1) qs X hX3 (E := ETab (T := T) L k w) (P := Pk) M
  have hr := pickT_keeps (M := M) (E := ETab (T := T) L k w) (P := Pk) (V := fun y v => RelV L w y.2 v)
    (R := secondT) (fun {u X} _ sl _ y he => by
      obtain ⟨zk, zv, hxs, -, hzv⟩ := he
      obtain ⟨_, tk, tv, ⟨⟩⟩ := sl
      simp only [SlotItems.dens, List.cons.injEq] at hxs
      show RelV L w y.2 (X.den M tv.id)
      rw [hxs.2.1]; exact hzv) _ S.val _ qs.val _ X hX sv ys hal
  have hu : ys.Pairwise (fun a b => ¬(Pk a = true ∧ Pk b = true)) := by
    refine (hperm.symm.pairwise x.2 fun h => ⟨h.2, h.1⟩).imp ?_
    intro a b hab hp
    have := Ty.deq_trans hc (Ty.deq_symm hc hp.1) hp.2
    simp [hab.1] at this
  have hfind : lookupBy (Ty.deq T k) kv x.1 = (ys.find? Pk).map (·.2) := by
    rw [lookupBy_find]; exact congrArg _ (find_perm hperm.symm (hperm.pairwise hu fun h e => h ⟨e.2, e.1⟩))
  refine ⟨?_, fun val hv => ?_⟩
  · refine (ha sv ys hal).trans ?_
    rw [hfind, Option.isSome_map]
    exact congrArg _ (by rw [Bool.eq_iff_iff, List.any_eq_true, List.find?_isSome])
  · rw [hfind] at hv
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact hr y hy

/-- The table `S` with `k ↦ v`, any old entry of `k` freed first; whether it found a slot. -/
def putSlots {sk sv : SmtSort} (eq : EqIn sk t) (S : SlotsIn t [sk, sv]) (k : TmIn t sk) (v : TmIn t sv) :
    Grown t fun u => SlotsIn u [sk, sv] × TmIn u .bool :=
  (lit true).bind fun h1 tr =>
  (keepQs (eq.lift h1) (k.lift h1) (S.lift h1)).bind fun h2 qs =>
  (filterSlots S.val qs.val (S.valid.le (by le_chain)) qs.valid).bind fun h3 S' =>
  (insertSlots ⟨(k.tm, v.tm, ()), by
    simp only [SlotItems.Valid]; exact ⟨k.valid.le (by le_chain), v.valid.le (by le_chain), trivial⟩⟩ (tr.lift (by le_chain))
    S'.val S'.valid).bind fun h4 r =>
  (not r.2).bind fun h5 o => .pure (r.1.lift h5, o)

/-- What putting `k ↦ v` in the table `S` claims at `X`: slots of the same number that stand for the table with it where
the condition holds, which is where it fits. -/
def Put {k w : Ty} (T : TypeTable) (M : SolverModel) (L : Layout) (X : TermTable) (S : List (Slot [L.sort k, L.sort w]))
    (kt : Tm (L.sort k)) (vt : Tm (L.sort w)) {u : TermTable} (r : SlotsIn u [L.sort k, L.sort w] × TmIn u .bool) : Prop :=
  r.1.val.length = S.length ∧
  (∀ (t0 : (Ty.table k w).den T) sv ys key val, SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = 2) → ys.Perm t0.1 →
      Holds2 (ETab L k w) ys sv → RelV L k key (X.den M kt.id) → RelV L w val (X.den M vt.id) → X.Holds M r.2.tm →
      ∃ sv' ys', SlotsDen X M r.1.val sv' ∧ sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = 2) ∧
        ys'.Perm (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val t0).1 ∧ Holds2 (ETab L k w) ys' sv') ∧
  ∀ (t0 : (Ty.table k w).den T) sv ys key, SlotsDen X M S sv → ys.Perm t0.1 → Holds2 (ETab L k w) ys sv →
      RelV L k key (X.den M kt.id) →
      ∀ val, (X.Holds M r.2.tm ↔ (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val t0).1.length ≤ sv.length)

theorem putSlots_keeps {k w : Ty} {eq : EqIn (L.sort k) t} (heq : EqMeans (T := T) M L k eq.val)
    (S : SlotsIn t [L.sort k, L.sort w]) (kt : TmIn t (L.sort k)) (vt : TmIn t (L.sort w)) :
    (putSlots eq S kt vt).Keeps fun X r => Put T M L X S.val kt.tm vt.tm r := by
  refine .bind (lit_keeps true) fun h1 tr htr => .bind
    (keepQs_keeps (ss := [L.sort w]) (E := ETab L k w) (eq := eq.lift h1) heq (kt.lift h1) (S.lift h1) Prod.fst etab_first)
      fun h2 qs hqs => ?_
  refine .bind (filterSlots_keeps _ _ _ _) fun h3 S' hS' => ?_
  refine .bind (insertSlots_keeps _ _ _ _) fun h4 r hr => .bind (not_keeps _) fun h5 o ho X hX => ?_
  obtain ⟨hlen, hS'⟩ := hS' X (by le_chain)
  have hlen := hlen (hqs X (by le_chain)).1
  have hr := hr X (by le_chain)
  have key1 : ∀ key sv ys, SlotsDen X M S.val sv → Holds2 (ETab L k w) ys sv → RelV L k key (X.den M kt.id) →
      ∃ sv1, sv1.length = sv.length ∧ sv1.map (·.2) = sv.map (·.2) ∧
        Holds2 (ETab L k w) (ys.filter fun e => !(k.deq T key e.1 || k.deq T e.1 key)) sv1 ∧
        SlotsDen X M r.1.val (insertVals [X.den M kt.id, X.den M vt.id] true sv1).1 ∧
        (X.Holds M o.tm ↔ (insertVals [X.den M kt.id, X.den M vt.id] true sv1).2 = false) := fun key sv ys hSd hh hk => by
    obtain ⟨sv1, hS1, hh1, hsnd⟩ := hS' M sv ys ((hqs X (by le_chain)).2 key sv ys hk hSd hh)
    obtain ⟨e1, e2⟩ := hr.2 M sv1 true (htr X (by le_chain) M) hS1
    refine ⟨sv1, by simpa using congrArg List.length hsnd, hsnd, hh1, e1, ?_⟩
    have ho := ho X hX M
    rw [e2] at ho
    simp only [TermTable.Holds, TmIn.tm, ho, Val.toBool, Bool.not_eq_true']
    exact Iff.rfl
  refine ⟨hr.1.trans hlen, fun t0 sv ys key val hSd hw hperm hh hk hv hc => ?_, fun t0 sv ys key hSd hperm hh hk val => ?_⟩
  · obtain ⟨sv1, hl1, hsnd, hh1, hS2, hiff⟩ := key1 key sv ys hSd hh hk
    have hw1 : ∀ p ∈ sv1, p.2.length = 2 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    obtain ⟨ys', hl', hw', hp', hh'⟩ := insertVals_rel hw1 hh1 rfl (y := (key, val)) ⟨_, _, rfl, hk, hv⟩ (hiff.1 hc)
    refine ⟨_, ys', hS2, hl'.trans hl1, hw', hp'.trans ?_, hh'⟩
    simp only [Builtin.tableInsert, Ty.eqV_eq]
    exact ((hperm.filter _).cons _).trans (List.perm_append_singleton _ _).symm
  · obtain ⟨sv1, hl1, -, hh1, -, hiff⟩ := key1 key sv ys hSd hh hk
    refine hiff.trans ?_
    rw [insert_exact, ← holds2_length hh1, hl1]
    have hlen : (ys.filter fun e => !(k.deq T key e.1 || k.deq T e.1 key)).length =
        (Builtin.tableRemove (Ty.deq T k) key t0).1.length := (hperm.filter _).length_eq
    simp only [Builtin.tableInsert, Ty.eqV_eq, List.length_append, List.length_singleton]
    rw [← hlen]
    omega

/-- How many of the bag `S`'s items equal `x`. -/
def countEqT (eq : EqIn s t) (x : TmIn t s) (S : SlotsIn t [s]) : Grown t (TmIn · .int) :=
  (hitQs eq x S).bind fun h1 qs => countT (S.lift h1) qs

theorem ebag_first {a : Ty} (y : a.den T) (vs : List Val) (h : EBag L a y vs) : ∃ z rest, vs = z :: rest ∧ RelV L a (id y) z :=
  let ⟨z, h, hz⟩ := h; ⟨z, [], h, hz⟩

theorem countEqT_keeps {a : Ty} {eq : EqIn (L.sort a) t} (heq : EqMeans (T := T) M L a eq.val) (x : TmIn t (L.sort a))
    (S : SlotsIn t [L.sort a]) : (countEqT eq x S).Keeps fun X r => ∀ z sv ys, RelV L a z (X.den M x.id) →
      SlotsDen X M S.val sv → Holds2 (EBag L a) ys sv → X.den M r.id = .int (countBy (Ty.deq T a) z ys) :=
  .bind (hitQs_keeps (ss := []) (E := EBag L a) heq x S id ebag_first) fun h1 qs hqs X hX z sv ys hz hS hh =>
    countT_keeps (S := S.lift h1) qs X hX M sv ys
      ((hqs X ((Grown.le _).trans hX)).2 z sv ys hz hS hh)

/-- Whether `x` is as often in `A` as in `B'`. -/
def sameCountT (eq : EqIn s t) (A B' : SlotsIn t [s]) (x : TmIn t s) : Grown t (TmIn · .bool) :=
  (countEqT eq x A).bind fun h1 c1 => (countEqT (eq.lift h1) (x.lift h1) (B'.lift h1)).bind fun h2 c2 => G.eq (c1.lift h2) c2

theorem sameCountT_keeps {a : Ty} {eq : EqIn (L.sort a) t} (heq : EqMeans (T := T) M L a eq.val) (A B' : SlotsIn t [L.sort a])
    (x : TmIn t (L.sort a)) : (sameCountT eq A B' x).Keeps fun X r => ∀ z svA ysA svB ysB, RelV L a z (X.den M x.id) →
      SlotsDen X M A.val svA → Holds2 (EBag L a) ysA svA → SlotsDen X M B'.val svB → Holds2 (EBag L a) ysB svB →
      X.den M r.id = .bool (countBy (Ty.deq T a) z ysA == countBy (Ty.deq T a) z ysB) := by
  refine .bind (countEqT_keeps heq _ _) fun h1 c1 hc1 => .bind (countEqT_keeps (eq := eq.lift h1) heq _ _)
    fun h2 c2 hc2 X hX z svA ysA svB ysB hz hSA hhA hSB hhB => ?_
  have h3 := (Grown.le _).trans hX
  refine (eq_keeps _ _ X hX M).trans ?_
  rw [TmIn.lift_id, hc1 X (h2.trans h3) z svA ysA hz hSA hhA, hc2 X h3 z svB ysB hz hSB hhB]
  show Val.bool (Val.beq _ _) = _
  simp only [Val.beq, natCast_beq]

/-- Whether `A` and `B'` hold as many items, and `one` holds of each of `A`'s. -/
def sameSizeAnd (A B' : SlotsIn t ss)
    (one : {u : TermTable} → t.Le u → (sl : Slot ss) → SlotOf (fun sl : Slot ss => sl) u sl → Grown u (TmIn · .bool)) :
    Grown t (TmIn · .bool) :=
  (sizeT A).bind fun h1 sA =>
  (sizeT (B'.lift h1)).bind fun h2 sB =>
  (G.eq (sA.lift h2) sB).bind fun h3 e1 =>
  (mapT TmIn.plain A.val fun h sl hsl =>
    one (h1.trans (h2.trans (h3.trans h))) sl (Stays.le (V := SlotOf fun sl => sl) (A.valid sl hsl) (h1.trans (h2.trans (h3.trans h))))).bind
      fun h4 qs =>
  (allSlotT (A.lift (by le_chain)) qs).bind fun h5 al => and (e1.lift (by le_chain)) al

theorem sameSizeAnd_keeps {A B' : SlotsIn t ss}
    {one : {u : TermTable} → t.Le u → (sl : Slot ss) → SlotOf (fun sl : Slot ss => sl) u sl → Grown u (TmIn · .bool)}
    (R : Slot ss → TermTable → Nat → Prop)
    (hone : ∀ {u} (h : t.Le u) sl (hs : SlotOf (fun sl : Slot ss => sl) u sl), (one h sl hs).Keeps fun X r => R sl X r.id) :
    (sameSizeAnd A B' one).Keeps fun X r => ∀ {α β : Type} {E : α → List Val → Prop} {E' : β → List Val → Prop}
      {P : α → Bool} svA ysA svB ysB, SlotsDen X M A.val svA → Holds2 E ysA svA → SlotsDen X M B'.val svB →
      Holds2 E' ysB svB → (∀ sl q y, R sl X q → E y (sl.2.dens X M) → X.den M q = .bool (P y)) →
      X.den M r.id = .bool (ysA.length == ysB.length && ysA.all P) := by
  refine .bind (sizeT_keeps _) fun h1 sA hsA => .bind (sizeT_keeps _) fun h2 sB hsB => .bind (eq_keeps _ _) fun h3 e1 he1 =>
    .bind (mapT_keeps (R := fun sl X q => R sl X q.id) _ _ fun sl hsl _ h => hone _ _ _)
      fun h4 qs hqs => .bind (allSlotT_keeps _) fun h5 al hal X hX α β E E' P svA ysA svB ysB hSA hhA hSB hhB hR => ?_
  have h6 := (Grown.le _).trans hX
  have hal' : Aligned X M E P A.val qs.val svA ysA :=
    aligned_forall2 _ (fun sl q y hq _ he => hR sl q.id y hq he) hSA hhA (hqs X (h5.trans h6))
  rw [and_keeps _ _ X hX M, TmIn.lift_id, he1 X (by le_chain) M, TmIn.lift_id, hsA X (by le_chain) M svA hSA,
    hsB X (by le_chain) M svB hSB, hal X h6 M svA ysA hal', ← holds2_length hhA, ← holds2_length hhB]
  show Val.bool (Val.beq _ _ && _) = _
  simp only [Val.beq, Val.toBool, natCast_beq]

/-- Whether two bags hold the same items as often. -/
def bagEqT (eq : EqIn s t) (A B' : SlotsIn t [s]) : Grown t (TmIn · .bool) :=
  sameSizeAnd A B' fun h sl hs => sameCountT (eq.lift h) (A.lift h) (B'.lift h) (firstT sl hs)

theorem bagEqT_keeps {a : Ty} {eq : EqIn (L.sort a) t} (heq : EqMeans (T := T) M L a eq.val) (A B' : SlotsIn t [L.sort a]) :
    (bagEqT eq A B').Keeps fun X r => ∀ svA ysA svB ysB, SlotsDen X M A.val svA → Holds2 (EBag L a) ysA svA →
      SlotsDen X M B'.val svB → Holds2 (EBag L a) ysB svB → X.den M r.id = .bool (bagBeq (Ty.deq T a) ysA ysB) :=
  (sameSizeAnd_keeps (M := M) (fun (sl : Slot [L.sort a]) X q => ∀ z svA ysA svB ysB, RelV L a z (X.den M sl.2.1.id) → SlotsDen X M A.val svA →
      Holds2 (EBag L a) ysA svA → SlotsDen X M B'.val svB → Holds2 (EBag L a) ysB svB →
      X.den M q = .bool (countBy (Ty.deq T a) z ysA == countBy (Ty.deq T a) z ysB))
    fun h sl hs => sameCountT_keeps (eq := eq.lift h) heq _ _ _).mono fun X _ h svA ysA svB ysB hSA hhA hSB hhB =>
      h svA ysA svB ysB hSA hhA hSB hhB fun sl q y hq he => by
        obtain ⟨w, hw, hyw⟩ := he
        rcases sl with ⟨f, t, ⟨⟩⟩
        simp only [SlotItems.dens, List.cons.injEq] at hw
        rw [← hw.1] at hyw
        exact hq y svA ysA svB ysB hyw hSA hhA hSB hhB

/-- Whether `key ↦ v` is in the table `S`. -/
def entryT {sk sv : SmtSort} (keq : EqIn sk t) (eq : EqIn sv t) (dv : TmIn t sv) (S : SlotsIn t [sk, sv]) (key : TmIn t sk)
    (v : TmIn t sv) : Grown t (TmIn · .bool) :=
  (lookupT keq key dv S).bind fun h1 r => ((eq.lift h1).app (v.lift h1, r.2)).bind fun h2 e => and (r.1.lift h2) e

theorem entryT_keeps {k v : Ty} {keq : EqIn (L.sort k) t} {eq : EqIn (L.sort v) t}
    (hkeq : EqMeans (T := T) M L k keq.val) (hc : k.comparable T = true) (heq : EqMeans (T := T) M L v eq.val)
    (dv : TmIn t (L.sort v)) (S : SlotsIn t [L.sort k, L.sort v]) (kt : TmIn t (L.sort k)) (vt : TmIn t (L.sort v)) :
    (entryT keq eq dv S kt vt).Keeps fun X r => ∀ (y : (Ty.table k v).den T) e sv ys, RelV L k e.1 (X.den M kt.id) →
      RelV L v e.2 (X.den M vt.id) → SlotsDen X M S.val sv → ys.Perm y.1 → Holds2 (ETab L k v) ys sv →
      X.den M r.id = .bool (entryIn y e) := by
  refine .bind (lookupT_keeps hkeq hc _ _ _) fun h1 r hr => .bind (heq _ _ _)
    fun h2 e2 he2 X hX y e sv ys hek hev hS hp hh => ?_
  have h3 := (Grown.le _).trans hX
  obtain ⟨hh1, hh2⟩ := hr X (h2.trans h3) y e.1 sv ys hS hp hh hek
  refine (and_keeps _ _ X hX M).trans ?_
  rw [TmIn.lift_id, hh1]
  cases hl : lookupBy (Ty.deq T k) e.1 y.1 with
  | none => simp [Val.toBool, entryIn, hl]
  | some w' =>
    rw [he2 X h3 e.2 w' hev (hh2 w' hl)]
    simp [Val.toBool, entryIn, hl]

/-- Whether two tables have as many entries, and each of `A`'s is in `B'`. -/
def tableEqT {sk sv : SmtSort} (keq : EqIn sk t) (eq : EqIn sv t) (dv : TmIn t sv) (A B' : SlotsIn t [sk, sv]) :
    Grown t (TmIn · .bool) :=
  sameSizeAnd A B' fun h sl hs =>
    entryT (keq.lift h) (eq.lift h) (dv.lift h) (B'.lift h) (firstT sl hs) (secondT sl hs)

theorem tableEqT_keeps {k v : Ty} {keq : EqIn (L.sort k) t} {eq : EqIn (L.sort v) t}
    (hkeq : EqMeans (T := T) M L k keq.val) (hc : k.comparable T = true) (heq : EqMeans (T := T) M L v eq.val)
    (dv : TmIn t (L.sort v)) (A B' : SlotsIn t [L.sort k, L.sort v]) :
    (tableEqT keq eq dv A B').Keeps fun X r => ∀ (y : (Ty.table k v).den T) svA ysA svB ysB,
      SlotsDen X M A.val svA → Holds2 (ETab L k v) ysA svA → SlotsDen X M B'.val svB → ysB.Perm y.1 →
      Holds2 (ETab L k v) ysB svB → X.den M r.id = .bool (ysA.length == ysB.length && ysA.all (entryIn y)) :=
  (sameSizeAnd_keeps (M := M) (fun (sl : Slot [L.sort k, L.sort v]) X q => ∀ (y : (Ty.table k v).den T) e sv ys, RelV L k e.1 (X.den M sl.2.1.id) →
      RelV L v e.2 (X.den M sl.2.2.1.id) → SlotsDen X M B'.val sv → ys.Perm y.1 → Holds2 (ETab L k v) ys sv →
      X.den M q = .bool (entryIn y e))
    fun h sl hs => entryT_keeps (keq := keq.lift h) (eq := eq.lift h) hkeq hc heq _ _ _ _).mono
      fun X _ h y svA ysA svB ysB hSA hhA hSB hpB hhB => h svA ysA svB ysB hSA hhA hSB hhB fun sl q e hq he => by
        obtain ⟨zk, zv, hw, hzk, hzv⟩ := he
        rcases sl with ⟨f, tk, tv, ⟨⟩⟩
        simp only [SlotItems.dens, List.cons.injEq] at hw
        rw [← hw.1] at hzk
        rw [← hw.2.1] at hzv
        exact hq y e svB ysB hzk hzv hSB hpB hhB
end G
end Tazuna.Smt
