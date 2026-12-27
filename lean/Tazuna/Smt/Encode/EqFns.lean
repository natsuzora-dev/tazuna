import Tazuna.Smt.Encode.Eq

/-! Equality of lists, tuples and variants. -/

namespace Tazuna.Smt

open Tazuna.Ir

namespace G
variable {T : Signatures} {M : SolverModel} {L : Layout T} {ss : List SmtSort} {t : TermTable} {s : SmtSort}

/-- The `k`th occupied slot's item, counting on from `r`, else `dv`. -/
def nthT (k : Nat) : {t : TermTable} → TmIn t s → TmIn t .int → (S : List (Slot [s])) → SlotsValid t S → Build t (TmIn · s)
  | _, dv, _, [], _ => .pure dv
  | _, dv, r, sl :: S, hS =>
    have hS' := AllIn.cons_iff.1 hS
    let f : TmIn _ .bool := ⟨sl.1.id, hS'.1.1⟩
    (int k).bind fun h1 ik => (G.eq (r.lift h1) ik).bind fun h2 e => (and (f.lift (by le_chain)) e).bind fun h3 here =>
    (oneIf (f.lift (by le_chain))).bind fun h4 o => (add (r.lift (by le_chain)) o).bind fun h5 r' =>
    have h := h1.trans (h2.trans (h3.trans (h4.trans h5)))
    (nthT k (dv.lift h) r' S (hS'.2.le h)).bind fun h6 rest =>
    ite (here.lift (by le_chain)) ((firstT sl hS'.1).lift (by le_chain)) rest

theorem nthT_keeps {a : Ty} (k : Nat) : {t : TermTable} → (dv : TmIn t (L.sort a)) → (r : TmIn t .int) →
    (S : List (Slot [L.sort a])) → (hS : SlotsValid t S) →
    (nthT k dv r S hS).Keeps fun X res => ∀ sv (ys : List (a.den T)) (c : Nat), SlotsDen X M S sv → Holds2 (EBag L a) ys sv →
      X.den M r.id = .int c → (hc : c ≤ k) → (hk : k < c + ys.length) → RelV L a (ys[k - c]'(by omega)) (X.den M res.id)
  | _, dv, r, [], _ => fun X _ sv ys c hS hh _ hc hk => by
    match sv, hS with
    | [], _ =>
      have : ys = [] := by cases ys <;> simp_all [Holds2, occupied, Forall2]
      subst this; simp at hk; omega
  | _, dv, r, (f, x, ()) :: S, hS => by
    rw [nthT]
    refine .bind (int_keeps _) fun h1 ik hik => .bind (eq_keeps _ _) fun h2 e he => .bind (and_keeps _ _) fun h3 here hhere =>
      .bind (oneIf_keeps _) fun h4 o ho => .bind (add_keeps _ _) fun h5 r' hr' => .bind (nthT_keeps k _ _ S _)
      fun h6 rest hrest X hX sv ys c hSd hh hrc hc hk => ?_
    have h7 := (Build.le _).trans hX
    have hr'v := hr' X (by le_chain) M
    rw [TmIn.lift_id, hrc, ho X (by le_chain) M] at hr'v
    have hev := he X (by le_chain) M
    rw [hik X (by le_chain) M, TmIn.lift_id, hrc] at hev
    have hhv : X.den M here.id = .bool ((X.den M f.id).toBool && (Val.int c == Val.int (k : Nat))) := by
      match sv, hSd with
      | (b, _) :: _, ⟨hf, _⟩ => rw [show X.den M f.id = _ from hf]; exact hhere X (by le_chain) M hf fun _ => hev
    rw [ite_keeps _ _ _ X hX M, TmIn.lift_id, hhv, TmIn.lift_id]
    match sv, ys, hSd with
    | (false, vs) :: sv, ys, ⟨hf, _, hSd⟩ =>
      have ih := hrest X h7 sv ys c hSd (by simpa [Holds2, occupied] using hh)
        (by rw [hr'v]; simp [hf, Val.toInt, Val.toBool]) hc hk
      simpa [hf, Val.toBool] using ih
    | (true, vs) :: sv, y :: ys, ⟨hf, hxv, hSd⟩ =>
      simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at hh
      by_cases hck : c = k
      · subst hck
        obtain ⟨z, rfl, hz⟩ := hh.1
        simp only [SlotItems.dens, List.cons.injEq] at hxv
        have hself : (Val.int (c : Int) == Val.int (c : Int)) = true := by
          show Val.beq _ _ = true; simp [Val.beq]
        simpa [hf, Val.toBool, firstT, hxv.1, hself] using hz
      · have ih := hrest X h7 sv ys (c + 1) hSd hh.2
          (by rw [hr'v]; simp [hf, Val.toInt, Val.toBool]) (by omega) (by simp at hk; omega)
        have hne : (Val.int (c : Int) == Val.int (k : Int)) = false := by
          show Val.beq _ _ = false; simp [Val.beq]; omega
        have hi : k - c = (k - (c + 1)) + 1 := by omega
        simp only [hf, hne, Val.toBool, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        simp only [hi, List.getElem_cons_succ]
        exact ih
    | (true, _) :: _, [], _ => simp [Holds2, occupied, Forall2] at hh

/-- Whether the `k`th items of two lists are equal, when the first is `n` long and longer than `k`. -/
def nthEqT (eq : EqIn s t) (dv : TmIn t s) (n z : TmIn t .int) (A B' : SlotsIn t [s]) (k : Nat) : Build t (TmIn · .bool) :=
  (int k).bind fun h1 ik => (lt ik (n.lift h1)).bind fun h2 l => (not l).bind fun h3 nl =>
  have h := h1.trans (h2.trans h3)
  (nthT k (dv.lift h) (z.lift h) A.val (A.valid.le h)).bind fun h4 a =>
  (nthT k (dv.lift (by le_chain)) (z.lift (by le_chain)) B'.val (B'.valid.le (by le_chain))).bind fun h5 b =>
  ((eq.lift (by le_chain)).app (a.lift h5, b)).bind fun h6 e => or (nl.lift (by le_chain)) e

theorem nthEqT_keeps {a : Ty} {eq : EqIn (L.sort a) t} (heq : EqMeans (T := T) M L a eq.val) (dv : TmIn t (L.sort a))
    (n z : TmIn t .int) (A B' : SlotsIn t [L.sort a]) (k : Nat) :
    (nthEqT eq dv n z A B' k).Keeps fun X r => ∀ svA (x : List (a.den T)) svB (y : List (a.den T)), SlotsDen X M A.val svA →
      Holds2 (EBag L a) x svA → SlotsDen X M B'.val svB → Holds2 (EBag L a) y svB → X.den M n.id = .int x.length →
      X.den M z.id = .int (0 : Nat) → (hl : x.length = y.length) →
      ∃ b, X.den M r.id = .bool b ∧ (b = true ↔ ∀ hk : k < x.length, Ty.deq T a x[k] (y[k]'(hl ▸ hk)) = true) := by
  refine .bind (int_keeps _) fun h1 ik hik => .bind (lt_keeps _ _) fun h2 l hlt => .bind (not_keeps _) fun h3 nl hnl =>
    .bind (nthT_keeps (T := T) (M := M) k _ _ _ _) fun h4 na hna => .bind (nthT_keeps (T := T) (M := M) k _ _ _ _)
    fun h5 nb hnb => .bind (heq _ _ _) fun h6 e he X hX svA x svB y hSA hhA hSB hhB hn hz hl => ?_
  have h7 := (Build.le _).trans hX
  have hnlv : X.den M nl.id = .bool (!decide (k < x.length)) := by
    rw [hnl X (by le_chain) M, hlt X (by le_chain) M, hik X (by le_chain) M, TmIn.lift_id, hn]
    simp [Val.toInt, Val.toBool]
  have hee : ∀ hk : k < x.length, X.den M e.id = .bool (Ty.deq T a x[k] (y[k]'(hl ▸ hk))) := fun hk => by
    have ea := hna X (by le_chain) svA x 0 hSA hhA hz (Nat.zero_le _) (by omega)
    have eb := hnb X (by le_chain) svB y 0 hSB hhB hz (Nat.zero_le _) (by omega)
    simp only [Nat.sub_zero] at ea eb
    exact he X h7 _ _ ea eb
  by_cases hk : k < x.length
  · exact ⟨_, or_keeps _ _ X hX M hnlv fun _ => hee hk, by simp [hk]⟩
  · exact ⟨_, or_keeps _ _ X hX M (q := false) hnlv (by simp [hk]), by simp [hk]⟩

theorem allMap_at {α ι : Type} (Q : ι → α → Prop) (H : ι → TermTable → Prop) (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u (TmIn · .bool))
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u), (f hle k hk).Keeps fun X c => ∀ i, H i X →
      ∃ b, X.den M c.id = .bool b ∧ (b = true ↔ Q i k)) :
    (allMap ks f).Keeps fun X c => ∀ i, H i X → ∃ b, X.den M c.id = .bool b ∧ (b = true ↔ ∀ k ∈ ks, Q i k) :=
  .bind (mapT_keeps (R := fun k X c => ∀ i, H i X → ∃ b, X.den M c.id = .bool b ∧ (b = true ↔ Q i k)) ks f hf) fun _ _ hr =>
    ((allT_keeps _ _).and (allT_holds _ _)).mono fun X hX ⟨hb, hc⟩ i hi => by
      have hr := hr X ((allT _ _).le.trans hX)
      obtain ⟨b, e⟩ := hb M fun a ha => have ⟨_, _, h⟩ := forall2_mem_right hr a ha; (h i hi).imp fun _ h => h.1
      refine ⟨b, e, Iff.trans ?_ ((hc M).trans (forall2_all_iff (fun _ _ h => ?_) hr))⟩
      · exact iff_of_eq (congrArg (Val.toBool · = true) e).symm
      · obtain ⟨b, e, h⟩ := h i hi
        rw [← h, TermTable.Holds, e]; rfl

def nthsEqT (eq : EqIn s t) (dv : TmIn t s) (n z : TmIn t .int) (A B' : SlotsIn t [s]) : Build t (TmIn · .bool) :=
  allMap (List.range A.val.length) fun h k _ =>
    nthEqT (eq.lift h) (dv.lift h) (n.lift h) (z.lift h) (A.lift h) (B'.lift h) k

theorem nthsEqT_keeps {a : Ty} {eq : EqIn (L.sort a) t} (heq : EqMeans (T := T) M L a eq.val) (dv : TmIn t (L.sort a))
    (n z : TmIn t .int) (A B' : SlotsIn t [L.sort a]) :
    (nthsEqT eq dv n z A B').Keeps fun X r => ∀ svA (x : List (a.den T)) svB (y : List (a.den T)), SlotsDen X M A.val svA →
      Holds2 (EBag L a) x svA → SlotsDen X M B'.val svB → Holds2 (EBag L a) y svB → X.den M n.id = .int x.length →
      X.den M z.id = .int (0 : Nat) → (hl : x.length = y.length) →
      ∃ b, X.den M r.id = .bool b ∧
        (b = true ↔ ∀ k ∈ List.range A.val.length, ∀ hk : k < x.length, Ty.deq T a x[k] (y[k]'(hl ▸ hk)) = true) :=
  (allMap_at (M := M) (ι := { p : List (a.den T) × List (a.den T) // p.1.length = p.2.length })
    (fun p k => ∀ hk : k < p.1.1.length, Ty.deq T a p.1.1[k] (p.1.2[k]'(p.2 ▸ hk)) = true)
    (fun p X => ∃ svA svB, SlotsDen X M A.val svA ∧ Holds2 (EBag L a) p.1.1 svA ∧ SlotsDen X M B'.val svB ∧
      Holds2 (EBag L a) p.1.2 svB ∧ X.den M n.id = .int p.1.1.length ∧ X.den M z.id = .int (0 : Nat)) _ _
    fun k _ _ h => (nthEqT_keeps (eq := eq.lift h) heq _ _ _ _ _ k).mono
      fun X _ h p ⟨svA, svB, h1, h2, h3, h4, h5, h6⟩ => h svA _ svB _ h1 h2 h3 h4 h5 h6 p.2).mono
    fun X _ h svA x svB y h1 h2 h3 h4 h5 h6 hl => h ⟨(x, y), hl⟩ ⟨svA, svB, h1, h2, h3, h4, h5, h6⟩

/-- Whether two lists hold equal items in one order. -/
def listEqT (eq : EqIn s t) (dv : TmIn t s) (A B' : SlotsIn t [s]) : Build t (TmIn · .bool) :=
  (sizeT A).bind fun h1 n => (int 0).bind fun h2 z => (sizeT (B'.lift (by le_chain))).bind fun h3 nB =>
  (G.eq (n.lift (by le_chain)) nB).bind fun h4 e1 =>
  have h := h1.trans (h2.trans (h3.trans h4))
  (nthsEqT (eq.lift h) (dv.lift h) (n.lift (by le_chain)) (z.lift (by le_chain)) (A.lift h) (B'.lift h)).bind
    fun h5 al => and (e1.lift h5) al

theorem listEqT_keeps {a : Ty} {eq : EqIn (L.sort a) t} (heq : EqMeans (T := T) M L a eq.val) (dv : TmIn t (L.sort a))
    (A B' : SlotsIn t [L.sort a]) : (listEqT eq dv A B').Keeps fun X r => ∀ svA (x : List (a.den T)) svB (y : List (a.den T)),
      SlotsDen X M A.val svA → Holds2 (EBag L a) x svA → SlotsDen X M B'.val svB → Holds2 (EBag L a) y svB →
      X.den M r.id = .bool (listBeq (Ty.deq T a) x y) := by
  refine .bind (sizeT_keeps _) fun h1 n hn => .bind (int_keeps _) fun h2 z hz => .bind (sizeT_keeps _) fun h3 nB hnB =>
    .bind (eq_keeps _ _) fun h4 e1 he1 => ?_
  have h := h1.trans (h2.trans (h3.trans h4))
  have hs := nthsEqT_keeps (eq := eq.lift h) heq (dv.lift h) (n.lift (by le_chain)) (z.lift (by le_chain)) (A.lift h) (B'.lift h)
  refine .bind hs fun h5 al hal X hX svA x svB y hSA hhA hSB hhB => ?_
  have h6 := (Build.le _).trans hX
  have hnv : X.den M n.id = .int x.length := by rw [hn X (by le_chain) M svA hSA, ← holds2_length hhA]
  have he := he1 X (by le_chain) M
  rw [TmIn.lift_id, hnv, hnB X (by le_chain) M svB hSB, ← holds2_length hhB] at he
  by_cases hl : x.length = y.length
  · have hxA : x.length ≤ A.val.length := by
      rw [slotsDen_length hSA, holds2_length hhA]; exact occupied_length_le svA
    have hb : (Val.int (x.length : Int) == Val.int (y.length : Int)) = true := by
      rw [hl]; show Val.beq _ _ = true; simp [Val.beq]
    obtain ⟨b, e, hbi⟩ := hal X h6 svA x svB y hSA hhA hSB hhB hnv (hz X (by le_chain) M) hl
    refine (and_keeps _ _ X hX M (he.trans (congrArg _ hb)) fun _ => e).trans (congrArg _ ?_)
    rw [Bool.true_and, Bool.eq_iff_iff, listBeq_iff]
    refine hbi.trans
      ⟨fun h => ⟨hl, fun k hk => h k (List.mem_range.2 (by simp only [In.lift_val]; omega)) hk⟩, fun ⟨_, h⟩ k _ hk => h k hk⟩
  · have hb : listBeq (Ty.deq T a) x y = false := by
      rw [Bool.eq_false_iff]; intro h; exact hl (listBeq_iff.1 h).1
    have : (Val.int (x.length : Int) == Val.int (y.length : Int)) = false := by
      show Val.beq _ _ = false; simp [Val.beq]; omega
    exact (and_keeps _ _ X hX M (q := false) (he.trans (congrArg _ this)) (nomatch ·)).trans (by rw [hb]; rfl)
end G

def EqFns (L : LayoutTypes) : List Ty → Type
  | [] => Unit
  | a :: ts => EqT (L.sort a) × EqFns L ts

/-- `t` is a table the tests run in. -/
def EqFns.Valid {L : LayoutTypes} : {ts : List Ty} → TermTable → EqFns L ts → Prop
  | [], _, _ => True
  | _ :: _, t, (f, fs) => f.ok t ∧ fs.Valid t

instance {L : LayoutTypes} {ts : List Ty} : Stays (α := EqFns L ts) EqFns.Valid := ⟨fun {_ _} fs h hle => by
  induction ts with
  | nil => trivial
  | cons a ts ih => exact ⟨fs.1.keep h.1 hle, ih _ h.2⟩⟩

def EqFns.Means (T : Signatures) (M : SolverModel) (L : Layout T) : (ts : List Ty) → EqFns L ts → Prop
  | [], _ => True
  | a :: ts, (f, fs) => EqMeans (T := T) M L a f ∧ EqFns.Means T M L ts fs

/-- The tests of each variant's fields. -/
def EqFnss (L : LayoutTypes) : List (Alt Ty) → Type
  | [] => Unit
  | a :: vs => EqFns L a.tys × EqFnss L vs

def EqFnss.Valid {L : LayoutTypes} : {vs : List (Alt Ty)} → TermTable → EqFnss L vs → Prop
  | [], _, _ => True
  | _ :: _, t, (f, fs) => f.Valid t ∧ fs.Valid t

instance {L : LayoutTypes} {vs : List (Alt Ty)} : Stays (α := EqFnss L vs) EqFnss.Valid := ⟨fun {_ _} fs h hle => by
  induction vs with
  | nil => trivial
  | cons a vs ih => exact ⟨Stays.le (V := EqFns.Valid) h.1 hle, ih _ h.2⟩⟩

def EqFnss.Means (T : Signatures) (M : SolverModel) (L : Layout T) : (vs : List (Alt Ty)) → EqFnss L vs → Prop
  | [], _ => True
  | a :: vs, (fs, fss) => EqFns.Means T M L a.tys fs ∧ EqFnss.Means T M L vs fss

namespace G
variable {T : Signatures} {M : SolverModel} {L : Layout T} {t : TermTable}

/-- Whether the fields of `x` and `y` from the `j`th on, of the types `ts`, are equal. -/
def fieldsEqT (d k : Nat) : {t : TermTable} → Nat → (ts : List Ty) → (fs : EqFns L ts) → fs.Valid t → TmIn t (.dt d) →
    TmIn t (.dt d) → Build t (TmIn · .bool)
  | _, _, [], _, _, _, _ => lit true
  | _, j, _ :: ts, (f, fs), hf, x, y =>
    (sel d k j x).bind fun h1 a => (sel d k j (y.lift h1)).bind fun h2 b =>
    (f.run (f.keep hf.1 (by le_chain)) (a.lift h2, b)).bind fun h3 e =>
    have h := h1.trans (h2.trans h3)
    (fieldsEqT d k (j + 1) ts fs (Stays.le (V := EqFns.Valid) hf.2 h) (x.lift h) (y.lift h)).bind fun h4 r => and (e.lift h4) r

theorem fieldsEqT_keeps (d k : Nat) : {t : TermTable} → (j : Nat) → (ts : List Ty) → (fs : EqFns L ts) → (hf : fs.Valid t) →
    EqFns.Means T M L ts fs → (a b : TmIn t (.dt d)) →
    (fieldsEqT d k j ts fs hf a b).Keeps fun X r => ∀ (x y : Ty.dens T ts) (pa pb va vb : List Val),
      X.den M a.id = .ctor d k (pa ++ va) → X.den M b.id = .ctor d k (pb ++ vb) → pa.length = j → pb.length = j →
      RelVs L ts x va → RelVs L ts y vb → X.den M r.id = .bool ((Ty.semsWith (Dsl.val T) T ts).2 x y)
  | _, _, [], _, _, _, _, _ => (lit_keeps true).mono fun X _ h _ _ _ _ _ _ _ _ _ _ _ _ => h M
  | _, j, u :: ts, (f, fs), hf, hm, a, b => by
    rw [fieldsEqT]
    refine .bind (sel_keeps _) fun h1 sa hsa => .bind (sel_keeps _) fun h2 sb hsb => .bind (hm.1 _ _ _) fun h3 e he =>
      .bind (fieldsEqT_keeps d k (j + 1) ts fs _ hm.2 _ _) fun h4 r hr X hX x y pa pb va vb ea eb hpa hpb hx hy => ?_
    have h5 := (Build.le _).trans hX
    obtain ⟨x, xs⟩ := x
    obtain ⟨y, ys⟩ := y
    obtain ⟨v, va, rfl, hx, hxs⟩ := hx
    obtain ⟨w, vb, rfl, hy, hys⟩ := hy
    have sa' : X.den M sa.id = v := by
      rw [hsa X (by le_chain) M, ea]; simp [SolverModel.sel, ← hpa]
    have sb' : X.den M sb.id = w := by
      rw [hsb X (by le_chain) M, TmIn.lift_id, eb]; simp [SolverModel.sel, ← hpb]
    have e' := hr X h5 xs ys (pa ++ [v]) (pb ++ [w]) va vb (by simpa using ea) (by simpa using eb)
      (by simp [hpa]) (by simp [hpb]) hxs hys
    exact and_keeps _ _ X hX M (he X (by le_chain) x y (sa' ▸ hx) (sb' ▸ hy)) fun _ => e'

/-- Whether `x` and `y` are of one variant from the `k`th on, `vs`, with equal fields. -/
def altsEqT (d : Nat) : {t : TermTable} → Nat → (vs : List (Alt Ty)) → (fss : EqFnss L vs) → fss.Valid t → TmIn t (.dt d) →
    TmIn t (.dt d) → Build t (TmIn · .bool)
  | _, _, [], _, _, _, _ => lit false
  | _, k, a :: vs, (fs, fss), hf, x, y =>
    (is d k x).bind fun h1 ix => (is d k (y.lift h1)).bind fun h2 iy =>
    have h := h1.trans h2
    (fieldsEqT d k 0 a.tys fs (Stays.le (V := EqFns.Valid) hf.1 h) (x.lift h) (y.lift h)).bind fun h3 fe =>
    (and (iy.lift h3) fe).bind fun h4 c1 => (and (ix.lift (by le_chain)) c1).bind fun h5 c2 =>
    have h := h.trans (h3.trans (h4.trans h5))
    (altsEqT d (k + 1) vs fss (Stays.le (V := EqFnss.Valid) hf.2 h) (x.lift h) (y.lift h)).bind fun h6 r => or (c2.lift h6) r

theorem altsEqT_keeps (d : Nat) : {t : TermTable} → (k : Nat) → (vs : List (Alt Ty)) → (fss : EqFnss L vs) →
    (hf : fss.Valid t) → EqFnss.Means T M L vs fss → (a b : TmIn t (.dt d)) →
    (altsEqT d k vs fss hf a b).Keeps fun X r =>
      (((∃ j vs, X.den M a.id = .ctor d j vs ∧ j < k) ∨ (∃ j vs, X.den M b.id = .ctor d j vs ∧ j < k)) →
        X.den M r.id = .bool false) ∧
      ∀ x y, RelAlts L d k vs x (X.den M a.id) → RelAlts L d k vs y (X.den M b.id) →
        X.den M r.id = .bool ((Ty.semAltsWith (Dsl.val T) T vs).2 x y)
  | _, _, [], _, _, _, _, _ => (lit_keeps false).mono fun X _ h => ⟨fun _ => h M, fun x _ _ _ => nomatch x⟩
  | _, k, ⟨_, fs⟩ :: vs, (gs, fss), hf, hm, a, b => by
    rw [altsEqT]
    refine .bind (is_keeps _) fun h1 ia hia => .bind (is_keeps _) fun h2 ib hib =>
      .bind (fieldsEqT_keeps d k 0 _ gs _ hm.1 _ _) fun h3 fe hfe => .bind (and_keeps _ _) fun h4 c1 hc1 =>
      .bind (and_keeps _ _) fun h5 c2 hc2 => .bind (altsEqT_keeps d (k + 1) vs fss _ hm.2 _ _) fun h6 r hr X hX => ?_
    have h7 := (Build.le _).trans hX
    have hfe := hfe X (by le_chain)
    have hr := hr X h7
    simp only [TmIn.lift_id] at hfe hr
    dsimp only
    have ea := hia X (by le_chain) M
    have eb := hib X (by le_chain) M
    rw [TmIn.lift_id] at eb
    have hc {q p} (hq : (X.den M a.id).is d k = true → (X.den M b.id).is d k = true → X.den M fe.id = .bool q)
        (hp : X.den M r.id = .bool p) : X.den M (or (c2.lift h6) r).val.id =
          .bool (((X.den M a.id).is d k && ((X.den M b.id).is d k && q)) || p) := by
      refine or_keeps _ _ X hX M (?_ : X.den M c2.id = _) fun _ => hp
      cases ha : (X.den M a.id).is d k with
      | false => exact hc2 X (by le_chain) M (q := false) (ea.trans (congrArg _ ha)) (nomatch ·)
      | true =>
        refine hc2 X (by le_chain) M (ea.trans (congrArg _ ha)) fun _ => ?_
        cases hb : (X.den M b.id).is d k with
        | false => exact hc1 X (by le_chain) M (q := false) (eb.trans (congrArg _ hb)) (nomatch ·)
        | true => exact hc1 X (by le_chain) M (eb.trans (congrArg _ hb)) fun _ => hq ha hb
    refine ⟨fun h => ?_, fun x y hx hy => ?_⟩
    · have e := hr.1 (by
        rcases h with ⟨j, vs, h, hj⟩ | ⟨j, vs, h, hj⟩
        · exact .inl ⟨j, vs, h, by omega⟩
        · exact .inr ⟨j, vs, h, by omega⟩)
      rcases h with ⟨j, vs, h, hj⟩ | ⟨j, vs, h, hj⟩ <;>
        exact (hc (q := false) (by simp [h, Val.is, Nat.ne_of_lt hj]) e).trans (by simp [h, Val.is])
    · match x, y, hx, hy with
      | .inl x, .inl y, ⟨va, ea, hx⟩, ⟨vb, eb, hy⟩ =>
        have e1 := hfe x y [] [] va vb (by simpa using ea) (by simpa using eb) rfl rfl hx hy
        have e2 := hr.1 (.inl ⟨k, va, by simpa using ea, by omega⟩)
        refine (hc (fun _ _ => e1) e2).trans ?_
        rw [show (Ty.semAltsWith (Dsl.val T) T (⟨_, fs⟩ :: vs)).2 (.inl x) (.inl y) =
          (Ty.semsWith (Dsl.val T) T (fs.map Field.ty)).2 x y from rfl]
        simp [ea, eb, Val.is]
      | .inr x, .inr y, hx, hy =>
        obtain ⟨j, va, ea, hj⟩ := relAlts_index d (k + 1) vs x _ hx
        have e := hr.2 x y hx hy
        have hne : j ≠ k := by omega
        exact (hc (q := false) (by simp [ea, Val.is, hne]) e).trans (by simp [ea, Val.is, Ty.semAltsWith_cons, Carrier.sum])
      | .inl _, .inr y, ⟨va, ea, _⟩, hy =>
        obtain ⟨j, vb, eb, hj⟩ := relAlts_index d (k + 1) vs y _ hy
        have e := hr.1 (.inl ⟨k, va, by simpa using ea, by omega⟩)
        have hne : j ≠ k := by omega
        exact (hc (q := false) (by simp [ea, eb, Val.is, hne]) e).trans
          (by simp [ea, eb, Val.is, Ty.semAltsWith_cons, Carrier.sum])
      | .inr x, .inl _, hx, ⟨vb, eb, _⟩ =>
        obtain ⟨j, va, ea, hj⟩ := relAlts_index d (k + 1) vs x _ hx
        have e := hr.1 (.inr ⟨k, vb, by simpa using eb, by omega⟩)
        have hne : j ≠ k := by omega
        exact (hc (q := false) (by simp [ea, eb, Val.is, hne]) e).trans
          (by simp [ea, eb, Val.is, Ty.semAltsWith_cons, Carrier.sum])
end G
end Tazuna.Smt
