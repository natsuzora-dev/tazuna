import Tazuna.Smt.Encode.Prims

/-! What the arithmetic, the fields and the constructors mean. -/

namespace Tazuna.Smt

open Tazuna.Ir

namespace G
variable {t : TermTable}

theorem bin_keeps {s s1 s2 : SmtSort} {x : Build t (TmIn · s)} (a : TmIn t s1) (b : TmIn t s2) {op : SolverModel → Val → Val → Val}
    (h : ∀ M, x.den M = op M (a.den M) (b.den M)) : x.Keeps fun X c => ∀ M, X.den M c.id = op M (X.den M a.id) (X.den M b.id) :=
  fun X hX M => by rw [TmIn.den_at _ hX, Build.val_den, h, a.den_at (x.le.trans hX), b.den_at (x.le.trans hX)]

variable (a b : TmIn t .int)
theorem mul_keeps : (mul a b).Keeps fun X c => ∀ M, X.den M c.id = .int ((X.den M a.id).toInt * (X.den M b.id).toInt) :=
  bin_keeps a b (op := fun _ x y => .int (x.toInt * y.toInt)) node_den
theorem div_keeps : (div a b).Keeps fun X c => ∀ M, X.den M c.id =
    .int (if (X.den M b.id).toInt = 0 then M.divZero (X.den M a.id).toInt else (X.den M a.id).toInt / (X.den M b.id).toInt) :=
  bin_keeps a b (op := fun M x y => .int (if y.toInt = 0 then M.divZero x.toInt else x.toInt / y.toInt)) node_den
theorem mod_keeps : (mod a b).Keeps fun X c => ∀ M, X.den M c.id =
    .int (if (X.den M b.id).toInt = 0 then M.modZero (X.den M a.id).toInt else (X.den M a.id).toInt % (X.den M b.id).toInt) :=
  bin_keeps a b (op := fun M x y => .int (if y.toInt = 0 then M.modZero x.toInt else x.toInt % y.toInt)) node_den
theorem cat_keeps (a b : TmIn t .str) : (cat a b).Keeps fun X c => ∀ M, X.den M c.id = .str ((X.den M a.id).toStr.append (X.den M b.id).toStr) :=
  bin_keeps a b (op := fun _ x y => .str (x.toStr.append y.toStr)) node_den
theorem len_keeps (a : TmIn t .str) : (len a).Keeps fun X c => ∀ M, X.den M c.id = .int (X.den M a.id).toStr.1.length :=
  bin_keeps a a (op := fun _ x _ => .int x.toStr.1.length) node_den

theorem scaleT_keeps (k : Int) : (scaleT a k).Keeps fun X r => ∀ M, X.den M r.id = .int ((X.den M a.id).toInt * k) := by
  unfold scaleT
  split
  · rename_i n hg
    exact (int_keeps (n * k)).mono fun X hX h M => by
      rw [h M, a.den_at ((Build.le _).trans hX), a.den_lit hg]; rfl
  · refine .bind (int_keeps k) fun h1 c hc => (mul_keeps _ _).mono fun X hX h M => ?_
    rw [h M, hc X ((Build.le _).trans hX) M]; rfl

theorem absT_keeps : (absT a).Keeps fun X r => ∀ M (n : Nat), (X.den M a.id = .int n ∨ X.den M a.id = .int (-(n : Int))) →
    X.den M r.id = .int n := by
  refine .bind (int_keeps 0) fun h1 z hz => .bind (lt_keeps _ _) fun h2 l hl => .bind (sub_keeps _ _) fun h3 d hd X hX M n hn => ?_
  have hX' := (Build.le _).trans hX
  rw [ite_keeps _ _ _ X hX M, TmIn.lift_id, hl X (by le_chain) M, hd X hX' M]
  simp only [TmIn.lift_id, hz X (by le_chain) M]
  (rcases hn with hn | hn <;> simp only [hn, Val.toInt, Val.toBool] <;> split <;> simp_all); omega

theorem tdivT_keeps : (tdivT a b).Keeps fun X r => ∀ M (x y : Int), X.den M a.id = .int x → X.den M b.id = .int y →
    X.den M r.id = .int (Gleam.div x y) := by
  refine .bind (int_keeps 0) fun h1 z hz => .bind (absT_keeps _) fun h2 ax hax => .bind (absT_keeps _) fun h3 ay hay =>
    .bind (div_keeps _ _) fun h4 q hq => .bind (eq_keeps _ _) fun h5 y0 hy0 => .bind (lt_keeps _ _) fun h6 xn hxn =>
    .bind (lt_keeps _ _) fun h7 yn hyn => .bind (eq_keeps _ _) fun h8 same hs => .bind (sub_keeps _ _) fun h9 nq hnq =>
    .bind (ite_keeps _ _ _) fun h10 r hr X hX M x y hx hy => ?_
  have hX' := (Build.le _).trans hX
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg x
  obtain ⟨n, hn⟩ := Int.eq_nat_or_neg y
  have hax' := hax X (by le_chain) M m (by rcases hm with rfl | rfl <;> simp [hx])
  have hay' := hay X (by le_chain) M n (by rcases hn with rfl | rfl <;> simp [hy])
  rw [ite_keeps _ _ _ X hX M]
  simp only [TmIn.lift_id, hr X (by le_chain) M, hnq X (by le_chain) M, hs X (by le_chain) M, hyn X (by le_chain) M,
    hxn X (by le_chain) M, hy0 X (by le_chain) M, hq X (by le_chain) M, hax', hay', hz X (by le_chain) M, hx, hy]
  simp only [Val.toInt, Val.toBool, Gleam.div]
  by_cases hy0 : y = 0
  · subst hy0; simp [BEq.beq, Val.beq]
  · have hn0 : (n : Int) ≠ 0 := by rcases hn with rfl | rfl <;> omega
    simp only [BEq.beq, Val.beq, hy0, decide_false, Bool.false_eq_true, ite_false, hn0]
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
      simp [Int.neg_tdiv, Int.tdiv_neg] <;>
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp_all [Int.not_lt.mpr (Int.natCast_nonneg _)]

theorem tmodT_keeps : (tmodT a b).Keeps fun X r => ∀ M (x y : Int), X.den M a.id = .int x → X.den M b.id = .int y →
    X.den M r.id = .int (Gleam.mod x y) := by
  refine .bind (int_keeps 0) fun h1 z hz => .bind (absT_keeps _) fun h2 ax hax => .bind (absT_keeps _) fun h3 ay hay =>
    .bind (mod_keeps _ _) fun h4 q hq => .bind (eq_keeps _ _) fun h5 y0 hy0 => .bind (lt_keeps _ _) fun h6 xn hxn =>
    .bind (sub_keeps _ _) fun h7 nr hnr => .bind (ite_keeps _ _ _) fun h8 r hr X hX M x y hx hy => ?_
  have hX' := (Build.le _).trans hX
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg x
  obtain ⟨n, hn⟩ := Int.eq_nat_or_neg y
  have hax' := hax X (by le_chain) M m (by rcases hm with rfl | rfl <;> simp [hx])
  have hay' := hay X (by le_chain) M n (by rcases hn with rfl | rfl <;> simp [hy])
  rw [ite_keeps _ _ _ X hX M]
  simp only [TmIn.lift_id, hr X (by le_chain) M, hnr X (by le_chain) M, hxn X (by le_chain) M, hy0 X (by le_chain) M,
    hq X (by le_chain) M, hax', hay', hz X (by le_chain) M, hx, hy]
  simp only [Val.toInt, Val.toBool, Gleam.mod]
  by_cases hy0 : y = 0
  · subst hy0; simp [BEq.beq, Val.beq]
  · have hn0 : (n : Int) ≠ 0 := by rcases hn with rfl | rfl <;> omega
    simp only [BEq.beq, Val.beq, hy0, decide_false, Bool.false_eq_true, ite_false, hn0]
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
      simp [Int.neg_tmod, Int.tmod_neg, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)] <;>
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp_all [Int.not_lt.mpr (Int.natCast_nonneg _)]

/-- `x`'s `j`th field, where its variant is one of the `n + 1` from the `k`th on. -/
theorem fieldT_keeps {s : SmtSort} (d j : Nat) : {t : TermTable} → (x : TmIn t (.dt d)) → (k n : Nat) →
    (fieldT (s := s) d j x k n).Keeps fun X r => ∀ M i vals w, X.den M x.id = .ctor d i vals → vals[j]? = some w → k ≤ i → i ≤ k + n →
      X.den M r.id = w
  | _, x, k, 0 => fun X hX M i vals w he hw h1 h2 => by
    obtain rfl : i = k := by omega
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    refine (sel_keeps _ X hX M).trans ?_
    rw [he, SolverModel.sel_self M hl]
  | _, x, k, n + 1 => by
    refine .bind (is_keeps _) fun h1 c hc => .bind (sel_keeps _) fun h2 a ha => .bind (fieldT_keeps d j _ _ n)
      fun h3 b hb X hX M i vals w he hw hk1 hk2 => ?_
    have hX' := (Build.le _).trans hX
    rw [ite_keeps _ _ _ X hX M]
    simp only [TmIn.lift_id, hc X (by le_chain) M, ha X (by le_chain) M, he]
    by_cases hk : i = k
    · subst hk
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hw
      simp [Val.is, Val.toBool, SolverModel.sel_self M hl]
    · have : (i == k) = false := by simpa using hk
      simp only [Val.is, BEq.rfl, Bool.true_and, this, Val.toBool, Bool.false_eq_true, ite_false]
      exact hb X hX' M i vals w he hw (by omega) (by omega)
end G
end Tazuna.Smt
