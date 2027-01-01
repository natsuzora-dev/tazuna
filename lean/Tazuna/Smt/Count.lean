import Tazuna.Smt.Pick

/-! The indexes from zero up to a number are as many as it says. A list has a length, which is a number,
and its indexes, which are values: this is what one says of the other. -/

namespace Tazuna.Smt

theorem count_indexes (n : Int) :
    sumOver (fun v => v.Has .int ∧ (0 ≤ v.toInt ∧ v.toInt < n)) (fun _ => 1) = if 0 ≤ n then n else 0 := by
  have h : Enumerates (fun v => v.Has .int ∧ (0 ≤ v.toInt ∧ v.toInt < n))
      ((List.range n.toNat).map fun i => .num (Int.ofNat i)) := by
    refine ⟨?_, fun v => ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact List.nodup_range.imp fun h e => h (by injection e with e; exact Int.ofNat.inj e)
    · rw [List.mem_map]
      constructor
      · rintro ⟨hs, h₀, h₁⟩
        cases v <;> simp [SVal.Has] at hs
        rename_i m
        simp only [SVal.toInt] at h₀ h₁
        exact ⟨m.toNat, List.mem_range.2 (by omega), congrArg SVal.num (Int.toNat_of_nonneg h₀)⟩
      · rintro ⟨i, hi, rfl⟩
        have := List.mem_range.1 hi
        exact ⟨by simp [SVal.Has], Int.natCast_nonneg i, by simp only [SVal.toInt, Int.ofNat_eq_natCast]; omega⟩
  rw [sumOver_eq h]
  have : ∀ xs : List SVal, (xs.map fun _ => (1 : Int)).sum = xs.length := fun xs => by
    induction xs with
    | nil => rfl
    | cons _ xs ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  rw [this, List.length_map, List.length_range]
  split <;> omega

namespace Work

private def indexTm (hi : Nat) : Tm :=
  .op2 .and (.op2 .le (.int 0) (.bnd 0 .int)) (.op2 .lt (.bnd 0 .int) (.part hi))

/-- The sum of one over the indexes a condition holds for. -/
private def ones {G : Graph} {e : Tm} (c : Put1 G fun I => e.worth (G.worth I)) :
    Put1 G fun I ρ => .num (sumOver (fun v => v.Has .int ∧
      (e.worth (G.worth I) (ρ.set 0 v)).toBool = true) fun _ => 1) :=
  let a := c.graph.put (.int 1) (by simp [Node.kids])
  let s := a.graph.put (.fold .sum 0 .int "count" c.place a.place) fun j hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact a.ext.size c.lt
    · rw [List.mem_singleton.1 hj]; exact a.lt
  ⟨s.graph, (c.ext.trans a.ext).trans s.ext, s.place, s.lt, fun I ρ => by
    simp only [s.worth, Node.worth, Fold.over, a.worth, a.ext.worth c.lt, c.worth, toInt_num]⟩

private theorem indexTm_worth {W : Work} {hi : Nat} {I : Interp} {ρ : Asn} {n : Int}
    (hn : ∀ v, W.graph.worth I hi (ρ.set 0 v) = .num n) :
    sumOver (fun v => v.Has .int ∧ ((indexTm hi).worth (W.graph.worth I) (ρ.set 0 v)).toBool = true)
      (fun _ => 1) = if 0 ≤ n then n else 0 := by
  have : (fun v : SVal => v.Has .int ∧ ((indexTm hi).worth (W.graph.worth I) (ρ.set 0 v)).toBool = true) =
      fun v => v.Has .int ∧ (0 ≤ v.toInt ∧ v.toInt < n) := funext fun v => by
    by_cases hv : v.Has .int
    · obtain ⟨m, rfl⟩ := SVal.has_int hv
      simp [indexTm, Tm.worth, Asn.set_self, sop, toBool_tf, toInt_num, hn]
    · simp [hv]
  rw [this, count_indexes]

/-- Part `s` is what part `hi` is, and zero where that is less. -/
private def equalTm (s hi : Nat) : Tm :=
  .op2 .eq (.part s) (.op3 .ite (.op2 .le (.int 0) (.part hi)) (.part hi) (.int 0))

/-- The indexes up to a part are as many as it says. -/
def countPick (W : Work) (hi : Nat) : Option (Fact W.graph) :=
  if h : W.closed hi ∧ (W.infos.look hi).srt = some .int then
    let s := ones (W.graph.tm (indexTm hi) (by
      have := h.1.1
      simp only [indexTm, Tm.fits, Bool.true_and, Bool.and_true, decide_eq_true_eq]
      exact this))
    made h s
  else none
where
  made {hi : Nat} (h : W.closed hi ∧ (W.infos.look hi).srt = some .int) (s : Put1 W.graph fun I ρ =>
      .num (sumOver (fun v => v.Has .int ∧
        ((indexTm hi).worth (W.graph.worth I) (ρ.set 0 v)).toBool = true) fun _ => 1)) :
      Option (Fact W.graph) :=
    let e := s.graph.tm (equalTm s.place hi) (by
      have := s.ext.size h.1.1
      have := s.lt
      simp only [equalTm, Tm.fits, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨‹_›, ‹_›, ‹_›⟩)
    some ⟨e.graph, s.ext.trans e.ext, e.place, e.lt, fun I ρ => by
      obtain ⟨n, hn⟩ := SVal.has_int (h.1.has (I := I) (ρ := ρ) h.2)
      rw [e.worth, equalTm]
      simp only [Tm.worth, s.worth, s.ext.worth h.1.1, indexTm_worth fun v => (h.1.any ρ).trans hn, hn]
      simp only [sop, toBool_tf, SVal.eqv_iff, toInt_num]
      by_cases h₀ : 0 ≤ n <;> simp [h₀], [s.place]⟩

end Work

end Tazuna.Smt
