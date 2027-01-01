import Tazuna.Smt.Pick

/-! A sum over whole numbers is the same with every number moved by one. A list with an item put in
front holds the old items one index further on, so its sum is told by one over other indexes. -/

namespace Tazuna.Smt

private def next : SVal → SVal := fun v => .num (v.toInt + 1)

/-- What an enumeration is with every number moved. -/
private theorem enumerates_moved {P : SVal → Prop} {xs : List SVal} (k : Int)
    (h : Enumerates (fun v => v.Has .int ∧ P v) xs) :
    Enumerates (fun v => v.Has .int ∧ P (.num (v.toInt + k))) (xs.map fun v => .num (v.toInt - k)) := by
  refine ⟨?_, fun v => ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.1 h.1).imp_of_mem fun {a b} ha hb hn he => hn ?_
    obtain ⟨m, rfl⟩ := SVal.has_int ((h.2 a).2 ha).1
    obtain ⟨n, rfl⟩ := SVal.has_int ((h.2 b).2 hb).1
    injection he with he
    simp only [toInt_num] at he
    exact congrArg SVal.num (by omega)
  · rw [List.mem_map]
    constructor
    · rintro ⟨hv, hp⟩
      obtain ⟨n, rfl⟩ := SVal.has_int hv
      exact ⟨.num (n + k), (h.2 _).1 ⟨by simp [SVal.Has], hp⟩, by simp only [toInt_num]; congr 1; omega⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hs, hp⟩ := (h.2 u).2 hu
      obtain ⟨n, rfl⟩ := SVal.has_int hs
      refine ⟨by simp [SVal.Has], ?_⟩
      simpa only [toInt_num, show n - k + k = n by omega] using hp

theorem sumOver_moved {P : SVal → Prop} {f : SVal → Int} :
    sumOver (fun v => v.Has .int ∧ P (next v)) (fun v => f (next v)) =
      sumOver (fun v => v.Has .int ∧ P v) f := by
  by_cases h : ∃ xs, Enumerates (fun v => v.Has .int ∧ P v) xs
  · obtain ⟨xs, hx⟩ := h
    rw [sumOver_eq hx, sumOver_eq (P := fun v => v.Has .int ∧ P (next v)) (enumerates_moved 1 hx), List.map_map]
    refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
    obtain ⟨n, rfl⟩ := SVal.has_int ((hx.2 v).2 hv).1
    simp only [Function.comp, next, toInt_num, show n - 1 + 1 = n by omega]
  · have : ¬ ∃ xs, Enumerates (fun v => v.Has .int ∧ P (next v)) xs := fun ⟨xs, hx⟩ => h ⟨_, by
      have := enumerates_moved (P := fun v => P (next v)) (-1) hx
      have e : (fun v : SVal => v.Has .int ∧ P (next (.num (v.toInt + -1)))) = fun v => v.Has .int ∧ P v :=
        funext fun v => propext <| and_congr_right fun hv => by
          obtain ⟨n, rfl⟩ := SVal.has_int hv
          simp only [next, toInt_num, show n + -1 + 1 = n by omega]
      rwa [e] at this⟩
    rw [sumOver, dite_eq_right this, sumOver, dite_eq_right h]

/-- The number that a condition has its variable begin at, and the one it has it below. -/
def Graph.between (G : Graph) : Nat → Nat → Option (Int × Nat)
  | 0, _ => none
  | fuel + 1, c => match G.nodes[c]? with
    | some (.app .and [a, b]) =>
        let inner := (G.between fuel a).or (G.between fuel b)
        match G.nodes[a]?, G.nodes[b]? with
        | some (.app .le [z, x]), some (.app .lt [y, hi]) =>
            match G.nodes[z]? with
            | some (.int lo) => if x = y ∧ G.var? x = some 0 then some (lo, hi) else inner
            | _ => inner
        | _, _ => inner
    | _ => none

theorem Graph.between_says {G : Graph} {I : Interp} : ∀ {fuel c : Nat} {lo : Int} {hi : Nat},
    G.between fuel c = some (lo, hi) →
    ∀ ρ, (G.worth I c ρ).toBool = true → lo ≤ (ρ 0).toInt ∧ (ρ 0).toInt < (G.worth I hi ρ).toInt
  | 0, _, _, _, h, _, _ => by simp [Graph.between] at h
  | fuel + 1, c, lo, hi, h, ρ, hc => by
    unfold Graph.between at h
    split at h
    · rename_i a b hn
      rw [Graph.worth_node hn] at hc
      simp only [Node.worth, List.map_cons, List.map_nil, sop, toBool_tf, Bool.and_eq_true] at hc
      have inner : (G.between fuel a).or (G.between fuel b) = some (lo, hi) →
          lo ≤ (ρ 0).toInt ∧ (ρ 0).toInt < (G.worth I hi ρ).toInt := fun h => by
        rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
        · exact Graph.between_says h ρ hc.1
        · exact Graph.between_says h ρ hc.2
      split at h
      · rename_i z x y k ha hb
        split at h
        · rename_i hz
          split at h
          · rename_i hx
            obtain ⟨rfl, hx⟩ := hx
            cases h
            exact range ha hb hz hx hc
          · exact inner h
        · exact inner h
      · exact inner h
    · cases h
where
  range {G : Graph} {I : Interp} {a b z x hi : Nat} {lo : Int} {ρ : Asn}
      (ha : G.nodes[a]? = some (.app .le [z, x])) (hb : G.nodes[b]? = some (.app .lt [x, hi]))
      (hz : G.nodes[z]? = some (.int lo)) (hx : G.var? x = some 0)
      (hc : (G.worth I a ρ).toBool = true ∧ (G.worth I b ρ).toBool = true) :
      lo ≤ (ρ 0).toInt ∧ (ρ 0).toInt < (G.worth I hi ρ).toInt := by
    obtain ⟨h₁, h₂⟩ := hc
    rw [Graph.worth_node ha] at h₁
    rw [Graph.worth_node hb] at h₂
    simp only [Node.worth, List.map_cons, List.map_nil, Infos.var_worth hx, Graph.worth_node hz, sop] at h₁ h₂
    generalize G.worth I hi ρ = u at h₂ ⊢
    generalize ρ 0 = v at h₁ h₂ ⊢
    match v, u, h₂ with
    | .num _, .num _, h₂ => exact ⟨of_decide_eq_true h₁, of_decide_eq_true h₂⟩

namespace Work

private def nextTm : Tm := .op2 .add (.bnd 0 .int) (.int 1)

/-- The condition moved, and what its variable is between then. -/
private def movedTm (lo : Int) (hi c : Nat) : Tm :=
  .op2 .and (.op2 .and (.op2 .le (.int (lo - 1)) (.bnd 0 .int))
    (.op2 .lt (.bnd 0 .int) (.op2 .sub (.part hi) (.int 1)))) (.part c)

private theorem movedTm_worth {w : Nat → Worth} {lo : Int} {hi c : Nat} {ρ : Asn} {n : Int}
    (hn : ρ 0 = .num n) : ((movedTm lo hi c).worth w ρ).toBool = true ↔
      (lo - 1 ≤ n ∧ n < (w hi ρ).toInt - 1) ∧ (w c ρ).toBool = true := by
  simp only [movedTm, Tm.worth, hn, sop, toBool_tf, toInt_num, Bool.and_eq_true, decide_eq_true_eq]

/-- The sum with its variable moved by one. -/
def shiftPick (W : Work) (i : Nat) : Option (Fact W.graph) :=
  match hn : W.graph.nodes[i]? with
  | some (.fold .sum 0 .int p c a) => match hu : W.graph.between 8 c with
    | some (_, hi) => if hh : W.closed hi then moved hn hu hh (W.graph.tm nextTm rfl) else none
    | none => none
  | _ => none
where
  moved {i : Nat} {p : String} {c a hi : Nat} {lo : Int} (hn : W.graph.nodes[i]? = some (.fold .sum 0 .int p c a))
      (hu : W.graph.between 8 c = some (lo, hi)) (hh : W.closed hi)
      (t : Put1 W.graph fun I => nextTm.worth (W.graph.worth I)) : Option (Fact W.graph) :=
    have hi' := Graph.lt_of_node hn
    have hc : c < W.graph.size := Nat.lt_trans (W.graph.below _ _ hn _ (by simp [Node.kids])) hi'
    have ha : a < W.graph.size := Nat.lt_trans (W.graph.below _ _ hn _ (by simp [Node.kids])) hi'
    ((W.onto t.ext).at_ 0 1 t.place [c, a]).bind fun r => match hr : r.places with
      | [c', a'] =>
        have hc' : c' < r.graph.size := r.lt c' (by simp [hr])
        have hh' : hi < r.graph.size := (t.ext.trans r.ext).size hh.1
        have h : ∀ I (ρ : Asn) v, r.graph.worth I c' (ρ.set 0 v) = W.graph.worth I c (ρ.set 0 (next v)) ∧
            r.graph.worth I a' (ρ.set 0 v) = W.graph.worth I a (ρ.set 0 (next v)) := fun I ρ v => by
          have h := r.worth I (ρ.set 0 v)
          simp only [hr, Graph.worths, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
          have ht : (W.onto t.ext).graph.worth I t.place (ρ.set 0 v) = next v :=
            (t.worth I _).trans (by simp [nextTm, Tm.worth, Asn.set_self, sop, next, toInt_num])
          rw [ht, Asn.set_set] at h
          exact ⟨h.1.trans (congrFun (t.ext.worth hc) _), h.2.trans (congrFun (t.ext.worth ha) _)⟩
        said hn hu hh (t.ext.trans r.ext) (r.lt a' (by simp [hr])) h (r.graph.tm (movedTm lo hi c') (by
          simp only [movedTm, Tm.fits, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hh', hc'⟩))
      | _ => none
  said {i : Nat} {p : String} {c a hi : Nat} {lo : Int} (hn : W.graph.nodes[i]? = some (.fold .sum 0 .int p c a))
      (hu : W.graph.between 8 c = some (lo, hi)) (hh : W.closed hi) {G : Graph} (ext : W.graph.Ext G)
      {c' a' : Nat} (ha' : a' < G.size)
      (h : ∀ I (ρ : Asn) v, G.worth I c' (ρ.set 0 v) = W.graph.worth I c (ρ.set 0 (next v)) ∧
        G.worth I a' (ρ.set 0 v) = W.graph.worth I a (ρ.set 0 (next v)))
      (d : Put1 G fun I => (movedTm lo hi c').worth (G.worth I)) : Option (Fact W.graph) :=
    some <| W.sameAs (ext.trans d.ext) i (Graph.lt_of_node hn) (.fold .sum 0 .int p d.place a')
      (fun j hj => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact d.lt
        · rw [List.mem_singleton.1 hj]; exact d.ext.size ha') fun I ρ => by
        have cond : ∀ v : SVal, v.Has .int → ((d.graph.worth I d.place (ρ.set 0 v)).toBool = true ↔
            (W.graph.worth I c (ρ.set 0 (next v))).toBool = true) := fun v hv => by
          obtain ⟨n, rfl⟩ := SVal.has_int hv
          rw [d.worth, movedTm_worth (Asn.set_self ..), ext.worth hh.1, (h I ρ (.num n)).1]
          refine ⟨And.right, fun g => ⟨?_, g⟩⟩
          have b := Graph.between_says hu _ g
          rw [Asn.set_self, hh.any (ρ := ρ.set 0 _) (ρ.set 0 (.num n))] at b
          have : (next (.num n)).toInt = n + 1 := rfl
          omega
        rw [Graph.worth_node hn]
        simp only [Node.worth, d.ext.worth ha', fun v => (h I ρ v).2]
        refine congrArg SVal.num (Eq.trans ?_ (sumOver_moved
          (P := fun v => (W.graph.worth I c (ρ.set 0 v)).toBool = true)
          (f := fun v => (W.graph.worth I a (ρ.set 0 v)).toInt)))
        exact congrArg (sumOver · _) (funext fun v => propext (and_congr_right (cond v)))

end Work

end Tazuna.Smt
