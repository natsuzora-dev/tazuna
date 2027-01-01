import Tazuna.Smt.Differ

/-! A sum of sums is the same whichever is summed first. It is what holds a sum over rows, each a sum over
the past, against one sum over the past. -/

namespace Tazuna.Smt

private theorem sum_zero : ∀ xs : List SVal, (xs.map fun _ => (0 : Int)).sum = 0
  | [] => rfl
  | _ :: xs => by rw [List.map_cons, List.sum_cons, sum_zero xs]; rfl

private theorem lists_swap (f : SVal → SVal → Int) (ys : List SVal) : ∀ xs : List SVal,
    (xs.map fun x => (ys.map (f x)).sum).sum = (ys.map fun y => (xs.map fun x => f x y).sum).sum
  | [] => (sum_zero ys).symm
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, lists_swap f ys xs]
      exact (sum_add (f x) _ ys).symm

private theorem sumOver_congr {P : SVal → Prop} {f g : SVal → Int} (h : ∀ v, P v → f v = g v) :
    sumOver P f = sumOver P g := by
  unfold sumOver
  split
  · rename_i hx
    exact congrArg List.sum (List.map_congr_left fun v hv => h v ((hx.choose_spec.2 v).2 hv))
  · rfl

/-- Of few values, each with those that `Q` gives it, and these are few in all. -/
theorem sumOver_swap {P D : SVal → Prop} {Q : SVal → SVal → Prop} {f : SVal → SVal → Int} (hp : Few P)
    (hd : Few D) (h : ∀ x y, P x → Q x y → D y) :
    sumOver P (fun x => sumOver (Q x) (f x)) = sumOver D fun y => sumOver (fun x => P x ∧ Q x y) (f · y) := by
  classical
  obtain ⟨xs, hx⟩ := hp.enumerates
  obtain ⟨ys, hy⟩ := hd.enumerates
  rw [sumOver_eq hx, sumOver_eq hy]
  refine (congrArg List.sum (List.map_congr_left fun x hm =>
    sumOver_within (f x) hy.1 fun y hq => (hy.2 y).1 (h x y ((hx.2 x).2 hm) hq))).trans ?_
  rw [lists_swap]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  rw [sumOver_within (f · y) hx.1 fun x hq => (hx.2 x).1 hq.1]
  refine congrArg List.sum (List.map_congr_left fun x hm => ?_)
  simp [(hx.2 x).2 hm]

namespace Work

variable {W : Work}

/-- A part of a condition that reads the variable of level `l` alone and holds for few values of it. -/
def bound (W : Work) (l : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, c =>
      if W.only l c ∧ W.few l c = true then some c
      else match W.graph.nodes[c]? with
        | some (.app .and [a, b]) => (W.bound l fuel a).or (W.bound l fuel b)
        | _ => none

theorem bound_only {l : Nat} : ∀ {fuel c e : Nat}, W.bound l fuel c = some e → W.only l e ∧ W.few l e = true
  | 0, _, _, h => by simp [bound] at h
  | fuel + 1, c, e, h => by
      unfold bound at h
      split at h
      · rename_i hc; cases h; exact hc
      · split at h
        · exact (Option.or_eq_some_iff.1 h).elim bound_only fun h => bound_only h.2
        · cases h

theorem bound_says {l : Nat} {I : Interp} {ρ : Asn} : ∀ {fuel c e : Nat}, W.bound l fuel c = some e →
    (W.graph.worth I c ρ).toBool = true → (W.graph.worth I e ρ).toBool = true
  | 0, _, _, h, _ => by simp [bound] at h
  | fuel + 1, c, e, h, hc => by
      unfold bound at h
      split at h
      · cases h; exact hc
      · split at h
        · rename_i a b hn
          rw [Graph.worth_node hn] at hc
          simp only [Node.worth, List.map_cons, List.map_nil, sop, toBool_tf, Bool.and_eq_true] at hc
          exact (Option.or_eq_some_iff.1 h).elim (bound_says · hc.1) fun h => bound_says h.2 hc.2
        · cases h

/-- The variable of the outermost level and that of level `l` change places: the one is of level 2 then, and the
other of the outermost. -/
def turned (l : Nat) (ρ : Asn) : Asn := lift 0 3 (lift (l + 2) 3 (ρ 0) ρ 2) (lift (l + 2) 3 (ρ 0) ρ)

theorem turned_outer {l : Nat} (hl : 0 < l) (ρ : Asn) : turned l ρ 0 = ρ 2 := by
  have : ¬ l + 2 < 2 := by omega
  simp [turned, lift, show l ≠ 0 by omega, this]

theorem turned_inner {l : Nat} (hl : 0 < l) (ρ : Asn) : turned l ρ l = ρ 0 := by
  simp [turned, lift, show l ≠ 0 by omega, show l - 1 + 3 = l + 2 by omega, hl]

/-- These parts so. -/
def turn (W : Work) (l : Nat) (s t : Srt) (is : List Nat) : Option (Put W.graph fun I ρ => W.graph.worths is I (turned l ρ)) := do
  let u := W.graph.tm (.bnd 2 s) rfl
  let a ← (W.onto u.ext).moved 0 3 u.place is
  let v := a.graph.tm (.bnd 0 t) rfl
  let b ← (((W.onto u.ext).onto a.ext).onto v.ext).moved (l + 2) 3 v.place a.places
  if h : ∀ i, i ∈ is → i < W.graph.size then
    return ⟨b.graph, ((u.ext.trans a.ext).trans v.ext).trans b.ext, b.places, b.lt, fun I ρ => by
      rw [b.worth]
      have hv : v.graph.worth I v.place ρ = ρ 0 := v.worth I ρ
      show v.graph.worths a.places I (lift (l + 2) 3 (v.graph.worth I v.place ρ) ρ) = _
      rw [hv]
      have hu : ∀ ρ, u.graph.worth I u.place ρ = ρ 2 := fun ρ => u.worth I ρ
      refine (List.map_congr_left fun i hi => by rw [v.ext.worth (a.lt i hi)]).trans ((a.worth I _).trans ?_)
      show u.graph.worths is I (lift 0 3 (u.graph.worth I u.place _) _) = _
      rw [hu]
      exact List.map_congr_left fun i hi => by rw [u.ext.worth (h i hi)]; rfl⟩
  else none

/-- What stands in the places that `turn` gives. -/
private theorem turned_worth {G : Graph} {l : Nat} {is js : List Nat} (hl : 0 < l) {I : Interp}
    (h : ∀ ρ, G.worths js I ρ = W.graph.worths is I (turned l ρ))
    (free : ∀ i, i ∈ is → i < W.graph.size ∧ ∀ m, m ∈ (W.infos.look i).free → m = 0 ∨ m = l) (ρ : Asn) (x y : SVal) :
    G.worths js I ((ρ.set 0 y).set 2 x) = W.graph.worths is I ((ρ.set 0 x).set l y) :=
  (h _).trans <| List.map_congr_left fun i hi => (W.infos.look_says (free i hi).1 I).free _ _ fun m hm => by
    rcases (free i hi).2 m hm with rfl | rfl
    · rw [turned_outer hl, Asn.set_self, Asn.set_other _ _ (by omega), Asn.set_self]
    · rw [turned_inner hl, Asn.set_other _ _ (by omega), Asn.set_self, Asn.set_self]

/-- A sum put into a graph. -/
private def total (G : Graph) (l : Nat) (s : Srt) (p : String) (c a : Nat) (hc : c < G.size) (ha : a < G.size) :
    Put1 G fun I ρ => .num (sumOver (fun v => v.Has s ∧ (G.worth I c (ρ.set l v)).toBool = true)
      fun v => (G.worth I a (ρ.set l v)).toInt) :=
  G.put (.fold .sum l s p c a) (by simp [Node.kids, hc, ha])

private theorem orders {j l c d b e : Nat} {s t : Srt} {q : String} {I : Interp}
    (hj : W.graph.nodes[j]? = some (.fold .sum l t q d b)) (hc : W.only 0 c ∧ W.few 0 c = true)
    (he : W.only l e ∧ W.few l e = true)
    (hde : ∀ ρ, (W.graph.worth I d ρ).toBool = true → (W.graph.worth I e ρ).toBool = true) (ρ : Asn)
    {E : SVal → Prop} {A : SVal → Int} (hE : ∀ y, E y ↔ y.Has t ∧ (W.graph.worth I e (ρ.set l y)).toBool = true)
    (hA : ∀ y, E y → A y = sumOver (fun x => x.Has s ∧ (W.graph.worth I c (ρ.set 0 x)).toBool = true ∧
      (W.graph.worth I d ((ρ.set 0 x).set l y)).toBool = true)
      fun x => (W.graph.worth I b ((ρ.set 0 x).set l y)).toInt) :
    sumOver (fun x => x.Has s ∧ (W.graph.worth I c (ρ.set 0 x)).toBool = true)
      (fun x => (W.graph.worth I j (ρ.set 0 x)).toInt) = sumOver E A := by
  obtain rfl : E = _ := funext fun y => propext (hE y)
  refine Eq.trans ?_ ((sumOver_swap (Q := fun x y => y.Has t ∧ (W.graph.worth I d ((ρ.set 0 x).set l y)).toBool = true)
      (f := fun x y => (W.graph.worth I b ((ρ.set 0 x).set l y)).toInt) (Work.few_says (I := I) hc.1.1 hc.2 s ρ)
      (Work.few_says (I := I) he.1.1 he.2 t ρ) fun x y _ hy => ⟨hy.1, ?_⟩).trans ?_)
  · exact congrArg (sumOver _) (funext fun x => by rw [Graph.worth_node hj]; rfl)
  · have := hde _ hy.2
    rwa [he.1.any (ρ' := ρ.set l y) (by rw [Asn.set_self, Asn.set_self])] at this
  · refine sumOver_congr fun y hy => ?_
    rw [hA y hy]
    exact congrArg (sumOver · _) (funext fun x => propext
      ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.1, h₁.2, h₂.2⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, hy.1, h₃⟩⟩)

/-- A sum over the values that two conditions hold for. -/
private def totalBoth (G : Graph) (l : Nat) (s : Srt) (p : String) (c d a : Nat) (h : (c < G.size ∧ d < G.size) ∧ a < G.size) :
    Put1 G fun I ρ => .num (sumOver (fun v => v.Has s ∧ (G.worth I c (ρ.set l v)).toBool = true ∧
      (G.worth I d (ρ.set l v)).toBool = true) fun v => (G.worth I a (ρ.set l v)).toInt) :=
  let both := G.tm (tmAnd (.part c) (.part d)) (by simpa [Tm.fits] using h.1)
  let r := total both.graph l s p both.place a both.lt (both.ext.size h.2)
  ⟨r.graph, both.ext.trans r.ext, r.place, r.lt, fun I ρ => by
    rw [r.worth, both.ext.worth h.2]
    simp only [both.worth, Tm.worth, and_iff]⟩

private def equal (G : Graph) (i j : Nat) (hi : i < G.size) (hj : j < G.size)
    (h : ∀ I ρ, G.worth I i ρ = G.worth I j ρ) : Fact G :=
  let r := G.put (.app .eq [i, j]) (by simp [Node.kids, hi, hj])
  ⟨r.graph, r.ext, r.place, r.lt, fun I ρ => by
    rw [r.worth]
    simp only [Node.worth, List.map_cons, List.map_nil, sop, toBool_tf, SVal.eqv_iff, h], [i, j]⟩

/-- What is summed second, where the condition on what is summed first holds. -/
private structure Inner (G : Graph) (s : Srt) (c d b e : Nat) where
  graph : Graph
  ext : G.Ext graph
  place : Nat
  lt : place < graph.size
  worth : ∀ I (ρ : Asn) y, (G.worth I e (ρ.set 0 y)).toBool = true → graph.worth I place (ρ.set 0 y) =
    .num (sumOver (fun v => v.Has s ∧ (G.worth I c ((ρ.set 0 y).set 2 v)).toBool = true ∧
      (G.worth I d ((ρ.set 0 y).set 2 v)).toBool = true) fun v => (G.worth I b ((ρ.set 0 y).set 2 v)).toInt)

/-- The two orders, in a graph that has the parts with their variables turned. -/
private def swapped {j l c d b e c' d' b' e' : Nat} {s t : Srt} (p q : String)
    (hj : W.graph.nodes[j]? = some (.fold .sum l t q d b)) (hc : W.only 0 c ∧ W.few 0 c = true)
    (he : W.only l e ∧ W.few l e = true)
    (hde : ∀ I ρ, (W.graph.worth I d ρ).toBool = true → (W.graph.worth I e ρ).toBool = true)
    {G : Graph} (ext : W.graph.Ext G) (lt : (c' < G.size ∧ d' < G.size) ∧ b' < G.size ∧ e' < G.size)
    (parts : ∀ I (ρ : Asn) x y, G.worth I c' ((ρ.set 0 y).set 2 x) = W.graph.worth I c (ρ.set 0 x) ∧
      G.worth I d' ((ρ.set 0 y).set 2 x) = W.graph.worth I d ((ρ.set 0 x).set l y) ∧
      G.worth I b' ((ρ.set 0 y).set 2 x) = W.graph.worth I b ((ρ.set 0 x).set l y) ∧
      G.worth I e' (ρ.set 0 y) = W.graph.worth I e (ρ.set l y)) : Fact W.graph :=
  outer <|
    if h : d = e then
      let r := total G 2 s p c' b' lt.1.1 lt.2.1
      ⟨r.graph, r.ext, r.place, r.lt, fun I ρ y hy => (r.worth I _).trans <| congrArg SVal.num <|
        congrArg (sumOver · _) <| funext fun x => propext <| and_congr_right fun _ => by
          have : (G.worth I d' ((ρ.set 0 y).set 2 x)).toBool = true := by
            rwa [(parts I ρ x y).2.1, h, he.1.any (ρ' := ρ.set l y) (by rw [Asn.set_self, Asn.set_self]),
              ← (parts I ρ x y).2.2.2]
          exact ⟨fun h => ⟨h, this⟩, (·.1)⟩⟩
    else
      let r := totalBoth G 2 s p c' d' b' ⟨lt.1, lt.2.1⟩
      ⟨r.graph, r.ext, r.place, r.lt, fun I ρ y _ => r.worth I _⟩
where
  outer (inner : Inner G s c' d' b' e') : Fact W.graph :=
    last inner (total inner.graph 0 t q e' inner.place (inner.ext.size lt.2.2) inner.lt)
  last (inner : Inner G s c' d' b' e') (two : Put1 inner.graph fun I ρ => .num (sumOver (fun v => v.Has t ∧
        (inner.graph.worth I e' (ρ.set 0 v)).toBool = true) fun v => (inner.graph.worth I inner.place (ρ.set 0 v)).toInt)) :
      Fact W.graph :=
    have far := (ext.trans inner.ext).trans two.ext
    done inner two far (total two.graph 0 s p c j (far.size hc.1.1) (far.size (Graph.lt_of_node hj)))
  done (inner : Inner G s c' d' b' e') (two : Put1 inner.graph fun I ρ => .num (sumOver (fun v => v.Has t ∧
        (inner.graph.worth I e' (ρ.set 0 v)).toBool = true) fun v => (inner.graph.worth I inner.place (ρ.set 0 v)).toInt))
      (far : W.graph.Ext two.graph)
      (one : Put1 two.graph fun I ρ => .num (sumOver (fun v => v.Has s ∧
        (two.graph.worth I c (ρ.set 0 v)).toBool = true) fun v => (two.graph.worth I j (ρ.set 0 v)).toInt)) :
      Fact W.graph :=
    (equal one.graph one.place two.place one.lt (one.ext.size two.lt) fun I ρ => by
      rw [one.ext.worth two.lt, one.worth, two.worth, far.worth hc.1.1, far.worth (Graph.lt_of_node hj),
        inner.ext.worth lt.2.2]
      refine congrArg SVal.num (orders hj hc he (hde I) ρ (fun y => ?_) fun y hy => ?_)
      · rw [(parts I ρ (.num 0) y).2.2.2]
      · rw [inner.worth I ρ y hy.2, toInt_num]
        simp only [(parts I ρ _ y).2.2.1, (parts I ρ _ y).1, (parts I ρ _ y).2.1]).before (far.trans one.ext)

/-- **The sum of an inner sum, both ways round**: over the values that sum `i` is over, each time with what sum `j`
is at that value; and over what `j` is over, each time over the values of `i`. -/
def swapPick (W : Work) (i j : Nat) : Option (Fact W.graph) :=
  match W.graph.nodes[i]?, hj : W.graph.nodes[j]? with
  | some (.fold .sum 0 s p c _), some (.fold .sum l t q d b) =>
      match he : W.bound l 8 d with
      | some e =>
        if h : (W.only 0 c ∧ W.few 0 c = true) ∧ 0 < l ∧ ∀ k, k ∈ [c, d, b, e] →
            k < W.graph.size ∧ ∀ m, m ∈ (W.infos.look k).free → m = 0 ∨ m = l then
          (W.turn l s t [c, d, b, e]).bind fun r => match hr : r.places with
            | [c', d', b', e'] =>
              have lt : ∀ k, k ∈ [c', d', b', e'] → k < r.graph.size := hr ▸ r.lt
              some <| swapped (s := s) (c' := c') (d' := d') (b' := b') (e' := e') p q hj h.1
                (bound_only he) (fun _ _ => bound_says he) r.ext
                ⟨⟨lt _ (by simp), lt _ (by simp)⟩, lt _ (by simp), lt _ (by simp)⟩ fun I ρ x y => by
                  have g := turned_worth h.2.1 (r.worth I) h.2.2 ρ x y
                  have g' := r.worth I (ρ.set 0 y)
                  simp only [hr, Graph.worths, List.map_cons, List.map_nil, List.cons.injEq, and_true] at g g'
                  refine ⟨g.1.trans (h.1.1.any ?_), g.2.1, g.2.2.1, g'.2.2.2.trans ((bound_only he).1.any ?_)⟩
                  · rw [Asn.set_other _ _ (by omega)]
                  · rw [turned_inner h.2.1, Asn.set_self, Asn.set_self]
            | _ => none
        else none
      | none => none
  | _, _ => none

end Work

end Tazuna.Smt
