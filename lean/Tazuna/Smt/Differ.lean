import Tazuna.Smt.Pick

/-! Where sums come to less than what they are at a few values, another value makes them less.

A sum is over every value its condition holds for, and those are finitely many. Take the values named
out of it: what is left is a sum over the others, and a sum below zero has a member below zero. So
nothing need be known of how many there are. -/

namespace Tazuna.Smt

/-! ## Of sums -/

/-- So many times the sum of an amount over the values it is held for. -/
structure Share where
  times : Int
  held : SVal → Prop
  amount : SVal → Int

open Classical in
/-- What one value adds. -/
noncomputable def entry (ss : List Share) (v : SVal) : Int :=
  (ss.map fun s => s.times * if s.held v then s.amount v else 0).sum

noncomputable def total (ss : List Share) : Int :=
  (ss.map fun s => s.times * sumOver s.held s.amount).sum

open Classical in
/-- What the values add that are not seen yet, each once. -/
noncomputable def apart (f : SVal → Int) : List SVal → List SVal → Int
  | _, [] => 0
  | seen, t :: ts => (if t ∈ seen then 0 else f t) + apart f (t :: seen) ts

theorem sum_add (f g : SVal → Int) : ∀ xs : List SVal,
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.sum_cons, sum_add f g xs]; omega

private theorem sum_mul (c : Int) (f : SVal → Int) : ∀ xs : List SVal,
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, sum_mul c f xs, Int.mul_add]

open Classical in
theorem sumOver_within {P : SVal → Prop} (a : SVal → Int) {xs : List SVal} (hn : xs.Nodup)
    (h : ∀ v, P v → v ∈ xs) : sumOver P a = (xs.map fun v => if P v then a v else 0).sum := by
  rw [sumOver_eq (xs := xs.filter fun v => P v) ⟨hn.filter _, fun v => by simp; exact h v⟩]
  clear h hn
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : P x <;> simp [hx, ih]

private theorem total_eq {xs : List SVal} (hn : xs.Nodup) : ∀ {ss : List Share},
    (∀ s, s ∈ ss → ∀ v, s.held v → v ∈ xs) → total ss = (xs.map (entry ss)).sum
  | [], _ => by
      have : ∀ ys : List SVal, (ys.map (entry [])).sum = 0 := fun ys => by
        induction ys with
        | nil => rfl
        | cons y ys ih => rw [List.map_cons, List.sum_cons, ih]; rfl
      rw [this]; rfl
  | s :: ss, h => by
      have ih := total_eq hn (ss := ss) fun u hu => h u (by simp [hu])
      rw [show total (s :: ss) = s.times * sumOver s.held s.amount + total ss from rfl, ih,
        sumOver_within s.amount hn (h s (by simp)), ← sum_mul, ← sum_add]
      rfl

private theorem sum_erase (f : SVal → Int) {t : SVal} : ∀ {xs : List SVal}, t ∈ xs →
    (xs.map f).sum = f t + ((xs.erase t).map f).sum
  | x :: xs, h => by
      by_cases hx : x = t
      · subst hx; simp
      · have h := (List.mem_cons.1 h).resolve_left (Ne.symm hx)
        rw [List.erase_cons_tail (by simpa using hx)]
        simp only [List.map_cons, List.sum_cons, sum_erase f h]; omega

private theorem apart_le (f : SVal → Int) : ∀ (ts seen xs : List SVal), xs.Nodup →
    (∀ t, t ∈ ts → t ∈ xs ∨ t ∈ seen) → (∀ x, x ∈ xs → x ∉ seen) →
    (∀ x, x ∈ xs → x ∉ ts → 0 ≤ f x) → apart f seen ts ≤ (xs.map f).sum
  | [], _, xs, hn, hc, hs, h => by
      rw [apart]
      clear hn hc hs
      induction xs with
      | nil => exact Int.le_refl _
      | cons x xs ih =>
        have := h x (by simp) (by simp)
        have := ih fun y hy => h y (by simp [hy])
        rw [List.map_cons, List.sum_cons]; omega
  | t :: ts, seen, xs, hn, hc, hs, h => by
      rw [apart]
      split
      · rename_i ht
        rw [Int.zero_add]
        refine apart_le f ts (t :: seen) xs hn (fun u hu => (hc u (by simp [hu])).imp id fun g => by
          simp [g]) (fun x hx g => ?_) fun x hx g => h x hx fun g' => ?_
        · rcases List.mem_cons.1 g with rfl | g
          · exact hs x hx ht
          · exact hs x hx g
        · rcases List.mem_cons.1 g' with rfl | g'
          · exact hs x hx ht
          · exact g g'
      · rename_i ht
        have ht := (hc t (by simp)).resolve_right ht
        rw [sum_erase f ht]
        have := apart_le f ts (t :: seen) (xs.erase t) (hn.erase t) (fun u hu => ?_) (fun x hx g => ?_)
          fun x hx g => h x (List.mem_of_mem_erase hx) fun g' => ?_
        · omega
        · by_cases e : u = t
          · exact .inr (by simp [e])
          · exact (hc u (by simp [hu])).imp (List.mem_erase_of_ne e).2 fun g => by simp [g]
        · rcases List.mem_cons.1 g with rfl | g
          · exact hn.not_mem_erase hx
          · exact hs x (List.mem_of_mem_erase hx) g
        · rcases List.mem_cons.1 g' with rfl | g'
          · exact hn.not_mem_erase hx
          · exact g g'

private theorem few_held : ∀ {ss : List Share}, (∀ s, s ∈ ss → Few s.held) →
    Few fun v => ∃ s, s ∈ ss ∧ s.held v
  | [], _ => ⟨[], fun _ ⟨_, h, _⟩ => by cases h⟩
  | s :: ss, h => ((h s (by simp)).or (few_held (ss := ss) fun u hu => h u (by simp [hu]))).mono
      fun v ⟨u, hu, hv⟩ => by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact .inl hv
        · exact .inr ⟨u, hu, hv⟩

/-- **Where sums come to less than what they are at these values, another value makes them less.** -/
theorem another_less {ss : List Share} {ts : List SVal} (hf : ∀ s, s ∈ ss → Few s.held)
    (h : total ss < apart (entry ss) [] ts) : ∃ v, v ∉ ts ∧ entry ss v < 0 := by
  obtain ⟨xs, hn, hx⟩ := ((few_held hf).or (Q := fun v => v ∈ ts) ⟨ts, fun _ h => h⟩).enumerates
  rw [total_eq hn fun s hs v hv => (hx v).1 (.inl ⟨s, hs, hv⟩)] at h
  refine Classical.byContradiction fun g => Int.not_le.2 h ?_
  exact apart_le _ ts [] xs hn (fun t ht => .inl ((hx t).1 (.inr ht))) (fun _ _ => nofun)
    fun x _ ht => Int.not_lt.1 fun g' => g ⟨x, ht, g'⟩

theorem held_of_entry {v : SVal} : ∀ {ss : List Share}, entry ss v < 0 → ∃ s, s ∈ ss ∧ s.held v
  | [], h => absurd h (by simp [entry])
  | s :: ss, h => by
      by_cases hs : s.held v
      · exact ⟨s, by simp, hs⟩
      · have : entry (s :: ss) v = entry ss v := by simp [entry, hs]
        obtain ⟨u, hu, hv⟩ := held_of_entry (this ▸ h)
        exact ⟨u, by simp [hu], hv⟩

/-! ## In a graph -/

/-- A sum over the values of a sort, with its variable at the outermost level. -/
structure Sum (W : Work) (s : Srt) where
  times : Int
  part : Nat
  pool : String
  cond : Nat
  amount : Nat
  node : W.graph.nodes[part]? = some (.fold .sum 0 s pool cond amount)
  few : W.few 0 cond = true

variable {W : Work} {s : Srt} {I : Interp} {ρ : Asn}

def sumTm : List Tm → Tm := List.foldr (.op2 .add) (.int 0)

namespace Sum

noncomputable def share (I : Interp) (ρ : Asn) (x : Sum W s) : Share where
  times := x.times
  held v := v.Has s ∧ (W.graph.worth I x.cond (ρ.set 0 v)).toBool = true
  amount v := (W.graph.worth I x.amount (ρ.set 0 v)).toInt

def entryTm (xs : List (Sum W s)) : Tm := sumTm <| xs.map fun x =>
  .op2 .mul (.int x.times) (.op3 .ite (.part x.cond) (.part x.amount) (.int 0))

def totalTm (xs : List (Sum W s)) : Tm := sumTm <| xs.map fun x =>
  .op2 .mul (.int x.times) (.part x.part)

theorem share_set (x : Sum W s) (v : SVal) : x.share I (ρ.set 0 v) = x.share I ρ := by
  simp only [share, Asn.set_set]

theorem lt (x : Sum W s) : x.part < W.graph.size ∧ x.cond < W.graph.size ∧ x.amount < W.graph.size :=
  have h := Graph.lt_of_node x.node
  ⟨h, Nat.lt_trans (W.graph.below _ _ x.node _ (by simp [Node.kids])) h,
    Nat.lt_trans (W.graph.below _ _ x.node _ (by simp [Node.kids])) h⟩

theorem entry_worth {d : Nat → Worth} (hd : ∀ i, i < W.graph.size → d i = W.graph.worth I i)
    {v : SVal} (hv : v.Has s) : ∀ xs : List (Sum W s),
    (entryTm xs).worth d (ρ.set 0 v) = .num (entry (xs.map (share I ρ)) v)
  | [] => rfl
  | x :: xs => by
      have ih := entry_worth hd hv xs
      simp only [entryTm, sumTm, List.map_cons, List.foldr_cons] at ih ⊢
      rw [Tm.worth, ih]
      simp only [Tm.worth, sop, entry, List.map_cons, List.sum_cons, share, hv, true_and, toInt_num,
        hd _ x.lt.2.1, hd _ x.lt.2.2]
      split <;> rfl

theorem total_worth {d : Nat → Worth} (hd : ∀ i, i < W.graph.size → d i = W.graph.worth I i) :
    ∀ xs : List (Sum W s), (totalTm xs).worth d ρ = .num (total (xs.map (share I ρ)))
  | [] => rfl
  | x :: xs => by
      have ih := total_worth hd xs
      simp only [totalTm, sumTm, List.map_cons, List.foldr_cons] at ih ⊢
      rw [Tm.worth, ih]
      simp only [Tm.worth, hd _ x.lt.1, Graph.worth_node x.node]; rfl

theorem few_share (x : Sum W s) : Few (x.share I ρ).held :=
  Work.few_says x.lt.2.1 x.few s ρ

end Sum

/-- The value is one of these. -/
def amongTm (t : Nat) : Nat → List Nat → Tm
  | u, [] => .op2 .eq (.part t) (.part u)
  | u, v :: us => .op2 .or (.op2 .eq (.part t) (.part u)) (amongTm t v us)

/-- What the values add that are not seen yet, each with what it adds. -/
def apartTm : List Nat → List (Nat × Nat) → Tm
  | _, [] => .int 0
  | [], (t, r) :: ts => .op2 .add (.part r) (apartTm [t] ts)
  | u :: us, (t, r) :: ts =>
      .op2 .add (.op3 .ite (amongTm t u us) (.int 0) (.part r)) (apartTm (t :: u :: us) ts)

theorem among_worth {d : Nat → Worth} {t : Nat} : ∀ {us : List Nat} {u : Nat},
    ((amongTm t u us).worth d ρ).toBool = true ↔ d t ρ ∈ (u :: us).map (d · ρ)
  | [], u => by simp [amongTm, Tm.worth, sop, toBool_tf, SVal.eqv_iff]
  | v :: us, u => by
      rw [amongTm, Tm.worth, sop, toBool_tf, Bool.or_eq_true, among_worth, List.map_cons (a := u),
        List.mem_cons (a := d t ρ) (b := d u ρ)]
      simp only [Tm.worth, sop, toBool_tf, SVal.eqv_iff]

theorem apart_worth {d : Nat → Worth} {f : SVal → Int} : ∀ {ts : List (Nat × Nat)} {seen : List Nat},
    (∀ t, t ∈ ts → d t.2 ρ = .num (f (d t.1 ρ))) →
    (apartTm seen ts).worth d ρ = .num (apart f (seen.map (d · ρ)) (ts.map fun t => d t.1 ρ))
  | [], [], _ | [], _ :: _, _ => rfl
  | (t, r) :: ts, [], h => by
      have hr := h (t, r) (by simp)
      rw [apartTm, Tm.worth, apart_worth fun u hu => h u (by simp [hu])]
      simp only [Tm.worth, hr, sop, SVal.toInt, List.map_cons, List.map_nil, apart, List.not_mem_nil,
        ite_false]
  | (t, r) :: ts, u :: us, h => by
      have hr := h (t, r) (by simp)
      rw [apartTm, Tm.worth, apart_worth fun u hu => h u (by simp [hu])]
      simp only [Tm.worth, sop, among_worth, List.map_cons, apart, hr]
      split <;> rfl

namespace Work

/-- What part `k`, which reads the outermost variable, is at each of these parts. -/
noncomputable def _root_.Tazuna.Smt.Graph.atEach (G : Graph) (k : Nat) (ts : List Nat) (I : Interp)
    (ρ : Asn) : List SVal := ts.map fun t => G.worth I k (ρ.set 0 (G.worth I t ρ))

def atEach (W : Work) (k : Nat) (hk : k < W.graph.size) : (ts : List Nat) →
    (∀ t, t ∈ ts → t < W.graph.size) → Option (Put W.graph (W.graph.atEach k ts))
  | [], _ => some ⟨W.graph, .refl _, [], nofun, fun _ _ => rfl⟩
  | t :: ts, h => do
      let x ← W.at1 0 0 t k
      let y ← (W.onto x.ext).atEach k (x.ext.size hk) ts fun u hu => x.ext.size (h u (by simp [hu]))
      return ⟨y.graph, x.ext.trans y.ext, x.place :: y.places, fun i hi => by
          rcases List.mem_cons.1 hi with rfl | hi
          · exact y.ext.size x.lt
          · exact y.lt i hi, fun I ρ => by
          have hy := y.worth I ρ
          simp only [Graph.worths, Graph.atEach, List.map_cons, Work.onto] at hy ⊢
          rw [hy, show y.graph.worth I x.place = x.graph.worth I x.place from y.ext.worth x.lt, x.worth]
          congr 1
          exact List.map_congr_left fun u hu => by
            rw [x.ext.worth hk, x.ext.worth (h u (by simp [hu]))]⟩
  termination_by ts => ts.length

def sum? (W : Work) (s : Srt) (x : Int × Nat) : Option (Sum W s) :=
  match h : W.graph.nodes[x.2]? with
  | some (.fold .sum 0 u p c a) =>
      if hs : u = s ∧ W.few 0 c = true then some ⟨x.1, x.2, p, c, a, hs.1 ▸ h, hs.2⟩ else none
  | _ => none

/-- What another value is that makes the sums less: none of these, and it adds less than nothing. -/
def otherTm (s : Srt) (k : Nat) : List Nat → Tm
  | [] => .op2 .lt (.part k) (.int 0)
  | t :: ts => tmAnd (.op1 .not (.op2 .eq (.bnd 0 s) (.part t))) (otherTm s k ts)

theorem other_worth {d : Nat → Worth} {k : Nat} {n : Int} (hk : d k ρ = .num n) :
    ∀ {ts : List Nat}, ((otherTm s k ts).worth d ρ).toBool = true ↔
      ρ 0 ∉ ts.map (d · ρ) ∧ n < 0
  | [] => by simp [otherTm, Tm.worth, sop, hk, toBool_tf]
  | t :: ts => by
      rw [otherTm, Tm.worth, and_iff, other_worth hk]
      simp [Tm.worth, sop, toBool_tf, ← Bool.not_eq_true, SVal.eqv_iff, and_assoc]

private theorem of_zip {g h : Nat → SVal} : ∀ {ts rs : List Nat}, rs.map g = ts.map h →
    (ts.zip rs).map Prod.fst = ts ∧ ∀ t, t ∈ ts.zip rs → g t.2 = h t.1
  | [], [], _ => ⟨rfl, nofun⟩
  | [], _ :: _, e | _ :: _, [], e => by simp at e
  | t :: ts, r :: rs, e => by
      simp only [List.map_cons, List.cons.injEq] at e
      have ih := of_zip e.2
      refine ⟨by simp [ih.1], fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact e.1
      · exact ih.2 u hu

/-- Of what is said where a condition holds, the condition. -/
private def condition {G : Graph} (f : Fact G) : List Nat := match f.graph.nodes[f.place]? with
  | some (.app .imp [x, _]) => [x]
  | _ => []

def differPick (W : Work) (sums : List (Int × Nat)) (ts : List Nat) : Option (Fact W.graph) := do
  let (_, i) ← sums.head?
  let .fold _ _ s pool _ _ ← W.graph.nodes[i]? | none
  let xs ← sums.mapM (W.sum? s)
  if ht : ∀ t, t ∈ ts → W.closed t ∧ (W.infos.look t).srt = some s then
    if hf : (Sum.entryTm xs).fits W.graph.size = true then
      let k := W.graph.tm (Sum.entryTm xs) hf
      let r ← (W.onto k.ext).atEach k.place k.lt ts fun t h => k.ext.size (ht t h).1.1
      let V := W.onto (k.ext.trans r.ext)
      let other := otherTm s k.place ts
      let less := Tm.op2 .lt (Sum.totalTm xs) (apartTm [] (ts.zip r.places))
      (V.sayThat other (tmImp less other) 0 s pool fun I ρ => imp_iff.2 fun h => by
        have ext := k.ext.trans r.ext
        have hd : ∀ i, i < W.graph.size → V.graph.worth I i = W.graph.worth I i := fun i hi =>
          ext.worth hi
        have hk : V.graph.worth I k.place = k.graph.worth I k.place := r.ext.worth k.lt
        have val : ∀ (ρ : Asn) (v : SVal), v.Has s → V.graph.worth I k.place (ρ.set 0 v) =
            .num (entry (xs.map (Sum.share I ρ)) v) := fun ρ v hv => by
          rw [hk, k.worth]; exact Sum.entry_worth (fun _ _ => rfl) hv xs
        have shares : ∀ (ρ : Asn) (v : SVal), xs.map (Sum.share I (ρ.set 0 v)) =
            xs.map (Sum.share I ρ) := fun ρ v => List.map_congr_left fun x _ => x.share_set v
        have fixed : ∀ (ρ ρ' : Asn), ts.map (fun t => V.graph.worth I t ρ) =
            ts.map fun t => V.graph.worth I t ρ' := fun ρ ρ' => List.map_congr_left fun t h => by
          rw [hd t (ht t h).1.1]; exact (ht t h).1.any ρ'
        generalize hρ : ρ.set 0 _ = ρ' at h
        have hz := of_zip (h := fun t => V.graph.worth I k.place (ρ'.set 0 (V.graph.worth I t ρ')))
          (g := fun j => V.graph.worth I j ρ') ((r.worth I ρ').trans <| List.map_congr_left fun t h => by
            show k.graph.worth I k.place (ρ'.set 0 (k.graph.worth I t ρ')) = _
            rw [hk, hd t (ht t h).1.1, k.ext.worth (ht t h).1.1])
        have ha := apart_worth (d := V.graph.worth I) (ρ := ρ') (seen := [])
          (f := entry (xs.map (Sum.share I ρ'))) (ts := ts.zip r.places) fun t h => by
            have hm : t.1 ∈ ts := (List.of_mem_zip h).1
            refine (hz.2 t h).trans (val ρ' _ ?_)
            rw [hd _ (ht _ hm).1.1]; exact (ht _ hm).1.has (ht _ hm).2
        rw [Tm.worth, ha, Sum.total_worth hd] at h
        have hv : (ts.zip r.places).map (fun t => V.graph.worth I t.1 ρ') =
            ts.map fun t => V.graph.worth I t ρ' :=
          (List.map_map (g := fun t => V.graph.worth I t ρ')).symm.trans (congrArg _ hz.1)
        obtain ⟨v, hn, hlt⟩ := another_less (fun u hu => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 hu; exact x.few_share) (hv ▸ of_decide_eq_true h)
        obtain ⟨u, hu, hs⟩ := held_of_entry hlt
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 hu
        have hs : v.Has s := hs.1
        have e' : xs.map (Sum.share I ρ') = xs.map (Sum.share I ρ) := by rw [← hρ, shares]
        rw [← hρ]
        refine that_spec (P := fun v => (other.worth (V.graph.worth I) (ρ.set 0 v)).toBool = true)
          ⟨v, hs, (other_worth (val ρ v hs)).2 ⟨?_, e' ▸ hlt⟩⟩
        rw [Asn.set_self, fixed _ ρ']; exact hn).map fun f => { f.before (k.ext.trans r.ext) with parts := condition f }
    else none
  else none

end Work

end Tazuna.Smt
