import Tazuna.Smt.Put

/-! What a pick says. A search picks a binder and a value, and each kind of pick adds one formula that
is true in every reading, whatever is picked. So a wrong pick costs time and never an answer; one
that does not fit adds nothing. -/

namespace Tazuna.Smt

/-- A binder and a value are named by where they stand in the graph the picks before this made. -/
inductive Pick where
  /-- What the binder says of its body, said at this value. -/
  | at (binder value : Nat)
  /-- The binder is reached: a value that breaks an `all`, that makes an `ex` true, or that has the
  least key. -/
  | reached (binder : Nat)
  /-- The binder under the name of the outermost level: two that say the same become one. -/
  | outermost (binder : Nat)
  /-- Where these sums, each so many times, come to less than what they are at these values alone, some
  other value makes them less. It is what adding, removing and changing an entry does to a sum. -/
  | differ (sums : List (Int × Nat)) (values : List Nat)
  /-- The indexes from zero up to this number are as many as it says. -/
  | count (upTo : Nat)
  /-- A sum over whole numbers is the same with every number moved by one. -/
  | shift (sum : Nat)
  /-- The sum of an inner sum over the values of an outer one is the same summed the other way round. -/
  | swap (outer inner : Nat)
  deriving DecidableEq

/-- A formula put into a graph, true in every reading. -/
structure Fact (G : Graph) where
  graph : Graph
  ext : G.Ext graph
  place : Nat
  lt : place < graph.size
  holds : ∀ I ρ, (graph.worth I place ρ).toBool = true
  /-- The parts that it is about, for who goes on from it: of `outermost`, `count` and `shift` what the part picked is
  equal to, of `swap` the two sums, of `differ` the condition that the sums come to less. -/
  parts : List Nat := []

def Fact.before {G H : Graph} (f : Fact H) (h : G.Ext H) : Fact G :=
  ⟨f.graph, h.trans f.ext, f.place, f.lt, f.holds, f.parts⟩

/-! ## Finitely many values -/

theorem Few.enumerates {P : SVal → Prop} (h : Few P) : ∃ xs, Enumerates P xs := by
  obtain ⟨xs, hx⟩ := h
  induction xs generalizing P with
  | nil => exact ⟨[], List.nodup_nil, fun v => ⟨hx v, nofun⟩⟩
  | cons x xs ih =>
    obtain ⟨ys, hn, hy⟩ := ih (P := fun v => P v ∧ v ≠ x) fun v hv =>
      (List.mem_cons.1 (hx v hv.1)).resolve_left hv.2
    by_cases h : P x
    · refine ⟨x :: ys, List.nodup_cons.2 ⟨fun hm => ((hy x).2 hm).2 rfl, hn⟩, fun v => ?_⟩
      rw [List.mem_cons, ← hy]
      by_cases hv : v = x
      · simp [hv, h]
      · simp [hv]
    · refine ⟨ys, hn, fun v => ?_⟩
      rw [← hy]
      exact ⟨fun hv => ⟨hv, fun he => h (he ▸ hv)⟩, (·.1)⟩

theorem exists_least {P : SVal → Prop} {k : SVal → Int} (h : Few P) (he : ∃ v, P v) :
    ∃ m, (∃ v, P v ∧ k v = m) ∧ ∀ v, P v → m ≤ k v := by
  obtain ⟨xs, hx⟩ := h
  induction xs generalizing P with
  | nil => obtain ⟨v, hv⟩ := he; cases hx v hv
  | cons x xs ih =>
    by_cases hr : ∃ v, P v ∧ v ≠ x
    · obtain ⟨m, ⟨u, hu, hk⟩, hm⟩ := ih (P := fun v => P v ∧ v ≠ x) hr fun v hv =>
        (List.mem_cons.1 (hx v hv.1)).resolve_left hv.2
      by_cases hp : P x ∧ k x < m
      · refine ⟨k x, ⟨x, hp.1, rfl⟩, fun v hv => ?_⟩
        by_cases h : v = x
        · rw [h]; exact Int.le_refl _
        · have := hm v ⟨hv, h⟩; omega
      · refine ⟨m, ⟨u, hu.1, hk⟩, fun v hv => ?_⟩
        by_cases h : v = x
        · subst h; have : ¬ k v < m := fun g => hp ⟨hv, g⟩; omega
        · exact hm v ⟨hv, h⟩
    · obtain ⟨v, hv⟩ := he
      have only : ∀ v, P v → v = x := fun v hv => Classical.byContradiction fun h => hr ⟨v, hv, h⟩
      exact ⟨k x, ⟨v, hv, by rw [only v hv]⟩, fun v hv => by rw [only v hv]; exact Int.le_refl _⟩

theorem toInt_num (n : Int) : (SVal.num n).toInt = n := rfl

theorem toBool_tf (b : Bool) : (SVal.tf b).toBool = b := rfl

theorem imp_iff {x y : SVal} :
    (sop .imp [x, y]).toBool = true ↔ (x.toBool = true → y.toBool = true) := by
  simp only [sop, toBool_tf]; cases x.toBool <;> simp

theorem and_iff {x y : SVal} :
    (sop .and [x, y]).toBool = true ↔ x.toBool = true ∧ y.toBool = true := by
  simp only [sop, toBool_tf, Bool.and_eq_true]

abbrev tmImp : Tm → Tm → Tm := .op2 .imp
abbrev tmAnd : Tm → Tm → Tm := .op2 .and

namespace Work

variable {W : Work} {I : Interp} {ρ : Asn}

/-- The condition holds for few values of the variable of level `l`, whatever the others hold. -/
def few (W : Work) (l c : Nat) : Bool := match (W.infos.look c).ties with
  | none => true
  | some ts => ts.any fun t => t.level == l && t.given.isEmpty

theorem few_says {l c : Nat} (hc : c < W.graph.size) (h : W.few l c = true) (s : Srt) (ρ : Asn) :
    Few fun v => v.Has s ∧ (W.graph.worth I c (ρ.set l v)).toBool = true := by
  have hs := W.infos.look_says hc I
  unfold few at h
  split at h
  · rename_i hn; exact ⟨[], fun v hv => by have := hv.2; rw [hs.never hn] at this; cases this⟩
  · rename_i ts ht
    obtain ⟨t, hm, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact (hs.ties ts ht t hm ρ).mono fun v hv =>
      ⟨ρ.set l v, by rw [h.2]; exact nofun, by rw [h.1, Asn.set_self], hv.2⟩

/-- A term over the variable of level `l`, said at part `t`. -/
def say (W : Work) (e : Tm) (l t : Nat) (h : t < W.graph.size → ∀ (I : Interp) (ρ : Asn),
    (e.worth (W.graph.worth I) (ρ.set l (W.graph.worth I t ρ))).toBool = true) :
    Option (Fact W.graph) :=
  if hf : e.fits W.graph.size = true ∧ t < W.graph.size then
    let x := W.graph.tm e hf.1
    ((W.onto x.ext).at1 l 0 t x.place).map fun r =>
      ⟨r.graph, x.ext.trans r.ext, r.place, r.lt, fun I ρ => by
        rw [r.worth]
        show (x.graph.worth I x.place (ρ.set l (x.graph.worth I t ρ))).toBool = true
        rw [x.worth, x.ext.worth hf.2]; exact h hf.2 I ρ, []⟩
  else none

/-- A term said at the value another term holds for, where it holds for one. -/
def sayThat (W : Work) (hit e : Tm) (l : Nat) (s : Srt) (p : String)
    (h : ∀ (I : Interp) (ρ : Asn), (e.worth (W.graph.worth I) (ρ.set l (thatOver s fun v =>
      v.Has s ∧ (hit.worth (W.graph.worth I) (ρ.set l v)).toBool = true))).toBool = true) :
    Option (Fact W.graph) :=
  if hf : hit.fits W.graph.size = true ∧ e.fits W.graph.size = true then
    let w := W.graph.tm (.quant .that l s p hit) hf.1
    ((W.onto w.ext).say e l w.place fun _ I ρ => by
      show (e.worth (w.graph.worth I) (ρ.set l (w.graph.worth I w.place ρ))).toBool = true
      rw [w.ext.tm hf.2, w.worth]; exact h I ρ).map (·.before w.ext)
  else none

/-! ## One binder -/

section

variable {i l b c a : Nat} {s : Srt} {p : String}

theorem all_iff (hn : W.graph.nodes[i]? = some (.quant .all l s p b)) :
    (W.graph.worth I i ρ).toBool = true ↔
      ∀ v : SVal, v.Has s → (W.graph.worth I b (ρ.set l v)).toBool = true := by
  rw [Graph.worth_node hn]; exact toBool_boolVal

theorem ex_iff (hn : W.graph.nodes[i]? = some (.quant .ex l s p b)) :
    (W.graph.worth I i ρ).toBool = true ↔
      ∃ v : SVal, v.Has s ∧ (W.graph.worth I b (ρ.set l v)).toBool = true := by
  rw [Graph.worth_node hn]; exact toBool_boolVal

/-- The value a `that` stands for. -/
theorem that_spec {P : SVal → Prop} (h : ∃ v : SVal, v.Has s ∧ P v) :
    P (thatOver s fun v => v.Has s ∧ P v) := (thatOver_spec h).2

/-- What the least is where there is one. -/
theorem least_spec (hn : W.graph.nodes[i]? = some (.fold .least l s p c a)) (hc : c < W.graph.size)
    (hf : W.few l c = true)
    (he : ∃ v : SVal, v.Has s ∧ (W.graph.worth I c (ρ.set l v)).toBool = true) :
    (∃ v : SVal, v.Has s ∧ (W.graph.worth I c (ρ.set l v)).toBool = true ∧
      (W.graph.worth I a (ρ.set l v)).toInt = (W.graph.worth I i ρ).toInt) ∧
    ∀ v : SVal, v.Has s → (W.graph.worth I c (ρ.set l v)).toBool = true →
      (W.graph.worth I i ρ).toInt ≤ (W.graph.worth I a (ρ.set l v)).toInt := by
  obtain ⟨m, hm⟩ := exists_least (k := fun v => (W.graph.worth I a (ρ.set l v)).toInt)
    (few_says (I := I) hc hf s ρ) he
  have : (W.graph.worth I i ρ).toInt = m := by
    rw [Graph.worth_node hn]; exact leastOver_eq hm
  rw [this]
  exact ⟨hm.1.imp fun v h => ⟨h.1.1, h.1.2, h.2⟩, fun v h₁ h₂ => hm.2 v ⟨h₁, h₂⟩⟩

/-- A fold and a quantifier read nothing of the variable they bind. -/
theorem least_set (hn : W.graph.nodes[i]? = some (.fold .least l s p c a)) (v : SVal) :
    W.graph.worth I i (ρ.set l v) = W.graph.worth I i ρ := by
  simp only [Graph.worth_node hn, Node.worth, Asn.set_set]

end

/-- The binder at a value of its sort. -/
def atPick (W : Work) (i t : Nat) : Option (Fact W.graph) :=
  match hn : W.graph.nodes[i]? with
  | some (.quant q l s p b) =>
      if ht : W.closed t ∧ (W.infos.look t).srt = some s then
        match q with
        | .all => W.say (tmImp (.part i) (.part b)) l t fun _ I ρ => imp_iff.2 fun h => by
            have := (all_iff hn).1 h _ (ht.1.has (I := I) (ρ := ρ) ht.2)
            rwa [Asn.set_set] at this
        | .ex => W.say (tmImp (.part b) (.part i)) l t fun _ I ρ => imp_iff.2 fun h =>
            (ex_iff hn).2 ⟨_, ht.1.has (I := I) (ρ := ρ) ht.2, by rw [Asn.set_set]; exact h⟩
        | .that =>
            (W.at1 l 0 i b).bind fun r =>
              let V := W.onto r.ext
              if hb : b < W.graph.size then
                (V.say (tmImp (.part b) (.part r.place)) l t fun hV I ρ => imp_iff.2 fun h => by
                  have ht' : V.graph.worth I t = W.graph.worth I t := r.ext.worth ht.1.1
                  have hb' : V.graph.worth I b = W.graph.worth I b := r.ext.worth hb
                  simp only [Tm.worth, ht', hb'] at h ⊢
                  show (r.graph.worth I r.place _).toBool = true
                  rw [r.worth, Graph.worth_node hn, Asn.set_set]
                  have : ∀ ρ', (Node.quant .that l s p b).worth I (W.graph.worth I) ρ' =
                    thatOver s fun v => v.Has s ∧ (W.graph.worth I b (ρ'.set l v)).toBool = true :=
                    fun _ => rfl
                  rw [this]
                  simp only [Asn.set_set]
                  exact that_spec (P := fun v => (W.graph.worth I b (ρ.set l v)).toBool = true)
                    ⟨_, ht.1.has (I := I) (ρ := ρ) ht.2, h⟩).map (·.before r.ext)
              else none
      else none
  | some (.fold .least l s p c a) =>
      if h : (W.closed t ∧ (W.infos.look t).srt = some s) ∧ c < W.graph.size ∧ W.few l c = true then
        W.say (tmImp (.part c) (.op2 .le (.part i) (.part a))) l t fun _ I ρ => imp_iff.2 fun g => by
          have ht := h.1.1.has (I := I) (ρ := ρ) h.1.2
          refine decide_eq_true ?_
          rw [Tm.worth, least_set hn]
          exact (least_spec hn h.2.1 h.2.2 ⟨_, ht, g⟩).2 _ ht g
      else none
  | _ => none

/-- The value that shows what the binder says of its body. -/
def reachedPick (W : Work) (i : Nat) : Option (Fact W.graph) :=
  match hn : W.graph.nodes[i]? with
  | some (.quant q l s p b) =>
      match q with
      | .all => W.sayThat (.op1 .not (.part b)) (tmImp (.part b) (.part i)) l s p
          fun I ρ => imp_iff.2 fun h => (all_iff hn).2 fun v hv => by
            rw [Asn.set_set]
            refine Classical.byContradiction fun g => ?_
            have := that_spec (P := fun v => ((Tm.op1 .not (.part b)).worth (W.graph.worth I)
              (ρ.set l v)).toBool = true) ⟨v, hv, by simpa [Tm.worth, sop, toBool_tf] using g⟩
            rw [Tm.worth, sop, toBool_tf] at this
            rw [Tm.worth] at h this
            rw [h] at this; cases this
      | .ex => W.sayThat (.part b) (tmImp (.part i) (.part b)) l s p
          fun I ρ => imp_iff.2 fun h => by
            obtain ⟨v, hv, h⟩ := (ex_iff hn).1 h
            rw [Asn.set_set] at h
            exact that_spec (P := fun v => (W.graph.worth I b (ρ.set l v)).toBool = true) ⟨v, hv, h⟩
      | .that => none
  | some (.fold .least l s p c a) =>
      if hf : c < W.graph.size ∧ W.few l c = true then
        let hit := tmAnd (.part c) (.op2 .le (.part a) (.part i))
        W.sayThat hit (.op3 .ite (.quant .ex l s p (.part c)) hit (.op2 .eq (.part i) (.int 0))) l s p
          fun I ρ => by
            simp only [hit, Tm.worth, sop, toBool_tf, least_set hn, Asn.set_set, Quant.over]
            split
            · rename_i h
              obtain ⟨v, hv, h₁, h₂⟩ := (least_spec hn hf.1 hf.2 (toBool_boolVal.1 h)).1
              exact that_spec (P := fun v => ((W.graph.worth I c (ρ.set l v)).toBool && decide
                ((W.graph.worth I a (ρ.set l v)).toInt ≤ (W.graph.worth I i ρ).toInt)) = true)
                ⟨v, hv, by rw [h₁, h₂]; simp⟩
            · rename_i h
              rw [toBool_tf, SVal.eqv_iff, Graph.worth_node hn]
              refine congrArg SVal.num (dite_eq_right fun ⟨_, ⟨v, hv, _⟩, _⟩ => h ?_)
              exact toBool_boolVal.2 ⟨v, hv⟩
      else none
  | _ => none

/-- These parts with the variable of level `l` at the outermost level. -/
def outer (W : Work) (l : Nat) (s : Srt) (is : List Nat) :
    Option (Put W.graph fun I ρ => W.graph.worths is I (ρ.set l (ρ 0))) :=
  if h : ∀ i, i ∈ is → i < W.graph.size then
    let v := W.graph.tm (.bnd 0 s) rfl
    ((W.onto v.ext).at_ l 1 v.place is).map fun r =>
      ⟨r.graph, v.ext.trans r.ext, r.places, r.lt, fun I ρ => (r.worth I ρ).trans <|
        List.map_congr_left fun i hi => by
          show v.graph.worth I i (ρ.set l (v.graph.worth I v.place ρ)) = _
          rw [v.worth, v.ext.worth (h i hi), Tm.worth]⟩
  else none

/-- Two parts that say the same. -/
def sameAs (W : Work) {G : Graph} (h : W.graph.Ext G) (i : Nat) (hi : i < W.graph.size) (m : Node)
    (hk : ∀ j, j ∈ m.kids → j < G.size)
    (hm : ∀ I ρ, m.worth I (G.worth I) ρ = W.graph.worth I i ρ) : Fact W.graph :=
  let x := G.put m hk
  let e := x.graph.put (.app .eq [i, x.place]) (by simp [Node.kids, x.lt, x.ext.size (h.size hi)])
  ⟨e.graph, (h.trans x.ext).trans e.ext, e.place, e.lt, fun I ρ => by
    rw [e.worth]
    simp only [Node.worth, List.map_cons, List.map_nil, sop, toBool_tf, SVal.eqv_iff]
    rw [(h.trans x.ext).worth hi, x.worth, hm], [x.place]⟩

/-- The binder with its variable at the outermost level. -/
def outermostPick (W : Work) (i : Nat) : Option (Fact W.graph) :=
  match hn : W.graph.nodes[i]? with
  | some (.quant q l s p b) =>
      if hb : W.only l b then (W.outer l s [b]).bind fun r => match hr : r.places with
        | [b'] => some <| W.sameAs r.ext i (Graph.lt_of_node hn) (.quant q 0 s p b')
            (by rw [Node.kids, ← hr]; exact r.lt) fun I ρ => by
              have h := fun v => r.worth I (ρ.set 0 v)
              simp only [hr, Graph.worths, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
              have := fun v => hb.any (I := I) (ρ := (ρ.set 0 v).set l v) (ρ' := ρ.set l v)
                (by simp [Asn.set_self])
              simp only [Asn.set_self] at h
              rw [Graph.worth_node hn]; simp only [Node.worth, h, this]
        | _ => none
      else none
  | some (.fold g l s p c a) =>
      if hb : W.only l c ∧ W.only l a then (W.outer l s [c, a]).bind fun r => match hr : r.places with
        | [c', a'] => some <| W.sameAs r.ext i (Graph.lt_of_node hn) (.fold g 0 s p c' a')
            (by rw [Node.kids, ← hr]; exact r.lt) fun I ρ => by
              have h := fun v => r.worth I (ρ.set 0 v)
              simp only [hr, Graph.worths, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
              have h₁ := fun v => hb.1.any (I := I) (ρ := (ρ.set 0 v).set l v) (ρ' := ρ.set l v)
                (by simp [Asn.set_self])
              have h₂ := fun v => hb.2.any (I := I) (ρ := (ρ.set 0 v).set l v) (ρ' := ρ.set l v)
                (by simp [Asn.set_self])
              simp only [Asn.set_self] at h
              rw [Graph.worth_node hn]; simp only [Node.worth, h, h₁, h₂]
        | _ => none
      else none
  | _ => none

end Work

end Tazuna.Smt
