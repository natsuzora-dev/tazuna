import Tazuna.Smt.Info

/-! Parts put into a graph: a term over parts that are there, and what a binder says at one value. -/

namespace Tazuna.Smt

/-- What each of these parts says. -/
noncomputable def Graph.worths (G : Graph) (is : List Nat) (I : Interp) (ρ : Asn) : List SVal :=
  is.map fun i => G.worth I i ρ

/-- A graph that holds these parts too, each worth what `w` says. -/
structure Put (G : Graph) (w : Interp → Asn → List SVal) where
  graph : Graph
  ext : G.Ext graph
  places : List Nat
  lt : ∀ i, i ∈ places → i < graph.size
  worth : ∀ I ρ, graph.worths places I ρ = w I ρ

/-- The same for one part. -/
structure Put1 (G : Graph) (w : Interp → Worth) where
  graph : Graph
  ext : G.Ext graph
  place : Nat
  lt : place < graph.size
  worth : ∀ I ρ, graph.worth I place ρ = w I ρ

variable {G : Graph}

/-! ## A term over parts -/

inductive Tm where
  | part (i : Nat)
  | int (n : Int)
  | bnd (level : Nat) (s : Srt)
  | op1 (o : SOp Alts) (a : Tm)
  | op2 (o : SOp Alts) (a b : Tm)
  | op3 (o : SOp Alts) (a b c : Tm)
  | quant (q : Quant) (level : Nat) (s : Srt) (pool : String) (body : Tm)

namespace Tm

/-- Every part it names is there. -/
def fits (n : Nat) : Tm → Bool
  | part i => i < n
  | int _ | bnd .. => true
  | op1 _ a | quant _ _ _ _ a => a.fits n
  | op2 _ a b => a.fits n && b.fits n
  | op3 _ a b c => a.fits n && b.fits n && c.fits n

noncomputable def worth (d : Nat → Worth) : Tm → Worth
  | part i, ρ => d i ρ
  | int n, _ => .num n
  | bnd l _, ρ => ρ l
  | op1 o a, ρ => sop o [a.worth d ρ]
  | op2 o a b, ρ => sop o [a.worth d ρ, b.worth d ρ]
  | op3 o a b c, ρ => sop o [a.worth d ρ, b.worth d ρ, c.worth d ρ]
  | quant q l s _ a, ρ => q.over s fun v => (a.worth d (ρ.set l v)).toBool = true

theorem fits_mono {m n : Nat} (h : m ≤ n) : ∀ {e : Tm}, e.fits m = true → e.fits n = true
  | part _, g => by simp only [fits, decide_eq_true_iff] at g ⊢; omega
  | int _, _ | bnd .., _ => rfl
  | op1 _ a, g | quant _ _ _ _ a, g => fits_mono (e := a) h g
  | op2 _ a b, g => by
      simp only [fits, Bool.and_eq_true] at g ⊢; exact ⟨fits_mono h g.1, fits_mono h g.2⟩
  | op3 _ a b c, g => by
      simp only [fits, Bool.and_eq_true] at g ⊢
      exact ⟨⟨fits_mono h g.1.1, fits_mono h g.1.2⟩, fits_mono h g.2⟩

theorem worth_congr {d d' : Nat → Worth} {n : Nat} (h : ∀ i, i < n → d i = d' i) :
    ∀ {e : Tm}, e.fits n = true → e.worth d = e.worth d'
  | part i, g => by funext ρ; simp only [worth, h i (by simpa [fits] using g)]
  | int _, _ | bnd .., _ => rfl
  | op1 _ a, g => by funext ρ; simp only [worth, worth_congr (e := a) h g]
  | quant _ _ _ _ a, g => by funext ρ; simp only [worth, worth_congr (e := a) h g]
  | op2 _ a b, g => by
      simp only [fits, Bool.and_eq_true] at g
      funext ρ; simp only [worth, worth_congr h g.1, worth_congr h g.2]
  | op3 _ a b c, g => by
      simp only [fits, Bool.and_eq_true] at g
      funext ρ; simp only [worth, worth_congr h g.1.1, worth_congr h g.1.2, worth_congr h g.2]

end Tm

namespace Graph

theorem Ext.le {H : Graph} (h : G.Ext H) : G.size ≤ H.size := by
  cases hs : G.size with
  | zero => omega
  | succ n => have := h.size (i := n) (by omega); omega

theorem Ext.tm {H : Graph} {I : Interp} (h : G.Ext H) {e : Tm} (he : e.fits G.size = true) :
    e.worth (H.worth I) = e.worth (G.worth I) := Tm.worth_congr (fun _ hi => h.worth hi) he

/-- One node over parts that are there. -/
def put (G : Graph) (n : Node) (h : ∀ j, j ∈ n.kids → j < G.size) :
    Put1 G fun I => n.worth I (G.worth I) :=
  let a := G.add n h
  ⟨a.graph, a.ext, a.at_, a.lt, fun _ ρ => congrFun (a.worth h) ρ⟩

/-- A term put into the graph. -/
def tm (G : Graph) : (e : Tm) → e.fits G.size = true → Put1 G fun I => e.worth (G.worth I)
  | .part i, h => ⟨G, .refl G, i, by simpa [Tm.fits] using h, fun _ _ => rfl⟩
  | .int n, _ => G.put (.int n) (by simp [Node.kids])
  | .bnd l s, _ => G.put (.bnd l s) (by simp [Node.kids])
  | .op1 o a, h =>
      let x := G.tm a h
      let r := x.graph.put (.app o [x.place]) (by simp [Node.kids, x.lt])
      ⟨r.graph, x.ext.trans r.ext, r.place, r.lt, fun I ρ => by
        simp [r.worth, Node.worth, x.worth, Tm.worth]⟩
  | .quant q l s p a, h =>
      let x := G.tm a h
      let r := x.graph.put (.quant q l s p x.place) (by simp [Node.kids, x.lt])
      ⟨r.graph, x.ext.trans r.ext, r.place, r.lt, fun I ρ => by
        simp only [r.worth, Node.worth, x.worth, Tm.worth]⟩
  | .op2 o a b, h =>
      have h := Bool.and_eq_true_iff.1 h
      let x := G.tm a h.1
      let y := x.graph.tm b (Tm.fits_mono x.ext.le h.2)
      let r := y.graph.put (.app o [x.place, y.place]) (by simp [Node.kids, y.lt, y.ext.size x.lt])
      ⟨r.graph, (x.ext.trans y.ext).trans r.ext, r.place, r.lt, fun I ρ => by
        simp [r.worth, Node.worth, y.ext.worth x.lt, x.worth, y.worth, x.ext.tm h.2, Tm.worth]⟩
  | .op3 o a b c, h =>
      have h := Bool.and_eq_true_iff.1 h
      have g := Bool.and_eq_true_iff.1 h.1
      let x := G.tm a g.1
      let y := x.graph.tm b (Tm.fits_mono x.ext.le g.2)
      let z := y.graph.tm c (Tm.fits_mono (x.ext.trans y.ext).le h.2)
      let r := z.graph.put (.app o [x.place, y.place, z.place]) (by
        simp [Node.kids, z.lt, z.ext.size y.lt, z.ext.size (y.ext.size x.lt)])
      ⟨r.graph, ((x.ext.trans y.ext).trans z.ext).trans r.ext, r.place, r.lt, fun I ρ => by
        simp [r.worth, Node.worth, z.ext.worth y.lt, z.ext.worth (y.ext.size x.lt),
          y.ext.worth x.lt, x.worth, y.worth, z.worth, x.ext.tm g.2, (x.ext.trans y.ext).tm h.2,
          Tm.worth]⟩

end Graph

/-! ## A binder at one value

The variable of level `l` becomes the part `t`, and the binders inside, which are of deeper levels,
move to stand from level `b` on. Those further out than both stay. A part that reads no variable is what it was, so it is not
looked into; every other is put in once. -/

/-- What the variables of the parts that are looked into hold, given what those of the new ones do. -/
def lift (l b : Nat) (v : SVal) (ρ : Asn) : Asn := fun m =>
  if m = l then v else if l < m then ρ (m - (l + 1) + b) else if m < b then ρ m else default

theorem lift_set {l b k : Nat} {v u : SVal} {ρ : Asn} (h : l < k) :
    (lift l b v ρ).set k u = lift l b v (ρ.set (k - (l + 1) + b) u) := by
  funext m
  simp only [lift, Asn.set]
  by_cases h₁ : m = k
  · subst h₁; simp [h, Nat.ne_of_gt h]
  · by_cases h₂ : m = l
    · simp [h₂, show l ≠ k by omega]
    · by_cases h₃ : l < m
      · simp only [h₁, h₂, h₃, ite_true, ite_false]
        rw [ite_eq_right (by omega)]
      · simp only [h₁, h₂, h₃, ite_false]
        split
        · rw [ite_eq_right (by omega)]
        · rfl

/-- What is put in so far, and what each new part says. -/
structure Memo (G : Graph) (l b t : Nat) where
  graph : Graph
  ext : G.Ext graph
  done : Std.HashMap Nat Nat
  said : ∀ (i j : Nat), done[i]? = some j → j < graph.size ∧
    ∀ I ρ, graph.worth I j ρ = G.worth I i (lift l b (G.worth I t ρ) ρ)

variable {l b t : Nat}

/-- More put in, with these parts among it. -/
structure Memo.Step (m : Memo G l b t) (is : List Nat) where
  memo : Memo G l b t
  ext : m.graph.Ext memo.graph
  places : List Nat
  lt : ∀ j, j ∈ places → j < memo.graph.size
  said : ∀ I ρ, (places.map fun j => memo.graph.worth I j ρ) =
    is.map fun i => G.worth I i (lift l b (G.worth I t ρ) ρ)

structure Memo.Step1 (m : Memo G l b t) (i : Nat) where
  memo : Memo G l b t
  ext : m.graph.Ext memo.graph
  place : Nat
  lt : place < memo.graph.size
  said : ∀ I ρ, memo.graph.worth I place ρ = G.worth I i (lift l b (G.worth I t ρ) ρ)

namespace Memo

def each : (is : List Nat) → ((i : Nat) → i ∈ is → (m : Memo G l b t) → Option (m.Step1 i)) →
    (m : Memo G l b t) → Option (m.Step is)
  | [], _, m => some ⟨m, .refl _, [], nofun, fun _ _ => rfl⟩
  | i :: is, f, m => do
      let x ← f i (List.mem_cons_self ..) m
      let y ← each is (fun j hj => f j (List.mem_cons_of_mem _ hj)) x.memo
      return ⟨y.memo, x.ext.trans y.ext, x.place :: y.places, fun j hj => by
          rcases List.mem_cons.1 hj with rfl | hj
          · exact y.ext.size x.lt
          · exact y.lt j hj, fun I ρ => by
          rw [List.map_cons, List.map_cons, y.said, y.ext.worth x.lt, x.said]⟩

/-- One node more, which is what part `i` becomes. -/
def note (m : Memo G l b t) (i : Nat) (n : Node) (h : ∀ j, j ∈ n.kids → j < m.graph.size)
    (he : ∀ I ρ, n.worth I (m.graph.worth I) ρ = G.worth I i (lift l b (G.worth I t ρ) ρ)) :
    m.Step1 i :=
  let a := m.graph.put n h
  have said : ∀ I ρ, a.graph.worth I a.place ρ = G.worth I i (lift l b (G.worth I t ρ) ρ) :=
    fun I ρ => (a.worth I ρ).trans (he I ρ)
  { memo :=
      { graph := a.graph
        ext := m.ext.trans a.ext
        done := m.done.insert i a.place
        said := fun j k hk => by
          rw [Std.HashMap.getElem?_insert] at hk
          split at hk
          · rename_i hj
            cases hk; cases beq_iff_eq.1 hj
            exact ⟨a.lt, said⟩
          · obtain ⟨h₁, h₂⟩ := m.said j k hk
            exact ⟨a.ext.size h₁, fun I ρ => by rw [a.ext.worth h₁]; exact h₂ I ρ⟩ }
    ext := a.ext
    place := a.place
    lt := a.lt
    said }

def Step.note {m : Memo G l b t} {is : List Nat} (s : m.Step is) (i : Nat) (n : Node)
    (h : ∀ j, j ∈ n.kids → j < s.memo.graph.size)
    (he : ∀ I ρ, n.worth I (s.memo.graph.worth I) ρ = G.worth I i (lift l b (G.worth I t ρ) ρ)) :
    m.Step1 i :=
  let r := s.memo.note i n h he
  ⟨r.memo, s.ext.trans r.ext, r.place, r.lt, r.said⟩

def start (G : Graph) (l b t : Nat) : Memo G l b t := ⟨G, .refl _, ∅, by simp⟩

def Step.put {m : Memo G l b t} {is : List Nat} (r : m.Step is) (h : ∀ i, i ∈ is → ∀ I ρ,
    G.worth I i (Smt.lift l b (G.worth I t ρ) ρ) = G.worth I i (ρ.set l (G.worth I t ρ))) :
    Put G fun I ρ => G.worths is I (ρ.set l (G.worth I t ρ)) :=
  ⟨r.memo.graph, r.memo.ext, r.places, r.lt, fun I ρ => (r.said I ρ).trans <|
    List.map_congr_left fun i hi => h i hi I ρ⟩

/-- What a part becomes. None where a binder that reads the variable stands no deeper than it. -/
def go (s : Infos G G.size) (ht : t < G.size)
    (stay : ∀ k, b ≤ k → ∀ I ρ v, G.worth I t (ρ.set k v) = G.worth I t ρ)
    (i : Nat) (m : Memo G l b t) : Option (m.Step1 i) :=
  match hd : m.done[i]? with
  | some j => some ⟨m, .refl _, j, (m.said i j hd).1, (m.said i j hd).2⟩
  | none =>
    if hf : i < G.size ∧ (s.look i).free = [] then
      some ⟨m, .refl _, i, m.ext.size hf.1, fun I ρ => by
        rw [m.ext.worth hf.1]
        exact (s.look_says hf.1 I).free _ _ (by rw [hf.2]; exact nofun)⟩
    else match hn : G.nodes[i]? with
      | some (.bnd k u) =>
          if hk : k = l then some ⟨m, .refl _, t, m.ext.size ht, fun I ρ => by
            rw [m.ext.worth ht, Graph.worth_node hn, Node.worth, lift, ite_eq_left hk]⟩
          else if hl : l < k then
            some (m.note i (.bnd (k - (l + 1) + b) u) (by simp [Node.kids]) fun I ρ => by
              rw [Graph.worth_node hn, Node.worth, Node.worth, lift, ite_eq_right hk, ite_eq_left hl])
          else if hb : k < b then
            some ⟨m, .refl _, i, m.ext.size (Graph.lt_of_node hn), fun I ρ => by
              rw [m.ext.worth (Graph.lt_of_node hn), Graph.worth_node hn, Node.worth, Node.worth, lift,
                ite_eq_right hk, ite_eq_right hl, ite_eq_left hb]⟩
          else none
      | some (.at f as) =>
          (each as (fun j hj => have := G.below i _ hn j hj; go s ht stay j) m).map fun r =>
            r.note i (.at f r.places) r.lt fun I ρ => by
              rw [Graph.worth_node hn]; exact congrArg (I.app f) (r.said I ρ)
      | some (.app o as) =>
          (each as (fun j hj => have := G.below i _ hn j hj; go s ht stay j) m).map fun r =>
            r.note i (.app o r.places) r.lt fun I ρ => by
              rw [Graph.worth_node hn]; exact congrArg (sop o) (r.said I ρ)
      | some (.quant q k u p a) =>
          if hl : l < k then
            have := G.below i _ hn a (by simp [Node.kids])
            (go s ht stay a m).map fun r =>
              let s : m.Step [a] := ⟨r.memo, r.ext, [r.place], by simp [r.lt], by simp [r.said]⟩
              s.note i (.quant q (k - (l + 1) + b) u p r.place)
                (fun j hj => by rw [List.mem_singleton.1 hj]; exact r.lt) fun I ρ => by
                rw [Graph.worth_node hn]
                simp only [Node.worth, s, r.said, lift_set hl, stay _ (Nat.le_add_left b _)]
          else none
      | some (.fold g k u p c a) =>
          if hl : l < k then
            (each [c, a] (fun j hj => have := G.below i _ hn j hj; go s ht stay j) m).bind fun r =>
              match hr : r.places with
              | [c', a'] => some <|
                  r.note i (.fold g (k - (l + 1) + b) u p c' a') (by rw [Node.kids, ← hr]; exact r.lt)
                    fun I ρ => by
                      have h := r.said I
                      simp only [hr, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
                      rw [Graph.worth_node hn]
                      simp only [Node.worth, h, lift_set hl, stay _ (Nat.le_add_left b _)]
              | _ => none
          else none
      | _ => none
  termination_by i

end Memo

/-! ## A graph with its table -/

structure Work where
  graph : Graph
  infos : Infos graph graph.size

namespace Work

variable (W : Work)

def onto {H : Graph} (h : W.graph.Ext H) : Work := ⟨H, W.infos.onto h⟩

/-- The same, for many to go on from. -/
def settled : Work := let W' := W.onto W.graph.ext_settled; ⟨W'.graph, W'.infos.settled⟩

/-- It is there and reads no variable. -/
def closed (i : Nat) : Prop := i < W.graph.size ∧ (W.infos.look i).free = []

instance (i : Nat) : Decidable (W.closed i) := inferInstanceAs (Decidable (_ ∧ _))

/-- It reads no variable but this one. -/
def only (l i : Nat) : Prop := i < W.graph.size ∧ ∀ m, m ∈ (W.infos.look i).free → m = l

instance (l i : Nat) : Decidable (W.only l i) := inferInstanceAs (Decidable (_ ∧ _))

variable {W} {I : Interp} {ρ : Asn} {i s : Nat}

theorem closed.any (h : W.closed i) (ρ' : Asn) : W.graph.worth I i ρ = W.graph.worth I i ρ' :=
  (W.infos.look_says h.1 I).free _ _ (by rw [h.2]; exact nofun)

theorem closed.has (h : W.closed i) {s : Srt} (hs : (W.infos.look i).srt = some s) :
    (W.graph.worth I i ρ).Has s := (W.infos.look_says h.1 I).srt s hs h.2 ρ

theorem only.any (h : W.only l i) {ρ' : Asn} (hr : ρ l = ρ' l) :
    W.graph.worth I i ρ = W.graph.worth I i ρ' :=
  (W.infos.look_says h.1 I).free _ _ fun m hm => h.2 m hm ▸ hr

/-- It is there and reads variables below `b` only. -/
def below (b i : Nat) : Prop := i < W.graph.size ∧ ∀ m, m ∈ (W.infos.look i).free → m < b

variable (W) in
instance (b i : Nat) : Decidable (W.below b i) := inferInstanceAs (Decidable (_ ∧ _))

theorem below.stay (h : W.below b t) (k : Nat) (hk : b ≤ k) (I : Interp) (ρ : Asn) (v : SVal) :
    W.graph.worth I t (ρ.set k v) = W.graph.worth I t ρ :=
  (W.infos.look_says h.1 I).free _ _ fun m hm =>
    Asn.set_other _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (h.2 m hm) hk))

theorem only.lift (h : W.only l i) (v : SVal) :
    W.graph.worth I i (lift l b v ρ) = W.graph.worth I i (ρ.set l v) :=
  h.any (by simp [Smt.lift, Asn.set_self])

/-- These parts with the variable of level `l` as part `t`, which reads variables below `b` only, and
the others where `lift` has them. -/
def moved (W : Work) (l b t : Nat) (is : List Nat) : Option (Put W.graph fun I ρ =>
    W.graph.worths is I (Smt.lift l b (W.graph.worth I t ρ) ρ)) :=
  if h : W.below b t then
    ((Memo.start W.graph l b t).each is fun i _ m => m.go W.infos h.1 h.stay i).map fun r =>
      ⟨r.memo.graph, r.memo.ext, r.places, r.lt, r.said⟩
  else none

/-- These parts with the variable of level `l` as part `t`, which reads variables below `b` only. -/
def at_ (W : Work) (l b t : Nat) (is : List Nat) : Option (Put W.graph fun I ρ =>
    W.graph.worths is I (ρ.set l (W.graph.worth I t ρ))) :=
  if h : W.below b t ∧ ∀ i, i ∈ is → W.only l i then
    ((Memo.start W.graph l b t).each is fun i _ m => m.go W.infos h.1.1 h.1.stay i).map fun r =>
      r.put fun i hi _ _ => (h.2 i hi).lift _
  else none

/-- One part so. -/
def at1 (W : Work) (l b t i : Nat) : Option (Put1 W.graph fun I ρ =>
    W.graph.worth I i (ρ.set l (W.graph.worth I t ρ))) :=
  (W.at_ l b t [i]).bind fun r => match h : r.places with
    | [j] => some ⟨r.graph, r.ext, j, r.lt j (by simp [h]), fun I ρ => by
        have := r.worth I ρ; simpa [h, Graph.worths] using this⟩
    | _ => none

end Work

end Tazuna.Smt
