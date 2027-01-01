import Tazuna.Smt.Layers

/-! A formula as a graph: each part stands once, and whoever uses it names its place.

A spec that reads an unsettled `case` after another uses each condition again and again, so written
out as a tree a formula doubles at each step. Here two equal parts are one node, so what is done once
for each node is done once for each part.

A variable is named by how many binders stand outside the one that binds it. -/

namespace Tazuna.Smt

open Gleam (Str)

/-- Whether a condition holds for every value of a sort, whether for some, and a value it holds
for. -/
inductive Quant where
  | all | ex
  /-- Any fixed value of the sort where there is none. -/
  | that
  deriving DecidableEq, Hashable

/-- Over the values of a sort a condition holds for: the sum of an amount, and the least key. -/
inductive Fold where
  | sum | least
  deriving DecidableEq, Hashable

/-- One part. `pool` says where the search draws its instances from; the meaning ignores it. -/
inductive Node where
  | bnd (level : Nat) (s : Srt)
  | int (n : Int)
  | bool (b : Bool)
  | txt (s : Str)
  | at (f : FSym) (args : List Nat)
  | app (o : SOp Alts) (args : List Nat)
  | quant (q : Quant) (level : Nat) (s : Srt) (pool : String) (body : Nat)
  | fold (g : Fold) (level : Nat) (s : Srt) (pool : String) (cond amount : Nat)
  deriving DecidableEq, Hashable

namespace Node

/-- The parts it names. -/
def kids : Node → List Nat
  | bnd .. | int _ | bool _ | txt _ => []
  | .at _ as | app _ as => as
  | quant _ _ _ _ b => [b]
  | fold _ _ _ _ c a => [c, a]

/-- The same part with other names for the parts it names. -/
def map (f : Nat → Nat) : Node → Node
  | .at g as => .at g (as.map f)
  | app o as => app o (as.map f)
  | quant q l s p b => quant q l s p (f b)
  | fold g l s p c a => fold g l s p (f c) (f a)
  | n => n

theorem kids_map (f : Nat → Nat) : ∀ n : Node, (n.map f).kids = n.kids.map f
  | bnd .. | int _ | bool _ | txt _ | .at .. | app .. | quant .. | fold .. => rfl

end Node

/-! ## What a part says -/

/-- What each bound variable holds. -/
abbrev Asn := Nat → SVal

/-- The assignment with one level set. -/
def Asn.set (ρ : Asn) (l : Nat) (v : SVal) : Asn := fun m => if m = l then v else ρ m

theorem Asn.set_self (ρ : Asn) (l : Nat) (v : SVal) : ρ.set l v l = v := by simp [Asn.set]

theorem Asn.set_set (ρ : Asn) (l : Nat) (v u : SVal) : (ρ.set l v).set l u = ρ.set l u := by
  funext m; simp only [Asn.set]; split <;> rfl

theorem Asn.set_other (ρ : Asn) {l m : Nat} (v : SVal) (h : m ≠ l) : ρ.set l v m = ρ m := by
  simp [Asn.set, h]

/-- What a part is worth, given what the variables hold. -/
abbrev Worth := Asn → SVal

/-- A value that says whether a proposition holds. -/
noncomputable def boolVal (P : Prop) : SVal := .tf (@decide P (Classical.propDecidable P))

theorem toBool_boolVal {P : Prop} : (boolVal P).toBool = true ↔ P := by
  simp [boolVal, SVal.toBool]

/-- `xs` lists the values `P` holds for, each once. -/
def Enumerates (P : SVal → Prop) (xs : List SVal) : Prop :=
  xs.Nodup ∧ ∀ x, P x ↔ x ∈ xs

theorem perm_sum : ∀ {xs ys : List Int}, xs.Perm ys → xs.sum = ys.sum := by
  intro xs ys h
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Enumerates.perm {P : SVal → Prop} {xs ys : List SVal}
    (hx : Enumerates P xs) (hy : Enumerates P ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hx.1 hy.1).2 fun a => (hx.2 a).symm.trans (hy.2 a)

open Classical in
/-- The sum of `f` over the values `P` holds for; zero where they are not finitely many. -/
noncomputable def sumOver (P : SVal → Prop) (f : SVal → Int) : Int :=
  if h : ∃ xs, Enumerates P xs then ((h.choose).map f).sum else 0

theorem sumOver_eq {P : SVal → Prop} {f : SVal → Int} {xs : List SVal} (h : Enumerates P xs) :
    sumOver P f = (xs.map f).sum := by
  unfold sumOver
  split
  next h₂ => exact perm_sum ((h₂.choose_spec.perm h).map f)
  next h₂ => exact absurd ⟨xs, h⟩ h₂

open Classical in
/-- The least `k` over the values `P` holds for: the one that is reached and that nothing falls
below. Where there is none, zero. -/
noncomputable def leastOver (P : SVal → Prop) (k : SVal → Int) : Int :=
  if h : ∃ m, (∃ v, P v ∧ k v = m) ∧ ∀ v, P v → m ≤ k v then h.choose else 0

theorem leastOver_eq {P : SVal → Prop} {k : SVal → Int} {m : Int}
    (hm : (∃ v, P v ∧ k v = m) ∧ ∀ v, P v → m ≤ k v) : leastOver P k = m := by
  unfold leastOver
  split
  next h₂ =>
    obtain ⟨⟨v', hv', hkv'⟩, hlo'⟩ := h₂.choose_spec
    obtain ⟨v, hv, hkv⟩ := hm.1
    have h1 : m ≤ h₂.choose := hkv' ▸ hm.2 v' hv'
    have h2 : h₂.choose ≤ m := hkv ▸ hlo' v hv
    omega
  next h₂ => exact absurd ⟨m, hm⟩ h₂

open Classical in
/-- A value `P` holds for, where there is one, and the sort's fixed value elsewhere. -/
noncomputable def thatOver (s : Srt) (P : SVal → Prop) : SVal :=
  if h : ∃ v, P v then h.choose else s.junk

theorem thatOver_spec {s : Srt} {P : SVal → Prop} (h : ∃ v, P v) : P (thatOver s P) := by
  rw [thatOver, dite_eq_left h]; exact h.choose_spec

noncomputable def Quant.over (s : Srt) (P : SVal → Prop) : Quant → SVal
  | all => boolVal (∀ v : SVal, v.Has s → P v)
  | ex => boolVal (∃ v : SVal, v.Has s ∧ P v)
  | that => thatOver s fun v => v.Has s ∧ P v

noncomputable def Fold.over (P : SVal → Prop) (f : SVal → Int) : Fold → SVal
  | sum => .num (sumOver P f)
  | least => .num (leastOver P f)

/-- **What a part says**, in a reading, given what the parts it names say. A quantifier reads over
every value of its sort, so this is no program. -/
noncomputable def Node.worth (I : Interp) (d : Nat → Worth) : Node → Worth
  | bnd l _, ρ => ρ l
  | int n, _ => .num n
  | bool b, _ => .tf b
  | txt s, _ => .txt s
  | .at f as, ρ => I.app f (as.map fun a => d a ρ)
  | app o as, ρ => sop o (as.map fun a => d a ρ)
  | quant q l s _ b, ρ => q.over s fun v => (d b (ρ.set l v)).toBool = true
  | fold g l s _ c a, ρ =>
      g.over (fun v => v.Has s ∧ (d c (ρ.set l v)).toBool = true) fun v => (d a (ρ.set l v)).toInt

theorem Node.worth_congr {I : Interp} {d d' : Nat → Worth} : ∀ {n : Node},
    (∀ j, j ∈ n.kids → d j = d' j) → n.worth I d = n.worth I d'
  | bnd .., _ | int _, _ | bool _, _ | txt _, _ => rfl
  | .at _ as, h | app _ as, h => by
      funext ρ; simp only [worth]; congr 1
      exact List.map_congr_left fun a ha => congrFun (h a ha) ρ
  | quant _ _ _ _ b, h => by funext ρ; simp only [worth, h b (by simp [kids])]
  | fold _ _ _ _ c a, h => by
      funext ρ; simp only [worth, h c (by simp [kids]), h a (by simp [kids])]

theorem Node.worth_map {I : Interp} {d : Nat → Worth} (f : Nat → Nat) (n : Node) :
    (n.map f).worth I d = n.worth I fun j => d (f j) := by
  cases n <;> funext ρ <;> simp [map, worth, Function.comp_def]

/-! ## The graph -/

/-- The parts, each after those it names, and where each stands. -/
structure Graph where
  nodes : Layers Node
  place : LayerMap Node Nat
  below : ∀ (i : Nat) (n : Node), nodes[i]? = some n → ∀ j, j ∈ n.kids → j < i
  found : ∀ (n : Node) (i : Nat), place.get? n = some i → nodes[i]? = some n

namespace Graph

def empty : Graph := ⟨{}, {}, by simp [Layers.getElem?_def], by simp [LayerMap.get?]⟩

abbrev size (G : Graph) : Nat := G.nodes.size

/-- **What the part at a place says.** -/
noncomputable def worth (I : Interp) (G : Graph) (i : Nat) : Worth :=
  match G.nodes[i]? with
  | some n => n.worth I fun j => if _ : j < i then G.worth I j else default
  | none => default
  termination_by i

/-- `G'` holds every part of `G` where it was. -/
def Ext (G G' : Graph) : Prop := ∀ (i : Nat) (n : Node), G.nodes[i]? = some n → G'.nodes[i]? = some n

variable {I : Interp} {G G' : Graph}

/-- The same, all of it to be shared. -/
def settled (G : Graph) : Graph :=
  { nodes := G.nodes.settled
    place := G.place.settled
    below := fun i n h => G.below i n (by rwa [Layers.getElem?_settled] at h)
    found := fun n i h => by rw [Layers.getElem?_settled]; exact G.found n i (by rwa [LayerMap.get?_settled] at h) }

theorem ext_settled (G : Graph) : G.Ext G.settled := fun i n h => by
  show G.nodes.settled[i]? = some n
  rw [Layers.getElem?_settled]; exact h

theorem lt_of_node {i : Nat} {n : Node} (h : G.nodes[i]? = some n) : i < G.size :=
  (Layers.getElem?_eq_some_iff.1 h).1

theorem node_of_lt {i : Nat} (h : i < G.size) : ∃ n, G.nodes[i]? = some n :=
  ⟨_, Layers.getElem?_eq_getElem h⟩

theorem worth_node {i : Nat} {n : Node} (h : G.nodes[i]? = some n) :
    G.worth I i = n.worth I (G.worth I) := by
  rw [worth, h]
  exact Node.worth_congr fun j hj => dite_eq_left (G.below i n h j hj)

theorem Ext.refl (G : Graph) : G.Ext G := fun _ _ h => h

theorem Ext.trans {G'' : Graph} (h : G.Ext G') (h' : G'.Ext G'') : G.Ext G'' :=
  fun i n hi => h' i n (h i n hi)

theorem Ext.size {i : Nat} (h : G.Ext G') (hi : i < G.size) : i < G'.size :=
  have ⟨_, hn⟩ := node_of_lt hi
  lt_of_node (h _ _ hn)

theorem Ext.worth (h : G.Ext G') {i : Nat} (hi : i < G.size) : G'.worth I i = G.worth I i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    obtain ⟨n, hn⟩ := node_of_lt hi
    rw [worth_node hn, worth_node (h i n hn)]
    exact Node.worth_congr fun j hj =>
      have hj := G.below i n hn j hj
      ih j hj (Nat.lt_trans hj hi)

/-- A graph that holds one more part, and where it stands. -/
structure Added (G : Graph) (n : Node) where
  graph : Graph
  at_ : Nat
  ext : G.Ext graph
  node : graph.nodes[at_]? = some n

/-- The part of the graph this node is, put at the end where there is none. -/
def add (G : Graph) (n : Node) (h : ∀ j, j ∈ n.kids → j < G.size) : Added G n :=
  match hp : G.place.get? n with
  | some i => ⟨G, i, .refl G, G.found n i hp⟩
  | none =>
    { graph :=
        { nodes := G.nodes.push n
          place := G.place.insert n G.nodes.size
          below := fun i m hm j hj => by
            rw [Layers.getElem?_push] at hm
            split at hm
            · rename_i he; cases hm; exact he ▸ h j hj
            · exact G.below i m hm j hj
          found := fun m i hm => by
            rw [LayerMap.get?_insert] at hm
            split at hm
            · rename_i he
              cases hm; cases beq_iff_eq.1 he
              rw [Layers.getElem?_push, ite_eq_left rfl]
            · have := G.found m i hm
              rw [Layers.getElem?_push, ite_eq_right (Nat.ne_of_lt (lt_of_node this))]; exact this }
      at_ := G.nodes.size
      ext := fun i m hm => by
        show (G.nodes.push n)[i]? = some m
        rw [Layers.getElem?_push, ite_eq_right (Nat.ne_of_lt (lt_of_node hm))]; exact hm
      node := by rw [Layers.getElem?_push, ite_eq_left rfl] }

theorem Added.lt {n : Node} (a : Added G n) : a.at_ < a.graph.size := lt_of_node a.node

theorem Added.worth {n : Node} (a : Added G n) (h : ∀ j, j ∈ n.kids → j < G.size) :
    a.graph.worth I a.at_ = n.worth I (G.worth I) := by
  rw [worth_node a.node]
  exact Node.worth_congr fun j hj => a.ext.worth (h j hj)

/-! ## One graph put into another -/

/-- The first `k` parts of `G`, each at its place in a graph that holds `H` too. -/
structure Copied (G H : Graph) (k : Nat) where
  graph : Graph
  places : Array Nat
  ext : H.Ext graph
  size : places.size = k
  same : ∀ j m, places[j]? = some m → m < graph.size ∧ ∀ I, graph.worth I m = G.worth I j

/-- Where a part went. -/
def Copied.at_ {G H : Graph} {k : Nat} (c : Copied G H k) (j : Nat) : Nat :=
  if h : j < c.places.size then c.places[j] else j

theorem Copied.at_eq {G H : Graph} {k j : Nat} (c : Copied G H k) (h : j < k) :
    c.places[j]? = some (c.at_ j) := by
  have : j < c.places.size := by rw [c.size]; exact h
  simp [Copied.at_, this]

theorem Copied.lt {G H : Graph} {k j : Nat} (c : Copied G H k) (h : j < k) :
    c.at_ j < c.graph.size := (c.same j _ (c.at_eq h)).1

theorem Copied.worth {G H : Graph} {k j : Nat} (c : Copied G H k) (h : j < k) :
    c.graph.worth I (c.at_ j) = G.worth I j := (c.same j _ (c.at_eq h)).2 I

/-- The rest of `G` as well. -/
def Copied.rest {G H : Graph} {k : Nat} (c : Copied G H k) (hk : k ≤ G.size) : Copied G H G.size :=
  if h : k < G.size then
    let n := G.nodes[k]
    have hn : G.nodes[k]? = some n := Layers.getElem?_eq_getElem h
    have hk' : ∀ j, j ∈ n.kids → j < k := G.below k n hn
    have hlt : ∀ j, j ∈ (n.map c.at_).kids → j < c.graph.size := fun j hj => by
      rw [Node.kids_map] at hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      exact c.lt (hk' i hi)
    let a := c.graph.add (n.map c.at_) hlt
    Copied.rest (k := k + 1)
      { graph := a.graph
        places := c.places.push a.at_
        ext := c.ext.trans a.ext
        size := by simp [c.size]
        same := fun j m hm => by
          rw [Array.getElem?_push] at hm
          split at hm
          · rename_i he
            cases hm
            refine ⟨a.lt, fun I => ?_⟩
            rw [he, c.size, a.worth hlt, Node.worth_map, worth_node hn]
            exact Node.worth_congr fun i hi => c.worth (hk' i hi)
          · have := c.same j m hm
            exact ⟨a.ext.size this.1, fun I => (a.ext.worth this.1).trans (this.2 I)⟩ } h
  else ⟨c.graph, c.places, c.ext, c.size.trans (by omega), c.same⟩
  termination_by G.size - k

def copyTo (G H : Graph) : Copied G H G.size :=
  (⟨H, #[], .refl H, rfl, by simp⟩ : Copied G H 0).rest (Nat.zero_le _)

end Graph

end Tazuna.Smt
