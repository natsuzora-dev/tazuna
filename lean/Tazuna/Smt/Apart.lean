import Tazuna.Smt.Exp

/-! A sum whose condition says something that is not about what is summed: that stands before the sum
and not in it. So the lines of an order are one sum, whichever order was changed beside it. -/

namespace Tazuna.Smt

open Gleam (Str)

theorem Asn.set_swap (ρ : Asn) {l m : Nat} (v u : SVal) (h : l ≠ m) :
    (ρ.set l v).set m u = (ρ.set m u).set l v := by
  funext k
  simp only [Asn.set]
  by_cases h₁ : k = m
  · subst h₁; simp [Ne.symm h]
  · simp [h₁]

/-! ## Whether a part reads a variable -/

/-- Which of the first `k` parts read the variable of this level. -/
structure Reading (G : Graph) (l k : Nat) where
  arr : Array Bool
  size : arr.size = k
  says : ∀ i, arr[i]? = some false → ∀ I ρ v, G.worth I i (ρ.set l v) = G.worth I i ρ

namespace Reading

variable {G : Graph} {l k : Nat}

def look (s : Reading G l k) (i : Nat) : Bool := s.arr[i]? != some false

theorem look_says (s : Reading G l k) {i : Nat} (h : s.look i = false) (I : Interp) (ρ : Asn) (v : SVal) :
    G.worth I i (ρ.set l v) = G.worth I i ρ := by
  exact s.says i (by simpa [look] using h) I ρ v

def tell (s : Reading G l k) (n : Node) : Bool := match n with
  | .bnd m _ => m == l
  | n => n.kids.any s.look

theorem tell_says (s : Reading G l k) {n : Node} (h : s.tell n = false) (I : Interp) (ρ : Asn) (v : SVal) :
    n.worth I (G.worth I) (ρ.set l v) = n.worth I (G.worth I) ρ := by
  have kid : ∀ {j}, n.kids.any s.look = false → j ∈ n.kids → ∀ ρ v, G.worth I j (ρ.set l v) = G.worth I j ρ :=
    fun h hj ρ v => s.look_says (by simpa using List.any_eq_false.1 h _ hj) I ρ v
  have bound : ∀ {j m}, (∀ ρ v, G.worth I j (ρ.set l v) = G.worth I j ρ) → ∀ u,
      G.worth I j ((ρ.set l v).set m u) = G.worth I j (ρ.set m u) := fun {j m} hj u => by
    by_cases e : l = m
    · subst e; rw [Asn.set_set]
    · rw [Asn.set_swap _ _ _ e, hj]
  cases n with
  | bnd m t => exact Asn.set_other _ _ (by simpa [tell] using h)
  | int | bool | txt => rfl
  | «at» f as => exact congrArg (I.app f) (List.map_congr_left fun j hj => kid h (by simpa [Node.kids] using hj) ρ v)
  | app o as => exact congrArg (sop o) (List.map_congr_left fun j hj => kid h (by simpa [Node.kids] using hj) ρ v)
  | quant q m t p b =>
    have := bound (m := m) (kid h (j := b) (by simp [Node.kids]))
    simp only [Node.worth, this]
  | fold g m t p c a =>
    have hc := bound (m := m) (kid h (j := c) (by simp [Node.kids]))
    have ha := bound (m := m) (kid h (j := a) (by simp [Node.kids]))
    simp only [Node.worth, hc, ha]

def push (s : Reading G l k) {n : Node} (h : G.nodes[k]? = some n) : Reading G l (k + 1) where
  arr := s.arr.push (s.tell n)
  size := by rw [Array.size_push, s.size]
  says i hi I ρ v := by
    rw [Array.getElem?_push, s.size] at hi
    split at hi
    · rename_i he
      subst he
      rw [Graph.worth_node h]
      exact s.tell_says (Option.some.inj hi) I ρ v
    · exact s.says i hi I ρ v

/-- Told of as many parts as are asked for. -/
def upTo (G : Graph) (l : Nat) : (n : Nat) → n ≤ G.size → Reading G l n
  | 0, _ => ⟨#[], rfl, by simp⟩
  | n + 1, h => (upTo G l n (Nat.le_of_succ_le h)).push (Layers.getElem?_eq_getElem h)

end Reading

/-! ## The sum -/

namespace Exp

/-- A condition in two: what does not read the variable, and what is left. -/
structure Split (G : Graph) (l i : Nat) where
  apart : Exp
  left : Exp
  says : ∀ I ρ v, (G.worth I i (ρ.set l v)).toBool = ((evalE I ρ apart).toBool && (evalE I (ρ.set l v) left).toBool)

/-- The condition as it is, where all of it reads the variable. -/
def split {G : Graph} {l k : Nat} (s : Reading G l k) (i : Nat) (h : i < G.size) : Option (Split G l i) :=
  if hr : s.look i = false then
    some ⟨⟨G, i, h⟩, .bool true, fun I ρ v => by
      rw [s.look_says hr, evalE_bool]; exact (Bool.and_true _).symm⟩
  else match hn : G.nodes[i]? with
    | some (.app .and [a, b]) =>
        have ha := G.below i _ hn a (by simp [Node.kids])
        have hb := G.below i _ hn b (by simp [Node.kids])
        have both : ∀ I ρ, (G.worth I i ρ).toBool = ((G.worth I a ρ).toBool && (G.worth I b ρ).toBool) :=
          fun I ρ => by rw [Graph.worth_node hn]; rfl
        match split s a (Nat.lt_trans ha h), split s b (Nat.lt_trans hb h) with
        | none, none => none
        | some x, none => some ⟨x.apart, andS x.left ⟨G, b, Nat.lt_trans hb h⟩, fun I ρ v => by
            rw [both, x.says, evalE_andS, Bool.and_assoc]; rfl⟩
        | none, some y => some ⟨y.apart, andS ⟨G, a, Nat.lt_trans ha h⟩ y.left, fun I ρ v => by
            rw [both, y.says, evalE_andS, Bool.and_left_comm]; rfl⟩
        | some x, some y => some ⟨andS x.apart y.apart, andS x.left y.left, fun I ρ v => by
            rw [both, x.says, y.says, evalE_andS, evalE_andS]
            cases (evalE I ρ x.apart).toBool <;> cases (evalE I ρ y.apart).toBool <;> simp⟩
    | _ => none
  termination_by i

/-- `agg`, with what its condition says of other things before it. -/
def aggS (l : Nat) (s : Srt) (pool : String) (c a : Exp) : Exp :=
  match split (.upTo c.graph l (c.root + 1) c.inside) c.root c.inside with
  | none => .agg l s pool c a
  | some x => iteV x.apart (.agg l s pool x.left a) (.int 0)

end Exp

theorem evalE_aggS (I : Interp) (ρ : Asn) (l : Nat) (s : Srt) (p : String) (c a : Exp) :
    evalE I ρ (Exp.aggS l s p c a) = evalE I ρ (.agg l s p c a) := by
  unfold Exp.aggS
  split
  · rfl
  · rename_i x _
    rw [evalE_iteV, evalE_agg, evalE_agg, evalE_int]
    have hx : ∀ v, (evalE I (ρ.set l v) c).toBool = _ := fun v => x.says I ρ v
    simp only [hx]
    cases (evalE I ρ x.apart).toBool with
    | true => simp only [ite_true, Bool.true_and]
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_and, and_false]
      exact congrArg SVal.num (sumOver_eq (xs := []) ⟨List.nodup_nil, by simp⟩).symm

end Tazuna.Smt
