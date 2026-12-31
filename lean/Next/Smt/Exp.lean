import Next.Smt.Graph

/-! A formula, and the ways it is written.

A formula is a place in a graph of its own. What is put together from several is put into one graph,
so a part two of them share stands once. -/

namespace Tazuna.Smt

open Gleam (Str)

structure Exp where
  graph : Graph
  root : Nat
  inside : root < graph.size

/-- **What a formula says**, in a reading, given what its free variables hold. -/
noncomputable def evalE (I : Interp) (ρ : Asn) (e : Exp) : SVal := e.graph.worth I e.root ρ

noncomputable def evalEL (I : Interp) (ρ : Asn) (es : List Exp) : List SVal := es.map (evalE I ρ)

/-- A formula is true under a reading. -/
def Holds (I : Interp) (ρ : Asn) (e : Exp) : Prop := (evalE I ρ e).toBool = true

/-- These formulas in one graph, each at its place. -/
structure Joined (es : List Exp) where
  graph : Graph
  roots : List Nat
  len : roots.length = es.length
  lt : ∀ r, r ∈ roots → r < graph.size
  eval : ∀ I ρ, (roots.map fun r => graph.worth I r ρ) = evalEL I ρ es

namespace Joined

/-- One more formula. The smaller of the two graphs is put into the other. -/
def cons (e : Exp) {es : List Exp} (j : Joined es) : Joined (e :: es) :=
  if j.graph.size ≤ e.graph.size then
    let c := j.graph.copyTo e.graph
    { graph := c.graph
      roots := e.root :: j.roots.map c.at_
      len := by simp [j.len]
      lt := fun r hr => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact c.ext.size e.inside
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
          exact c.lt (j.lt i hi)
      eval := fun I ρ => by
        rw [evalEL, List.map_cons, List.map_cons, ← evalEL, ← j.eval I ρ, List.map_map, evalE,
          c.ext.worth e.inside]
        congr 1
        exact List.map_congr_left fun r hr => congrFun (c.worth (j.lt r hr)) ρ }
  else
    let c := e.graph.copyTo j.graph
    { graph := c.graph
      roots := c.at_ e.root :: j.roots
      len := by simp [j.len]
      lt := fun r hr => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact c.lt e.inside
        · exact c.ext.size (j.lt r hr)
      eval := fun I ρ => by
        rw [evalEL, List.map_cons, List.map_cons, ← evalEL, ← j.eval I ρ, evalE, c.worth e.inside]
        congr 1
        exact List.map_congr_left fun r hr => congrFun (c.ext.worth (j.lt r hr)) ρ }

end Joined

/-- Formulas in one graph, so that what they share stands once. -/
def join : (es : List Exp) → Joined es
  | [] => ⟨.empty, [], rfl, by simp, fun _ _ => rfl⟩
  | [e] => ⟨e.graph, [e.root], rfl, by simp [e.inside], fun _ _ => rfl⟩
  | e :: es => (join es).cons e

namespace Exp

/-- One node over the parts of a graph. -/
def over (G : Graph) (n : Node) (h : ∀ j, j ∈ n.kids → j < G.size) : Exp :=
  let a := G.add n h
  ⟨a.graph, a.at_, a.lt⟩

theorem evalE_over {I : Interp} {ρ : Asn} {G : Graph} {n : Node} (h : ∀ j, j ∈ n.kids → j < G.size) :
    evalE I ρ (over G n h) = n.worth I (G.worth I) ρ := congrFun ((G.add n h).worth h) ρ

/-- The variable the binder with this many binders outside it bound. -/
def bnd (level : Nat) (s : Srt) : Exp := over .empty (.bnd level s) (by simp [Node.kids])
def int (n : Int) : Exp := over .empty (.int n) (by simp [Node.kids])
def bool (b : Bool) : Exp := over .empty (.bool b) (by simp [Node.kids])
def txt (s : Str) : Exp := over .empty (.txt s) (by simp [Node.kids])

instance : Inhabited Exp := ⟨.int 0⟩

/-- A function symbol at its arguments. -/
def «at» (f : FSym) (args : List Exp) : Exp :=
  let j := join args
  over j.graph (.at f j.roots) j.lt

def app (o : SOp Alts) (args : List Exp) : Exp :=
  let j := join args
  over j.graph (.app o j.roots) j.lt

private def quant (q : Quant) (level : Nat) (s : Srt) (pool : String) (body : Exp) : Exp :=
  over body.graph (.quant q level s pool body.root) (by simp [Node.kids, body.inside])

/-- `pool` names where the search draws its instances from. It is a hint; the meaning ignores it. -/
def all : Nat → Srt → String → Exp → Exp := quant .all
def ex : Nat → Srt → String → Exp → Exp := quant .ex
/-- A value of the sort the condition holds for; a fixed value of the sort where there is none. -/
def that : Nat → Srt → String → Exp → Exp := quant .that

private def fold (g : Fold) (level : Nat) (s : Srt) (pool : String) (cond amount : Exp) : Exp :=
  match join [cond, amount] with
  | ⟨G, [c, a], _, lt, _⟩ => over G (.fold g level s pool c a) lt

/-- **The aggregate.** Over the values of the sort that `cond` holds for, the sum of `amount`. `size`
and `count` are this with `amount` one. -/
def agg : Nat → Srt → String → Exp → Exp → Exp := fold .sum
/-- The least `key` over the values of the sort that `cond` holds for; zero where there is no least
one. `max_by` is this with the key's sign turned round. -/
def least : Nat → Srt → String → Exp → Exp → Exp := fold .least

end Exp

section

variable (I : Interp) (ρ : Asn)

theorem evalE_bnd (l : Nat) (s : Srt) : evalE I ρ (.bnd l s) = ρ l := Exp.evalE_over _
theorem evalE_int (n : Int) : evalE I ρ (.int n) = .num n := Exp.evalE_over _
theorem evalE_bool (b : Bool) : evalE I ρ (.bool b) = .tf b := Exp.evalE_over _
theorem evalE_txt (s : Str) : evalE I ρ (.txt s) = .txt s := Exp.evalE_over _

theorem evalE_at (f : FSym) (es : List Exp) : evalE I ρ (.at f es) = I.app f (evalEL I ρ es) := by
  exact (Exp.evalE_over _).trans (congrArg _ ((join es).eval I ρ))

theorem evalE_app (o : SOp Alts) (es : List Exp) : evalE I ρ (.app o es) = sop o (evalEL I ρ es) := by
  exact (Exp.evalE_over _).trans (congrArg (sop o) ((join es).eval I ρ))

theorem evalE_all (l : Nat) (s : Srt) (p : String) (b : Exp) : evalE I ρ (.all l s p b) =
    boolVal (∀ v : SVal, v.Has s → (evalE I (ρ.set l v) b).toBool = true) := Exp.evalE_over _

theorem evalE_ex (l : Nat) (s : Srt) (p : String) (b : Exp) : evalE I ρ (.ex l s p b) =
    boolVal (∃ v : SVal, v.Has s ∧ (evalE I (ρ.set l v) b).toBool = true) := Exp.evalE_over _

theorem evalE_that (l : Nat) (s : Srt) (p : String) (b : Exp) : evalE I ρ (.that l s p b) =
    thatOver s fun v => v.Has s ∧ (evalE I (ρ.set l v) b).toBool = true := Exp.evalE_over _

private theorem evalE_fold (g : Fold) (l : Nat) (s : Srt) (p : String) (c a : Exp) :
    evalE I ρ (Exp.fold g l s p c a) =
      g.over (fun v => v.Has s ∧ (evalE I (ρ.set l v) c).toBool = true)
        fun v => (evalE I (ρ.set l v) a).toInt := by
  unfold Exp.fold
  split
  · rename_i G i j _ lt eval _
    have h : ∀ ρ, G.worth I i ρ = evalE I ρ c ∧ G.worth I j ρ = evalE I ρ a := fun ρ => by
      simpa [evalEL] using eval I ρ
    refine (Exp.evalE_over _).trans ?_
    simp only [Node.worth, h]

theorem evalE_agg (l : Nat) (s : Srt) (p : String) (c a : Exp) : evalE I ρ (.agg l s p c a) =
    .num (sumOver (fun v => v.Has s ∧ (evalE I (ρ.set l v) c).toBool = true)
      fun v => (evalE I (ρ.set l v) a).toInt) := evalE_fold ..

theorem evalE_least (l : Nat) (s : Srt) (p : String) (c a : Exp) : evalE I ρ (.least l s p c a) =
    .num (leastOver (fun v => v.Has s ∧ (evalE I (ρ.set l v) c).toBool = true)
      fun v => (evalE I (ρ.set l v) a).toInt) := evalE_fold ..

end

/-! ## Writing formulas -/

namespace Exp

def ands : List Exp → Exp
  | [] => .bool true
  | [a] => a
  | a :: r => .app .and [a, ands r]

def ors : List Exp → Exp
  | [] => .bool false
  | [a] => a
  | a :: r => .app .or [a, ors r]

@[inline] def imp (a b : Exp) : Exp := .app .imp [a, b]
@[inline] def neg (a : Exp) : Exp := .app .not [a]
@[inline] def eq (a b : Exp) : Exp := .app .eq [a, b]
@[inline] def le (a b : Exp) : Exp := .app .le [a, b]
@[inline] def lt (a b : Exp) : Exp := .app .lt [a, b]
@[inline] def add (a b : Exp) : Exp := .app .add [a, b]
@[inline] def ite (c a b : Exp) : Exp := .app .ite [c, a, b]

/-- `and` and `or` where one side is already settled: the `case` a spec writes does not run the arm
it does not take, and a formula must not carry it either. -/
def isLit (b : Bool) (e : Exp) : Bool := e.graph.nodes[e.root]'e.inside == .bool b

theorem isLit_bool (b c : Bool) : isLit b (.bool c) = (c == b) := by
  have : (Exp.bool c).graph.nodes[(Exp.bool c).root]? = some (.bool c) := Graph.Added.node _
  rw [Array.getElem?_eq_getElem (Exp.bool c).inside, Option.some.injEq] at this
  rw [isLit, this]
  cases b <;> cases c <;> rfl

def andS (a b : Exp) : Exp :=
  if isLit true a then b else if isLit true b then a
  else if isLit false a || isLit false b then .bool false else .app .and [a, b]

def orS (a b : Exp) : Exp :=
  if isLit false a then b else if isLit false b then a
  else if isLit true a || isLit true b then .bool true else .app .or [a, b]

/-- Whether a part can be told to be a condition from its outermost node. -/
def _root_.Tazuna.Smt.Node.isCond : Node → Bool
  | .bool _ | .quant .all .. | .quant .ex .. => true
  | .at f _ => f.cod == .bool
  | .app o [_] => match o with | .not | .tst _ _ => true | _ => false
  | .app o [_, _] => match o with | .le | .lt | .eq | .and | .or | .imp => true | _ => false
  | _ => false

/-- What a formula denies, where that is a condition. -/
def denied (a : Exp) : Option Exp :=
  match h : a.graph.nodes[a.root]'a.inside with
  | .app .not [x] =>
      have lt : x < a.graph.size := Nat.lt_trans
        (a.graph.below a.root _ (by rw [Array.getElem?_eq_getElem a.inside, h]) x (by simp [Node.kids])) a.inside
      if a.graph.nodes[x].isCond then some ⟨a.graph, x, lt⟩ else none
  | _ => none

def negS (a : Exp) : Exp :=
  if isLit true a then .bool false else if isLit false a then .bool true
  else match a.denied with
    | some x => x
    | none => .app .not [a]

def impS (a b : Exp) : Exp :=
  if isLit false a || isLit true b then .bool true else if isLit true a then b
  else if isLit false b then negS a else .app .imp [a, b]

/-- `ite` between two values. -/
def iteV (c a b : Exp) : Exp :=
  if isLit true c then a else if isLit false c then b else .app .ite [c, a, b]

/-- `ite` between two conditions, which `and` and `or` say as well where one of them is settled. At
any other sort they do not, so a value takes `iteV`. -/
def iteS (c a b : Exp) : Exp :=
  if isLit true c then a else if isLit false c then b
  else if isLit false b then andS c a else if isLit true a then orS c b
  else .app .ite [c, a, b]

/-! ## How large a formula is -/

/-- How many parts there are in the graph. Each is written once. -/
def shared (e : Exp) : Nat := e.graph.size

/-- How many nodes a formula would have, were each part written out wherever it is used. -/
def nodes (e : Exp) : Nat :=
  let sizes := e.graph.nodes.foldl (init := #[]) fun (acc : Array Nat) n =>
    acc.push (1 + (n.kids.filterMap (acc[·]?)).sum)
  (sizes[e.root]?).elim 0 id

/-- Whether two formulas are written alike. -/
instance : BEq Exp where
  beq a b := match (join [a, b]).roots with
    | [i, j] => i == j
    | _ => false

end Exp

/-! ## The short ways of writing a formula say what the long ones say

`andS` and the rest leave out what is already settled. A reader of a question sees the short form, so
each is proved to say what the form it stands for says. -/

theorem evalE_app1 (I : Interp) (ρ : Asn) (o : SOp Alts) (a : Exp) :
    evalE I ρ (.app o [a]) = sop o [evalE I ρ a] := by simp [evalE_app, evalEL]

theorem evalE_app2 (I : Interp) (ρ : Asn) (o : SOp Alts) (a b : Exp) :
    evalE I ρ (.app o [a, b]) = sop o [evalE I ρ a, evalE I ρ b] := by simp [evalE_app, evalEL]

theorem evalE_app3 (I : Interp) (ρ : Asn) (o : SOp Alts) (a b c : Exp) :
    evalE I ρ (.app o [a, b, c]) = sop o [evalE I ρ a, evalE I ρ b, evalE I ρ c] := by
  simp [evalE_app, evalEL]

theorem toBool_of_isLit {b : Bool} {e : Exp} (h : Exp.isLit b e = true) (I : Interp)
    (ρ : Asn) : (evalE I ρ e).toBool = b := by
  have hn := e.graph.nodes.getElem?_eq_getElem e.inside
  rw [beq_iff_eq.1 (show (_ == Node.bool b) = true from h)] at hn
  rw [evalE, Graph.worth_node hn]; rfl

theorem evalE_andS (I : Interp) (ρ : Asn) (a b : Exp) :
    (evalE I ρ (Exp.andS a b)).toBool = ((evalE I ρ a).toBool && (evalE I ρ b).toBool) := by
  unfold Exp.andS
  split
  · rename_i h; rw [toBool_of_isLit h I ρ]; simp
  split
  · rename_i _ h; rw [toBool_of_isLit h I ρ]; simp
  split
  · rename_i _ _ h
    have h' : Exp.isLit false a = true ∨ Exp.isLit false b = true := by simpa using h
    rcases h' with h' | h' <;> rw [toBool_of_isLit h' I ρ] <;> simp [evalE_bool, SVal.toBool]
  · simp [evalE_app2, sop, SVal.toBool]

theorem evalE_orS (I : Interp) (ρ : Asn) (a b : Exp) :
    (evalE I ρ (Exp.orS a b)).toBool = ((evalE I ρ a).toBool || (evalE I ρ b).toBool) := by
  unfold Exp.orS
  split
  · rename_i h; rw [toBool_of_isLit h I ρ]; simp
  split
  · rename_i _ h; rw [toBool_of_isLit h I ρ]; simp
  split
  · rename_i _ _ h
    have h' : Exp.isLit true a = true ∨ Exp.isLit true b = true := by simpa using h
    rcases h' with h' | h' <;> rw [toBool_of_isLit h' I ρ] <;> simp [evalE_bool, SVal.toBool]
  · simp [evalE_app2, sop, SVal.toBool]

/-- What `isCond` tells is so: the value is a truth value. -/
theorem isCond_tf {I : Interp} {d : Nat → Worth} {n : Node} (h : n.isCond = true) (ρ : Asn) :
    ∃ b, n.worth I d ρ = .tf b := by
  unfold Node.isCond at h
  split at h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · rename_i f as
    exact SVal.has_bool (beq_iff_eq.1 h ▸ I.has f _)
  · split at h <;> try (cases h; done)
    · exact ⟨_, rfl⟩
    · simp only [Node.worth, List.map_cons, List.map_nil, sop]; split <;> exact ⟨_, rfl⟩
  · split at h <;> first
      | (cases h; done) | exact ⟨_, rfl⟩
      | (simp only [Node.worth, List.map_cons, List.map_nil, sop]; split <;> exact ⟨_, rfl⟩)
  · cases h

/-- A formula that denies a condition is worth what the condition is not. -/
theorem denied_tf {a x : Exp} (h : a.denied = some x) (I : Interp) (ρ : Asn) :
    ∃ b, evalE I ρ x = .tf b ∧ evalE I ρ a = .tf !b := by
  unfold Exp.denied at h
  split at h
  · rename_i y hy
    dsimp only at h
    split at h <;> cases h
    rename_i hc
    have hn := a.graph.nodes.getElem?_eq_getElem a.inside
    rw [hy] at hn
    have hy' := a.graph.below _ _ hn y (by simp [Node.kids])
    obtain ⟨b, hb⟩ := isCond_tf (d := a.graph.worth I) (I := I) hc ρ
    have hx : a.graph.worth I y ρ = .tf b := by
      rw [Graph.worth_node (Array.getElem?_eq_getElem (Nat.lt_trans hy' a.inside)), hb]
    exact ⟨b, hx, by simp [evalE, Graph.worth_node hn, Node.worth, hx, sop, SVal.toBool]⟩
  · cases h

theorem evalE_negS (I : Interp) (ρ : Asn) (a : Exp) :
    (evalE I ρ (Exp.negS a)).toBool = !(evalE I ρ a).toBool := by
  unfold Exp.negS
  split
  · rename_i h; rw [toBool_of_isLit h I ρ]; simp [evalE_bool, SVal.toBool]
  split
  · rename_i _ h; rw [toBool_of_isLit h I ρ]; simp [evalE_bool, SVal.toBool]
  split
  · rename_i h
    obtain ⟨b, hx, ha⟩ := denied_tf h I ρ
    simp [hx, ha, SVal.toBool]
  · simp [evalE_app1, sop, SVal.toBool]

theorem evalE_impS (I : Interp) (ρ : Asn) (a b : Exp) :
    (evalE I ρ (Exp.impS a b)).toBool = (!(evalE I ρ a).toBool || (evalE I ρ b).toBool) := by
  unfold Exp.impS
  split
  · rename_i h
    have h' : Exp.isLit false a = true ∨ Exp.isLit true b = true := by simpa using h
    rcases h' with h' | h' <;> rw [toBool_of_isLit h' I ρ] <;> simp [evalE_bool, SVal.toBool]
  split
  · rename_i _ h; rw [toBool_of_isLit h I ρ]; simp
  split
  · rename_i _ _ h; rw [evalE_negS, toBool_of_isLit h I ρ]; simp
  · simp [evalE_app2, sop, SVal.toBool]

theorem evalE_iteS_toBool (I : Interp) (ρ : Asn) (c a b : Exp) :
    (evalE I ρ (Exp.iteS c a b)).toBool =
      (if (evalE I ρ c).toBool then (evalE I ρ a).toBool else (evalE I ρ b).toBool) := by
  unfold Exp.iteS
  split
  · rename_i h; rw [toBool_of_isLit h I ρ]; simp
  split
  · rename_i _ h; rw [toBool_of_isLit h I ρ]; simp
  split
  · rename_i _ _ h
    rw [evalE_andS, toBool_of_isLit h I ρ]
    cases hc : (evalE I ρ c).toBool <;> simp
  split
  · rename_i _ _ _ h
    rw [evalE_orS, toBool_of_isLit h I ρ]
    cases hc : (evalE I ρ c).toBool <;> simp
  · rw [evalE_app3]
    cases hc : (evalE I ρ c).toBool <;> simp_all [sop]

theorem evalE_iteV (I : Interp) (ρ : Asn) (c a b : Exp) :
    evalE I ρ (Exp.iteV c a b) =
      (if (evalE I ρ c).toBool then evalE I ρ a else evalE I ρ b) := by
  unfold Exp.iteV
  split
  · rename_i h; rw [toBool_of_isLit h I ρ]; simp
  split
  · rename_i _ h; rw [toBool_of_isLit h I ρ]; simp
  · rw [evalE_app3]; rfl

end Tazuna.Smt
