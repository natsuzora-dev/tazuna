import Tazuna.Smt.Grown
import Tazuna.Semantics.Lists

/-! Building terms through the table: `B` threads the table. A builder checks its node as it runs; on handles valid in
the table, which is all the encoder passes, the check holds, and each builder's lemma says what its result means
there. -/

namespace Tazuna.Smt

/-- How the encoder builds terms. -/
abbrev B := StateM TermTable

/-- A tree at the sort it is read at, or a `var` where the sorts differ, which a valid handle rules out. -/
def Term.asSort (s : SmtSort) : (Σ s, Term s) → Term s
  | ⟨s', t⟩ => if h : s' = s then h ▸ t else .var 0

@[simp] theorem Term.asSort_self (s : SmtSort) (t : Term s) : Term.asSort s ⟨s, t⟩ = t := by simp [Term.asSort]

namespace TermTable

/-- The tree at a handle, at the handle's sort. -/
noncomputable def tree (t : TermTable) {s : SmtSort} (x : Tm s) : Term s := Term.asSort s (t.unfold x.id)

/-- The assertion at `x` holds in `M`. -/
def Holds (t : TermTable) (M : SolverModel) (x : Tm .bool) : Prop := (t.den M x.id).toBool = true

theorem Holds.le {t t' : TermTable} (hle : t.Le t') {M : SolverModel} {x : Tm .bool} (hx : x.id < t.size) :
    t'.Holds M x ↔ t.Holds M x := by
  simp only [Holds, den_le hle M hx]

theorem tree_denote {t : TermTable} {s : SmtSort} {x : Tm s} (hx : x.Valid t) (M : SolverModel) :
    (t.tree x).denote M = t.den M x.id := by
  have hs : (t.unfold x.id).1 = s := by rw [← sortAt_eq]; exact hx.2
  rw [den_eq, tree]
  generalize t.unfold x.id = u at hs
  obtain ⟨s', u⟩ := u
  cases hs
  simp

theorem tree_le {t t' : TermTable} (hle : t.Le t') {s : SmtSort} {x : Tm s} (hx : x.id < t.size) :
    t'.tree x = t.tree x := by
  simp only [tree, unfold_le hle hx]

theorem holds_tree {t : TermTable} {x : Tm .bool} (hx : x.Valid t) (M : SolverModel) :
    ((t.tree x).denote M).toBool = true ↔ t.Holds M x := by
  rw [tree_denote hx]; rfl

theorem unfold_tree {t : TermTable} {x : Tm .bool} (hx : x.Valid t) : t.unfold x.id = ⟨.bool, t.tree x⟩ := by
  have hs : (t.unfold x.id).1 = .bool := by rw [← sortAt_eq]; exact hx.2
  simp only [tree]
  generalize t.unfold x.id = u at hs
  obtain ⟨s', u⟩ := u
  dsimp only at hs
  subst hs
  simp

end TermTable

namespace TermTable

/-- The node `n`, interned; where `t` does not accept it, which no valid children allow, an id past the table and
`t` as it is. Irreducible, so that elaborating a claim never runs a builder on a symbolic table. -/
@[irreducible] def mkNode (t : TermTable) (n : Node) : Tm n.sort × TermTable :=
  if h : t.accepts n = true then
    match t.mk n (accepts_fits h) with
    | ⟨(t', i), _⟩ => (⟨i⟩, t')
  else (⟨t.size⟩, t)

theorem mkNode_le (t : TermTable) (n : Node) : t.Le (t.mkNode n).2 := by
  simp only [mkNode]
  split
  · exact (t.mk n _).2.1
  · exact Le.refl _

theorem mkNode_get {t : TermTable} {n : Node} (h : t.accepts n = true) :
    (t.mkNode n).2.get? (t.mkNode n).1.id = some n := by
  simp only [mkNode, h, dite_true]
  exact (t.mk n _).2.2

/-- The children's values in the table that holds them, and what `mkNode` makes of them there. -/
theorem mkNode_den {t : TermTable} {n : Node} (h : t.accepts n = true) (M : SolverModel) :
    (t.mkNode n).2.den M (t.mkNode n).1.id = (n.map fun j M' => t.den M' j).eval M := by
  rw [den_get (mkNode_get h)]
  congr 1
  exact NodeF.map_congr fun j hj => funext fun M' => den_le (mkNode_le t n) M' ((accepts_fits h).below j hj)

theorem mkNode_valid {t : TermTable} {n : Node} (h : t.accepts n = true) : (t.mkNode n).1.Valid (t.mkNode n).2 :=
  have hg := mkNode_get h
  ⟨get?_lt hg, sortAt_get hg⟩

/-- `t` accepts a node whose children are in `t` at the sorts it wants. -/
theorem accepts_of {t : TermTable} {n : Node}
    (h : ∀ p ∈ n.wants, p.1 < t.size ∧ ∀ s, p.2 = some s → t.sortAt p.1 = s) : t.accepts n = true := by
  simp only [accepts, List.all_eq_true]
  intro p hp
  obtain ⟨hl, hs⟩ := h p hp
  obtain ⟨m, hm⟩ := get?_of_lt hl
  simp only [hm]
  cases ho : p.2 with
  | none => rfl
  | some s => have := hs s ho; rw [sortAt_get hm] at this; simp [this]

/-- The children of a node of `t` have, in any table that keeps `t`, the sorts the node wants. -/
theorem wants_sorts {t T : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) (hle : t.Le T) :
    ∀ p ∈ n.wants, ∀ s, p.2 = some s → T.sortAt p.1 = s := fun p hp s hs => by
  obtain ⟨m, hm, e⟩ := (t.wf.fits i n h).typed p hp s hs
  rw [sortAt_get (hle _ _ hm), e]

/-- A node whose children are replaced by ids of the same sorts is accepted where the node's were. -/
theorem accepts_setKids {t : TermTable} {n : Node} (hn : ∀ p ∈ n.wants, ∀ s, p.2 = some s → t.sortAt p.1 = s)
    {ks : List Nat} (hl : ks.length = n.kids.length) (hks : ∀ k ∈ ks, k < t.size)
    (hs : ks.map t.sortAt = n.kids.map t.sortAt) : t.accepts (n.setKids ks hl) = true := by
  refine accepts_of fun p hp => ?_
  simp only [NodeF.wants, NodeF.kids_setKids, NodeF.kidSorts_setKids] at hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip] at hi
  have hi1 : i < ks.length := by omega
  have hi2 : i < n.kids.length := by omega
  simp only [List.getElem_zip]
  refine ⟨hks _ (List.getElem_mem hi1), fun s hs' => ?_⟩
  have e : t.sortAt ks[i] = t.sortAt n.kids[i] := by
    have := congrArg (·[i]?) hs; simpa [hi1, hi2] using this
  rw [e]
  have hi3 : i < n.wants.length := by simp [NodeF.wants, n.kidSorts_length]; omega
  exact hn (n.kids[i], n.kidSorts[i]) (List.mem_iff_getElem.2 ⟨i, hi3, by simp [NodeF.wants]⟩) s hs'

/-- The literal at `i`, if its node is one: the one way a builder reads a value it can fold. -/
def litAt? (t : TermTable) (i : Nat) : Option Lit := (t.get? i).bind NodeF.lit?

theorem litAt?_get {t : TermTable} {i : Nat} {l : Lit} (h : t.litAt? i = some l) : t.get? i = some (.lit l) := by
  unfold litAt? at h
  cases hg : t.get? i with
  | none => simp [hg] at h
  | some n => simp only [hg, Option.bind_some] at h; rw [NodeF.lit?_some h]

theorem litAt?_den {t T : TermTable} (hle : t.Le T) {i : Nat} {l : Lit} (h : t.litAt? i = some l) (M : SolverModel) :
    T.den M i = l.val := by
  rw [den_get (hle _ _ (litAt?_get h))]
  rfl

theorem litAt?_le {t T : TermTable} (hle : t.Le T) {i : Nat} (hi : i < t.size) : T.litAt? i = t.litAt? i := by
  obtain ⟨n, hn⟩ := get?_of_lt hi
  simp only [litAt?, hn, hle _ _ hn]

theorem node_lit? {t : TermTable} {i : Nat} (hi : i < t.size) : (t.node i hi).lit? = t.litAt? i := by
  rw [litAt?, get?_node hi, Option.bind_some]

end TermTable

namespace B

/-- The node `n`, interned. -/
@[inline] def node (n : Node) : B (Tm n.sort) := fun st => st.mkNode n

def lit (b : Bool) : B (Tm .bool) := node (.lit (.bool b))

def not (a : Tm .bool) : B (Tm .bool) := node (.not a.id)

def or (a b : Tm .bool) : B (Tm .bool) := node (.or a.id b.id)

end B


/-! ## Building the encoder's terms

Each builder below makes one node as `Term`'s constructor of the same name does, or folds as the tree helper of the
same name did, so the table holds the trees the encoder used to build. What a builder gives is stated with `Made`:
the table only grows, and its claim holds in every table that keeps the one it built in, so a claim made once is read
in the last table without moving it. -/

@[simp] theorem toBool_bool (b : Bool) : (Val.bool b).toBool = b := rfl

/-- Whether `v` is built by constructor `k` of datatype `d`: a tester's value. -/
def Val.is (v : Val) (d k : Nat) : Bool := match v with
  | .ctor d' k' _ => d' == d && k' == k
  | _ => false

namespace Tm

/-- `x` at a sort equal to its own. -/
def cast {s s' : SmtSort} (_ : s = s') (x : Tm s) : Tm s' := ⟨x.id⟩

@[simp] theorem cast_id {s s' : SmtSort} (h : s = s') (x : Tm s) : (x.cast h).id = x.id := rfl

theorem Valid.cast {s s' : SmtSort} {t : TermTable} {x : Tm s} (h : s = s') (hx : x.Valid t) : (x.cast h).Valid t := by
  subst h; exact hx

end Tm

/-- Running a builder from `st` gave `r`: a table that keeps `st`'s, in each extension `T` of which `P T r.1` holds. -/
def Made {α : Type} (st : TermTable) (r : α × TermTable) (P : TermTable → α → Prop) : Prop :=
  st.Le r.2 ∧ ∀ T, r.2.Le T → P T r.1

/-- Closes `a.Le b` along the chain of `Le` hypotheses a run of binds leaves. -/
syntax "le_chain" : tactic
macro_rules
  | `(tactic| le_chain) =>
    `(tactic| first | exact TermTable.Le.refl _ | assumption | exact TermTable.Le.trans ‹_› (by le_chain))

/-- Closes `x.Valid t` from a validity of `x` at a table that a chain of `Le` hypotheses leads to `t` from. -/
syntax "valid_chain" : tactic
macro_rules
  | `(tactic| valid_chain) => `(tactic| first | assumption | exact Tm.Valid.le ‹_› (by le_chain))

namespace Made

variable {α β : Type} {st : TermTable} {P Q : TermTable → α → Prop}

theorem le {r : α × TermTable} (h : Made st r P) : st.Le r.2 := h.1

/-- The claim in the table built. -/
theorem here {r : α × TermTable} (h : Made st r P) : P r.2 r.1 := h.2 _ (TermTable.Le.refl _)

theorem mono {r : α × TermTable} (h : Made st r P) (hq : ∀ T a, r.2.Le T → P T a → Q T a) : Made st r Q :=
  ⟨h.1, fun T hT => hq T _ hT (h.2 T hT)⟩

theorem pure' {a : α} (h : ∀ T, st.Le T → Q T a) : Made st ((pure a : B α) st) Q := ⟨TermTable.Le.refl _, h⟩

theorem bind' {x : B α} {f : α → B β} {Q : TermTable → β → Prop} (hx : Made st (x st) P)
    (hf : ∀ a st', st.Le st' → (∀ T, st'.Le T → P T a) → Made st' (f a st') Q) :
    Made st ((x >>= f) st) Q := by
  have h := hf (x st).1 (x st).2 hx.1 hx.2
  exact ⟨hx.1.trans h.1, h.2⟩

/-- A claim made from a table that keeps `st`'s is made from `st`. -/
theorem of_le {st' : TermTable} {r : α × TermTable} (hle : st.Le st') (h : Made st' r P) : Made st r P :=
  ⟨hle.trans h.1, h.2⟩

end Made

theorem B.run_bind {α β : Type} (x : B α) (f : α → B β) (st : TermTable) : (x >>= f) st = f (x st).1 (x st).2 := rfl

theorem B.run_pure {α : Type} (a : α) (st : TermTable) : (pure a : B α) st = (a, st) := rfl


namespace B

def var (s : SmtSort) (n : Nat) : B (Tm s) := node (.var s n)
def param (s : SmtSort) (i : Nat) : B (Tm s) := node (.param s i)
def int (n : Int) : B (Tm .int) := node (.lit (.int n))
def str (x : Str) : B (Tm .str) := node (.lit (.str x))
def and (a b : Tm .bool) : B (Tm .bool) := node (.and a.id b.id)
def ite {s : SmtSort} (c : Tm .bool) (a b : Tm s) : B (Tm s) := node (.ite s c.id a.id b.id)
def eq {s : SmtSort} (a b : Tm s) : B (Tm .bool) := node (.eq s a.id b.id)
def lt (a b : Tm .int) : B (Tm .bool) := node (.lt a.id b.id)
def le (a b : Tm .int) : B (Tm .bool) := node (.le a.id b.id)
def add (a b : Tm .int) : B (Tm .int) := node (.add a.id b.id)
def sub (a b : Tm .int) : B (Tm .int) := node (.sub a.id b.id)
def mul (a b : Tm .int) : B (Tm .int) := node (.mul a.id b.id)
def div (a b : Tm .int) : B (Tm .int) := node (.div a.id b.id)
def mod (a b : Tm .int) : B (Tm .int) := node (.mod a.id b.id)
def len (a : Tm .str) : B (Tm .int) := node (.len a.id)
def cat (a b : Tm .str) : B (Tm .str) := node (.cat a.id b.id)
def slt (a b : Tm .str) : B (Tm .bool) := node (.slt a.id b.id)
def ctor (d k : Nat) (args : List (Σ s, Tm s)) : B (Tm (.dt d)) := node (.ctor d k (args.map (·.2.id)).toArray)
def is (d k : Nat) (a : Tm (.dt d)) : B (Tm .bool) := node (.is d k a.id)
def sel {s : SmtSort} (d k j : Nat) (a : Tm (.dt d)) : B (Tm s) := node (.sel s d k j a.id)
/-- `body` read at `args`: its `param i` is the `i`-th argument. -/
def call {s : SmtSort} (body : Tm s) (args : List (Σ s, Tm s)) : B (Tm s) :=
  node (.call s body.id (args.map (·.2.id)).toArray)

/-- `andT`: a `true` side gives the other. -/
def andT (a b : Tm .bool) : B (Tm .bool) := fun st =>
  if st.litAt? a.id = some (.bool true) then (b, st)
  else if st.litAt? b.id = some (.bool true) then (a, st)
  else and a b st

/-- What `f` builds of each of `xs`, left to right. -/
def mapL {α β : Type} (f : α → B β) : List α → B (List β)
  | [] => pure []
  | x :: xs => do
    let y ← f x
    let ys ← mapL f xs
    pure (y :: ys)

/-- `allT`: `true`, and each one before it. -/
def allT : List (Tm .bool) → B (Tm .bool)
  | [] => lit true
  | a :: r => do and a (← allT r)

/-- `anyT`: `false`, or each one before it. -/
def anyT : List (Tm .bool) → B (Tm .bool)
  | [] => lit false
  | a :: r => do or a (← anyT r)

/-- `sumT`: `0`, plus each one before it. -/
def sumT : List (Tm .int) → B (Tm .int)
  | [] => int 0
  | a :: r => do add a (← sumT r)

end B

section
open TermTable

/-- What running a builder from `st` gives: a table that keeps `st`'s, and a valid result. -/
structure Built {s : SmtSort} (st : TermTable) (r : Tm s × TermTable) : Prop where
  le : st.Le r.2
  valid : r.1.Valid r.2

variable {st : TermTable} {M : SolverModel}

theorem holds_of_lit {a : Tm .bool} (h : st.litAt? a.id = some (.bool true)) (M : SolverModel) : st.Holds M a := by
  simp only [Holds, litAt?_den (Le.refl _) h]; rfl

theorem B.andT_spec {a b : Tm .bool} (ha : a.Valid st) (hb : b.Valid st) :
    Built st (B.andT a b st) ∧
      ∀ M, ((B.andT a b st).2.Holds M (B.andT a b st).1 ↔ st.Holds M a ∧ st.Holds M b) := by
  unfold B.andT
  split
  · rename_i h
    exact ⟨⟨Le.refl _, hb⟩, fun M => ⟨fun hb' => ⟨holds_of_lit h M, hb'⟩, fun h' => h'.2⟩⟩
  split
  · rename_i h
    exact ⟨⟨Le.refl _, ha⟩, fun M => ⟨fun ha' => ⟨ha', holds_of_lit h M⟩, fun h' => h'.1⟩⟩
  · have hc : st.accepts (.and a.id b.id) = true :=
      accepts_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, ha.1, ha.2, hb.1, hb.2])
    refine ⟨⟨TermTable.mkNode_le _ _, TermTable.mkNode_valid hc⟩, fun M => ?_⟩
    simp only [B.and, B.node, Holds, TermTable.mkNode_den hc M, NodeF.map, NodeF.eval, Val.toBool]
    simp

end

namespace TermTable

/-- The values at a list of handles. -/
noncomputable def dens (t : TermTable) (M : SolverModel) (xs : List (Σ s, Tm s)) : List Val := xs.map fun x => t.den M x.2.id

/-- Each of `xs` names a node of its sort in `t`. -/
def AllValid (t : TermTable) (xs : List (Σ s, Tm s)) : Prop := ∀ x ∈ xs, x.2.Valid t

@[simp] theorem dens_append (t : TermTable) (M : SolverModel) (xs ys : List (Σ s, Tm s)) :
    t.dens M (xs ++ ys) = t.dens M xs ++ t.dens M ys := by
  simp [dens]

theorem AllValid.le {t t' : TermTable} {xs : List (Σ s, Tm s)} (h : t.AllValid xs) (hle : t.Le t') : t'.AllValid xs :=
  fun x hx => (h x hx).le hle

theorem dens_le {t t' : TermTable} (hle : t.Le t') (M : SolverModel) {xs : List (Σ s, Tm s)} (h : t.AllValid xs) :
    t'.dens M xs = t.dens M xs :=
  List.map_congr_left fun x hx => den_le hle M (h x hx).1

end TermTable

section
open TermTable
variable {st : TermTable}

theorem TermTable.mkNode_made {n : Node} (h : st.accepts n = true) :
    Made st (st.mkNode n) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = (n.map fun j M' => T.den M' j).eval M :=
  ⟨mkNode_le st n, fun T hT =>
    ⟨(mkNode_valid h).le hT, fun M => by rw [den_get (hT _ _ (mkNode_get h))]⟩⟩

/-- The made claim of a node whose children are valid at the sorts it wants: its value from theirs. -/
theorem B.node_made {n : Node} (h : ∀ p ∈ n.wants, p.1 < st.size ∧ ∀ s, p.2 = some s → st.sortAt p.1 = s) :
    Made st (B.node n st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = (n.map fun j M' => T.den M' j).eval M :=
  TermTable.mkNode_made (accepts_of h)

/-- Closes `node_made`'s hypothesis from the children's validity. -/
syntax "wants_valid" : tactic
macro_rules
  | `(tactic| wants_valid) => `(tactic| (simp only [NodeF.wants, NodeF.kids, NodeF.kidSorts, List.zip_cons_cons,
      List.zip_nil_left, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq, List.not_mem_nil,
      implies_true, and_true, Option.some.injEq, forall_eq'] <;>
      simp_all [Tm.Valid]))

theorem B.var_made (s : SmtSort) (n : Nat) : Made st (B.var s n st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = M.vars n :=
  B.node_made (by simp [NodeF.wants, NodeF.kids])

theorem B.param_made (s : SmtSort) (i : Nat) : Made st (B.param s i st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = M.params i :=
  B.node_made (by simp [NodeF.wants, NodeF.kids])

theorem B.int_made (n : Int) : Made st (B.int n st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int n :=
  B.node_made (by simp [NodeF.wants, NodeF.kids])

theorem B.str_made (x : Str) : Made st (B.str x st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .str x :=
  B.node_made (by simp [NodeF.wants, NodeF.kids])

theorem B.lit_made (b : Bool) : Made st (B.lit b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool b :=
  B.node_made (by simp [NodeF.wants, NodeF.kids])

theorem B.not_made {a : Tm .bool} (ha : a.Valid st) :
    Made st (B.not a st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool !(T.den M a.id).toBool :=
  B.node_made (by wants_valid)

theorem B.and_made {a b : Tm .bool} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.and a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).toBool && (T.den M b.id).toBool) :=
  B.node_made (by wants_valid)

/-- `andT` folds a `true` side away; on boolean values it is their conjunction, and a `false` left side makes it
`false` whatever the right side is. -/
theorem B.andT_made {a b : Tm .bool} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.andT a b st) fun T r => r.Valid T ∧ (∀ M x y, T.den M a.id = .bool x → T.den M b.id = .bool y →
      T.den M r.id = .bool (x && y)) ∧ ∀ M, T.den M a.id = .bool false → T.den M r.id = .bool false := by
  unfold B.andT
  split
  · rename_i h
    refine ⟨Le.refl _, fun T hT => ⟨hb.le hT, fun M x y hx hy => ?_, fun M hx => ?_⟩⟩
    · have := holds_of_lit h M
      rw [Holds, ← den_le hT M ha.1, hx] at this
      simp only [Val.toBool] at this
      rw [hy, this, Bool.true_and]
    · have := holds_of_lit h M
      rw [Holds, ← den_le hT M ha.1, hx] at this
      simp [Val.toBool] at this
  · split
    · rename_i h
      refine ⟨Le.refl _, fun T hT => ⟨ha.le hT, fun M x y hx hy => ?_, fun M hx => hx⟩⟩
      have := holds_of_lit h M
      rw [Holds, ← den_le hT M hb.1, hy] at this
      simp only [Val.toBool] at this
      rw [hx, this, Bool.and_true]
    · refine (B.node_made (n := .and a.id b.id) (by wants_valid)).mono fun T r _ h =>
        ⟨h.1, fun M x y hx hy => ?_, fun M hx => ?_⟩
      · rw [h.2 M]
        simp [NodeF.map, NodeF.eval, hx, hy, Val.toBool]
      · rw [h.2 M]
        simp [NodeF.map, NodeF.eval, hx, Val.toBool]

theorem B.or_made {a b : Tm .bool} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.or a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).toBool || (T.den M b.id).toBool) :=
  B.node_made (by wants_valid)

theorem B.ite_made {s : SmtSort} {c : Tm .bool} {a b : Tm s} (hc : c.Valid st) (ha : a.Valid st)
    (hb : b.Valid st) :
    Made st (B.ite c a b st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = if (T.den M c.id).toBool then T.den M a.id else T.den M b.id :=
  B.node_made (by wants_valid)

theorem B.eq_made {s : SmtSort} {a b : Tm s} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.eq a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool (T.den M a.id == T.den M b.id) :=
  B.node_made (by wants_valid)

theorem B.lt_made {a b : Tm .int} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.lt a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool (decide ((T.den M a.id).toInt < (T.den M b.id).toInt)) :=
  B.node_made (by wants_valid)

theorem B.le_made {a b : Tm .int} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.le a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool (decide ((T.den M a.id).toInt ≤ (T.den M b.id).toInt)) :=
  B.node_made (by wants_valid)

theorem B.add_made {a b : Tm .int} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.add a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int ((T.den M a.id).toInt + (T.den M b.id).toInt) :=
  B.node_made (by wants_valid)

theorem B.sub_made {a b : Tm .int} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.sub a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int ((T.den M a.id).toInt - (T.den M b.id).toInt) :=
  B.node_made (by wants_valid)

theorem B.mul_made {a b : Tm .int} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.mul a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int ((T.den M a.id).toInt * (T.den M b.id).toInt) :=
  B.node_made (by wants_valid)

theorem B.div_made {a b : Tm .int} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.div a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id =
      let x := (T.den M a.id).toInt
      let y := (T.den M b.id).toInt
      .int (if y = 0 then M.divZero x else x / y) :=
  B.node_made (by wants_valid)

theorem B.mod_made {a b : Tm .int} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.mod a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id =
      let x := (T.den M a.id).toInt
      let y := (T.den M b.id).toInt
      .int (if y = 0 then M.modZero x else x % y) :=
  B.node_made (by wants_valid)

theorem B.len_made {a : Tm .str} (ha : a.Valid st) :
    Made st (B.len a st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int (T.den M a.id).toStr.1.length :=
  B.node_made (by wants_valid)

theorem B.cat_made {a b : Tm .str} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.cat a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .str ((T.den M a.id).toStr ++ (T.den M b.id).toStr) :=
  B.node_made (by wants_valid)

theorem B.slt_made {a b : Tm .str} (ha : a.Valid st) (hb : b.Valid st) :
    Made st (B.slt a b st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = .bool (decide ((T.den M a.id).toStr.1 < (T.den M b.id).toStr.1)) :=
  B.node_made (by wants_valid)

theorem B.is_made {d k : Nat} {a : Tm (.dt d)} (ha : a.Valid st) :
    Made st (B.is d k a st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).is d k) :=
  B.node_made (by wants_valid)

theorem B.sel_made {s : SmtSort} {d k j : Nat} {a : Tm (.dt d)} (ha : a.Valid st) :
    Made st ((B.sel d k j a : B (Tm s)) st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = M.sel d k j (T.den M a.id) :=
  B.node_made (by wants_valid)

theorem B.ctor_made {d k : Nat} {args : List (Σ s, Tm s)} (ha : st.AllValid args) :
    Made st (B.ctor d k args st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .ctor d k (T.dens M args) :=
  (B.node_made fun p hp => by
    have h1 := (List.of_mem_zip hp).1
    have h2 := (List.of_mem_zip hp).2
    obtain ⟨x, hx, e⟩ : ∃ x ∈ args, x.2.id = p.1 := by simpa [NodeF.kids] using h1
    exact ⟨e ▸ (ha x hx).1, fun s hs => by simp [NodeF.kidSorts, hs] at h2⟩).mono
    fun _ _ _ h => ⟨h.1, fun M => by rw [h.2]; simp [NodeF.map, NodeF.eval, TermTable.dens]⟩

theorem B.call_made {s : SmtSort} {body : Tm s} {args : List (Σ s, Tm s)} (hb : body.Valid st)
    (ha : st.AllValid args) :
    Made st (B.call body args st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M args)) body.id := by
  have hn := B.node_made (st := st) (n := .call s body.id (args.map (·.2.id)).toArray) fun p hp => by
    simp only [NodeF.wants, NodeF.kids, NodeF.kidSorts, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hb.1, by simp [hb.2]⟩
    · have h1 := (List.of_mem_zip hp).1
      have h2 := (List.of_mem_zip hp).2
      obtain ⟨x, hx, e⟩ : ∃ x ∈ args, x.2.id = p.1 := by simpa using h1
      exact ⟨e ▸ (ha x hx).1, fun s hs => by simp [hs] at h2⟩
  refine hn.mono fun T r _ h => ⟨h.1, fun M => ?_⟩
  rw [h.2]
  simp only [NodeF.map, NodeF.eval, List.map_toArray, List.map_map]
  rfl

theorem B.mapL_made {α β : Type} {f : α → B β} {P : α → TermTable → β → Prop} {st0 : TermTable} :
    {st : TermTable} → st0.Le st → (xs : List α) →
    (∀ x ∈ xs, ∀ st', st0.Le st' → Made st' (f x st') (P x)) →
    Made st (B.mapL f xs st) fun T ys => Ir.Forall2 (fun x y => P x T y) xs ys
  | _, _, [], _ => Made.pure' fun _ _ => trivial
  | st, h0, x :: xs, hf => by
    show Made st ((f x >>= fun y => B.mapL f xs >>= fun ys => pure (y :: ys)) st) _
    refine Made.bind' (hf x List.mem_cons_self st h0) fun y st1 h1 hy => ?_
    refine Made.bind' (B.mapL_made (h0.trans h1) xs fun x' hx' st' h' =>
      hf x' (List.mem_cons_of_mem _ hx') st' h') fun ys st2 h2 hys => ?_
    exact Made.pure' fun T hT => ⟨hy T (h2.trans hT), hys T hT⟩

theorem B.anyT_made : {st : TermTable} → {as : List (Tm .bool)} → (∀ a ∈ as, a.Valid st) →
    Made st (B.anyT as st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool (as.any fun a => (T.den M a.id).toBool)
  | st, [], _ => (B.lit_made false).mono fun T _ _ h => ⟨h.1, fun M => by simp [h.2 M]⟩
  | st, a :: r, h => by
    show Made st ((B.anyT r >>= fun t => B.or a t) st) _
    refine Made.bind' (B.anyT_made fun x hx => h x (List.mem_cons_of_mem _ hx)) fun t st1 h1 ht => ?_
    have vo := B.or_made ((h a List.mem_cons_self).le h1) (ht _ (Le.refl _)).1
    refine vo.mono fun T x hT hx => ⟨hx.1, fun M => ?_⟩
    rw [hx.2 M, (ht T (vo.le.trans hT)).2 M]
    simp [Val.toBool]

theorem B.allT_made : {st : TermTable} → {as : List (Tm .bool)} → (∀ a ∈ as, a.Valid st) →
    Made st (B.allT as st) fun T r => r.Valid T ∧ ∀ M, (T.Holds M r ↔ ∀ a ∈ as, T.Holds M a)
  | st, [], _ => (B.lit_made true).mono fun T _ _ h => ⟨h.1, fun M => by simp [Holds, h.2, Val.toBool]⟩
  | st, a :: r, h => by
    show Made st ((B.allT r >>= fun t => B.and a t) st) _
    refine Made.bind' (B.allT_made fun x hx => h x (List.mem_cons_of_mem _ hx)) fun t st1 h1 ht => ?_
    refine (B.and_made ((h a List.mem_cons_self).le h1) (ht _ (Le.refl _)).1).mono fun T x hT hx => ⟨hx.1, fun M => ?_⟩
    have := (ht T (Made.le (B.and_made ((h a List.mem_cons_self).le h1) (ht _ (Le.refl _)).1) |>.trans hT)).2 M
    simp only [Holds, hx.2 M, Val.toBool, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp] at this ⊢
    exact and_congr Iff.rfl this

theorem B.sumT_made : {st : TermTable} → {as : List (Tm .int)} → (∀ a ∈ as, a.Valid st) →
    Made st (B.sumT as st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int (as.map fun a => (T.den M a.id).toInt).sum
  | st, [], _ => (B.int_made 0).mono fun T _ _ h => ⟨h.1, fun M => by simp [h.2 M]⟩
  | st, a :: r, h => by
    show Made st ((B.sumT r >>= fun t => B.add a t) st) _
    refine Made.bind' (B.sumT_made fun x hx => h x (List.mem_cons_of_mem _ hx)) fun t st1 h1 ht => ?_
    have vo := B.add_made ((h a List.mem_cons_self).le h1) (ht _ (Le.refl _)).1
    refine vo.mono fun T x hT hx => ⟨hx.1, fun M => ?_⟩
    rw [hx.2 M, (ht T (vo.le.trans hT)).2 M]
    simp [Val.toInt]

end

/-! ## Builders typed by their table

Each makes one node from handles of `t` and proves that the node fits, so nothing is checked at run time; its claim is
the value of what it built. -/

/-- Arguments in `t`: plain handles with one proof, so moving them to a table that keeps `t` costs nothing. -/
structure ArgsIn (t : TermTable) where
  args : List (Σ s, Tm s)
  valid : t.AllValid args

@[inline] def ArgsIn.lift {t t' : TermTable} (as : ArgsIn t) (h : t.Le t') : ArgsIn t' := ⟨as.args, as.valid.le h⟩

@[inline] def ArgsIn.nil {t : TermTable} : ArgsIn t := ⟨[], fun _ h => nomatch h⟩

@[inline] def ArgsIn.cons {t : TermTable} {s : SmtSort} (x : TmIn t s) (as : ArgsIn t) : ArgsIn t :=
  ⟨⟨s, x.tm⟩ :: as.args, List.forall_mem_cons.2 ⟨x.valid, as.valid⟩⟩

@[simp] theorem ArgsIn.lift_args {t t' : TermTable} (as : ArgsIn t) (h : t.Le t') : (as.lift h).args = as.args := rfl

/-- Plain values in `t` with one proof, as `ArgsIn`: `V` says that a value's handles are in a table. -/
structure ListIn {β : Type} (V : TermTable → β → Prop) (t : TermTable) where
  ids : List β
  valid : ∀ x ∈ ids, V t x

/-- Boolean handles in `t`. -/
abbrev GoalsIn := ListIn (@Tm.Valid .bool)

@[inline] def GoalsIn.lift {t t' : TermTable} (g : GoalsIn t) (h : t.Le t') : GoalsIn t' :=
  ⟨g.ids, fun x hx => (g.valid x hx).le h⟩

instance {t : TermTable} : Append (GoalsIn t) where
  append a b := ⟨a.ids ++ b.ids, fun x hx => (List.mem_append.1 hx).elim (a.valid x) (b.valid x)⟩

theorem holds_ite {X : TermTable} {M : SolverModel} {r c a b : Tm .bool}
    (h : X.den M r.id = if (X.den M c.id).toBool then X.den M a.id else X.den M b.id) :
    X.Holds M r ↔ (X.Holds M c → X.Holds M a) ∧ (¬ X.Holds M c → X.Holds M b) := by
  unfold TermTable.Holds; rw [h]; split <;> simp_all

namespace G

variable {t : TermTable} {s : SmtSort}

/-- The node `n`, interned, from the proof that it fits at the end of `t`. -/
@[inline] def node (n : Node) (h : Seg.Fits t.get? t.size n) : Grown t (TmIn · n.sort) :=
  let r := t.mk n h
  ⟨r.1.1, r.2.1, ⟨r.1.2, TermTable.get?_lt r.2.2, TermTable.sortAt_get r.2.2⟩⟩

theorem node_den {n : Node} {h : Seg.Fits t.get? t.size n} (M : SolverModel) :
    (node n h).den M = (n.map fun j M' => t.den M' j).eval M := by
  have hg := (t.mk n h).2.2
  have hle := (t.mk n h).2.1
  simp only [node, Grown.den, TmIn.den]
  rw [TermTable.den_get hg]
  congr 1
  exact NodeF.map_congr fun j hj => funext fun M' => TermTable.den_le hle M' (h.below j hj)

def lit (b : Bool) : Grown t (TmIn · .bool) := node (.lit (.bool b)) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def ite (c : TmIn t .bool) (a b : TmIn t s) : Grown t (TmIn · s) :=
  node (.ite s c.id a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, c.id_lt, c.sortAt_id, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def is (d k : Nat) (a : TmIn t (.dt d)) : Grown t (TmIn · .bool) :=
  node (.is d k a.id) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id]))

def sel (d k j : Nat) (a : TmIn t (.dt d)) : Grown t (TmIn · s) :=
  node (.sel s d k j a.id) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id]))

def not (a : TmIn t .bool) : Grown t (TmIn · .bool) :=
  node (.not a.id) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id]))

def and (a b : TmIn t .bool) : Grown t (TmIn · .bool) :=
  node (.and a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def or (a b : TmIn t .bool) : Grown t (TmIn · .bool) :=
  node (.or a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def eq (a b : TmIn t s) : Grown t (TmIn · .bool) :=
  node (.eq s a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def add (a b : TmIn t .int) : Grown t (TmIn · .int) :=
  node (.add a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def lt (a b : TmIn t .int) : Grown t (TmIn · .bool) :=
  node (.lt a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def le (a b : TmIn t .int) : Grown t (TmIn · .bool) :=
  node (.le a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def param (s : SmtSort) (i : Nat) : Grown t (TmIn · s) :=
  node (.param s i) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def var (s : SmtSort) (n : Nat) : Grown t (TmIn · s) :=
  node (.var s n) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def int (n : Int) : Grown t (TmIn · .int) := node (.lit (.int n)) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def str (x : Str) : Grown t (TmIn · .str) := node (.lit (.str x)) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def ctor (d k : Nat) (as : ArgsIn t) : Grown t (TmIn · (.dt d)) :=
  node (.ctor d k (as.args.map (·.2.id)).toArray) (TermTable.fits_of fun p hp => by
    have h1 := (List.of_mem_zip hp).1
    have h2 := (List.of_mem_zip hp).2
    obtain ⟨x, hx, e⟩ : ∃ x ∈ as.args, x.2.id = p.1 := by simpa [NodeF.kids] using h1
    exact ⟨e ▸ (as.valid x hx).1, fun s hs => by simp [NodeF.kidSorts, hs] at h2⟩)

/-- `body` read at `as`: its `param i` is the `i`-th argument. -/
def call (body : TmIn t s) (as : ArgsIn t) : Grown t (TmIn · s) :=
  node (.call s body.id (as.args.map (·.2.id)).toArray) (TermTable.fits_of fun p hp => by
    simp only [NodeF.wants, NodeF.kids, NodeF.kidSorts, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨body.id_lt, by simp [body.sortAt_id]⟩
    · have h1 := (List.of_mem_zip hp).1
      have h2 := (List.of_mem_zip hp).2
      obtain ⟨x, hx, e⟩ : ∃ x ∈ as.args, x.2.id = p.1 := by simpa using h1
      exact ⟨e ▸ (as.valid x hx).1, fun s hs => by simp [hs] at h2⟩)

theorem lit_den (b : Bool) (M : SolverModel) : (lit (t := t) b).den M = .bool b := node_den M

theorem int_den (n : Int) (M : SolverModel) : (int (t := t) n).den M = .int n := node_den M

theorem ite_den (c : TmIn t .bool) (a b : TmIn t s) (M : SolverModel) :
    (ite c a b).den M = if (c.den M).toBool then a.den M else b.den M := node_den M

theorem is_den {d k : Nat} (a : TmIn t (.dt d)) (M : SolverModel) : (is d k a).den M = .bool ((a.den M).is d k) :=
  node_den M

theorem sel_den {d k j : Nat} (a : TmIn t (.dt d)) (M : SolverModel) :
    (sel d k j a : Grown t (TmIn · s)).den M = M.sel d k j (a.den M) := node_den M

theorem not_den (a : TmIn t .bool) (M : SolverModel) : (not a).den M = .bool !(a.den M).toBool := node_den M

theorem and_den (a b : TmIn t .bool) (M : SolverModel) :
    (and a b).den M = .bool ((a.den M).toBool && (b.den M).toBool) := node_den M

theorem or_den (a b : TmIn t .bool) (M : SolverModel) :
    (or a b).den M = .bool ((a.den M).toBool || (b.den M).toBool) := node_den M

theorem eq_den (a b : TmIn t s) (M : SolverModel) : (eq a b).den M = .bool (a.den M == b.den M) := node_den M

theorem add_den (a b : TmIn t .int) (M : SolverModel) :
    (add a b).den M = .int ((a.den M).toInt + (b.den M).toInt) := node_den M

theorem lt_den (a b : TmIn t .int) (M : SolverModel) :
    (lt a b).den M = .bool (decide ((a.den M).toInt < (b.den M).toInt)) := node_den M
theorem le_den (a b : TmIn t .int) (M : SolverModel) :
    (le a b).den M = .bool (decide ((a.den M).toInt ≤ (b.den M).toInt)) := node_den M

theorem param_den (i : Nat) (M : SolverModel) : (param (t := t) s i).den M = M.params i := node_den M

theorem var_den (n : Nat) (M : SolverModel) : (var (t := t) s n).den M = M.vars n := node_den M

theorem ctor_den (d k : Nat) (as : ArgsIn t) (M : SolverModel) : (ctor d k as).den M = .ctor d k (t.dens M as.args) := by
  exact (node_den M).trans (by simp [NodeF.map, NodeF.eval, TermTable.dens])

theorem call_den (body : TmIn t s) (as : ArgsIn t) (M : SolverModel) :
    (call body as).den M = body.den (M.at (t.dens M as.args)) := by
  exact (node_den M).trans (by simp only [NodeF.map, NodeF.eval, List.map_toArray, List.map_map]; rfl)

/-- `anyT`: `false`, or each one before it. -/
def anyT {t : TermTable} : (as : List (Tm .bool)) → (∀ a ∈ as, a.Valid t) → Grown t (TmIn · .bool)
  | [], _ => lit false
  | a :: r, h => (anyT r fun x hx => h x (.tail _ hx)).bind fun hl rest => or ⟨a.id, (h a (.head _)).le hl⟩ rest

theorem anyT_den {t : TermTable} : (as : List (Tm .bool)) → (h : ∀ a ∈ as, a.Valid t) → (M : SolverModel) →
    (anyT as h).den M = .bool (as.any fun a => (t.den M a.id).toBool)
  | [], _, M => lit_den false M
  | a :: r, h, M => by
    have ih := anyT_den r (fun x hx => h x (.tail _ hx)) M
    rw [anyT, Grown.bind_den, or_den, Grown.val_den, ih]
    simp only [TmIn.den, TermTable.den_le (anyT r fun x hx => h x (.tail _ hx)).le M (h a (.head _)).1,
      List.any_cons, Val.toBool]

/-- `allT`: `true`, and each one before it. -/
def allT {t : TermTable} : (as : List (Tm .bool)) → (∀ a ∈ as, a.Valid t) → Grown t (TmIn · .bool)
  | [], _ => lit true
  | a :: r, h => (allT r fun x hx => h x (.tail _ hx)).bind fun hl rest => and ⟨a.id, (h a (.head _)).le hl⟩ rest

theorem allT_den {t : TermTable} : (as : List (Tm .bool)) → (h : ∀ a ∈ as, a.Valid t) → (M : SolverModel) →
    (allT as h).den M = .bool (as.all fun a => (t.den M a.id).toBool)
  | [], _, M => lit_den true M
  | a :: r, h, M => by
    have ih := allT_den r (fun x hx => h x (.tail _ hx)) M
    rw [allT, Grown.bind_den, and_den, Grown.val_den, ih]
    simp only [TmIn.den, TermTable.den_le (allT r fun x hx => h x (.tail _ hx)).le M (h a (.head _)).1,
      List.all_cons, Val.toBool]

theorem _root_.Tazuna.Smt.TmIn.den_lit {s : SmtSort} (x : TmIn t s) {l : Lit} (h : x.node.lit? = some l) (M : SolverModel) :
    x.den M = l.val :=
  TermTable.litAt?_den (.refl t) (by rw [← TermTable.node_lit? x.id_lt]; exact h) M

/-- `and`, where a `true` side gives the other. -/
def andT (a b : TmIn t .bool) : Grown t (TmIn · .bool) :=
  if a.node.lit? = some (.bool true) then .pure b
  else if b.node.lit? = some (.bool true) then .pure a
  else and a b

theorem andT_den (a b : TmIn t .bool) (M : SolverModel) :
    ((andT a b).den M).toBool = ((a.den M).toBool && (b.den M).toBool) := by
  unfold andT
  split
  · rename_i h
    rw [Grown.pure_den, a.den_lit h]
    rfl
  · split
    · rename_i h
      rw [Grown.pure_den, b.den_lit h, Lit.val, toBool_bool, Bool.and_true]
    · rw [and_den]
      rfl

/-! What the boolean builders' values mean, read as `Holds` in a table that keeps theirs. -/

theorem _root_.Tazuna.Smt.TmIn.holds_at {X : TermTable} (x : TmIn t .bool) (h : t.Le X) (M : SolverModel) :
    X.Holds M x.tm ↔ (x.den M).toBool = true := by
  show (X.den M x.id).toBool = true ↔ _
  rw [TmIn.den_at x h]

theorem lit_holds (b : Bool) : (lit (t := t) b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ b = true) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Grown.val_den, lit_den, toBool_bool]

theorem lit_keeps (b : Bool) : (lit (t := t) b).Keeps fun X c => ∀ M, X.den M c.id = .bool b :=
  fun X hX M => by rw [TmIn.den_at _ hX, Grown.val_den, lit_den]

theorem var_keeps (s : SmtSort) (n : Nat) : (var (t := t) s n).Keeps fun X c => ∀ M, X.den M c.id = M.vars n :=
  fun X hX M => by rw [TmIn.den_at _ hX, Grown.val_den, var_den]

theorem add_keeps (a b : TmIn t .int) :
    (add a b).Keeps fun X c => ∀ M, X.den M c.id = .int ((X.den M a.id).toInt + (X.den M b.id).toInt) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Grown.val_den, add_den, TmIn.den_at a ((add a b).le.trans hX),
      TmIn.den_at b ((add a b).le.trans hX)]

theorem int_keeps (n : Int) : (int (t := t) n).Keeps fun X c => ∀ M, X.den M c.id = .int n :=
  fun X hX M => by rw [TmIn.den_at _ hX, Grown.val_den, int_den]

theorem lt_keeps (a b : TmIn t .int) :
    (lt a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (decide ((X.den M a.id).toInt < (X.den M b.id).toInt)) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Grown.val_den, lt_den, TmIn.den_at a ((lt a b).le.trans hX),
      TmIn.den_at b ((lt a b).le.trans hX)]

theorem le_keeps (a b : TmIn t .int) :
    (le a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (decide ((X.den M a.id).toInt ≤ (X.den M b.id).toInt)) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Grown.val_den, le_den, TmIn.den_at a ((le a b).le.trans hX),
      TmIn.den_at b ((le a b).le.trans hX)]

theorem eq_keeps (a b : TmIn t s) :
    (eq a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (X.den M a.id == X.den M b.id) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Grown.val_den, eq_den, TmIn.den_at a ((eq a b).le.trans hX),
      TmIn.den_at b ((eq a b).le.trans hX)]

theorem is_keeps {d k : Nat} (a : TmIn t (.dt d)) :
    (is d k a).Keeps fun X c => ∀ M, X.den M c.id = .bool ((X.den M a.id).is d k) :=
  fun X hX M => by rw [TmIn.den_at _ hX, Grown.val_den, is_den, TmIn.den_at a ((is d k a).le.trans hX)]

theorem sel_keeps {d k j : Nat} (a : TmIn t (.dt d)) :
    (sel d k j a : Grown t (TmIn · s)).Keeps fun X c => ∀ M, X.den M c.id = M.sel d k j (X.den M a.id) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Grown.val_den, sel_den, TmIn.den_at a ((sel d k j a : Grown t (TmIn · s)).le.trans hX)]

theorem not_keeps (a : TmIn t .bool) :
    (not a).Keeps fun X c => ∀ M, X.den M c.id = .bool !(X.den M a.id).toBool :=
  fun X hX M => by rw [TmIn.den_at _ hX, Grown.val_den, not_den, TmIn.den_at a ((not a).le.trans hX)]

theorem not_holds (a : TmIn t .bool) : (not a).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ¬ X.Holds M a.tm) :=
  fun X hX M => by
    rw [TmIn.holds_at _ hX, Grown.val_den, not_den, toBool_bool, TmIn.holds_at a ((not a).le.trans hX)]
    simp

theorem or_keeps (a b : TmIn t .bool) :
    (or a b).Keeps fun X c => ∀ M, X.den M c.id = .bool ((X.den M a.id).toBool || (X.den M b.id).toBool) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Grown.val_den, or_den, TmIn.den_at a ((or a b).le.trans hX),
      TmIn.den_at b ((or a b).le.trans hX)]

theorem or_holds (a b : TmIn t .bool) :
    (or a b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.tm ∨ X.Holds M b.tm) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Grown.val_den, or_den, toBool_bool, TmIn.holds_at a ((or a b).le.trans hX),
    TmIn.holds_at b ((or a b).le.trans hX), Bool.or_eq_true]

theorem and_holds (a b : TmIn t .bool) :
    (and a b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.tm ∧ X.Holds M b.tm) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Grown.val_den, and_den, toBool_bool, TmIn.holds_at a ((and a b).le.trans hX),
    TmIn.holds_at b ((and a b).le.trans hX), Bool.and_eq_true]

theorem andT_holds (a b : TmIn t .bool) :
    (andT a b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.tm ∧ X.Holds M b.tm) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Grown.val_den, andT_den, TmIn.holds_at a ((andT a b).le.trans hX),
    TmIn.holds_at b ((andT a b).le.trans hX), Bool.and_eq_true]

theorem ite_keeps (c : TmIn t .bool) (a b : TmIn t s) : (ite c a b).Keeps fun X r =>
    ∀ M, X.den M r.id = if (X.den M c.id).toBool then X.den M a.id else X.den M b.id := fun X hX M => by
  have hle := (ite c a b).le.trans hX
  rw [TmIn.den_at _ hX, Grown.val_den, ite_den, TmIn.den_at c hle, TmIn.den_at a hle, TmIn.den_at b hle]

theorem ite_holds (c a b : TmIn t .bool) : (ite c a b).Keeps fun X r =>
    ∀ M, (X.Holds M r.tm ↔ (X.Holds M c.tm → X.Holds M a.tm) ∧ (¬ X.Holds M c.tm → X.Holds M b.tm)) :=
  fun X hX M => holds_ite (ite_keeps c a b X hX M)

theorem and_keeps (a b : TmIn t .bool) : (and a b).Keeps fun X r =>
    ∀ M, X.den M r.id = .bool ((X.den M a.id).toBool && (X.den M b.id).toBool) := fun X hX M => by
  have hle := (and a b).le.trans hX
  rw [TmIn.den_at _ hX, Grown.val_den, and_den, TmIn.den_at a hle, TmIn.den_at b hle]

theorem anyT_holds (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (anyT as h).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∃ a ∈ as, X.Holds M a) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Grown.val_den, anyT_den, toBool_bool, List.any_eq_true]
  exact exists_congr fun a => and_congr_right fun ha => by
    rw [TermTable.Holds, TermTable.den_le ((anyT as h).le.trans hX) M (h a ha).1]

theorem anyT_keeps (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (anyT as h).Keeps fun X c => ∀ M, X.den M c.id = .bool (as.any fun a => (X.den M a.id).toBool) := fun X hX M => by
  rw [TmIn.den_at _ hX, Grown.val_den, anyT_den]
  congr 1
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true]
  exact exists_congr fun a => and_congr_right fun ha => by rw [TermTable.den_le ((anyT as h).le.trans hX) M (h a ha).1]

theorem allT_holds (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (allT as h).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∀ a ∈ as, X.Holds M a) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Grown.val_den, allT_den, toBool_bool, List.all_eq_true]
  exact forall_congr' fun a => imp_congr_right fun ha => by
    rw [TermTable.Holds, TermTable.den_le ((allT as h).le.trans hX) M (h a ha).1]

/-- What `f` builds of each of `rest`, left to right, from a table that keeps `f`'s, each read by `out` as a plain value
whose handles `V` keeps in later tables. -/
def mapT.go {α β : Type} {V : TermTable → β → Prop} {F : TermTable → Type}
    (out : {u : TermTable} → F u → {b : β // V u b}) (hV : ∀ {u u' : TermTable} {b : β}, V u b → u.Le u' → V u' b)
    {t : TermTable} {ks : List α} (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u F) {s : TermTable} :
    (rest : List α) → (∀ k ∈ rest, k ∈ ks) → t.Le s → Grown s (ListIn V)
  | [], _, _ => .pure ⟨[], fun _ h => nomatch h⟩
  | k :: rest, hsub, hs => (f hs k (hsub k (.head _))).bind fun hl x =>
    -- Read before the rest: `out` takes the table, which must not stay referenced while the rest grows it.
    let b := out x
    (mapT.go out hV f rest (fun k' hk => hsub k' (.tail _ hk)) (hs.trans hl)).bind fun hl' xs =>
    .pure ⟨b.1 :: xs.ids, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hV b.2 hl'
      · exact xs.valid y hy⟩

/-- What `f` builds of each of `ks`, left to right, read by `out`. `f` is passed down unchanged, not rewrapped per
element. -/
def mapT {α β : Type} {V : TermTable → β → Prop} {F : TermTable → Type}
    (out : {u : TermTable} → F u → {b : β // V u b}) (hV : ∀ {u u' : TermTable} {b : β}, V u b → u.Le u' → V u' b)
    {t : TermTable} (ks : List α) (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u F) : Grown t (ListIn V) :=
  mapT.go out hV f ks (fun _ h => h) (.refl t)

theorem mapT.go_keeps {α β : Type} {V : TermTable → β → Prop} {F : TermTable → Type}
    {out : {u : TermTable} → F u → {b : β // V u b}} {hV : ∀ {u u' : TermTable} {b : β}, V u b → u.Le u' → V u' b}
    {R : α → TermTable → β → Prop} {t : TermTable} {ks : List α}
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u F)
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u), (f hle k hk).Keeps fun X c => R k X (out c).1) :
    {s : TermTable} → (rest : List α) → (hsub : ∀ k ∈ rest, k ∈ ks) → (hs : t.Le s) →
    (mapT.go out hV f rest hsub hs).Keeps fun X r => Ir.Forall2 (fun k x => R k X x) rest r.ids
  | _, [], _, _ => fun _ _ => trivial
  | _, k :: rest, hsub, hs => fun X hX => by
    have ih := mapT.go_keeps (V := V) (out := out) (hV := hV) (R := R) f hf rest (fun k' hk => hsub k' (.tail _ hk))
      (hs.trans (f hs k (hsub k (.head _))).le)
    exact ⟨hf k _ hs X ((mapT.go out hV f rest _ _).le.trans hX), ih X hX⟩

/-- Each of `mapT`'s values meets what its builder claims of it, in every table that keeps theirs. -/
theorem mapT_keeps {α β : Type} {V : TermTable → β → Prop} {F : TermTable → Type}
    {out : {u : TermTable} → F u → {b : β // V u b}} {hV : ∀ {u u' : TermTable} {b : β}, V u b → u.Le u' → V u' b}
    {R : α → TermTable → β → Prop} {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u F)
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u), (f hle k hk).Keeps fun X c => R k X (out c).1) :
    (mapT out hV ks f).Keeps fun X r => Ir.Forall2 (fun k x => R k X x) ks r.ids :=
  mapT.go_keeps (V := V) (out := out) (hV := hV) (R := R) f hf ks _ _

/-- The disjunction of what `f` builds of each of `ks`. -/
def anyMap {α : Type} {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u (TmIn · .bool)) : Grown t (TmIn · .bool) :=
  (mapT TmIn.plain Tm.Valid.le ks f).bind fun _ r => anyT r.ids r.valid

/-- The conjunction of what `f` builds of each of `ks`. -/
def allMap {α : Type} {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u (TmIn · .bool)) : Grown t (TmIn · .bool) :=
  (mapT TmIn.plain Tm.Valid.le ks f).bind fun _ r => allT r.ids r.valid

theorem anyMap_iff {α : Type} (Q : α → TermTable → SolverModel → Prop) {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u (TmIn · .bool))
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u),
      (f hle k hk).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ Q k X M)) :
    (anyMap ks f).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∃ k ∈ ks, Q k X M) := by
  unfold anyMap
  refine Grown.Keeps.bind (mapT_keeps (R := fun k X c => ∀ M, (X.Holds M c ↔ Q k X M)) ks f hf) fun _ r hr => ?_
  refine (anyT_holds _ _).mono fun X hX hc M => ?_
  rw [hc M]
  exact Ir.forall2_exists_iff (fun _ _ h => h M) (hr X ((anyT _ _).le.trans hX))

theorem allMap_iff {α : Type} (Q : α → TermTable → SolverModel → Prop) {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u (TmIn · .bool))
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u),
      (f hle k hk).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ Q k X M)) :
    (allMap ks f).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∀ k ∈ ks, Q k X M) := by
  unfold allMap
  refine Grown.Keeps.bind (mapT_keeps (R := fun k X c => ∀ M, (X.Holds M c ↔ Q k X M)) ks f hf) fun _ r hr => ?_
  refine (allT_holds _ _).mono fun X hX hc M => ?_
  rw [hc M]
  exact Ir.forall2_all_iff (fun _ _ h => h M) (hr X ((allT _ _).le.trans hX))

end G

/-- A condition built as the literal `true` holds. -/
theorem TmIn.holds_of_lit {t : TermTable} (a : TmIn t .bool) (h : a.node.lit? = some (.bool true)) {X : TermTable}
    (hX : t.Le X) (M : SolverModel) : X.Holds M a.tm := by
  rw [a.holds_at hX, a.den_lit h]; rfl

/-- A value read where it is needed: `build` makes its nodes in the table there is by then, and nothing does where no
one reads it. -/
structure Read (t : TermTable) (s : SmtSort) where
  build : {u : TermTable} → t.Le u → Grown u (TmIn · s)

namespace Read

variable {t t' : TermTable} {s : SmtSort}

@[inline] def of (x : TmIn t s) : Read t s := ⟨fun h => .pure (x.lift h)⟩

@[inline] def lift (x : Read t s) (h : t.Le t') : Read t' s := ⟨fun h' => x.build (h.trans h')⟩

/-- The value read is `w` in every model where `E` holds. -/
def When (x : Read t s) (E : SolverModel → Prop) (w : SolverModel → Val) : Prop :=
  ∀ ⦃u : TermTable⦄ (h : t.Le u), (x.build h).Keeps fun X y => ∀ M, E M → X.den M y.id = w M

theorem When.lift {x : Read t s} {E : SolverModel → Prop} {w : SolverModel → Val} (hx : x.When E w) (h : t.Le t') :
    (x.lift h).When E w := fun _ h' => hx (h.trans h')

theorem when_of (x : TmIn t s) (E : SolverModel → Prop) : (Read.of x).When E x.den :=
  fun _ h _ hX M _ => x.den_at (h.trans hX) M

/-- The value read is `w` in every model. -/
abbrev Gives (x : Read t s) (w : SolverModel → Val) : Prop := x.When (fun _ => True) w

theorem gives_of (x : TmIn t s) : (Read.of x).Gives x.den := when_of x _

/-- Field `j` of constructor `k` of the value, whatever constructor builds it. -/
@[inline] def sel {d : Nat} (x : Read t (.dt d)) (k j : Nat) : Read t s :=
  ⟨fun h => (x.build h).bind fun _ y => G.sel d k j y⟩

theorem When.sel {d : Nat} {x : Read t (.dt d)} {E : SolverModel → Prop} {w : SolverModel → Val} (hx : x.When E w)
    (k j : Nat) : (x.sel k j : Read t s).When E fun M => M.sel d k j (w M) := fun _ h => by
  dsimp only [Read.sel]
  exact Grown.Keeps.bind (hx h) fun _ y hy => (G.sel_keeps y).mono fun X hX hr M hE => by
    rw [hr M, hy X ((Grown.le _).trans hX) M hE]

/-- Whether constructor `k` builds the value. -/
@[inline] def is {d : Nat} (x : Read t (.dt d)) (k : Nat) : Read t .bool :=
  ⟨fun h => (x.build h).bind fun _ y => G.is d k y⟩

theorem When.is {d : Nat} {x : Read t (.dt d)} {E : SolverModel → Prop} {w : SolverModel → Val} (hx : x.When E w)
    (k : Nat) : (x.is k).When E fun M => .bool ((w M).is d k) := fun _ h => by
  dsimp only [Read.is]
  exact Grown.Keeps.bind (hx h) fun _ y hy => (G.is_keeps y).mono fun X hX hr M hE => by
    rw [hr M, hy X ((Grown.le _).trans hX) M hE]

/-- The variable `n`. -/
@[inline] def var (s : SmtSort) (n : Nat) : Read t s := ⟨fun _ => G.var s n⟩

theorem gives_var (s : SmtSort) (n : Nat) : (Read.var (t := t) s n).Gives fun M => M.vars n :=
  fun _ _ => (G.var_keeps s n).mono fun _ _ h M _ => h M

end Read

/-- A value an untyped builder gave, with its claim in every table that keeps the one it is in. -/
structure Claimed {α : Type} (P : TermTable → α → Prop) (u : TermTable) where
  val : α
  holds : ∀ T, u.Le T → P T val

/-- What the untyped builder `x` builds from `t`, with the claim `h` of it: how typed builders reach untyped layers
until those are typed. -/
@[inline, irreducible] def B.grown {α : Type} {P : TermTable → α → Prop} {t : TermTable} (x : B α) (h : Made t (x t) P) :
    Grown t (Claimed P) :=
  let r := x t
  ⟨r.2, h.1, ⟨r.1, h.2⟩⟩

theorem B.grown_keeps {α : Type} {P : TermTable → α → Prop} {t : TermTable} (x : B α) (h : Made t (x t) P) :
    (B.grown x h).Keeps fun X r => P X r.val :=
  fun X hX => (B.grown x h).val.holds X hX

theorem B.grown_holds {α : Type} {P Q : TermTable → α → Prop} {t : TermTable} (x : B α) (h : Made t (x t) P)
    (hQ : Made t (x t) Q) : (B.grown x h).Keeps fun X r => Q X r.val := by
  unfold B.grown; exact hQ.2

/-- Runs the typed reader `f` on `x` where `x` is valid in the table, and `other` where it is not, which no caller that
keeps its handles valid reaches: how untyped callers reach typed readers until they are typed. -/
@[inline] def B.typed {α : Type} {s : SmtSort} {F : TermTable → Type} (x : Tm s)
    (f : {t : TermTable} → TmIn t s → Grown t F) (out : {t : TermTable} → F t → α) (other : B α) : B α := fun st =>
  if h : x.Valid st then
    let r := f ⟨x.id, h⟩
    (out r.val, r.tab)
  else other st

theorem B.typed_made {α : Type} {s : SmtSort} {F : TermTable → Type} {x : Tm s} {st : TermTable} (h : x.Valid st)
    {f : {t : TermTable} → TmIn t s → Grown t F} {out : {t : TermTable} → F t → α} {other : B α}
    {P : TermTable → α → Prop} (hf : ∀ T, (f ⟨x.id, h⟩).tab.Le T → P T (out (f ⟨x.id, h⟩).val)) :
    Made st (B.typed x f out other st) P := by
  simp only [B.typed, h, dite_true]
  exact ⟨(f _).le, hf⟩

theorem B.typed_den {s s' : SmtSort} {x : Tm s} {st : TermTable} (h : x.Valid st)
    {f : {t : TermTable} → TmIn t s → Grown t (TmIn · s')} {other : B (Tm s')} {V : SolverModel → Val → Val}
    (hf : ∀ M, (f ⟨x.id, h⟩).den M = V M (st.den M x.id)) :
    Made st (B.typed x f TmIn.tm other st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = V M (T.den M x.id) :=
  B.typed_made h fun T hT => ⟨(f _).val.valid.le hT, fun M => by
    show T.den M (f _).val.id = _
    rw [TermTable.den_le hT M (f _).val.id_lt, TermTable.den_le ((f _).le.trans hT) M h.1]
    exact hf M⟩

/-- `B.typed` for a reader of two handles. -/
@[inline] def B.typed₂ {α : Type} {s s' : SmtSort} {F : TermTable → Type} (x : Tm s) (y : Tm s')
    (f : {t : TermTable} → TmIn t s → TmIn t s' → Grown t F) (out : {t : TermTable} → F t → α) (other : B α) : B α :=
  fun st =>
    if h : x.Valid st ∧ y.Valid st then
      let r := f ⟨x.id, h.1⟩ ⟨y.id, h.2⟩
      (out r.val, r.tab)
    else other st

theorem B.typed₂_den {s s' s'' : SmtSort} {x : Tm s} {y : Tm s'} {st : TermTable} (hx : x.Valid st) (hy : y.Valid st)
    {f : {t : TermTable} → TmIn t s → TmIn t s' → Grown t (TmIn · s'')} {other : B (Tm s'')}
    {V : SolverModel → Val → Val → Val} (hf : ∀ M, (f ⟨x.id, hx⟩ ⟨y.id, hy⟩).den M = V M (st.den M x.id) (st.den M y.id)) :
    Made st (B.typed₂ x y f TmIn.tm other st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = V M (T.den M x.id) (T.den M y.id) := by
  simp only [B.typed₂, hx, hy, and_self, dite_true]
  refine ⟨(f _ _).le, fun T hT => ⟨(f _ _).val.valid.le hT, fun M => ?_⟩⟩
  show T.den M (f _ _).val.id = _
  rw [TermTable.den_le hT M (f _ _).val.id_lt, TermTable.den_le ((f _ _).le.trans hT) M hx.1,
    TermTable.den_le ((f _ _).le.trans hT) M hy.1]
  exact hf M

section Examples

/-- `x + 1`, built twice, then `f(p) = p + 1` called at `x`. -/
private def sample : TermTable × List Nat :=
  let b : B (List Nat) := do
    let x : Tm .int ← B.var .int 0
    let one ← B.int 1
    let a ← B.add x one
    let b ← B.add x one
    let p : Tm .int ← B.param .int 0
    let body ← B.add p one
    let c : Tm .int ← B.call body [⟨_, x⟩]
    pure [x.id, one.id, a.id, b.id, p.id, body.id, c.id]
  let (ids, t) := b.run TermTable.empty
  (t, ids)

private def model : SolverModel :=
  { vars := fun _ => .int 41, divZero := id, modZero := id, selOther := fun _ _ _ v => v, defs := fun _ => .bool false,
    funs := fun _ _ => 0, params := fun _ => .bool false, calls := fun _ _ => .bool false, lets := fun _ => .bool false }

-- A node built twice is one id, and the table holds it once.
#guard match sample with
  | (t, [_, _, a, b, _, _, _]) => a == b && t.size == 6
  | _ => false

-- `x + 1` and the call of `p + 1` at `x` both mean 42 where `x` is 41.
#guard match sample with
  | (t, [_, _, a, _, _, _, c]) => t.denOf model a == .int 42 && t.denOf model c == .int 42
  | _ => false

-- An ill-typed node is refused: `and` of two ints adds nothing and gets an id past the table.
#guard match sample with
  | (t, [x, one, _, _, _, _, _]) =>
    let (r, t') := t.mkNode (.and x one)
    r.id == t.size && t'.size == t.size
  | _ => false

-- A fork adds to its own segment: the parent keeps its size and does not find the fork's node, two forks give the
-- same node the same id, and a fork finds its parent's nodes at their ids.
#guard match sample with
  | (t, [x, one, a, _, _, _, _]) =>
    let (k₁, f₁) := t.fork.mkNode (.lit (.int 2))
    let (k₂, _) := t.fork.mkNode (.lit (.int 2))
    let (a', _) := t.fork.mkNode (.add x one)
    k₁.id == k₂.id && k₁.id == t.size && f₁.size == t.size + 1 && t.size == 6 && a'.id == a &&
      (t.lookup (.lit (.int 2))).isNone && f₁.lookup (.lit (.int 2)) == some k₁.id
  | _ => false

end Examples

end Tazuna.Smt
