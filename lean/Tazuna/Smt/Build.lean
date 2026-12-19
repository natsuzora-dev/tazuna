import Tazuna.Smt.Intern
import Tazuna.Semantics.Lists

/-! Building terms through the table: `B` threads the table, and with it the interning bridge's memo for the trees
the encoder's lower layers still build, until they build here too and the memo goes (G1.10). A builder checks its
node as it runs; on handles valid in the table, which is all the encoder passes, the check holds, and each builder's
lemma says what its result means there. -/

namespace Tazuna.Smt

/-- How the encoder builds terms. -/
abbrev B := StateM Interning

namespace Tm

/-- `x` names a node of sort `s` in `t`. -/
def Valid {s : SmtSort} (t : TermTable) (x : Tm s) : Prop := x.id < t.size ∧ t.sortAt x.id = s

theorem Valid.le {s : SmtSort} {t t' : TermTable} {x : Tm s} (h : x.Valid t) (hle : t.Le t') : x.Valid t' :=
  ⟨hle.lt h.1, by rw [TermTable.sortAt_eq, TermTable.unfold_le hle h.1, ← TermTable.sortAt_eq]; exact h.2⟩

end Tm

namespace TermTable

/-- The tree at a handle, at the handle's sort. -/
noncomputable def tree (t : TermTable) {s : SmtSort} (x : Tm s) : Term s := Op.asSort s (t.unfold x.id)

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

theorem strips_of {ks : List (Σ s, Term s)} (h : ∀ k ∈ ks, k.2.strip = k.2) : Term.strips ks = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨s, u⟩ := k
    simp only [Term.strips, List.mem_cons, forall_eq_or_imp] at h ⊢
    rw [h.1, ih h.2]

theorem strip_asSort {s : SmtSort} {k : Σ s, Term s} (h : k.2.strip = k.2) : (Op.asSort s k).strip = Op.asSort s k := by
  obtain ⟨s', u⟩ := k
  simp only [Op.asSort]
  split
  · rename_i e; subst e; exact h
  · rfl

/-- A table's trees hold no `shared` marker: `Op.build` makes none. -/
theorem unfold_strip (t : TermTable) (i : Nat) : (t.unfold i).2.strip = (t.unfold i).2 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    cases h : t.get? i with
    | none => rw [unfold_none h]; rfl
    | some n =>
      have hb := (t.wf.fits i n h).below
      rw [unfold_get h]
      have hk : ∀ k ∈ n.kids.toList.map t.unfold, k.2.strip = k.2 := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
        exact ih j (hb j (Array.mem_toList_iff.1 hj))
      generalize n.kids.toList.map t.unfold = ks at hk
      generalize n.sort = s
      rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ks⟩⟩⟩⟩ <;> cases n.op <;>
        simp only [Op.build, Term.strip, IntArgs.strip, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hk ⊢ <;>
        (try rfl)
      all_goals (try simp_all [strip_asSort, strips_of])

theorem tree_le {t t' : TermTable} (hle : t.Le t') {s : SmtSort} {x : Tm s} (hx : x.id < t.size) :
    t'.tree x = t.tree x := by
  simp only [tree, unfold_le hle hx]

theorem holds_tree {t : TermTable} {x : Tm .bool} (hx : x.Valid t) (M : SolverModel) :
    ((t.tree x).denote M).toBool = true ↔ t.Holds M x := by
  rw [tree_denote hx]; rfl

theorem unfold_tree {t : TermTable} {x : Tm .bool} (hx : x.Valid t) : t.unfold x.id = ⟨.bool, (t.tree x).strip⟩ := by
  have hs : (t.unfold x.id).1 = .bool := by rw [← sortAt_eq]; exact hx.2
  have hst := unfold_strip t x.id
  simp only [tree]
  generalize t.unfold x.id = u at hs hst
  obtain ⟨s', u⟩ := u
  dsimp only at hs hst
  subst hs
  simp [hst]

end TermTable

namespace Interning

def empty : Interning := ⟨.empty, {}, InternMemo.ok_empty _⟩

/-- Building on `t`, the bridge's memo empty. -/
def on (t : TermTable) : Interning := ⟨t, {}, InternMemo.ok_empty t⟩

/-- The node of `op`, sort `s` and children `kids`, interned; where `st` does not accept it, which no valid
children allow, an id past the table and `st` as it is. -/
def mkNode (st : Interning) (op : Op) (s : SmtSort) (kids : Array Nat) : Tm s × Interning :=
  match st with
  | ⟨tab, memo, ok⟩ =>
    if h : tab.accepts op s kids = true then
      match tab.mk op s kids h with
      | ⟨(tab', i), hm⟩ => (⟨i⟩, ⟨tab', memo, ok.le hm.1⟩)
    else (⟨tab.size⟩, ⟨tab, memo, ok⟩)

theorem mkNode_le (st : Interning) (op : Op) (s : SmtSort) (kids : Array Nat) :
    st.tab.Le (st.mkNode op s kids).2.tab := by
  obtain ⟨tab, memo, ok⟩ := st
  simp only [mkNode]
  split
  · exact (tab.mk op s kids _).2.1
  · exact TermTable.Le.refl _

theorem mkNode_get {st : Interning} {op : Op} {s : SmtSort} {kids : Array Nat} (h : st.tab.accepts op s kids = true) :
    (st.mkNode op s kids).2.tab.get? (st.mkNode op s kids).1.id = some (st.tab.node op s kids) := by
  obtain ⟨tab, memo, ok⟩ := st
  simp only [mkNode, h, dite_true]
  exact (tab.mk op s kids _).2.2

/-- The children's values in the table that holds them, and what `mkNode` makes of them there. -/
theorem mkNode_den {st : Interning} {op : Op} {s : SmtSort} {kids : Array Nat} (h : st.tab.accepts op s kids = true)
    (M : SolverModel) :
    (st.mkNode op s kids).2.tab.den M (st.mkNode op s kids).1.id =
      op.eval M (kids.toList.map fun j M' => st.tab.den M' j) := by
  rw [TermTable.den_get (mkNode_get h)]
  simp only [TermTable.node]
  congr 1
  refine List.map_congr_left fun j hj => funext fun M' => TermTable.den_le (mkNode_le st op s kids) M' ?_
  simp only [TermTable.accepts, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at h
  exact h.1 j (Array.mem_toList_iff.1 hj)

theorem mkNode_valid {st : Interning} {op : Op} {s : SmtSort} {kids : Array Nat} (h : st.tab.accepts op s kids = true) :
    (st.mkNode op s kids).1.Valid (st.mkNode op s kids).2.tab := by
  have hg := mkNode_get h
  exact ⟨TermTable.get?_lt hg, by simp [TermTable.sortAt, Seg.sortIn, hg, TermTable.node]⟩

theorem accepts_iff {t : TermTable} {op : Op} {s : SmtSort} {kids : List Nat} (hk : ∀ j ∈ kids, j < t.size) :
    t.accepts op s kids.toArray = true ↔ op.fits s (kids.map t.sortAt) = true := by
  simp only [TermTable.accepts, Bool.and_eq_true, List.all_toArray, List.all_eq_true, decide_eq_true_eq,
    ]
  exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩

end Interning

namespace B

def lit (b : Bool) : B (Tm .bool) := fun st => st.mkNode (.bool b) .bool #[]

def not (a : Tm .bool) : B (Tm .bool) := fun st => st.mkNode .not .bool #[a.id]

def or (a b : Tm .bool) : B (Tm .bool) := fun st => st.mkNode .or .bool #[a.id, b.id]

/-- Whether the node at `a` is the literal `true`. -/
def isTrue (t : TermTable) (a : Tm .bool) : Bool := (t.get? a.id).any (·.op == .bool true)

/-- `andT`: a `true` side gives the other. -/
def andT (a b : Tm .bool) : B (Tm .bool) := fun st =>
  if isTrue st.tab a then (b, st) else if isTrue st.tab b then (a, st) else st.mkNode .and .bool #[a.id, b.id]

end B

section
open TermTable

/-- What running a builder from `st` gives: a table that keeps `st`'s, and a valid result. -/
structure Built {s : SmtSort} (st : Interning) (r : Tm s × Interning) : Prop where
  le : st.tab.Le r.2.tab
  valid : r.1.Valid r.2.tab

variable {st : Interning} {M : SolverModel}

theorem holds_of_isTrue {a : Tm .bool} (h : B.isTrue st.tab a = true) (M : SolverModel) : st.tab.Holds M a := by
  simp only [B.isTrue, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨n, hn, hop⟩ := h
  rw [Holds, den_get hn, hop]
  rfl

theorem B.andT_spec {a b : Tm .bool} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Built st (B.andT a b st) ∧
      ∀ M, ((B.andT a b st).2.tab.Holds M (B.andT a b st).1 ↔ st.tab.Holds M a ∧ st.tab.Holds M b) := by
  unfold B.andT
  split
  · rename_i h
    exact ⟨⟨Le.refl _, hb⟩, fun M => ⟨fun hb' => ⟨holds_of_isTrue h M, hb'⟩, fun h' => h'.2⟩⟩
  · split
    · rename_i h
      exact ⟨⟨Le.refl _, ha⟩, fun M => ⟨fun ha' => ⟨ha', holds_of_isTrue h M⟩, fun h' => h'.1⟩⟩
    · have hc : st.tab.accepts .and .bool #[a.id, b.id] = true :=
        (Interning.accepts_iff (kids := [a.id, b.id]) (by simp [ha.1, hb.1])).2 (by simp [Op.fits, ha.2, hb.2])
      refine ⟨⟨Interning.mkNode_le _ _ _ _, Interning.mkNode_valid hc⟩, fun M => ?_⟩
      simp only [Holds, Interning.mkNode_den hc M, Op.eval, Val.toBool]
      simp

end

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
def Made {α : Type} (st : Interning) (r : α × Interning) (P : TermTable → α → Prop) : Prop :=
  st.tab.Le r.2.tab ∧ ∀ T, r.2.tab.Le T → P T r.1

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

variable {α β : Type} {st : Interning} {P Q : TermTable → α → Prop}

theorem le {r : α × Interning} (h : Made st r P) : st.tab.Le r.2.tab := h.1

/-- The claim in the table built. -/
theorem here {r : α × Interning} (h : Made st r P) : P r.2.tab r.1 := h.2 _ (TermTable.Le.refl _)

/-- The claim in a table that keeps the one built. -/
theorem at_ {r : α × Interning} (h : Made st r P) {T : TermTable} (hT : r.2.tab.Le T) : P T r.1 := h.2 T hT

theorem mono {r : α × Interning} (h : Made st r P) (hq : ∀ T a, r.2.tab.Le T → P T a → Q T a) : Made st r Q :=
  ⟨h.1, fun T hT => hq T _ hT (h.2 T hT)⟩

theorem pure' {a : α} (h : ∀ T, st.tab.Le T → Q T a) : Made st ((pure a : B α) st) Q := ⟨TermTable.Le.refl _, h⟩

theorem bind' {x : B α} {f : α → B β} {Q : TermTable → β → Prop} (hx : Made st (x st) P)
    (hf : ∀ a st', st.tab.Le st'.tab → (∀ T, st'.tab.Le T → P T a) → Made st' (f a st') Q) :
    Made st ((x >>= f) st) Q := by
  have h := hf (x st).1 (x st).2 hx.1 hx.2
  exact ⟨hx.1.trans h.1, h.2⟩

/-- A claim made from a table that keeps `st`'s is made from `st`. -/
theorem of_le {st' : Interning} {r : α × Interning} (hle : st.tab.Le st'.tab) (h : Made st' r P) : Made st r P :=
  ⟨hle.trans h.1, h.2⟩

end Made

theorem B.run_bind {α β : Type} (x : B α) (f : α → B β) (st : Interning) : (x >>= f) st = f (x st).1 (x st).2 := rfl

theorem B.run_pure {α : Type} (a : α) (st : Interning) : (pure a : B α) st = (a, st) := rfl

namespace Interning

theorem mkNode_made {st : Interning} {op : Op} {s : SmtSort} {kids : Array Nat} (h : st.tab.accepts op s kids = true) :
    Made st (st.mkNode op s kids) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = op.eval M (kids.toList.map fun j M' => T.den M' j) :=
  ⟨mkNode_le st op s kids, fun T hT =>
    ⟨(mkNode_valid h).le hT, fun M => by
      rw [TermTable.den_get (hT _ _ (mkNode_get h))]
      rfl⟩⟩

end Interning

namespace B

/-- The node of `op` over `kids`, at sort `s`. -/
@[inline] def node {s : SmtSort} (op : Op) (kids : Array Nat) : B (Tm s) := fun st => st.mkNode op s kids

def var (s : SmtSort) (n : Nat) : B (Tm s) := node (.var n) #[]
def param (s : SmtSort) (i : Nat) : B (Tm s) := node (.param i) #[]
def int (n : Int) : B (Tm .int) := node (.int n) #[]
def str (x : Str) : B (Tm .str) := node (.str x) #[]
def and (a b : Tm .bool) : B (Tm .bool) := node .and #[a.id, b.id]
def ite {s : SmtSort} (c : Tm .bool) (a b : Tm s) : B (Tm s) := node .ite #[c.id, a.id, b.id]
def eq {s : SmtSort} (a b : Tm s) : B (Tm .bool) := node .eq #[a.id, b.id]
def lt (a b : Tm .int) : B (Tm .bool) := node .lt #[a.id, b.id]
def le (a b : Tm .int) : B (Tm .bool) := node .le #[a.id, b.id]
def add (a b : Tm .int) : B (Tm .int) := node .add #[a.id, b.id]
def sub (a b : Tm .int) : B (Tm .int) := node .sub #[a.id, b.id]
def mul (a b : Tm .int) : B (Tm .int) := node .mul #[a.id, b.id]
def div (a b : Tm .int) : B (Tm .int) := node .div #[a.id, b.id]
def mod (a b : Tm .int) : B (Tm .int) := node .mod #[a.id, b.id]
def len (a : Tm .str) : B (Tm .int) := node .len #[a.id]
def cat (a b : Tm .str) : B (Tm .str) := node .cat #[a.id, b.id]
def slt (a b : Tm .str) : B (Tm .bool) := node .slt #[a.id, b.id]
def ctor (d k : Nat) (args : List (Σ s, Tm s)) : B (Tm (.dt d)) := node (.ctor d k) (args.map (·.2.id)).toArray
def is (d k : Nat) (a : Tm (.dt d)) : B (Tm .bool) := node (.is d k) #[a.id]
def sel {s : SmtSort} (d k j : Nat) (a : Tm (.dt d)) : B (Tm s) := node (.sel d k j) #[a.id]
/-- `body` read at `args`: its `param i` is the `i`-th argument. -/
def call {s : SmtSort} (body : Tm s) (args : List (Σ s, Tm s)) : B (Tm s) :=
  node .call (body.id :: args.map (·.2.id)).toArray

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
variable {st : Interning}

private theorem accepts_of {op : Op} {s : SmtSort} {kids : List Nat} (hk : ∀ j ∈ kids, j < st.tab.size)
    (hf : op.fits s (kids.map st.tab.sortAt) = true) : st.tab.accepts op s kids.toArray = true :=
  (Interning.accepts_iff hk).2 hf

/-- What a node built over valid children means. -/
abbrev Means {s : SmtSort} (T : TermTable) (r : Tm s) (v : SolverModel → Val) : Prop :=
  r.Valid T ∧ ∀ M, T.den M r.id = v M

theorem B.leaf_made {s : SmtSort} {op : Op} (hf : op.fits s [] = true) :
    Made st ((B.node op #[] : B (Tm s)) st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = op.eval M [] :=
  Interning.mkNode_made (accepts_of (kids := []) (by simp) hf)

theorem B.var_made (s : SmtSort) (n : Nat) : Made st (B.var s n st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = M.vars n :=
  B.leaf_made (by simp [Op.fits])

theorem B.param_made (s : SmtSort) (i : Nat) : Made st (B.param s i st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = M.params i :=
  B.leaf_made (by simp [Op.fits])

theorem B.int_made (n : Int) : Made st (B.int n st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int n :=
  B.leaf_made (by simp [Op.fits])

theorem B.str_made (x : Str) : Made st (B.str x st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .str x :=
  B.leaf_made (by simp [Op.fits])

theorem B.lit_made (b : Bool) : Made st (B.lit b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool b :=
  B.leaf_made (by simp [Op.fits])

/-- A node of one child valid at sort `s₁`. -/
theorem B.node1_made {s s₁ : SmtSort} {op : Op} {a : Tm s₁} (ha : a.Valid st.tab) (hf : op.fits s [s₁] = true) :
    Made st ((B.node op #[a.id] : B (Tm s)) st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = op.eval M [fun M' => T.den M' a.id] :=
  (Interning.mkNode_made (accepts_of (kids := [a.id]) (by simpa using ha.1) (by simpa [ha.2] using hf))).mono
    fun _ _ _ h => ⟨h.1, fun M => by rw [h.2]; rfl⟩

/-- A node of two children, valid at sorts `s₁` and `s₂`. -/
theorem B.node2_made {s s₁ s₂ : SmtSort} {op : Op} {a : Tm s₁} {b : Tm s₂} (ha : a.Valid st.tab) (hb : b.Valid st.tab)
    (hf : op.fits s [s₁, s₂] = true) :
    Made st ((B.node op #[a.id, b.id] : B (Tm s)) st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = op.eval M [fun M' => T.den M' a.id, fun M' => T.den M' b.id] :=
  (Interning.mkNode_made (accepts_of (kids := [a.id, b.id]) (by simp [ha.1, hb.1]) (by simpa [ha.2, hb.2] using hf))).mono
    fun _ _ _ h => ⟨h.1, fun M => by rw [h.2]; rfl⟩

theorem B.node3_made {s s₁ s₂ s₃ : SmtSort} {op : Op} {a : Tm s₁} {b : Tm s₂} {c : Tm s₃} (ha : a.Valid st.tab)
    (hb : b.Valid st.tab) (hc : c.Valid st.tab) (hf : op.fits s [s₁, s₂, s₃] = true) :
    Made st ((B.node op #[a.id, b.id, c.id] : B (Tm s)) st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = op.eval M [fun M' => T.den M' a.id, fun M' => T.den M' b.id, fun M' => T.den M' c.id] :=
  (Interning.mkNode_made (accepts_of (kids := [a.id, b.id, c.id]) (by simp [ha.1, hb.1, hc.1])
    (by simpa [ha.2, hb.2, hc.2] using hf))).mono fun _ _ _ h => ⟨h.1, fun M => by rw [h.2]; rfl⟩

theorem B.not_made {a : Tm .bool} (ha : a.Valid st.tab) :
    Made st (B.not a st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool !(T.den M a.id).toBool :=
  B.node1_made ha (by simp [Op.fits])

theorem B.and_made {a b : Tm .bool} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.and a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).toBool && (T.den M b.id).toBool) :=
  B.node2_made ha hb (by simp [Op.fits])

/-- `andT` folds a `true` side away; on boolean values it is their conjunction, and a `false` left side makes it
`false` whatever the right side is. -/
theorem B.andT_made {a b : Tm .bool} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.andT a b st) fun T r => r.Valid T ∧ (∀ M x y, T.den M a.id = .bool x → T.den M b.id = .bool y →
      T.den M r.id = .bool (x && y)) ∧ ∀ M, T.den M a.id = .bool false → T.den M r.id = .bool false := by
  unfold B.andT
  split
  · rename_i h
    refine ⟨Le.refl _, fun T hT => ⟨hb.le hT, fun M x y hx hy => ?_, fun M hx => ?_⟩⟩
    · have := holds_of_isTrue h M
      rw [Holds, ← den_le hT M ha.1, hx] at this
      simp only [Val.toBool] at this
      rw [hy, this, Bool.true_and]
    · have := holds_of_isTrue h M
      rw [Holds, ← den_le hT M ha.1, hx] at this
      simp [Val.toBool] at this
  · split
    · rename_i h
      refine ⟨Le.refl _, fun T hT => ⟨ha.le hT, fun M x y hx hy => ?_, fun M hx => hx⟩⟩
      have := holds_of_isTrue h M
      rw [Holds, ← den_le hT M hb.1, hy] at this
      simp only [Val.toBool] at this
      rw [hx, this, Bool.and_true]
    · have hc : st.tab.accepts .and .bool #[a.id, b.id] = true :=
        (Interning.accepts_iff (kids := [a.id, b.id]) (by simp [ha.1, hb.1])).2 (by simp [Op.fits, ha.2, hb.2])
      refine (Interning.mkNode_made hc).mono fun T r _ h => ⟨h.1, fun M x y hx hy => ?_, fun M hx => ?_⟩
      · rw [h.2 M]
        simp [Op.eval, hx, hy, Val.toBool]
      · rw [h.2 M]
        simp [Op.eval, hx, Val.toBool]

theorem B.or_made {a b : Tm .bool} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.or a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).toBool || (T.den M b.id).toBool) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.ite_made {s : SmtSort} {c : Tm .bool} {a b : Tm s} (hc : c.Valid st.tab) (ha : a.Valid st.tab)
    (hb : b.Valid st.tab) :
    Made st (B.ite c a b st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = if (T.den M c.id).toBool then T.den M a.id else T.den M b.id :=
  B.node3_made hc ha hb (by simp [Op.fits])

theorem B.eq_made {s : SmtSort} {a b : Tm s} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.eq a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool (T.den M a.id == T.den M b.id) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.lt_made {a b : Tm .int} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.lt a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool (decide ((T.den M a.id).toInt < (T.den M b.id).toInt)) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.le_made {a b : Tm .int} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.le a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool (decide ((T.den M a.id).toInt ≤ (T.den M b.id).toInt)) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.add_made {a b : Tm .int} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.add a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int ((T.den M a.id).toInt + (T.den M b.id).toInt) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.sub_made {a b : Tm .int} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.sub a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int ((T.den M a.id).toInt - (T.den M b.id).toInt) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.mul_made {a b : Tm .int} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.mul a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int ((T.den M a.id).toInt * (T.den M b.id).toInt) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.div_made {a b : Tm .int} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.div a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id =
      let x := (T.den M a.id).toInt
      let y := (T.den M b.id).toInt
      .int (if y = 0 then M.divZero x else x / y) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.mod_made {a b : Tm .int} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.mod a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id =
      let x := (T.den M a.id).toInt
      let y := (T.den M b.id).toInt
      .int (if y = 0 then M.modZero x else x % y) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.len_made {a : Tm .str} (ha : a.Valid st.tab) :
    Made st (B.len a st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .int (T.den M a.id).toStr.1.length :=
  B.node1_made ha (by simp [Op.fits])

theorem B.cat_made {a b : Tm .str} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.cat a b st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .str ((T.den M a.id).toStr ++ (T.den M b.id).toStr) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.slt_made {a b : Tm .str} (ha : a.Valid st.tab) (hb : b.Valid st.tab) :
    Made st (B.slt a b st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = .bool (decide ((T.den M a.id).toStr.1 < (T.den M b.id).toStr.1)) :=
  B.node2_made ha hb (by simp [Op.fits])

theorem B.is_made {d k : Nat} {a : Tm (.dt d)} (ha : a.Valid st.tab) :
    Made st (B.is d k a st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool ((T.den M a.id).is d k) :=
  B.node1_made ha (by simp [Op.fits])

theorem B.sel_made {s : SmtSort} {d k j : Nat} {a : Tm (.dt d)} (ha : a.Valid st.tab) :
    Made st ((B.sel d k j a : B (Tm s)) st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = M.sel d k j (T.den M a.id) :=
  B.node1_made ha (by simp [Op.fits])

theorem B.ctor_made {d k : Nat} {args : List (Σ s, Tm s)} (ha : st.tab.AllValid args) :
    Made st (B.ctor d k args st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .ctor d k (T.dens M args) :=
  (Interning.mkNode_made (accepts_of (kids := args.map (·.2.id))
    (by simpa using fun x h => (ha x h).1) (by simp [Op.fits]))).mono
    fun _ _ _ h => ⟨h.1, fun M => by rw [h.2]; simp [Op.eval, TermTable.dens]⟩

theorem B.call_made {s : SmtSort} {body : Tm s} {args : List (Σ s, Tm s)} (hb : body.Valid st.tab)
    (ha : st.tab.AllValid args) :
    Made st (B.call body args st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M args)) body.id := by
  have hacc : st.tab.accepts .call s (body.id :: args.map (·.2.id)).toArray = true :=
    accepts_of (by simpa [hb.1] using fun x h => (ha x h).1) (by simp [Op.fits, hb.2])
  refine (Interning.mkNode_made hacc).mono fun T r _ h => ⟨h.1, fun M => ?_⟩
  rw [h.2]
  simp only [List.map_cons, List.map_map, Op.eval]
  rfl

theorem B.mapL_made {α β : Type} {f : α → B β} {P : α → TermTable → β → Prop} {st0 : Interning} :
    {st : Interning} → st0.tab.Le st.tab → (xs : List α) →
    (∀ x ∈ xs, ∀ st', st0.tab.Le st'.tab → Made st' (f x st') (P x)) →
    Made st (B.mapL f xs st) fun T ys => Ir.Forall2 (fun x y => P x T y) xs ys
  | _, _, [], _ => Made.pure' fun _ _ => trivial
  | st, h0, x :: xs, hf => by
    show Made st ((f x >>= fun y => B.mapL f xs >>= fun ys => pure (y :: ys)) st) _
    refine Made.bind' (hf x List.mem_cons_self st h0) fun y st1 h1 hy => ?_
    refine Made.bind' (B.mapL_made (h0.trans h1) xs fun x' hx' st' h' =>
      hf x' (List.mem_cons_of_mem _ hx') st' h') fun ys st2 h2 hys => ?_
    exact Made.pure' fun T hT => ⟨hy T (h2.trans hT), hys T hT⟩

theorem B.anyT_made : {st : Interning} → {as : List (Tm .bool)} → (∀ a ∈ as, a.Valid st.tab) →
    Made st (B.anyT as st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool (as.any fun a => (T.den M a.id).toBool)
  | st, [], _ => (B.lit_made false).mono fun T _ _ h => ⟨h.1, fun M => by simp [h.2 M]⟩
  | st, a :: r, h => by
    show Made st ((B.anyT r >>= fun t => B.or a t) st) _
    refine Made.bind' (B.anyT_made fun x hx => h x (List.mem_cons_of_mem _ hx)) fun t st1 h1 ht => ?_
    have vo := B.or_made ((h a List.mem_cons_self).le h1) (ht _ (Le.refl _)).1
    refine vo.mono fun T x hT hx => ⟨hx.1, fun M => ?_⟩
    rw [hx.2 M, (ht T (vo.le.trans hT)).2 M]
    simp [Val.toBool]

theorem B.allT_made : {st : Interning} → {as : List (Tm .bool)} → (∀ a ∈ as, a.Valid st.tab) →
    Made st (B.allT as st) fun T r => r.Valid T ∧ ∀ M, (T.Holds M r ↔ ∀ a ∈ as, T.Holds M a)
  | st, [], _ => (B.lit_made true).mono fun T _ _ h => ⟨h.1, fun M => by simp [Holds, h.2, Val.toBool]⟩
  | st, a :: r, h => by
    show Made st ((B.allT r >>= fun t => B.and a t) st) _
    refine Made.bind' (B.allT_made fun x hx => h x (List.mem_cons_of_mem _ hx)) fun t st1 h1 ht => ?_
    refine (B.and_made ((h a List.mem_cons_self).le h1) (ht _ (Le.refl _)).1).mono fun T x hT hx => ⟨hx.1, fun M => ?_⟩
    have := (ht T (Made.le (B.and_made ((h a List.mem_cons_self).le h1) (ht _ (Le.refl _)).1) |>.trans hT)).2 M
    simp only [Holds, hx.2 M, Val.toBool, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp] at this ⊢
    exact and_congr Iff.rfl this

theorem B.sumT_made : {st : Interning} → {as : List (Tm .int)} → (∀ a ∈ as, a.Valid st.tab) →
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

end Tazuna.Smt
