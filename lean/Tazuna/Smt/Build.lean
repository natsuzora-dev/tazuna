import Tazuna.Smt.InTable
import Tazuna.Semantics.Lists

/-! Building terms in the table: each builder of `G` makes one node from handles its table holds, so the node fits by
its type and nothing is checked at run time. `Build` carries the table and that it keeps the one built from. -/

namespace Tazuna.Smt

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

/-- Closes `a.Le b` along the chain of `Le` hypotheses a run of binds leaves. -/
syntax "le_chain" : tactic
macro_rules
  | `(tactic| le_chain) =>
    `(tactic| first | exact TermTable.Le.refl _ | assumption | exact TermTable.Le.trans ‹_› (by le_chain))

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

/-- Boolean handles in `t`. -/
abbrev GoalsIn := In (AllIn (@Tm.Valid .bool))

theorem holds_ite {X : TermTable} {M : SolverModel} {r c a b : Tm .bool}
    (h : X.den M r.id = if (X.den M c.id).toBool then X.den M a.id else X.den M b.id) :
    X.Holds M r ↔ (X.Holds M c → X.Holds M a) ∧ (¬ X.Holds M c → X.Holds M b) := by
  unfold TermTable.Holds; rw [h]; split <;> simp_all

namespace G

variable {t : TermTable} {s : SmtSort}

/-- The node `n`, interned, from the proof that it fits at the end of `t`. -/
@[inline] def node (n : Node) (h : Seg.Fits t.get? t.size n) : Build t (TmIn · n.sort) :=
  let r := t.mk n h
  ⟨r.1.1, r.2.1, ⟨r.1.2, TermTable.get?_lt r.2.2, TermTable.sortAt_get r.2.2⟩⟩

theorem node_den {n : Node} {h : Seg.Fits t.get? t.size n} (M : SolverModel) :
    (node n h).den M = (n.map fun j M' => t.den M' j).eval M := by
  have hg := (t.mk n h).2.2
  have hle := (t.mk n h).2.1
  simp only [node, Build.den, TmIn.den]
  rw [TermTable.den_get hg]
  congr 1
  exact NodeF.map_congr fun j hj => funext fun M' => TermTable.den_le hle M' (h.below j hj)

def lit (b : Bool) : Build t (TmIn · .bool) := node (.lit (.bool b)) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def ite (c : TmIn t .bool) (a b : TmIn t s) : Build t (TmIn · s) :=
  node (.ite s c.id a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, c.id_lt, c.sortAt_id, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def is (d k : Nat) (a : TmIn t (.dt d)) : Build t (TmIn · .bool) :=
  node (.is d k a.id) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id]))

def sel (d k j : Nat) (a : TmIn t (.dt d)) : Build t (TmIn · s) :=
  node (.sel s d k j a.id) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id]))

def not (a : TmIn t .bool) : Build t (TmIn · .bool) :=
  node (.not a.id) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id]))

def and (a b : TmIn t .bool) : Build t (TmIn · .bool) :=
  node (.and a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def or (a b : TmIn t .bool) : Build t (TmIn · .bool) :=
  node (.or a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def eq (a b : TmIn t s) : Build t (TmIn · .bool) :=
  node (.eq s a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def add (a b : TmIn t .int) : Build t (TmIn · .int) :=
  node (.add a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def sub (a b : TmIn t .int) : Build t (TmIn · .int) :=
  node (.sub a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def lt (a b : TmIn t .int) : Build t (TmIn · .bool) :=
  node (.lt a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def slt (a b : TmIn t .str) : Build t (TmIn · .bool) :=
  node (.slt a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def le (a b : TmIn t .int) : Build t (TmIn · .bool) :=
  node (.le a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

def param (s : SmtSort) (i : Nat) : Build t (TmIn · s) :=
  node (.param s i) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def var (s : SmtSort) (n : Nat) : Build t (TmIn · s) :=
  node (.var s n) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def int (n : Int) : Build t (TmIn · .int) := node (.lit (.int n)) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def str (x : Str) : Build t (TmIn · .str) := node (.lit (.str x)) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

def ctor (d k : Nat) (as : ArgsIn t) : Build t (TmIn · (.dt d)) :=
  node (.ctor d k (as.args.map (·.2.id)).toArray) (TermTable.fits_of fun p hp => by
    have h1 := (List.of_mem_zip hp).1
    have h2 := (List.of_mem_zip hp).2
    obtain ⟨x, hx, e⟩ : ∃ x ∈ as.args, x.2.id = p.1 := by simpa [NodeF.kids] using h1
    exact ⟨e ▸ (as.valid x hx).1, fun s hs => by simp [NodeF.kidSorts, hs] at h2⟩)

/-- `body` read at `as`: its `param i` is the `i`-th argument. -/
def call (body : TmIn t s) (as : ArgsIn t) : Build t (TmIn · s) :=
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
    (sel d k j a : Build t (TmIn · s)).den M = M.sel d k j (a.den M) := node_den M

theorem not_den (a : TmIn t .bool) (M : SolverModel) : (not a).den M = .bool !(a.den M).toBool := node_den M

theorem and_den (a b : TmIn t .bool) (M : SolverModel) :
    (and a b).den M = .bool ((a.den M).toBool && (b.den M).toBool) := node_den M

theorem or_den (a b : TmIn t .bool) (M : SolverModel) :
    (or a b).den M = .bool ((a.den M).toBool || (b.den M).toBool) := node_den M

theorem eq_den (a b : TmIn t s) (M : SolverModel) : (eq a b).den M = .bool (a.den M == b.den M) := node_den M

theorem add_den (a b : TmIn t .int) (M : SolverModel) :
    (add a b).den M = .int ((a.den M).toInt + (b.den M).toInt) := node_den M

theorem sub_den (a b : TmIn t .int) (M : SolverModel) :
    (sub a b).den M = .int ((a.den M).toInt - (b.den M).toInt) := node_den M

theorem lt_den (a b : TmIn t .int) (M : SolverModel) :
    (lt a b).den M = .bool (decide ((a.den M).toInt < (b.den M).toInt)) := node_den M
theorem slt_den (a b : TmIn t .str) (M : SolverModel) :
    (slt a b).den M = .bool (decide ((a.den M).toStr.1 < (b.den M).toStr.1)) := node_den M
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
def anyT {t : TermTable} : (as : List (Tm .bool)) → (∀ a ∈ as, a.Valid t) → Build t (TmIn · .bool)
  | [], _ => lit false
  | a :: r, h => (anyT r fun x hx => h x (.tail _ hx)).bind fun hl rest => or ⟨a.id, (h a (.head _)).le hl⟩ rest

theorem anyT_den {t : TermTable} : (as : List (Tm .bool)) → (h : ∀ a ∈ as, a.Valid t) → (M : SolverModel) →
    (anyT as h).den M = .bool (as.any fun a => (t.den M a.id).toBool)
  | [], _, M => lit_den false M
  | a :: r, h, M => by
    have ih := anyT_den r (fun x hx => h x (.tail _ hx)) M
    rw [anyT, Build.bind_den, or_den, Build.val_den, ih]
    simp only [TmIn.den, TermTable.den_le (anyT r fun x hx => h x (.tail _ hx)).le M (h a (.head _)).1,
      List.any_cons, Val.toBool]

/-- `allT`: `true`, and each one before it. -/
def allT {t : TermTable} : (as : List (Tm .bool)) → (∀ a ∈ as, a.Valid t) → Build t (TmIn · .bool)
  | [], _ => lit true
  | a :: r, h => (allT r fun x hx => h x (.tail _ hx)).bind fun hl rest => and ⟨a.id, (h a (.head _)).le hl⟩ rest

theorem allT_den {t : TermTable} : (as : List (Tm .bool)) → (h : ∀ a ∈ as, a.Valid t) → (M : SolverModel) →
    (allT as h).den M = .bool (as.all fun a => (t.den M a.id).toBool)
  | [], _, M => lit_den true M
  | a :: r, h, M => by
    have ih := allT_den r (fun x hx => h x (.tail _ hx)) M
    rw [allT, Build.bind_den, and_den, Build.val_den, ih]
    simp only [TmIn.den, TermTable.den_le (allT r fun x hx => h x (.tail _ hx)).le M (h a (.head _)).1,
      List.all_cons, Val.toBool]

theorem _root_.Tazuna.Smt.TmIn.den_lit {s : SmtSort} (x : TmIn t s) {l : Lit} (h : x.node.lit? = some l) (M : SolverModel) :
    x.den M = l.val :=
  TermTable.litAt?_den (.refl t) (by rw [← TermTable.node_lit? x.id_lt]; exact h) M

/-- `and`, where a `true` side gives the other. -/
def andT (a b : TmIn t .bool) : Build t (TmIn · .bool) :=
  if a.node.lit? = some (.bool true) then .pure b
  else if b.node.lit? = some (.bool true) then .pure a
  else and a b

theorem andT_den (a b : TmIn t .bool) (M : SolverModel) :
    ((andT a b).den M).toBool = ((a.den M).toBool && (b.den M).toBool) := by
  unfold andT
  split
  · rename_i h
    rw [Build.pure_den, a.den_lit h]
    rfl
  · split
    · rename_i h
      rw [Build.pure_den, b.den_lit h, Lit.val, toBool_bool, Bool.and_true]
    · rw [and_den]
      rfl

/-! What the boolean builders' values mean, read as `Holds` in a table that keeps theirs. -/

theorem _root_.Tazuna.Smt.TmIn.holds_at {X : TermTable} (x : TmIn t .bool) (h : t.Le X) (M : SolverModel) :
    X.Holds M x.tm ↔ (x.den M).toBool = true := by
  show (X.den M x.id).toBool = true ↔ _
  rw [TmIn.den_at x h]

theorem lit_holds (b : Bool) : (lit (t := t) b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ b = true) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, lit_den, toBool_bool]

theorem lit_keeps (b : Bool) : (lit (t := t) b).Keeps fun X c => ∀ M, X.den M c.id = .bool b :=
  fun X hX M => by rw [TmIn.den_at _ hX, Build.val_den, lit_den]

theorem var_keeps (s : SmtSort) (n : Nat) : (var (t := t) s n).Keeps fun X c => ∀ M, X.den M c.id = M.vars n :=
  fun X hX M => by rw [TmIn.den_at _ hX, Build.val_den, var_den]

theorem add_keeps (a b : TmIn t .int) :
    (add a b).Keeps fun X c => ∀ M, X.den M c.id = .int ((X.den M a.id).toInt + (X.den M b.id).toInt) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Build.val_den, add_den, TmIn.den_at a ((add a b).le.trans hX),
      TmIn.den_at b ((add a b).le.trans hX)]

theorem sub_keeps (a b : TmIn t .int) :
    (sub a b).Keeps fun X c => ∀ M, X.den M c.id = .int ((X.den M a.id).toInt - (X.den M b.id).toInt) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Build.val_den, sub_den, TmIn.den_at a ((sub a b).le.trans hX),
      TmIn.den_at b ((sub a b).le.trans hX)]

theorem int_keeps (n : Int) : (int (t := t) n).Keeps fun X c => ∀ M, X.den M c.id = .int n :=
  fun X hX M => by rw [TmIn.den_at _ hX, Build.val_den, int_den]

theorem lt_keeps (a b : TmIn t .int) :
    (lt a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (decide ((X.den M a.id).toInt < (X.den M b.id).toInt)) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Build.val_den, lt_den, TmIn.den_at a ((lt a b).le.trans hX),
      TmIn.den_at b ((lt a b).le.trans hX)]

theorem slt_keeps (a b : TmIn t .str) :
    (slt a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (decide ((X.den M a.id).toStr.1 < (X.den M b.id).toStr.1)) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Build.val_den, slt_den, TmIn.den_at a ((slt a b).le.trans hX),
      TmIn.den_at b ((slt a b).le.trans hX)]

theorem le_keeps (a b : TmIn t .int) :
    (le a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (decide ((X.den M a.id).toInt ≤ (X.den M b.id).toInt)) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Build.val_den, le_den, TmIn.den_at a ((le a b).le.trans hX),
      TmIn.den_at b ((le a b).le.trans hX)]

theorem eq_keeps (a b : TmIn t s) :
    (eq a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (X.den M a.id == X.den M b.id) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Build.val_den, eq_den, TmIn.den_at a ((eq a b).le.trans hX),
      TmIn.den_at b ((eq a b).le.trans hX)]

theorem is_keeps {d k : Nat} (a : TmIn t (.dt d)) :
    (is d k a).Keeps fun X c => ∀ M, X.den M c.id = .bool ((X.den M a.id).is d k) :=
  fun X hX M => by rw [TmIn.den_at _ hX, Build.val_den, is_den, TmIn.den_at a ((is d k a).le.trans hX)]

theorem sel_keeps {d k j : Nat} (a : TmIn t (.dt d)) :
    (sel d k j a : Build t (TmIn · s)).Keeps fun X c => ∀ M, X.den M c.id = M.sel d k j (X.den M a.id) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Build.val_den, sel_den, TmIn.den_at a ((sel d k j a : Build t (TmIn · s)).le.trans hX)]

theorem not_keeps (a : TmIn t .bool) :
    (not a).Keeps fun X c => ∀ M, X.den M c.id = .bool !(X.den M a.id).toBool :=
  fun X hX M => by rw [TmIn.den_at _ hX, Build.val_den, not_den, TmIn.den_at a ((not a).le.trans hX)]

theorem not_holds (a : TmIn t .bool) : (not a).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ¬ X.Holds M a.tm) :=
  fun X hX M => by
    rw [TmIn.holds_at _ hX, Build.val_den, not_den, toBool_bool, TmIn.holds_at a ((not a).le.trans hX)]
    simp

theorem or_keeps (a b : TmIn t .bool) :
    (or a b).Keeps fun X c => ∀ M, X.den M c.id = .bool ((X.den M a.id).toBool || (X.den M b.id).toBool) :=
  fun X hX M => by
    rw [TmIn.den_at _ hX, Build.val_den, or_den, TmIn.den_at a ((or a b).le.trans hX),
      TmIn.den_at b ((or a b).le.trans hX)]

theorem or_holds (a b : TmIn t .bool) :
    (or a b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.tm ∨ X.Holds M b.tm) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, or_den, toBool_bool, TmIn.holds_at a ((or a b).le.trans hX),
    TmIn.holds_at b ((or a b).le.trans hX), Bool.or_eq_true]

theorem and_holds (a b : TmIn t .bool) :
    (and a b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.tm ∧ X.Holds M b.tm) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, and_den, toBool_bool, TmIn.holds_at a ((and a b).le.trans hX),
    TmIn.holds_at b ((and a b).le.trans hX), Bool.and_eq_true]

theorem andT_holds (a b : TmIn t .bool) :
    (andT a b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.tm ∧ X.Holds M b.tm) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, andT_den, TmIn.holds_at a ((andT a b).le.trans hX),
    TmIn.holds_at b ((andT a b).le.trans hX), Bool.and_eq_true]

theorem ite_keeps (c : TmIn t .bool) (a b : TmIn t s) : (ite c a b).Keeps fun X r =>
    ∀ M, X.den M r.id = if (X.den M c.id).toBool then X.den M a.id else X.den M b.id := fun X hX M => by
  have hle := (ite c a b).le.trans hX
  rw [TmIn.den_at _ hX, Build.val_den, ite_den, TmIn.den_at c hle, TmIn.den_at a hle, TmIn.den_at b hle]

theorem ite_holds (c a b : TmIn t .bool) : (ite c a b).Keeps fun X r =>
    ∀ M, (X.Holds M r.tm ↔ (X.Holds M c.tm → X.Holds M a.tm) ∧ (¬ X.Holds M c.tm → X.Holds M b.tm)) :=
  fun X hX M => holds_ite (ite_keeps c a b X hX M)

theorem and_keeps (a b : TmIn t .bool) : (and a b).Keeps fun X r =>
    ∀ M, X.den M r.id = .bool ((X.den M a.id).toBool && (X.den M b.id).toBool) := fun X hX M => by
  have hle := (and a b).le.trans hX
  rw [TmIn.den_at _ hX, Build.val_den, and_den, TmIn.den_at a hle, TmIn.den_at b hle]

theorem anyT_holds (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (anyT as h).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∃ a ∈ as, X.Holds M a) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, anyT_den, toBool_bool, List.any_eq_true]
  exact exists_congr fun a => and_congr_right fun ha => by
    rw [TermTable.Holds, TermTable.den_le ((anyT as h).le.trans hX) M (h a ha).1]

theorem anyT_keeps (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (anyT as h).Keeps fun X c => ∀ M, X.den M c.id = .bool (as.any fun a => (X.den M a.id).toBool) := fun X hX M => by
  rw [TmIn.den_at _ hX, Build.val_den, anyT_den]
  congr 1
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true]
  exact exists_congr fun a => and_congr_right fun ha => by rw [TermTable.den_le ((anyT as h).le.trans hX) M (h a ha).1]

theorem allT_holds (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (allT as h).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∀ a ∈ as, X.Holds M a) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, allT_den, toBool_bool, List.all_eq_true]
  exact forall_congr' fun a => imp_congr_right fun ha => by
    rw [TermTable.Holds, TermTable.den_le ((allT as h).le.trans hX) M (h a ha).1]

/-- What `f` builds of each of `rest`, left to right, from a table that keeps `f`'s, each read by `out` as a plain value
in its table. -/
def mapT.go {α β : Type} {V : TermTable → β → Prop} [Stays V] {F : TermTable → Type}
    (out : {u : TermTable} → F u → In V u)
    {t : TermTable} {ks : List α} (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u F) {s : TermTable} :
    (rest : List α) → (∀ k ∈ rest, k ∈ ks) → t.Le s → Build s (In (AllIn V))
  | [], _, _ => .pure ⟨[], fun _ h => nomatch h⟩
  | k :: rest, hsub, hs => (f hs k (hsub k (.head _))).bind fun hl x =>
    -- Read before the rest: `out` takes the table, which must not stay referenced while the rest grows it.
    let b := out x
    (mapT.go out f rest (fun k' hk => hsub k' (.tail _ hk)) (hs.trans hl)).bind fun hl' xs =>
    .pure ⟨b.val :: xs.val, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Stays.le b.valid hl'
      · exact xs.valid y hy⟩

/-- What `f` builds of each of `ks`, left to right, read by `out`. `f` is passed down unchanged, not rewrapped per
element. -/
def mapT {α β : Type} {V : TermTable → β → Prop} [Stays V] {F : TermTable → Type}
    (out : {u : TermTable} → F u → In V u)
    {t : TermTable} (ks : List α) (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u F) :
    Build t (In (AllIn V)) :=
  mapT.go out f ks (fun _ h => h) (.refl t)

theorem mapT.go_keeps {α β : Type} {V : TermTable → β → Prop} [Stays V] {F : TermTable → Type}
    {out : {u : TermTable} → F u → In V u}
    {R : α → TermTable → β → Prop} {t : TermTable} {ks : List α}
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u F)
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u), (f hle k hk).Keeps fun X c => R k X (out c).val) :
    {s : TermTable} → (rest : List α) → (hsub : ∀ k ∈ rest, k ∈ ks) → (hs : t.Le s) →
    (mapT.go out f rest hsub hs).Keeps fun X r => Ir.Forall2 (fun k x => R k X x) rest r.val
  | _, [], _, _ => fun _ _ => trivial
  | _, k :: rest, hsub, hs => fun X hX => by
    have ih := mapT.go_keeps (V := V) (out := out) (R := R) f hf rest (fun k' hk => hsub k' (.tail _ hk))
      (hs.trans (f hs k (hsub k (.head _))).le)
    exact ⟨hf k _ hs X ((mapT.go out f rest _ _).le.trans hX), ih X hX⟩

/-- Each of `mapT`'s values meets what its builder claims of it, in every table that keeps theirs. -/
theorem mapT_keeps {α β : Type} {V : TermTable → β → Prop} [Stays V] {F : TermTable → Type}
    {out : {u : TermTable} → F u → In V u}
    {R : α → TermTable → β → Prop} {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u F)
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u), (f hle k hk).Keeps fun X c => R k X (out c).val) :
    (mapT out ks f).Keeps fun X r => Ir.Forall2 (fun k x => R k X x) ks r.val :=
  mapT.go_keeps (V := V) (out := out) (R := R) f hf ks _ _

/-- The disjunction of what `f` builds of each of `ks`. -/
def anyMap {α : Type} {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u (TmIn · .bool)) : Build t (TmIn · .bool) :=
  (mapT TmIn.plain ks f).bind fun _ r => anyT r.val r.valid

/-- The conjunction of what `f` builds of each of `ks`. -/
def allMap {α : Type} {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u (TmIn · .bool)) : Build t (TmIn · .bool) :=
  (mapT TmIn.plain ks f).bind fun _ r => allT r.val r.valid

theorem anyMap_iff {α : Type} (Q : α → TermTable → SolverModel → Prop) {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u (TmIn · .bool))
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u),
      (f hle k hk).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ Q k X M)) :
    (anyMap ks f).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∃ k ∈ ks, Q k X M) := by
  unfold anyMap
  refine Build.Keeps.bind (mapT_keeps (R := fun k X c => ∀ M, (X.Holds M c ↔ Q k X M)) ks f hf) fun _ r hr => ?_
  refine (anyT_holds _ _).mono fun X hX hc M => ?_
  rw [hc M]
  exact Ir.forall2_exists_iff (fun _ _ h => h M) (hr X ((anyT _ _).le.trans hX))

theorem allMap_iff {α : Type} (Q : α → TermTable → SolverModel → Prop) {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u (TmIn · .bool))
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u),
      (f hle k hk).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ Q k X M)) :
    (allMap ks f).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∀ k ∈ ks, Q k X M) := by
  unfold allMap
  refine Build.Keeps.bind (mapT_keeps (R := fun k X c => ∀ M, (X.Holds M c ↔ Q k X M)) ks f hf) fun _ r hr => ?_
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
  build : {u : TermTable} → t.Le u → Build u (TmIn · s)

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
  exact Build.Keeps.bind (hx h) fun _ y hy => (G.sel_keeps y).mono fun X hX hr M hE => by
    rw [hr M, hy X ((Build.le _).trans hX) M hE]

/-- Whether constructor `k` builds the value. -/
@[inline] def is {d : Nat} (x : Read t (.dt d)) (k : Nat) : Read t .bool :=
  ⟨fun h => (x.build h).bind fun _ y => G.is d k y⟩

theorem When.is {d : Nat} {x : Read t (.dt d)} {E : SolverModel → Prop} {w : SolverModel → Val} (hx : x.When E w)
    (k : Nat) : (x.is k).When E fun M => .bool ((w M).is d k) := fun _ h => by
  dsimp only [Read.is]
  exact Build.Keeps.bind (hx h) fun _ y hy => (G.is_keeps y).mono fun X hX hr M hE => by
    rw [hr M, hy X ((Build.le _).trans hX) M hE]

/-- The variable `n`. -/
@[inline] def var (s : SmtSort) (n : Nat) : Read t s := ⟨fun _ => G.var s n⟩

theorem gives_var (s : SmtSort) (n : Nat) : (Read.var (t := t) s n).Gives fun M => M.vars n :=
  fun _ _ => (G.var_keeps s n).mono fun _ _ h M _ => h M

end Read

section Examples

/-- `x + 1`, built twice, then `f(p) = p + 1` called at `x`. -/
private def sample : TermTable × List Nat :=
  let b : Build TermTable.empty fun _ => List Nat :=
    (G.var .int 0).bind fun _ x =>
    (G.int 1).bind fun h2 one =>
    (G.add (x.lift h2) one).bind fun h3 a =>
    (G.add (x.lift (h2.trans h3)) (one.lift h3)).bind fun h4 b =>
    (G.param .int 0).bind fun h5 p =>
    (G.add p (one.lift (h3.trans (h4.trans h5)))).bind fun h6 body =>
    let x' := x.lift (h2.trans (h3.trans (h4.trans (h5.trans h6))))
    (G.call body ⟨[⟨_, x'.tm⟩], fun _ h => List.mem_singleton.1 h ▸ x'.valid⟩).bind fun _ c =>
    .pure [x.id, one.id, a.id, b.id, p.id, body.id, c.id]
  (b.tab, b.val)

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

-- A fork adds to its own segment: the parent keeps its size and does not find the fork's node, two forks give the
-- same node the same id, and a fork finds its parent's nodes at their ids.
#guard match sample with
  | (t, [_, _, a, _, _, _, _]) =>
    let k₁ := G.int 2 (t := t.fork)
    let k₂ := G.int 2 (t := t.fork)
    let a' := (G.var .int 0).bind (t := t.fork) fun _ x => (G.int 1).bind fun h one => G.add (x.lift h) one
    k₁.val.id == k₂.val.id && k₁.val.id == t.size && k₁.tab.size == t.size + 1 && t.size == 6 && a'.val.id == a &&
      (t.lookup (.lit (.int 2))).isNone && k₁.tab.lookup (.lit (.int 2)) == some k₁.val.id
  | _ => false

end Examples

end Tazuna.Smt
