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

theorem accepts_setKids {t u : TermTable} {n : Node} (hn : ∀ p ∈ n.wants, ∀ s, p.2 = some s → t.sortAt p.1 = s)
    {ks : List Nat} (hl : ks.length = n.kids.length) (hks : ∀ k ∈ ks, k < u.size)
    (hs : ks.map u.sortAt = n.kids.map t.sortAt) : u.accepts (n.setKids ks hl) = true := by
  refine accepts_of fun p hp => ?_
  simp only [NodeF.wants, NodeF.kids_setKids, NodeF.kidSorts_setKids] at hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip] at hi
  have hi1 : i < ks.length := by omega
  have hi2 : i < n.kids.length := by omega
  simp only [List.getElem_zip]
  refine ⟨hks _ (List.getElem_mem hi1), fun s hs' => ?_⟩
  have e : u.sortAt ks[i] = t.sortAt n.kids[i] := by
    have := congrArg (·[i]?) hs; simpa [hi1, hi2] using this
  rw [e]
  have hi3 : i < n.wants.length := by simp [NodeF.wants, n.kidSorts_length]; omega
  exact hn (n.kids[i], n.kidSorts[i]) (List.mem_iff_getElem.2 ⟨i, hi3, by simp [NodeF.wants]⟩) s hs'

theorem node_lit? {t : TermTable} {i : Nat} (hi : i < t.size) : (t.node i hi).lit? = t.litAt? i := by
  rw [litAt?, get?_node hi, Option.bind_some]

end TermTable

@[simp] theorem toBool_bool (b : Bool) : (Val.bool b).toBool = b := rfl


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

def ArgValid (t : TermTable) (x : Σ s, Tm s) : Prop := x.2.Valid t

instance : Stays ArgValid := ⟨fun h hle => Tm.Valid.le h hle⟩

namespace TermTable

/-- The values at a list of handles. -/
noncomputable def dens (t : TermTable) (M : SolverModel) (xs : List (Σ s, Tm s)) : List Val := xs.map fun x => t.den M x.2.id

@[simp] theorem dens_append (t : TermTable) (M : SolverModel) (xs ys : List (Σ s, Tm s)) :
    t.dens M (xs ++ ys) = t.dens M xs ++ t.dens M ys := by
  simp [dens]

theorem dens_le {t t' : TermTable} (hle : t.Le t') (M : SolverModel) {xs : List (Σ s, Tm s)} (h : AllIn ArgValid t xs) :
    t'.dens M xs = t.dens M xs :=
  List.map_congr_left fun x hx => den_le hle M (h x hx).1

end TermTable

/-! ## Builders typed by their table

Each makes one node from handles of `t` and proves that the node fits, so nothing is checked at run time; its claim is
the value of what it built. -/

abbrev ArgsIn := In (AllIn ArgValid)

@[inline] def ArgsIn.nil {t : TermTable} : ArgsIn t := ⟨[], fun _ h => nomatch h⟩

@[inline] def ArgsIn.cons {t : TermTable} {s : SmtSort} (x : TmIn t s) (as : ArgsIn t) : ArgsIn t :=
  ⟨⟨s, x.tm⟩ :: as.val, List.forall_mem_cons.2 ⟨x.valid, as.valid⟩⟩

abbrev GoalsIn := In (AllIn (@Tm.Valid .bool))

theorem holds_ite {X : TermTable} {M : SolverModel} {r c a b : Tm .bool}
    (h : X.den M r.id = if (X.den M c.id).toBool then X.den M a.id else X.den M b.id) :
    X.Holds M r ↔ (X.Holds M c → X.Holds M a) ∧ (¬ X.Holds M c → X.Holds M b) := by
  unfold TermTable.Holds; rw [h]; split <;> simp_all

namespace TmIn

variable {t : TermTable} {σ : SmtSort}

theorem get?_id (x : TmIn t σ) {n : Node} (h : x.node = n) : t.get? x.id = some n := by
  rw [TermTable.get?_node x.id_lt]; exact congrArg some h

def lit? (x : TmIn t σ) : Option Lit := t.litAt? x.id

theorem not_kid {x : TmIn t σ} {a : Nat} (h : x.node = .not a) :
    (⟨a⟩ : Tm .bool).Valid t ∧ a < x.id ∧ ∀ M, x.den M = .bool !(t.den M a).toBool := by
  have hn := x.get?_id h
  have hl : a < x.id := TermTable.below hn (by simp [NodeF.kids])
  exact ⟨⟨Nat.lt_trans hl x.id_lt,
    TermTable.wants_sorts hn (TermTable.Le.refl _) (a, some .bool) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) _ rfl⟩,
    hl, fun M => (TermTable.den_get hn).trans rfl⟩

theorem ite_kids {x : TmIn t σ} {s' : SmtSort} {c a b : Nat} (h : x.node = .ite s' c a b) :
    ((⟨c⟩ : Tm .bool).Valid t ∧ (⟨a⟩ : Tm σ).Valid t ∧ (⟨b⟩ : Tm σ).Valid t) ∧ (c < x.id ∧ a < x.id ∧ b < x.id) ∧
      ∀ M, x.den M = if (t.den M c).toBool then t.den M a else t.den M b := by
  have hn := x.get?_id h
  have hw := TermTable.wants_sorts hn (TermTable.Le.refl _)
  have hs : s' = σ := by have := x.valid.2; rw [TermTable.sortAt_get hn] at this; exact this
  subst hs
  have hk : ∀ j ∈ [c, a, b], j < x.id := fun j hj => TermTable.below hn (by simpa [NodeF.kids] using hj)
  have hv : ∀ j ∈ [c, a, b], j < t.size := fun j hj => Nat.lt_trans (hk j hj) x.id_lt
  simp only [NodeF.wants, NodeF.kids, NodeF.kidSorts, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Option.some.injEq, forall_eq'] at hw
  exact ⟨⟨⟨hv c (by simp), hw.1⟩, ⟨hv a (by simp), hw.2.1⟩, ⟨hv b (by simp), hw.2.2⟩⟩,
    ⟨hk c (by simp), hk a (by simp), hk b (by simp)⟩, fun M => (TermTable.den_get hn).trans rfl⟩

theorem two_kids {x : TmIn t σ} {n : Node} (h : x.node = n) {a b : Nat} {s : SmtSort} (hk : n.kids = [a, b])
    (hs : n.kidSorts = [some s, some s]) : ((⟨a⟩ : Tm s).Valid t ∧ (⟨b⟩ : Tm s).Valid t) ∧ a < x.id ∧ b < x.id := by
  have hn := x.get?_id h
  have hw := TermTable.wants_sorts hn (.refl t)
  simp only [NodeF.wants, hk, hs] at hw
  have ha : a < x.id := TermTable.below hn (by simp [hk])
  have hb : b < x.id := TermTable.below hn (by simp [hk])
  exact ⟨⟨⟨Nat.lt_trans ha x.id_lt, hw _ (.head _) _ rfl⟩, Nat.lt_trans hb x.id_lt, hw _ (.tail _ (.head _)) _ rfl⟩, ha, hb⟩

end TmIn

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

/-- `node_den`, in every table that keeps the node's. -/
theorem node_keeps {n : Node} {h : Seg.Fits t.get? t.size n} :
    (node n h).Keeps fun X c => ∀ M, X.den M c.id = (n.map fun j M' => X.den M' j).eval M :=
  fun _ hX _ => TermTable.den_get (hX _ _ (t.mk n h).2.2)

def lit (b : Bool) : Build t (TmIn · .bool) := node (.lit (.bool b)) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids]))

private def iteNode (c : TmIn t .bool) (a b : TmIn t s) : Build t (TmIn · s) :=
  node (.ite s c.id a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, c.id_lt, c.sortAt_id, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

private def notNode (a : TmIn t .bool) : Build t (TmIn · .bool) :=
  node (.not a.id) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id]))

/-- A choice: the arm the condition names where it is a literal, the one arm where both are it, else the node. -/
def ite (c : TmIn t .bool) (a b : TmIn t s) : Build t (TmIn · s) :=
  match c.lit? with
  | some (.bool true) => .pure a
  | some (.bool false) => .pure b
  | _ => if a.id = b.id then .pure a else iteNode c a b

theorem lit_den (b : Bool) (M : SolverModel) : (lit (t := t) b).den M = .bool b := node_den M

theorem _root_.Tazuna.Smt.TmIn.den_lit (x : TmIn t s) {l : Lit} (h : x.lit? = some l) (M : SolverModel) :
    x.den M = l.val := TermTable.litAt?_den (.refl t) h M

theorem ite_den (c : TmIn t .bool) (a b : TmIn t s) (M : SolverModel) :
    (ite c a b).den M = if (c.den M).toBool then a.den M else b.den M := by
  unfold ite
  split
  · rename_i h; rw [c.den_lit h]; rfl
  · rename_i h; rw [c.den_lit h]; rfl
  · split
    · rename_i h
      have e : b.den M = a.den M := by simp [TmIn.den, h]
      rw [Build.pure_den, e, ite_self]
    · exact node_den M

def iteS (c : TmIn t .bool) (a b : TmIn t s) :
    Build t fun u => { r : TmIn u s // ∀ M, r.den M = if (c.den M).toBool then a.den M else b.den M } :=
  (ite c a b).sure (ite_den c a b)

def not (a : TmIn t .bool) : Build t (TmIn · .bool) :=
  match a.lit? with
  | some (.bool b) => lit (!b)
  | _ => notNode a

private def andNode (a b : TmIn t .bool) : Build t (TmIn · .bool) :=
  node (.and a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

private def orNode (a b : TmIn t .bool) : Build t (TmIn · .bool) :=
  node (.or a.id b.id) (TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))

/-- Both. A `true` side gives the other, whose value may be no boolean: see `and_den`. -/
def and (a b : TmIn t .bool) : Build t (TmIn · .bool) :=
  match a.lit?, b.lit? with
  | some (.bool false), _ | _, some (.bool false) => lit false
  | some (.bool true), _ => .pure b
  | _, some (.bool true) => .pure a
  | _, _ => if a.id = b.id then .pure a else andNode a b

/-- Either. A `false` side gives the other, as in `and`. -/
def or (a b : TmIn t .bool) : Build t (TmIn · .bool) :=
  match a.lit?, b.lit? with
  | some (.bool true), _ | _, some (.bool true) => lit true
  | some (.bool false), _ => .pure b
  | _, some (.bool false) => .pure a
  | _, _ => if a.id = b.id then .pure a else orNode a b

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
  node (.ctor d k (as.val.map (·.2.id)).toArray) (TermTable.fits_of fun p hp => by
    have h1 := (List.of_mem_zip hp).1
    have h2 := (List.of_mem_zip hp).2
    obtain ⟨x, hx, e⟩ : ∃ x ∈ as.val, x.2.id = p.1 := by simpa [NodeF.kids] using h1
    exact ⟨e ▸ (as.valid x hx).1, fun s hs => by simp [NodeF.kidSorts, hs] at h2⟩)

theorem int_den (n : Int) (M : SolverModel) : (int (t := t) n).den M = .int n := node_den M

theorem and_den (a b : TmIn t .bool) (M : SolverModel) :
    ((and a b).den M).toBool = ((a.den M).toBool && (b.den M).toBool) ∧
      ∀ {p q}, a.den M = .bool p → (p = true → b.den M = .bool q) → (and a b).den M = .bool (p && q) := by
  have hl {x : TmIn t .bool} {c : Bool} (h : x.lit? = some (.bool c)) : x.den M = .bool c := x.den_lit h M
  unfold and
  split
  · rename_i h; rw [lit_den, hl h]
    exact ⟨rfl, fun {p q} ha _ => by cases ha; rfl⟩
  · rename_i h _; rw [lit_den, hl h]
    exact ⟨by simp [Val.toBool], fun {p q} ha hb => by
      cases p <;> simp_all⟩
  · rename_i h _; rw [Build.pure_den, hl h]
    exact ⟨rfl, fun {p q} ha hb => by cases ha; simpa using hb rfl⟩
  · rename_i h _ _; rw [Build.pure_den, hl h]
    exact ⟨by simp [Val.toBool], fun {p q} ha hb => by cases p <;> simp_all⟩
  · split
    · rename_i h
      have e : b.den M = a.den M := by simp [TmIn.den, h]
      rw [Build.pure_den, e]
      exact ⟨by simp, fun {p q} ha hb => by cases p <;> simp_all⟩
    · have e : (andNode a b).den M = .bool ((a.den M).toBool && (b.den M).toBool) := node_den M
      rw [e]
      exact ⟨rfl, fun {p q} ha hb => by cases p <;> simp_all [Val.toBool]⟩

theorem or_den (a b : TmIn t .bool) (M : SolverModel) :
    ((or a b).den M).toBool = ((a.den M).toBool || (b.den M).toBool) ∧
      ∀ {p q}, a.den M = .bool p → (p = false → b.den M = .bool q) → (or a b).den M = .bool (p || q) := by
  have hl {x : TmIn t .bool} {c : Bool} (h : x.lit? = some (.bool c)) : x.den M = .bool c := x.den_lit h M
  unfold or
  split
  · rename_i h; rw [lit_den, hl h]
    exact ⟨rfl, fun {p q} ha _ => by cases ha; rfl⟩
  · rename_i h _; rw [lit_den, hl h]
    exact ⟨by simp [Val.toBool], fun {p q} ha hb => by
      cases p <;> simp_all⟩
  · rename_i h _; rw [Build.pure_den, hl h]
    exact ⟨rfl, fun {p q} ha hb => by cases ha; simpa using hb rfl⟩
  · rename_i h _ _; rw [Build.pure_den, hl h]
    exact ⟨by simp [Val.toBool], fun {p q} ha hb => by cases p <;> simp_all⟩
  · split
    · rename_i h
      have e : b.den M = a.den M := by simp [TmIn.den, h]
      rw [Build.pure_den, e]
      exact ⟨by simp, fun {p q} ha hb => by cases p <;> simp_all⟩
    · have e : (orNode a b).den M = .bool ((a.den M).toBool || (b.den M).toBool) := node_den M
      rw [e]
      exact ⟨rfl, fun {p q} ha hb => by cases p <;> simp_all [Val.toBool]⟩

theorem eq_den (a b : TmIn t s) (M : SolverModel) : (eq a b).den M = .bool (a.den M == b.den M) := node_den M

theorem param_den (i : Nat) (M : SolverModel) : (param (t := t) s i).den M = M.params i := node_den M

theorem ctor_den (d k : Nat) (as : ArgsIn t) (M : SolverModel) : (ctor d k as).den M = .ctor d k (t.dens M as.val) := by
  exact (node_den M).trans (by simp [NodeF.map, NodeF.eval, TermTable.dens])

def anyT {t : TermTable} : (as : List (Tm .bool)) → (∀ a ∈ as, a.Valid t) → Build t (TmIn · .bool)
  | [], _ => lit false
  | a :: r, h => (anyT r fun x hx => h x (.tail _ hx)).bind fun hl rest => or ⟨a.id, (h a (.head _)).le hl⟩ rest

theorem anyT_den {t : TermTable} : (as : List (Tm .bool)) → (h : ∀ a ∈ as, a.Valid t) → (M : SolverModel) →
    ((anyT as h).den M).toBool = (as.any fun a => (t.den M a.id).toBool) ∧
      ((∀ a ∈ as, ∃ b, t.den M a.id = .bool b) → (anyT as h).den M = .bool (as.any fun a => (t.den M a.id).toBool))
  | [], _, M => ⟨congrArg Val.toBool (lit_den false M), fun _ => lit_den false M⟩
  | a :: r, h, M => by
    have ih := anyT_den r (fun x hx => h x (.tail _ hx)) M
    have ha : t.den M a.id = (anyT r fun x hx => h x (.tail _ hx)).tab.den M a.id :=
      (TermTable.den_le (anyT r fun x hx => h x (.tail _ hx)).le M (h a (.head _)).1).symm
    rw [anyT, Build.bind_den, List.any_cons]
    refine ⟨(or_den _ _ M).1.trans ?_, fun hb => ?_⟩
    · rw [Build.val_den, ih.1, ha]; rfl
    · obtain ⟨b, hab⟩ := hb a (.head _)
      rw [hab]
      exact (or_den _ _ M).2 (ha.symm.trans hab) fun _ => (Build.val_den ..).trans (ih.2 fun x hx => hb x (.tail _ hx))

def allT {t : TermTable} : (as : List (Tm .bool)) → (∀ a ∈ as, a.Valid t) → Build t (TmIn · .bool)
  | [], _ => lit true
  | a :: r, h => (allT r fun x hx => h x (.tail _ hx)).bind fun hl rest => and ⟨a.id, (h a (.head _)).le hl⟩ rest

theorem allT_den {t : TermTable} : (as : List (Tm .bool)) → (h : ∀ a ∈ as, a.Valid t) → (M : SolverModel) →
    ((allT as h).den M).toBool = (as.all fun a => (t.den M a.id).toBool) ∧
      ((∀ a ∈ as, ∃ b, t.den M a.id = .bool b) → (allT as h).den M = .bool (as.all fun a => (t.den M a.id).toBool))
  | [], _, M => ⟨congrArg Val.toBool (lit_den true M), fun _ => lit_den true M⟩
  | a :: r, h, M => by
    have ih := allT_den r (fun x hx => h x (.tail _ hx)) M
    have ha : t.den M a.id = (allT r fun x hx => h x (.tail _ hx)).tab.den M a.id :=
      (TermTable.den_le (allT r fun x hx => h x (.tail _ hx)).le M (h a (.head _)).1).symm
    rw [allT, Build.bind_den, List.all_cons]
    refine ⟨(and_den _ _ M).1.trans ?_, fun hb => ?_⟩
    · rw [Build.val_den, ih.1, ha]; rfl
    · obtain ⟨b, hab⟩ := hb a (.head _)
      rw [hab]
      exact (and_den _ _ M).2 (ha.symm.trans hab) fun _ => (Build.val_den ..).trans (ih.2 fun x hx => hb x (.tail _ hx))

theorem not_den (a : TmIn t .bool) (M : SolverModel) : (not a).den M = .bool !(a.den M).toBool := by
  unfold not
  split
  · rename_i b h; rw [lit_den, a.den_lit h]; rfl
  · exact node_den M

theorem _root_.Tazuna.Smt.TmIn.holds_at {X : TermTable} (x : TmIn t .bool) (h : t.Le X) (M : SolverModel) :
    X.Holds M x.tm ↔ (x.den M).toBool = true := by
  show (X.den M x.id).toBool = true ↔ _
  rw [TmIn.den_at x h]

theorem lit_holds (b : Bool) : (lit (t := t) b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ b = true) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, lit_den, toBool_bool]

theorem lit_keeps (b : Bool) : (lit (t := t) b).Keeps fun X c => ∀ M, X.den M c.id = .bool b := node_keeps

theorem var_keeps (s : SmtSort) (n : Nat) : (var (t := t) s n).Keeps fun X c => ∀ M, X.den M c.id = M.vars n := node_keeps

theorem add_keeps (a b : TmIn t .int) :
    (add a b).Keeps fun X c => ∀ M, X.den M c.id = .int ((X.den M a.id).toInt + (X.den M b.id).toInt) := node_keeps

theorem sub_keeps (a b : TmIn t .int) :
    (sub a b).Keeps fun X c => ∀ M, X.den M c.id = .int ((X.den M a.id).toInt - (X.den M b.id).toInt) := node_keeps

theorem int_keeps (n : Int) : (int (t := t) n).Keeps fun X c => ∀ M, X.den M c.id = .int n := node_keeps

theorem str_keeps (x : Str) : (str (t := t) x).Keeps fun X c => ∀ M, X.den M c.id = .str x := node_keeps

theorem lt_keeps (a b : TmIn t .int) :
    (lt a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (decide ((X.den M a.id).toInt < (X.den M b.id).toInt)) := node_keeps

theorem slt_keeps (a b : TmIn t .str) :
    (slt a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (decide ((X.den M a.id).toStr.1 < (X.den M b.id).toStr.1)) := node_keeps

theorem le_keeps (a b : TmIn t .int) :
    (le a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (decide ((X.den M a.id).toInt ≤ (X.den M b.id).toInt)) := node_keeps

theorem eq_keeps (a b : TmIn t s) :
    (eq a b).Keeps fun X c => ∀ M, X.den M c.id = .bool (X.den M a.id == X.den M b.id) := node_keeps

theorem not_keeps (a : TmIn t .bool) :
    (not a).Keeps fun X c => ∀ M, X.den M c.id = .bool !(X.den M a.id).toBool := fun X hX M => by
  rw [TmIn.den_at _ hX, Build.val_den, not_den, TmIn.den_at a ((not a).le.trans hX)]

theorem not_holds (a : TmIn t .bool) : (not a).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ¬ X.Holds M a.tm) :=
  fun X hX M => by
    rw [TmIn.holds_at _ hX, Build.val_den, not_den, toBool_bool, TmIn.holds_at a ((not a).le.trans hX)]
    simp

theorem or_keeps (a b : TmIn t .bool) : (or a b).Keeps fun X c => ∀ M {p q},
    X.den M a.id = .bool p → (p = false → X.den M b.id = .bool q) → X.den M c.id = .bool (p || q) := fun X hX M p q => by
  rw [TmIn.den_at _ hX, Build.val_den, TmIn.den_at a ((or a b).le.trans hX), TmIn.den_at b ((or a b).le.trans hX)]
  exact (or_den a b M).2

theorem or_holds (a b : TmIn t .bool) :
    (or a b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.tm ∨ X.Holds M b.tm) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, (or_den a b M).1, TmIn.holds_at a ((or a b).le.trans hX),
    TmIn.holds_at b ((or a b).le.trans hX), Bool.or_eq_true]

theorem and_keeps (a b : TmIn t .bool) : (and a b).Keeps fun X c => ∀ M {p q},
    X.den M a.id = .bool p → (p = true → X.den M b.id = .bool q) → X.den M c.id = .bool (p && q) := fun X hX M p q => by
  rw [TmIn.den_at _ hX, Build.val_den, TmIn.den_at a ((and a b).le.trans hX), TmIn.den_at b ((and a b).le.trans hX)]
  exact (and_den a b M).2

theorem and_holds (a b : TmIn t .bool) :
    (and a b).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.tm ∧ X.Holds M b.tm) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, (and_den a b M).1, TmIn.holds_at a ((and a b).le.trans hX),
    TmIn.holds_at b ((and a b).le.trans hX), Bool.and_eq_true]

theorem ite_keeps (c : TmIn t .bool) (a b : TmIn t s) : (ite c a b).Keeps fun X r =>
    ∀ M, X.den M r.id = if (X.den M c.id).toBool then X.den M a.id else X.den M b.id := fun X hX M => by
  have hl := (ite c a b).le.trans hX
  rw [TmIn.den_at _ hX, Build.val_den, ite_den, TmIn.den_at c hl, TmIn.den_at a hl, TmIn.den_at b hl]

theorem ite_holds (c a b : TmIn t .bool) : (ite c a b).Keeps fun X r =>
    ∀ M, (X.Holds M r.tm ↔ (X.Holds M c.tm → X.Holds M a.tm) ∧ (¬ X.Holds M c.tm → X.Holds M b.tm)) :=
  fun X hX M => holds_ite (ite_keeps c a b X hX M)

/-- `x` where `c` holds, and nothing where it does not. -/
def when (c x : TmIn t .bool) : Build t (TmIn · .bool) := (lit true).bind fun h y => ite (c.lift h) (x.lift h) y

theorem when_holds (c x : TmIn t .bool) : (when c x).Keeps fun X r => ∀ M, (X.Holds M r.tm ↔ (X.Holds M c.tm → X.Holds M x.tm)) :=
  .bind (lit_holds true) fun _ _ hy => (ite_holds _ _ _).mono fun X hX hr M => by
    rw [hr M]; simp only [TmIn.lift_tm, (hy X ((ite _ _ _).le.trans hX) M).2 rfl, implies_true, and_true]

theorem ctor_keeps (d k : Nat) (as : ArgsIn t) :
    (ctor d k as).Keeps fun X x => ∀ M, X.den M x.id = .ctor d k (X.dens M as.val) :=
  node_keeps.mono fun X _ h M => (h M).trans (by simp [NodeF.map, NodeF.eval, TermTable.dens])

theorem anyT_holds (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (anyT as h).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∃ a ∈ as, X.Holds M a) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, (anyT_den ..).1, List.any_eq_true]
  exact exists_congr fun a => and_congr_right fun ha => by
    rw [TermTable.Holds, TermTable.den_le ((anyT as h).le.trans hX) M (h a ha).1]

theorem anyT_keeps (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (anyT as h).Keeps fun X c => ∀ M, (∀ a ∈ as, ∃ b, X.den M a.id = .bool b) →
      X.den M c.id = .bool (as.any fun a => (X.den M a.id).toBool) := fun X hX M hb => by
  have hl := (anyT as h).le.trans hX
  rw [TmIn.den_at _ hX, Build.val_den, (anyT_den as h M).2 fun a ha => by
    rw [← TermTable.den_le hl M (h a ha).1]; exact hb a ha]
  congr 1
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true]
  exact exists_congr fun a => and_congr_right fun ha => by rw [TermTable.den_le hl M (h a ha).1]

theorem allT_keeps (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (allT as h).Keeps fun X c => ∀ M, (∀ a ∈ as, ∃ b, X.den M a.id = .bool b) →
      ∃ b, X.den M c.id = .bool b := fun X hX M hb => by
  have hl := (allT as h).le.trans hX
  rw [TmIn.den_at _ hX, Build.val_den, (allT_den as h M).2 fun a ha => by
    rw [← TermTable.den_le hl M (h a ha).1]; exact hb a ha]
  exact ⟨_, rfl⟩

theorem allT_holds (as : List (Tm .bool)) (h : ∀ a ∈ as, a.Valid t) :
    (allT as h).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∀ a ∈ as, X.Holds M a) := fun X hX M => by
  rw [TmIn.holds_at _ hX, Build.val_den, (allT_den ..).1, List.all_eq_true]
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

/-- Every node the builder adds is an operator's. -/
def _root_.Tazuna.Smt.Build.Ops {F : TermTable → Type} (x : Build t F) : Prop :=
  ∀ i n, x.tab.get? i = some n → t.get? i = some n ∨ n.isOp = true

theorem pure_ops {F : TermTable → Type} (a : F t) : (Build.pure a).Ops := fun _ _ => .inl

theorem node_ops {n : Node} {h : Seg.Fits t.get? t.size n} (ho : n.isOp = true) : (node n h).Ops := fun i m hm =>
  (TermTable.mk_get (h := h) hm).imp_right fun e => by rw [e, ho]

theorem lit_ops (b : Bool) : (lit (t := t) b).Ops := node_ops rfl

theorem not_ops (a : TmIn t .bool) : (not a).Ops := by
  unfold not; split <;> first | exact lit_ops _ | exact node_ops rfl

theorem and_ops (a b : TmIn t .bool) : (and a b).Ops := by
  unfold and; (repeat' split) <;> first | exact lit_ops _ | exact pure_ops _ | exact node_ops rfl

theorem or_ops (a b : TmIn t .bool) : (or a b).Ops := by
  unfold or; (repeat' split) <;> first | exact lit_ops _ | exact pure_ops _ | exact node_ops rfl

end G

end Tazuna.Smt
