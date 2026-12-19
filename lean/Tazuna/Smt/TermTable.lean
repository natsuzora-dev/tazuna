import Tazuna.Smt.Term

/-! A hash-consed term table, after `Std.Sat.AIG`: a node names its children by id, children come first, and an index
finds a node's id. Equal trees get one id, so a term used twice is one id and no pointer test ever finds a repeat. -/

namespace Tazuna.Smt

deriving instance Hashable for SmtSort

instance : Hashable Str := ⟨fun x => hash x.1⟩

/-- An operator with its non-term payload. A node's children are ids, so comparing two nodes is O(arity). `app f` is
`UFn` number `f`; a `call`'s first child is its body and the rest are its arguments. -/
inductive Op where
  | var (n : Nat)
  | int (n : Int)
  | str (x : Str)
  | bool (b : Bool)
  | not
  | and
  | or
  | ite
  | eq
  | lt
  | le
  | add
  | sub
  | mul
  | div
  | mod
  | len
  | cat
  | slt
  | ctor (d k : Nat)
  | is (d k : Nat)
  | sel (d k j : Nat)
  | app (f : Nat)
  | param (i : Nat)
  | call
deriving DecidableEq, Hashable

namespace Op

/-- Whether a node of sort `s` with children of sorts `ks` is well typed, as `Term`'s constructors are. -/
def fits : Op → SmtSort → List SmtSort → Bool
  | .var _, _, ks | .param _, _, ks => ks == []
  | .int _, s, ks => s == .int && ks == []
  | .str _, s, ks => s == .str && ks == []
  | .bool _, s, ks => s == .bool && ks == []
  | .not, s, ks => s == .bool && ks == [.bool]
  | .and, s, ks | .or, s, ks => s == .bool && ks == [.bool, .bool]
  | .ite, s, ks => ks == [.bool, s, s]
  | .eq, s, ks => s == .bool && match ks with
    | [a, b] => a == b
    | _ => false
  | .lt, s, ks | .le, s, ks => s == .bool && ks == [.int, .int]
  | .add, s, ks | .sub, s, ks | .mul, s, ks | .div, s, ks | .mod, s, ks => s == .int && ks == [.int, .int]
  | .len, s, ks => s == .int && ks == [.str]
  | .cat, s, ks => s == .str && ks == [.str, .str]
  | .slt, s, ks => s == .bool && ks == [.str, .str]
  | .ctor d _, s, _ => s == .dt d
  | .is d _, s, ks => s == .bool && ks == [.dt d]
  | .sel d _ _, _, ks => ks == [.dt d]
  | .app f, s, ks => s == .int && (f == 0 && ks == [.int, .int] || f == 1 && ks == [.int])
  | .call, s, ks => ks.head? == some s

/-- Whether a node reads no `param` outside a `call`'s body, from whether its children do. -/
def closed : Op → List Bool → Bool
  | .param _, _ => false
  | .call, _ :: as => as.all id
  | _, cs => cs.all id

/-- `closed` over the children's ids, read by `f`, without building the list of them. -/
def closedOf (op : Op) (f : Nat → Bool) (kids : Array Nat) : Bool := match op with
  | .param _ => false
  | .call => kids.toList.tail.all f
  | _ => kids.all f

theorem closedOf_eq (op : Op) (f : Nat → Bool) (kids : Array Nat) :
    op.closedOf f kids = op.closed (kids.toList.map f) := by
  rcases kids with ⟨l⟩
  cases op
  case call => cases l <;> simp [closedOf, closed]
  all_goals simp [closedOf, closed]

/-- A child's tree at the sort its parent reads it at, or a `var` where the sorts differ, which `fits` rules out. -/
def asSort (s : SmtSort) : (Σ s, Term s) → Term s
  | ⟨s', t⟩ => if h : s' = s then h ▸ t else .var 0

@[simp] theorem asSort_self (s : SmtSort) (t : Term s) : asSort s ⟨s, t⟩ = t := by simp [asSort]

/-- The tree of a node of sort `s` whose children's trees are `ks`. A node that does not `fits` gets a `var` of its
sort, or a tree with such a `var` inside, and no table holds one. -/
def build : Op → SmtSort → List (Σ s, Term s) → Σ s, Term s
  | .var n, s, [] => ⟨s, .var n⟩
  | .param i, s, [] => ⟨s, .param i⟩
  | .int n, _, [] => ⟨_, .int n⟩
  | .str x, _, [] => ⟨_, .str x⟩
  | .bool b, _, [] => ⟨_, .bool b⟩
  | .not, _, [a] => ⟨_, .not (asSort _ a)⟩
  | .and, _, [a, b] => ⟨_, .and (asSort _ a) (asSort _ b)⟩
  | .or, _, [a, b] => ⟨_, .or (asSort _ a) (asSort _ b)⟩
  | .ite, s, [c, a, b] => ⟨s, .ite (asSort _ c) (asSort s a) (asSort s b)⟩
  | .eq, _, [a, b] => ⟨_, .eq a.2 (asSort a.1 b)⟩
  | .lt, _, [a, b] => ⟨_, .lt (asSort _ a) (asSort _ b)⟩
  | .le, _, [a, b] => ⟨_, .le (asSort _ a) (asSort _ b)⟩
  | .add, _, [a, b] => ⟨_, .add (asSort _ a) (asSort _ b)⟩
  | .sub, _, [a, b] => ⟨_, .sub (asSort _ a) (asSort _ b)⟩
  | .mul, _, [a, b] => ⟨_, .mul (asSort _ a) (asSort _ b)⟩
  | .div, _, [a, b] => ⟨_, .div (asSort _ a) (asSort _ b)⟩
  | .mod, _, [a, b] => ⟨_, .mod (asSort _ a) (asSort _ b)⟩
  | .len, _, [a] => ⟨_, .len (asSort _ a)⟩
  | .cat, _, [a, b] => ⟨_, .cat (asSort _ a) (asSort _ b)⟩
  | .slt, _, [a, b] => ⟨_, .slt (asSort _ a) (asSort _ b)⟩
  | .ctor d k, _, ks => ⟨_, .ctor d k ks⟩
  | .is d k, _, [a] => ⟨_, .is d k (asSort _ a)⟩
  | .sel d k j, s, [a] => ⟨s, .sel d k j (asSort (.dt d) a)⟩
  | .app _, _, [a, b] => ⟨_, .app .cat (.cons (asSort _ a) (.cons (asSort _ b) .nil))⟩
  | .app _, _, [a] => ⟨_, .app .len (.cons (asSort _ a) .nil)⟩
  | .call, s, b :: as => ⟨s, .call (asSort s b) as⟩
  | _, s, _ => ⟨s, .var 0⟩

/-- A node's value from its children's, each read in the model it is given: a `call` reads its body in the model
whose parameters are its arguments. -/
def eval (M : SolverModel) : Op → List (SolverModel → Val) → Val
  | .var n, _ => M.vars n
  | .param i, _ => M.params i
  | .int n, _ => .int n
  | .str x, _ => .str x
  | .bool b, _ => .bool b
  | .not, [a] => .bool !(a M).toBool
  | .and, [a, b] => .bool ((a M).toBool && (b M).toBool)
  | .or, [a, b] => .bool ((a M).toBool || (b M).toBool)
  | .ite, [c, a, b] => if (c M).toBool then a M else b M
  | .eq, [a, b] => .bool (a M == b M)
  | .lt, [a, b] => .bool (decide ((a M).toInt < (b M).toInt))
  | .le, [a, b] => .bool (decide ((a M).toInt ≤ (b M).toInt))
  | .add, [a, b] => .int ((a M).toInt + (b M).toInt)
  | .sub, [a, b] => .int ((a M).toInt - (b M).toInt)
  | .mul, [a, b] => .int ((a M).toInt * (b M).toInt)
  | .div, [a, b] =>
    let x := (a M).toInt
    let y := (b M).toInt
    .int (if y = 0 then M.divZero x else x / y)
  | .mod, [a, b] =>
    let x := (a M).toInt
    let y := (b M).toInt
    .int (if y = 0 then M.modZero x else x % y)
  | .len, [a] => .int (a M).toStr.1.length
  | .cat, [a, b] => .str ((a M).toStr ++ (b M).toStr)
  | .slt, [a, b] => .bool (decide ((a M).toStr.1 < (b M).toStr.1))
  | .ctor d k, as => .ctor d k (as.map (· M))
  | .is d k, [a] => .bool (match a M with
    | .ctor d' k' _ => d' == d && k' == k
    | _ => false)
  | .sel d k j, [a] => M.sel d k j (a M)
  | .app f, as => .int (M.funs f (as.map fun a => (a M).toInt))
  | .call, b :: as => b (M.at (as.map (· M)))
  | _, _ => .bool false

/-- Only a `call` reads a child in another model. -/
theorem eval_vals (M : SolverModel) {op : Op} (h : op ≠ .call) (fs : List (SolverModel → Val)) :
    op.eval M fs = op.eval M (fs.map fun f _ => f M) := by
  cases op with
  | call => exact absurd rfl h
  | ctor d k => simp [eval, Function.comp_def]
  | app f => simp [eval, Function.comp_def]
  | _ => rcases fs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, fs⟩⟩⟩⟩ <;> rfl

end Op

/-- A tree's operator and children: what `Op.build` takes apart again. -/
def Term.parts : {s : SmtSort} → Term s → Op × List (Σ s, Term s)
  | _, .var n => (.var n, [])
  | _, .param i => (.param i, [])
  | _, .int n => (.int n, [])
  | _, .str x => (.str x, [])
  | _, .bool b => (.bool b, [])
  | _, .not a => (.not, [⟨_, a⟩])
  | _, .and a b => (.and, [⟨_, a⟩, ⟨_, b⟩])
  | _, .or a b => (.or, [⟨_, a⟩, ⟨_, b⟩])
  | _, .ite c a b => (.ite, [⟨_, c⟩, ⟨_, a⟩, ⟨_, b⟩])
  | _, .eq a b => (.eq, [⟨_, a⟩, ⟨_, b⟩])
  | _, .lt a b => (.lt, [⟨_, a⟩, ⟨_, b⟩])
  | _, .le a b => (.le, [⟨_, a⟩, ⟨_, b⟩])
  | _, .add a b => (.add, [⟨_, a⟩, ⟨_, b⟩])
  | _, .sub a b => (.sub, [⟨_, a⟩, ⟨_, b⟩])
  | _, .mul a b => (.mul, [⟨_, a⟩, ⟨_, b⟩])
  | _, .div a b => (.div, [⟨_, a⟩, ⟨_, b⟩])
  | _, .mod a b => (.mod, [⟨_, a⟩, ⟨_, b⟩])
  | _, .len a => (.len, [⟨_, a⟩])
  | _, .cat a b => (.cat, [⟨_, a⟩, ⟨_, b⟩])
  | _, .slt a b => (.slt, [⟨_, a⟩, ⟨_, b⟩])
  | _, .ctor d k as => (.ctor d k, as)
  | _, .is d k a => (.is d k, [⟨_, a⟩])
  | _, .sel d k j a => (.sel d k j, [⟨_, a⟩])
  | _, .app .cat (.cons a (.cons b .nil)) => (.app 0, [⟨_, a⟩, ⟨_, b⟩])
  | _, .app .len (.cons a .nil) => (.app 1, [⟨_, a⟩])
  | _, .shared _ t => (.call, [⟨_, t⟩])
  | _, .call b as => (.call, ⟨_, b⟩ :: as)

theorem Op.build_fst {op : Op} {s : SmtSort} {ks : List (Σ s, Term s)} (h : op.fits s (ks.map (·.1)) = true) :
    (op.build s ks).1 = s := by
  rcases ks with _ | ⟨⟨s₁, a⟩, _ | ⟨⟨s₂, b⟩, _ | ⟨⟨s₃, c⟩, ks⟩⟩⟩ <;> cases op <;> simp [Op.fits] at h <;>
    repeat' (first | (obtain ⟨h₁, h⟩ := h; subst h₁) | subst h)
  all_goals simp [Op.build]

theorem Op.parts_build {op : Op} {s : SmtSort} {ks : List (Σ s, Term s)} (h : op.fits s (ks.map (·.1)) = true) :
    (op.build s ks).2.parts = (op, ks) := by
  rcases ks with _ | ⟨⟨s₁, a⟩, _ | ⟨⟨s₂, b⟩, _ | ⟨⟨s₃, c⟩, ks⟩⟩⟩ <;> cases op <;> simp [Op.fits] at h <;>
    repeat' (first | (obtain ⟨h₁, h⟩ := h; subst h₁) | subst h)
  all_goals simp [Op.build, Term.parts]

theorem Op.denote_build (M : SolverModel) {op : Op} {s : SmtSort} {ks : List (Σ s, Term s)}
    (h : op.fits s (ks.map (·.1)) = true) :
    (op.build s ks).2.denote M = op.eval M (ks.map fun k M' => k.2.denote M') := by
  rcases ks with _ | ⟨⟨s₁, a⟩, _ | ⟨⟨s₂, b⟩, _ | ⟨⟨s₃, c⟩, ks⟩⟩⟩ <;> cases op <;> simp [Op.fits] at h <;>
    repeat' (first | (obtain ⟨h₁, h⟩ := h; subst h₁) | subst h)
  all_goals simp [Op.build, Term.denote, Op.eval, IntArgs.denotes, UFn.num, Function.comp_def]
  all_goals rfl

structure Node where
  op : Op
  sort : SmtSort
  kids : Array Nat
  /-- Set by `TermTable.mk` from the children, so it is a function of `op` and `kids`. -/
  closed : Bool
deriving DecidableEq, Hashable

/-- One segment of a table: the nodes it adds, ids `start ..< start + nodes.size`, and its index. -/
structure Seg where
  start : Nat
  nodes : Array Node
  index : Std.HashMap Node Nat

namespace Seg

/-- The node at `i` in a chain of segments, innermost first. -/
def getIn : List Seg → Nat → Option Node
  | [], _ => none
  | g :: gs, i => if g.start ≤ i then g.nodes[i - g.start]? else getIn gs i

def lookupIn : List Seg → Node → Option Nat
  | [], _ => none
  | g :: gs, n => match g.index[n]? with
    | some i => some i
    | none => lookupIn gs n

/-- `g` with `n` added at id `k`, the chain's size. It takes `g` apart first, so its array and index grow in place. -/
def push : Seg → Node → Nat → Seg
  | ⟨start, nodes, index⟩, n, k => ⟨start, nodes.push n, index.insert n k⟩

def sizeIn : List Seg → Nat
  | [] => 0
  | g :: _ => g.start + g.nodes.size

/-- Each segment starts where its parent ends. -/
def Starts : List Seg → Prop
  | [] => True
  | g :: gs => g.start = sizeIn gs ∧ Starts gs

-- An id past the table has the tree `bool false` (`TermTable.unfold`), so its sort is `bool`.
set_option linter.tazuna.silentDefault false in
def sortIn (get : Nat → Option Node) (j : Nat) : SmtSort := ((get j).map (·.sort)).getD .bool

-- An id past the table is no child of any node (`Fits.below`).
set_option linter.tazuna.silentDefault false in
def closedIn (get : Nat → Option Node) (j : Nat) : Bool := ((get j).map (·.closed)).getD false

/-- A node at `i` among `get`: its children come before it, and it is typed and closed as they say. -/
structure Fits (get : Nat → Option Node) (i : Nat) (n : Node) : Prop where
  below : ∀ j ∈ n.kids, j < i
  typed : n.op.fits n.sort (n.kids.toList.map (sortIn get)) = true
  closed : n.closed = n.op.closed (n.kids.toList.map (closedIn get))

structure Wf (gs : List Seg) : Prop where
  starts : Starts gs
  fits : ∀ i n, getIn gs i = some n → Fits (getIn gs) i n
  /-- The index finds every node, at its id. With `fits`, equal trees get one id (`TermTable.unfold_inj`). -/
  index : ∀ n i, lookupIn gs n = some i ↔ getIn gs i = some n

theorem getIn_lt : {gs : List Seg} → Starts gs → {i : Nat} → {n : Node} → getIn gs i = some n → i < sizeIn gs
  | [], _, _, _, h => by simp [getIn] at h
  | g :: gs, hs, i, _, h => by
    simp only [getIn, sizeIn] at h ⊢
    by_cases hc : g.start ≤ i
    · simp only [hc, ite_true] at h
      have := (Array.getElem?_eq_some_iff.1 h).1
      omega
    · simp only [hc, ite_false] at h
      have := getIn_lt hs.2 h
      have := hs.1
      omega

theorem getIn_of_lt : {gs : List Seg} → Starts gs → {i : Nat} → i < sizeIn gs → ∃ n, getIn gs i = some n
  | [], _, _, h => by simp [sizeIn] at h
  | g :: gs, hs, i, h => by
    simp only [getIn, sizeIn] at h ⊢
    by_cases hc : g.start ≤ i
    · simp only [hc, ite_true]
      exact ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    · simp only [hc, ite_false]
      exact getIn_of_lt hs.2 (by rw [← hs.1]; omega)

theorem getIn_push (g : Seg) (gs : List Seg) (n : Node) (k i : Nat) :
    getIn (g.push n k :: gs) i = if i = sizeIn (g :: gs) then some n else getIn (g :: gs) i := by
  simp only [getIn, sizeIn, push]
  by_cases h : g.start ≤ i
  · by_cases e : i = g.start + g.nodes.size
    · subst e; simp
    · simp [h, e, Array.getElem?_push, show i - g.start ≠ g.nodes.size by omega]
  · simp [h, show i ≠ g.start + g.nodes.size by omega]

theorem lookupIn_push (g : Seg) (gs : List Seg) (n : Node) (k : Nat) (n' : Node) :
    lookupIn (g.push n k :: gs) n' = if n = n' then some k else lookupIn (g :: gs) n' := by
  simp only [lookupIn, push, Std.HashMap.getElem?_insert, beq_iff_eq]
  by_cases e : n = n' <;> simp [e]

theorem getIn_fork {gs : List Seg} (hs : Starts gs) (i : Nat) :
    getIn (⟨sizeIn gs, #[], {}⟩ :: gs) i = getIn gs i := by
  simp only [getIn]
  split
  · cases h : getIn gs i with
    | none => simp
    | some n => have := getIn_lt hs h; omega
  · rfl

theorem lookupIn_fork (gs : List Seg) (n : Node) : lookupIn (⟨sizeIn gs, #[], {}⟩ :: gs) n = lookupIn gs n := by
  simp [lookupIn]

theorem Fits.congr {get get' : Nat → Option Node} {i : Nat} {n : Node} (he : ∀ j < i, get' j = get j)
    (h : Fits get i n) : Fits get' i n := by
  have hk : ∀ j ∈ n.kids.toList, get' j = get j := fun j hj => he j (h.below j (Array.mem_toList_iff.1 hj))
  have e₁ : n.kids.toList.map (sortIn get') = n.kids.toList.map (sortIn get) :=
    List.map_congr_left fun j hj => by simp [sortIn, hk j hj]
  have e₂ : n.kids.toList.map (closedIn get') = n.kids.toList.map (closedIn get) :=
    List.map_congr_left fun j hj => by simp [closedIn, hk j hj]
  exact ⟨h.below, e₁ ▸ h.typed, e₂ ▸ h.closed⟩

theorem Wf.unique {gs : List Seg} (hw : Wf gs) {i j : Nat} {n : Node} (hi : getIn gs i = some n)
    (hj : getIn gs j = some n) : i = j := by
  have := ((hw.index n i).2 hi).symm.trans ((hw.index n j).2 hj)
  simpa using this

theorem Wf.push {g : Seg} {gs : List Seg} (hw : Wf (g :: gs)) {n : Node} (hl : lookupIn (g :: gs) n = none)
    (hf : Fits (getIn (g :: gs)) (sizeIn (g :: gs)) n) :
    Wf (g.push n (sizeIn (g :: gs)) :: gs) := by
  have hs := hw.starts
  have hold : ∀ j < sizeIn (g :: gs), getIn (g.push n (sizeIn (g :: gs)) :: gs) j = getIn (g :: gs) j :=
    fun j hj => by rw [getIn_push]; simp [show j ≠ sizeIn (g :: gs) by omega]
  refine ⟨hs, fun i m h => ?_, fun m i => ?_⟩
  · rw [getIn_push] at h
    by_cases ei : i = sizeIn (g :: gs)
    · simp only [ei, ite_true, Option.some.injEq] at h
      subst ei h; exact hf.congr hold
    · simp only [ei, ite_false] at h
      have hi := getIn_lt hs h
      exact (hw.fits i m h).congr fun j hj => hold j (by omega)
  · rw [lookupIn_push, getIn_push]
    by_cases e : n = m
    · subst e
      by_cases ei : i = sizeIn (g :: gs)
      · simp [ei]
      · simp only [ei, ite_true, ite_false, Option.some.injEq]
        constructor
        · intro h; exact absurd h.symm ei
        · intro h; rw [← hw.index] at h; simp [hl] at h
    · simp only [e, ite_false]
      rw [hw.index]
      by_cases ei : i = sizeIn (g :: gs)
      · simp only [ei, ite_true, Option.some.injEq]
        constructor
        · intro h; have := getIn_lt hs h; omega
        · intro h; exact absurd h e
      · simp [ei]

theorem Wf.fork {gs : List Seg} (hw : Wf gs) : Wf (⟨sizeIn gs, #[], {}⟩ :: gs) := by
  have e : getIn (⟨sizeIn gs, #[], {}⟩ :: gs) = getIn gs := funext (getIn_fork hw.starts)
  exact ⟨⟨rfl, hw.starts⟩, by rw [e]; exact hw.fits, by rw [e]; simpa [lookupIn_fork] using hw.index⟩

end Seg

open Seg

/-- A chain of segments. Older segments are frozen and shared; only the head grows, so a parallel job that forks
gets its own ids, and the ids never depend on job order. -/
structure TermTable where
  of ::
  head : Seg
  rest : List Seg
  wf : Wf (head :: rest)

/-- A typed handle into a table, valid where `id < size` and `sortAt id = s`. -/
structure Tm (s : SmtSort) where
  id : Nat

namespace TermTable

def segs (t : TermTable) : List Seg := t.head :: t.rest

/-- `getIn t.segs i`, read from the head before the list of segments is built. -/
def get? (t : TermTable) (i : Nat) : Option Node :=
  if t.head.start ≤ i then t.head.nodes[i - t.head.start]? else getIn t.rest i

def lookup (t : TermTable) (n : Node) : Option Nat := match t.head.index[n]? with
  | some i => some i
  | none => lookupIn t.rest n

def size (t : TermTable) : Nat := t.head.start + t.head.nodes.size

def sortAt (t : TermTable) (i : Nat) : SmtSort := sortIn t.get? i

def closedAt (t : TermTable) (i : Nat) : Bool := closedIn t.get? i

/-- `t'` keeps every node of `t` at its id. -/
def Le (t t' : TermTable) : Prop := ∀ i n, t.get? i = some n → t'.get? i = some n

def empty : TermTable := ⟨⟨0, #[], {}⟩, [], ⟨⟨rfl, trivial⟩, fun i n h => by simp [getIn] at h, fun n i => by
  simp [getIn, lookupIn]⟩⟩

/-- A table whose new nodes go to a segment of their own, so `t` stays as it is. -/
def fork (t : TermTable) : TermTable := ⟨⟨t.size, #[], {}⟩, t.segs, t.wf.fork⟩

/-- The node `mk` adds: its closedness is its children's. -/
def node (t : TermTable) (op : Op) (s : SmtSort) (kids : Array Nat) : Node :=
  ⟨op, s, kids, op.closedOf t.closedAt kids⟩

/-- Whether `mk` may add the node: its children are in `t` and it is typed. -/
def accepts (t : TermTable) (op : Op) (s : SmtSort) (kids : Array Nat) : Bool :=
  kids.all (· < t.size) && op.fits s (kids.toList.map t.sortAt)

theorem get?_lt {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) : i < t.size :=
  getIn_lt t.wf.starts h

theorem get?_of_lt {t : TermTable} {i : Nat} (h : i < t.size) : ∃ n, t.get? i = some n :=
  getIn_of_lt t.wf.starts h

theorem get?_fork (t : TermTable) (i : Nat) : t.fork.get? i = t.get? i := getIn_fork t.wf.starts i

theorem accepts_fits {t : TermTable} {op : Op} {s : SmtSort} {kids : Array Nat} (h : t.accepts op s kids = true) :
    Fits t.get? t.size (t.node op s kids) := by
  simp only [accepts, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at h
  exact ⟨h.1, h.2, Op.closedOf_eq _ _ _⟩

/-- `t` with `n` at id `t.size`. It takes `t` apart first, so the head segment is unshared and grows in place. -/
def push (t : TermTable) (n : Node) (hl : t.lookup n = none) (hf : Fits t.get? t.size n) : TermTable :=
  match t with
  | ⟨g, gs, wf⟩ => ⟨g.push n (sizeIn (g :: gs)), gs, wf.push hl hf⟩

theorem get?_push (t : TermTable) (n : Node) (hl : t.lookup n = none) (hf : Fits t.get? t.size n) (i : Nat) :
    (t.push n hl hf).get? i = if i = t.size then some n else t.get? i := by
  obtain ⟨g, gs, wf⟩ := t
  exact getIn_push g gs n _ i

/-- Intern: the node's id when `t` holds it, else a new id at the head. -/
def mk (t : TermTable) (op : Op) (s : SmtSort) (kids : Array Nat) (h : t.accepts op s kids = true) :
    {p : TermTable × Nat // t.Le p.1 ∧ p.1.get? p.2 = some (t.node op s kids)} :=
  let n := t.node op s kids
  match hl : t.lookup n with
  | some i => ⟨(t, i), fun _ _ h => h, (t.wf.index n i).1 hl⟩
  | none =>
    let k := t.size
    ⟨(t.push n hl (accepts_fits h), k), fun i m hm => by
      have := get?_lt hm
      rw [get?_push]; simp [show i ≠ t.size by omega, hm],
      by rw [get?_push]; simp [n, k]⟩

/-- The tree at an id. Noncomputable on purpose, so no compiled code unfolds a DAG into a tree by accident. -/
noncomputable def unfold (t : TermTable) (i : Nat) : Σ s, Term s :=
  match h : t.get? i with
  | none => ⟨.bool, .bool false⟩
  | some n => n.op.build n.sort (n.kids.toList.attach.map fun (j : {j // j ∈ n.kids.toList}) =>
      have : j.1 < i := (t.wf.fits i n h).below j.1 (Array.mem_toList_iff.1 j.2)
      t.unfold j.1)
termination_by i

/-- The value at an id, by recursion on ids. Noncomputable on purpose: it reads a shared node once per use, so compiled
code reads values through `denM`'s memo. -/
noncomputable def den (t : TermTable) (M : SolverModel) (i : Nat) : Val :=
  match h : t.get? i with
  | none => .bool false
  | some n => n.op.eval M (n.kids.toList.attach.map fun (j : {j // j ∈ n.kids.toList}) =>
      have : j.1 < i := (t.wf.fits i n h).below j.1 (Array.mem_toList_iff.1 j.2)
      fun M' => t.den M' j.1)
termination_by i

theorem unfold_none {t : TermTable} {i : Nat} (h : t.get? i = none) : t.unfold i = ⟨.bool, .bool false⟩ := by
  rw [unfold]; split <;> simp_all

theorem unfold_get {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) :
    t.unfold i = n.op.build n.sort (n.kids.toList.map t.unfold) := by
  rw [unfold]
  split
  · simp_all
  · rename_i n' h'
    rw [h] at h'; cases h'
    simp

theorem den_none {t : TermTable} {M : SolverModel} {i : Nat} (h : t.get? i = none) : t.den M i = .bool false := by
  rw [den]; split <;> simp_all

theorem den_get {t : TermTable} {M : SolverModel} {i : Nat} {n : Node} (h : t.get? i = some n) :
    t.den M i = n.op.eval M (n.kids.toList.map fun j M' => t.den M' j) := by
  rw [den]
  split
  · simp_all
  · rename_i n' h'
    rw [h] at h'; cases h'
    simp

theorem unfold_fst (t : TermTable) (i : Nat) : (t.unfold i).1 = t.sortAt i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    cases h : t.get? i with
    | none => simp [unfold_none h, sortAt, sortIn, h]
    | some n =>
      have hf := t.wf.fits i n h
      rw [unfold_get h, Op.build_fst]
      · simp [sortAt, sortIn, h]
      · simp only [List.map_map, Function.comp_def]
        rw [List.map_congr_left fun j hj => ih j (hf.below j (Array.mem_toList_iff.1 hj))]
        exact hf.typed

theorem fits_unfold {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) :
    n.op.fits n.sort ((n.kids.toList.map t.unfold).map (·.1)) = true := by
  rw [List.map_map]
  have : (fun j => (t.unfold j).1) = t.sortAt := funext (unfold_fst t)
  simp only [Function.comp_def, this]
  exact (t.wf.fits i n h).typed

/-- Extending a table keeps the tree at every older id (`Std.Sat.AIG.LawfulOperator`). -/
theorem unfold_le {t t' : TermTable} (hle : t.Le t') {i : Nat} (hi : i < t.size) : t'.unfold i = t.unfold i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    obtain ⟨n, h⟩ := get?_of_lt hi
    have hb := (t.wf.fits i n h).below
    rw [unfold_get (hle i n h), unfold_get h]
    congr 1
    exact List.map_congr_left fun j hj =>
      have := hb j (Array.mem_toList_iff.1 hj)
      ih j this (by omega)

/-- `mk`'s id holds the node built from its children's trees. -/
theorem unfold_mk (t : TermTable) (op : Op) (s : SmtSort) (kids : Array Nat) (h : t.accepts op s kids = true) :
    (t.mk op s kids h).1.1.unfold (t.mk op s kids h).1.2 = op.build s (kids.toList.map t.unfold) := by
  have ⟨hle, hget⟩ := (t.mk op s kids h).2
  have hb := (accepts_fits h).below
  rw [unfold_get hget]
  simp only [node]
  congr 1
  exact List.map_congr_left fun j hj => unfold_le hle (hb j (Array.mem_toList_iff.1 hj))

theorem map_inj {α β : Type} {f : α → β} : {l₁ l₂ : List α} → (∀ a ∈ l₁, ∀ b ∈ l₂, f a = f b → a = b) →
    l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _ => rfl
  | a :: l₁, b :: l₂, hi, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hi a List.mem_cons_self b List.mem_cons_self h.1,
      map_inj (fun x hx y hy => hi x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h.2]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- Equal trees have one id: what lets the printer name a repeated tree once, and the text depend on the trees
alone. -/
theorem unfold_inj {t : TermTable} {i j : Nat} (hi : i < t.size) (hj : j < t.size) (h : t.unfold i = t.unfold j) :
    i = j := by
  induction i using Nat.strongRecOn generalizing j with
  | _ i ih =>
    obtain ⟨n, hn⟩ := get?_of_lt hi
    obtain ⟨m, hm⟩ := get?_of_lt hj
    have fn := t.wf.fits i n hn
    have fm := t.wf.fits j m hm
    rw [unfold_get hn, unfold_get hm] at h
    have hp := congrArg (fun x : Σ s, Term s => x.2.parts) h
    simp only [Op.parts_build (fits_unfold hn), Op.parts_build (fits_unfold hm), Prod.mk.injEq] at hp
    have hs : n.sort = m.sort := by
      have := congrArg (·.1) h
      simpa [Op.build_fst (fits_unfold hn), Op.build_fst (fits_unfold hm)] using this
    have hk : n.kids.toList = m.kids.toList := map_inj (fun a ha b hb e =>
      have := fn.below a (Array.mem_toList_iff.1 ha)
      ih a this (by omega) (by have := fm.below b (Array.mem_toList_iff.1 hb); omega) e) hp.2
    have hnm : n = m := by
      have hc := fn.closed
      rw [hp.1, hk, ← fm.closed] at hc
      cases n; cases m
      simp_all [Array.toList_inj]
    subst hnm
    exact t.wf.unique hn hm

/-- The value at an id is its tree's SMT-LIB meaning. -/
theorem den_eq (t : TermTable) (M : SolverModel) (i : Nat) : t.den M i = (t.unfold i).2.denote M := by
  induction i using Nat.strongRecOn generalizing M with
  | _ i ih =>
    cases h : t.get? i with
    | none =>
      rw [unfold_none h, den]
      split <;> simp_all [Term.denote]
    | some n =>
      have hb := (t.wf.fits i n h).below
      rw [den_get h, unfold_get h, Op.denote_build M (fits_unfold h), List.map_map]
      congr 1
      exact List.map_congr_left fun j hj => funext fun M' => ih j (hb j (Array.mem_toList_iff.1 hj)) M'

theorem den_le {t t' : TermTable} (hle : t.Le t') (M : SolverModel) {i : Nat} (hi : i < t.size) :
    t'.den M i = t.den M i := by
  rw [den_eq, den_eq, unfold_le hle hi]

theorem Le.refl (t : TermTable) : t.Le t := fun _ _ h => h

theorem Le.trans {t t' t'' : TermTable} (h₁ : t.Le t') (h₂ : t'.Le t'') : t.Le t'' := fun i n h => h₂ i n (h₁ i n h)

theorem Le.lt {t t' : TermTable} (h : t.Le t') {i : Nat} (hi : i < t.size) : i < t'.size :=
  have ⟨_, hn⟩ := get?_of_lt hi
  get?_lt (h _ _ hn)

theorem le_fork (t : TermTable) : t.Le t.fork := fun i n h => by rw [get?_fork]; exact h

theorem sortAt_eq (t : TermTable) (i : Nat) : t.sortAt i = (t.unfold i).1 := (unfold_fst t i).symm

end TermTable

/-- An explicit memo over ids: each value it holds is related by `R` to its id. `R` and not a function, so that the
memo of a noncomputable function (`TermTable.den`) compiles: a relation is erased. -/
structure IdMemo {α : Type} (R : Nat → α → Prop) where
  vals : Std.HashMap Nat α
  ok : ∀ i a, vals[i]? = some a → R i a

/-- A memo of `f`: each value it holds is `f`'s at its id. -/
abbrev EqMemo {α : Type} (f : Nat → α) := IdMemo fun i a => a = f i

namespace IdMemo

variable {α : Type} {R : Nat → α → Prop}

def empty : IdMemo R := ⟨{}, by intro i a h; simp at h⟩

def find? (m : IdMemo R) (i : Nat) : Option {a // R i a} :=
  match h : m.vals[i]? with
  | some a => some ⟨a, m.ok i a h⟩
  | none => none

/-- `m` with `a` at `i`. -/
def set (m : IdMemo R) (i : Nat) (a : α) (h : R i a) : IdMemo R :=
  ⟨m.vals.insert i a, by
    intro j b hj
    rw [Std.HashMap.getElem?_insert] at hj
    split at hj
    · rename_i e; cases hj; exact eq_of_beq e ▸ h
    · exact m.ok j b hj⟩

end IdMemo

namespace TermTable

/-- An explicit memo of `den M` over ids. -/
abbrev DenMemo (t : TermTable) (M : SolverModel) := EqMemo (t.den M)

mutual
/-- `den M i`, read through the memo `m` and recorded in it: a shared node is read once. A `call`'s body is read in
its arguments' model, with a memo of its own. -/
def denM (t : TermTable) (M : SolverModel) (i : Nat) (m : t.DenMemo M) : {v // v = t.den M i} × t.DenMemo M :=
  match m.find? i with
  | some v => (v, m)
  | none =>
    let r : {v // v = t.den M i} × t.DenMemo M := match h : t.get? i with
      | none => (⟨.bool false, (den_none h).symm⟩, m)
      | some n =>
        let below : List {j // j < i} := n.kids.toList.attach.map fun j =>
          ⟨j.1, (t.wf.fits i n h).below j.1 (Array.mem_toList_iff.1 j.2)⟩
        have hbel : below.map Subtype.val = n.kids.toList := by simp [below]
        if hc : n.op = .call then
          match hb : below with
          | b :: args =>
            have := b.2
            let (xs, m) := t.densM M i args m
            (⟨(t.denM (M.at xs.1) b.1 .empty).1.1, by
              rw [(t.denM (M.at xs.1) b.1 .empty).1.2, xs.2, den_get h, hc, ← hbel]
              simp [Op.eval, Function.comp_def]⟩, m)
          | [] => (⟨.bool false, by rw [den_get h, hc, ← hbel]; simp [Op.eval]⟩, m)
        else
          let (xs, m) := t.densM M i below m
          (⟨n.op.eval M (xs.1.map fun v _ => v), by
            rw [den_get h, Op.eval_vals M hc (n.kids.toList.map _), xs.2, ← hbel]
            simp [Function.comp_def]⟩, m)
    (r.1, r.2.set i r.1.1 r.1.2)
termination_by (i, 1, 0)

/-- `denM` of each of `xs`, left to right. -/
def densM (t : TermTable) (M : SolverModel) (i : Nat) (xs : List {j // j < i}) (m : t.DenMemo M) :
    {vs // vs = xs.map fun x => t.den M x.1} × t.DenMemo M :=
  match xs with
  | [] => (⟨[], rfl⟩, m)
  | x :: xs =>
    have := x.2
    let (v, m) := t.denM M x.1 m
    let (vs, m) := t.densM M i xs m
    (⟨v.1 :: vs.1, by rw [v.2, vs.2]; rfl⟩, m)
termination_by (i, 0, xs.length)
end

/-- `den M i`, as compiled code reads it. -/
def denOf (t : TermTable) (M : SolverModel) (i : Nat) : Val := (t.denM M i .empty).1.1

@[simp] theorem denOf_eq (t : TermTable) (M : SolverModel) (i : Nat) : t.denOf M i = t.den M i :=
  (t.denM M i .empty).1.2

/-- `mk` with the node checked as it runs: `none` where `t` does not accept it. -/
def mk? (t : TermTable) (op : Op) (s : SmtSort) (kids : Array Nat) : Option (TermTable × Nat) :=
  if h : t.accepts op s kids = true then some (t.mk op s kids h).1 else none

end TermTable

section Examples

/-- `x + 1`, built twice, then `f(p) = p + 1` called at `x`. -/
private def sample : Option (TermTable × List Nat) := do
  let (t, x) ← TermTable.empty.mk? (.var 0) .int #[]
  let (t, one) ← t.mk? (.int 1) .int #[]
  let (t, a) ← t.mk? .add .int #[x, one]
  let (t, b) ← t.mk? .add .int #[x, one]
  let (t, p) ← t.mk? (.param 0) .int #[]
  let (t, body) ← t.mk? .add .int #[p, one]
  let (t, c) ← t.mk? .call .int #[body, x]
  pure (t, [x, one, a, b, p, body, c])

private def model : SolverModel :=
  { vars := fun _ => .int 41, divZero := id, modZero := id, selOther := fun _ _ _ v => v, defs := fun _ => .bool false,
    funs := fun _ _ => 0, params := fun _ => .bool false, calls := fun _ _ => .bool false, lets := fun _ => .bool false }

-- A node built twice is one id, and the table holds it once.
#guard match sample with
  | some (t, [_, _, a, b, _, _, _]) => a == b && t.size == 6
  | _ => false

-- A body that reads a parameter is open, and its call is closed.
#guard match sample with
  | some (t, [_, _, _, _, _, body, c]) =>
    (t.get? body).map (·.closed) == some false && (t.get? c).map (·.closed) == some true
  | _ => false

-- `x + 1` and the call of `p + 1` at `x` both mean 42 where `x` is 41.
#guard match sample with
  | some (t, [_, _, a, _, _, _, c]) => t.denOf model a == .int 42 && t.denOf model c == .int 42
  | _ => false

-- An ill-typed node is refused: `and` of two ints.
#guard match sample with
  | some (t, [x, one, _, _, _, _, _]) => (t.mk? .and .bool #[x, one]).isNone
  | _ => false

-- A fork adds to its own segment: the parent keeps its size and does not find the fork's node, two forks give the
-- same node the same id, and a fork finds its parent's nodes at their ids.
#guard match sample with
  | some (t, [x, one, a, _, _, _, _]) =>
    match t.fork.mk? (.int 2) .int #[], t.fork.mk? (.int 2) .int #[], t.fork.mk? .add .int #[x, one] with
    | some (f₁, k₁), some (_, k₂), some (_, a') =>
      k₁ == k₂ && k₁ == t.size && f₁.size == t.size + 1 && t.size == 6 && a' == a &&
        (t.lookup (t.node (.int 2) .int #[])).isNone && (f₁.lookup (t.node (.int 2) .int #[])) == some k₁
    | _, _, _ => false
  | _ => false

end Examples

end Tazuna.Smt
