import Tazuna.Smt.Road

namespace Tazuna.Smt

instance : Hashable Str := ⟨fun x => hash x.1⟩

deriving instance DecidableEq, Hashable for UFn

instance {α : Type} [Hashable α] {n : Nat} : Hashable (Vector α n) := ⟨fun v => hash v.toArray⟩

/-- A node's fixed value. -/
inductive Lit where
  | int (n : Int)
  | str (x : Str)
  | bool (b : Bool)
deriving DecidableEq, Hashable

namespace Lit

def sort : Lit → SmtSort
  | int _ => .int
  | str _ => .str
  | bool _ => .bool

def val : Lit → Val
  | int n => .int n
  | str x => .str x
  | bool b => .bool b

def term : (l : Lit) → Term l.sort
  | int n => .int n
  | str x => .str x
  | bool b => .bool b

end Lit

/-- One node of a term: `Term`'s constructors with children of type `κ` (ids in a table, trees, or values), so a
traversal is a fold of one algebra. A sort is stored only where the operator leaves it free; `eq` stores its operands'
sort, so the sort each child must have is a function of the node alone. -/
inductive NodeF (κ : Type) where
  | var (s : SmtSort) (n : Nat)
  | param (s : SmtSort) (i : Nat)
  | lit (l : Lit)
  | not (a : κ)
  | and (a b : κ)
  | or (a b : κ)
  | ite (s : SmtSort) (c a b : κ)
  | eq (s : SmtSort) (a b : κ)
  | lt (a b : κ)
  | le (a b : κ)
  | add (a b : κ)
  | sub (a b : κ)
  | mul (a b : κ)
  | div (a b : κ)
  | mod (a b : κ)
  | len (a : κ)
  | cat (a b : κ)
  | slt (a b : κ)
  | ctor (d k : Nat) (args : Array κ)
  | is (d k : Nat) (a : κ)
  | sel (s : SmtSort) (d k j : Nat) (a : κ)
  | app {n : Nat} (f : UFn n) (args : Vector κ n)
  /-- `body` read at `args`: its `param i` is the `i`-th argument. -/
  | call (s : SmtSort) (body : κ) (args : Array κ)
deriving DecidableEq, Hashable

namespace NodeF

variable {κ κ' κ'' : Type}

/-- The children, in `Term`'s order. -/
def kids : NodeF κ → List κ
  | var .. | param .. | lit _ => []
  | not a | len a | is _ _ a | sel _ _ _ _ a => [a]
  | and a b | or a b | eq _ a b | lt a b | le a b | add a b | sub a b | mul a b | div a b | mod a b | cat a b
  | slt a b => [a, b]
  | ite _ c a b => [c, a, b]
  | ctor _ _ as => as.toList
  | app _ as => as.toList
  | call _ b as => b :: as.toList

/-- The sort each child must have, where the node fixes one: a constructor's and a call's arguments are free. -/
def kidSorts : NodeF κ → List (Option SmtSort)
  | var .. | param .. | lit _ => []
  | not _ => [some .bool]
  | and .. | or .. => [some .bool, some .bool]
  | ite s .. => [some .bool, some s, some s]
  | eq s .. => [some s, some s]
  | lt .. | le .. | add .. | sub .. | mul .. | div .. | mod .. => [some .int, some .int]
  | len _ => [some .str]
  | cat .. | slt .. => [some .str, some .str]
  | ctor _ _ as => as.toList.map fun _ => none
  | is d .. | sel _ d .. => [some (.dt d)]
  | app _ as => as.toList.map fun _ => some .int
  | call s _ as => some s :: as.toList.map fun _ => none

/-- Each child with the sort it must have. -/
def wants (n : NodeF κ) : List (κ × Option SmtSort) := n.kids.zip n.kidSorts

/-- The node's sort: the operator's, or the stored one where the operator leaves it free. -/
def sort : NodeF κ → SmtSort
  | var s _ | param s _ | ite s .. | sel s .. | call s .. => s
  | lit l => l.sort
  | not _ | and .. | or .. | eq .. | lt .. | le .. | slt .. | is .. => .bool
  | add .. | sub .. | mul .. | div .. | mod .. | len _ | app .. => .int
  | cat .. => .str
  | ctor d .. => .dt d

def map (f : κ → κ') : NodeF κ → NodeF κ'
  | var s i => var s i
  | param s i => param s i
  | lit l => lit l
  | not a => not (f a)
  | and a b => and (f a) (f b)
  | or a b => or (f a) (f b)
  | ite s c a b => ite s (f c) (f a) (f b)
  | eq s a b => eq s (f a) (f b)
  | lt a b => lt (f a) (f b)
  | le a b => le (f a) (f b)
  | add a b => add (f a) (f b)
  | sub a b => sub (f a) (f b)
  | mul a b => mul (f a) (f b)
  | div a b => div (f a) (f b)
  | mod a b => mod (f a) (f b)
  | len a => len (f a)
  | cat a b => cat (f a) (f b)
  | slt a b => slt (f a) (f b)
  | ctor d k as => ctor d k (as.map f)
  | is d k a => is d k (f a)
  | sel s d k j a => sel s d k j (f a)
  | app g as => app g (as.map f)
  | call s b as => call s (f b) (as.map f)

/-- `map` with each child's membership: what a recursion over children below a node reads. -/
@[inline] def pmap : (n : NodeF κ) → ((k : κ) → k ∈ n.kids → κ') → NodeF κ'
  | var s i, _ => var s i
  | param s i, _ => param s i
  | lit l, _ => lit l
  | not a, f => not (f a (by simp [kids]))
  | and a b, f => and (f a (by simp [kids])) (f b (by simp [kids]))
  | or a b, f => or (f a (by simp [kids])) (f b (by simp [kids]))
  | ite s c a b, f => ite s (f c (by simp [kids])) (f a (by simp [kids])) (f b (by simp [kids]))
  | eq s a b, f => eq s (f a (by simp [kids])) (f b (by simp [kids]))
  | lt a b, f => lt (f a (by simp [kids])) (f b (by simp [kids]))
  | le a b, f => le (f a (by simp [kids])) (f b (by simp [kids]))
  | add a b, f => add (f a (by simp [kids])) (f b (by simp [kids]))
  | sub a b, f => sub (f a (by simp [kids])) (f b (by simp [kids]))
  | mul a b, f => mul (f a (by simp [kids])) (f b (by simp [kids]))
  | div a b, f => div (f a (by simp [kids])) (f b (by simp [kids]))
  | mod a b, f => mod (f a (by simp [kids])) (f b (by simp [kids]))
  | len a, f => len (f a (by simp [kids]))
  | cat a b, f => cat (f a (by simp [kids])) (f b (by simp [kids]))
  | slt a b, f => slt (f a (by simp [kids])) (f b (by simp [kids]))
  | ctor d k as, f => ctor d k (as.attach.map fun x => f x.1 (by simpa [kids] using x.2))
  | is d k a, f => is d k (f a (by simp [kids]))
  | sel s d k j a, f => sel s d k j (f a (by simp [kids]))
  | app g as, f => app g (as.attach.map fun x => f x.1 (by simpa [kids] using x.2))
  | call s b as, f => call s (f b (by simp [kids])) (as.attach.map fun x => f x.1 (by simp [kids, x.2]))

/-- The node with children `ks`, in `kids`' order. -/
def setKids : (n : NodeF κ) → (ks : List κ') → ks.length = n.kids.length → NodeF κ'
  | var s i, _, _ => var s i
  | param s i, _, _ => param s i
  | lit l, _, _ => lit l
  | not _, ks, h => not (ks[0]'(by simp [kids] at h; omega))
  | and .., ks, h => and (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | or .., ks, h => or (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | ite s .., ks, h =>
    ite s (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega)) (ks[2]'(by simp [kids] at h; omega))
  | eq s .., ks, h => eq s (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | lt .., ks, h => lt (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | le .., ks, h => le (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | add .., ks, h => add (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | sub .., ks, h => sub (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | mul .., ks, h => mul (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | div .., ks, h => div (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | mod .., ks, h => mod (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | len _, ks, h => len (ks[0]'(by simp [kids] at h; omega))
  | cat .., ks, h => cat (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | slt .., ks, h => slt (ks[0]'(by simp [kids] at h; omega)) (ks[1]'(by simp [kids] at h; omega))
  | ctor d k _, ks, _ => ctor d k ks.toArray
  | is d k _, ks, h => is d k (ks[0]'(by simp [kids] at h; omega))
  | sel s d k j _, ks, h => sel s d k j (ks[0]'(by simp [kids] at h; omega))
  | app g _, ks, h => app g ⟨ks.toArray, by simpa [kids] using h⟩
  | call s .., ks, h => call s (ks[0]'(by simp [kids] at h; omega)) (ks.drop 1).toArray

/-- A node's value from its children's, each read in the model it is given: a `call` reads its body in the model
whose parameters are its arguments. -/
def eval (M : SolverModel) : NodeF (SolverModel → Val) → Val
  | var _ n => M.vars n
  | param _ i => M.params i
  | lit l => l.val
  | not a => .bool !(a M).toBool
  | and a b => .bool ((a M).toBool && (b M).toBool)
  | or a b => .bool ((a M).toBool || (b M).toBool)
  | ite _ c a b => if (c M).toBool then a M else b M
  | eq _ a b => .bool (a M == b M)
  | lt a b => .bool (decide ((a M).toInt < (b M).toInt))
  | le a b => .bool (decide ((a M).toInt ≤ (b M).toInt))
  | add a b => .int ((a M).toInt + (b M).toInt)
  | sub a b => .int ((a M).toInt - (b M).toInt)
  | mul a b => .int ((a M).toInt * (b M).toInt)
  | div a b =>
    let x := (a M).toInt
    let y := (b M).toInt
    .int (if y = 0 then M.divZero x else x / y)
  | mod a b =>
    let x := (a M).toInt
    let y := (b M).toInt
    .int (if y = 0 then M.modZero x else x % y)
  | len a => .int (a M).toStr.1.length
  | cat a b => .str ((a M).toStr ++ (b M).toStr)
  | slt a b => .bool (decide ((a M).toStr.1 < (b M).toStr.1))
  | ctor d k as => .ctor d k (as.toList.map (· M))
  | is d k a => .bool (match a M with
    | .ctor d' k' _ => d' == d && k' == k
    | _ => false)
  | sel _ d k j a => M.sel d k j (a M)
  | app f as => .int (M.funs f.num (as.toList.map fun a => (a M).toInt))
  | call _ b as => b (M.at (as.toList.map (· M)))

/-- Each child's tree has the sort the node wants of it. -/
def Typed (n : NodeF (Σ s, Term s)) : Prop := ∀ p ∈ n.wants, ∀ s, p.2 = some s → p.1.1 = s

theorem mem_wants {n : NodeF κ} {k : κ} {o : Option SmtSort} (h : (k, o) ∈ n.wants) : k ∈ n.kids :=
  (List.of_mem_zip h).1

theorem mem_zip_map {β : Type} {f : κ → β} : {l : List κ} → {k : κ} → k ∈ l → (k, f k) ∈ l.zip (l.map f)
  | a :: l, k, hk => by
    rcases List.mem_cons.1 hk with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_map h)

theorem mem_wants_app {n : Nat} {f : UFn n} {as : Vector κ n} {k : κ} (hk : k ∈ as.toList) :
    (k, some SmtSort.int) ∈ (app f as).wants :=
  mem_zip_map (f := fun _ => some SmtSort.int) hk

/-- The tree of a node whose children are trees of the sorts it wants. -/
def tree : (n : NodeF (Σ s, Term s)) → n.Typed → Term n.sort
  | var _ i, _ => .var i
  | param _ i, _ => .param i
  | lit l, _ => l.term
  | not a, h => .not (a.2.cast (h (a, some .bool) (by simp [wants, kids, kidSorts]) _ rfl))
  | and a b, h => .and (a.2.cast (h (a, some .bool) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .bool) (by simp [wants, kids, kidSorts]) _ rfl))
  | or a b, h => .or (a.2.cast (h (a, some .bool) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .bool) (by simp [wants, kids, kidSorts]) _ rfl))
  | ite s c a b, h => .ite (c.2.cast (h (c, some .bool) (by simp [wants, kids, kidSorts]) _ rfl))
      (a.2.cast (h (a, some s) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some s) (by simp [wants, kids, kidSorts]) _ rfl))
  | eq s a b, h => .eq (a.2.cast (h (a, some s) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some s) (by simp [wants, kids, kidSorts]) _ rfl))
  | lt a b, h => .lt (a.2.cast (h (a, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
  | le a b, h => .le (a.2.cast (h (a, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
  | add a b, h => .add (a.2.cast (h (a, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
  | sub a b, h => .sub (a.2.cast (h (a, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
  | mul a b, h => .mul (a.2.cast (h (a, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
  | div a b, h => .div (a.2.cast (h (a, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
  | mod a b, h => .mod (a.2.cast (h (a, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .int) (by simp [wants, kids, kidSorts]) _ rfl))
  | len a, h => .len (a.2.cast (h (a, some .str) (by simp [wants, kids, kidSorts]) _ rfl))
  | cat a b, h => .cat (a.2.cast (h (a, some .str) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .str) (by simp [wants, kids, kidSorts]) _ rfl))
  | slt a b, h => .slt (a.2.cast (h (a, some .str) (by simp [wants, kids, kidSorts]) _ rfl))
      (b.2.cast (h (b, some .str) (by simp [wants, kids, kidSorts]) _ rfl))
  | ctor d k as, _ => .ctor d k as.toList
  | is d k a, h => .is d k (a.2.cast (h (a, some (.dt d)) (by simp [wants, kids, kidSorts]) _ rfl))
  | sel _ d k j a, h => .sel d k j (a.2.cast (h (a, some (.dt d)) (by simp [wants, kids, kidSorts]) _ rfl))
  | app .cat as, h => .app .cat (.cons (as[0].2.cast (h (as[0], some .int) (mem_wants_app (by simp)) _ rfl))
      (.cons (as[1].2.cast (h (as[1], some .int) (mem_wants_app (by simp)) _ rfl)) .nil))
  | app .len as, h => .app .len (.cons (as[0].2.cast (h (as[0], some .int) (mem_wants_app (by simp)) _ rfl)) .nil)
  | call s b as, h => .call (b.2.cast (h (b, some s) (by simp [wants, kids, kidSorts]) _ rfl)) as.toList

end NodeF

/-- A tree's top node: what `NodeF.tree` builds back. -/
def Term.node : {s : SmtSort} → Term s → NodeF (Σ s, Term s)
  | s, .var i => .var s i
  | s, .param i => .param s i
  | _, .int n => .lit (.int n)
  | _, .str x => .lit (.str x)
  | _, .bool b => .lit (.bool b)
  | _, .not a => .not ⟨_, a⟩
  | _, .and a b => .and ⟨_, a⟩ ⟨_, b⟩
  | _, .or a b => .or ⟨_, a⟩ ⟨_, b⟩
  | s, .ite c a b => .ite s ⟨_, c⟩ ⟨_, a⟩ ⟨_, b⟩
  | _, @Term.eq s a b => .eq s ⟨_, a⟩ ⟨_, b⟩
  | _, .lt a b => .lt ⟨_, a⟩ ⟨_, b⟩
  | _, .le a b => .le ⟨_, a⟩ ⟨_, b⟩
  | _, .add a b => .add ⟨_, a⟩ ⟨_, b⟩
  | _, .sub a b => .sub ⟨_, a⟩ ⟨_, b⟩
  | _, .mul a b => .mul ⟨_, a⟩ ⟨_, b⟩
  | _, .div a b => .div ⟨_, a⟩ ⟨_, b⟩
  | _, .mod a b => .mod ⟨_, a⟩ ⟨_, b⟩
  | _, .len a => .len ⟨_, a⟩
  | _, .cat a b => .cat ⟨_, a⟩ ⟨_, b⟩
  | _, .slt a b => .slt ⟨_, a⟩ ⟨_, b⟩
  | _, .ctor d k as => .ctor d k as.toArray
  | _, .is d k a => .is d k ⟨_, a⟩
  | s, .sel d k j a => .sel s d k j ⟨_, a⟩
  | _, .app .cat (.cons a (.cons b .nil)) => .app .cat #v[⟨_, a⟩, ⟨_, b⟩]
  | _, .app .len (.cons a .nil) => .app .len #v[⟨_, a⟩]
  | s, .call b as => .call s ⟨_, b⟩ as.toArray

namespace NodeF

variable {κ κ' κ'' : Type}

theorem sigma_cast {s : SmtSort} (t : Σ s, Term s) (e : t.1 = s) : (⟨s, t.2.cast e⟩ : Σ s, Term s) = t := by
  obtain ⟨_, _⟩ := t; subst e; rfl

@[simp] theorem denote_cast {s s' : SmtSort} (M : SolverModel) (t : Term s) (e : s = s') :
    (t.cast e).denote M = t.denote M := by subst e; rfl

theorem vector_two {α : Type} (as : Vector α 2) : as.toList = [as[0], as[1]] := by
  apply List.ext_getElem <;> simp
  intro n h1 _; match n, h1 with | 0, _ | 1, _ => rfl

theorem vector_one {α : Type} (as : Vector α 1) : as.toList = [as[0]] := by
  apply List.ext_getElem <;> simp
  intro n h1; match n, h1 with | 0, _ => rfl

theorem node_tree (n : NodeF (Σ s, Term s)) (h : n.Typed) : (n.tree h).node = n := by
  cases n
  case app f as =>
    cases f
    · simp only [tree, sort, Term.node, sigma_cast]
      congr 1; apply Vector.ext; intro i hi; match i, hi with | 0, _ | 1, _ => rfl
    · simp only [tree, sort, Term.node, sigma_cast]
      congr 1; apply Vector.ext; intro i hi; match i, hi with | 0, _ => rfl
  case lit l => cases l <;> rfl
  case ite => simp only [tree, sort, Term.node]; congr 1 <;> exact sigma_cast _ _
  case call => simp only [tree, sort, Term.node]; congr 1; exact sigma_cast _ _
  all_goals simp [tree, sort, Term.node, sigma_cast]

theorem tree_denote (M : SolverModel) (n : NodeF (Σ s, Term s)) (h : n.Typed) :
    (n.tree h).denote M = (n.map fun p M' => p.2.denote M').eval M := by
  cases n
  case app f as =>
    cases f
    · simp [tree, map, eval, Term.denote, IntArgs.denotes, UFn.num, vector_two]
    · simp [tree, map, eval, Term.denote, IntArgs.denotes, UFn.num, vector_one]
  case lit l => cases l <;> rfl
  case is a => simp only [tree, map, eval, Term.denote, denote_cast]; cases a.2.denote M <;> rfl
  all_goals simp [tree, map, eval, Term.denote, Function.comp_def]

/-- Cases on a node and on the length of a list of children for it. -/
local macro "kids_cases" n:ident ks:ident h:ident : tactic => `(tactic|
  (cases $n:ident <;> simp only [kids, List.length_cons, List.length_nil, Array.length_toList, Vector.length_toList] at $h:ident <;>
    rcases $ks:ident with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at $h:ident))

@[simp] theorem kids_map (f : κ → κ') (n : NodeF κ) : (n.map f).kids = n.kids.map f := by
  cases n <;> simp [map, kids, Vector.toList_map]

@[simp] theorem kidSorts_map (f : κ → κ') (n : NodeF κ) : (n.map f).kidSorts = n.kidSorts := by
  cases n <;> simp [map, kidSorts, Vector.toList_map]

@[simp] theorem sort_map (f : κ → κ') (n : NodeF κ) : (n.map f).sort = n.sort := by cases n <;> rfl

theorem wants_map (f : κ → κ') (n : NodeF κ) : (n.map f).wants = n.wants.map fun p => (f p.1, p.2) := by
  simp [wants, List.zip_map_left]

@[simp] theorem map_map (f : κ → κ') (g : κ' → κ'') (n : NodeF κ) : (n.map f).map g = n.map (g ∘ f) := by
  cases n <;> simp [map]

theorem map_congr {f g : κ → κ'} {n : NodeF κ} (h : ∀ k ∈ n.kids, f k = g k) : n.map f = n.map g := by
  cases n <;> simp_all [map, kids]

theorem kidSorts_length (n : NodeF κ) : n.kidSorts.length = n.kids.length := by
  cases n <;> simp [kidSorts, kids]

@[simp] theorem kids_setKids (n : NodeF κ) (ks : List κ') (h : ks.length = n.kids.length) :
    (n.setKids ks h).kids = ks := by
  kids_cases n ks h <;> simp [setKids, kids]

@[simp] theorem kidSorts_setKids (n : NodeF κ) (ks : List κ') (h : ks.length = n.kids.length) :
    (n.setKids ks h).kidSorts = n.kidSorts := by
  cases n <;> simp only [kids, List.length_cons, Array.length_toList, Vector.length_toList] at h <;>
    simp [setKids, kidSorts, List.map_const', h, Vector.toList]

@[simp] theorem sort_setKids (n : NodeF κ) (ks : List κ') (h : ks.length = n.kids.length) :
    (n.setKids ks h).sort = n.sort := by
  cases n <;> rfl

theorem setKids_map (g : κ → κ'') (n : NodeF κ) (ks : List κ') (h : ks.length = (n.map g).kids.length) :
    (n.map g).setKids ks h = n.setKids ks (by simpa using h) := by
  cases n <;> rfl

theorem map_setKids (f : κ' → κ'') (n : NodeF κ) (ks : List κ') (h : ks.length = n.kids.length) :
    (n.setKids ks h).map f = n.setKids (ks.map f) (by simpa using h) := by
  kids_cases n ks h <;> simp [setKids, map]

theorem setKids_kids (n : NodeF κ) : n.setKids n.kids rfl = n := by
  cases n <;> simp [setKids, kids, Vector.toList]

theorem setKids_congr {n m : NodeF κ} {ks ks' : List κ'} (hn : n = m) (hk : ks = ks') (h : ks.length = n.kids.length)
    (h' : ks'.length = m.kids.length) : n.setKids ks h = m.setKids ks' h' := by
  subst hn hk; rfl

theorem ext {n m : NodeF κ} (hs : n.map (fun _ => ()) = m.map (fun _ => ())) (hk : n.kids = m.kids) : n = m := by
  have e1 := setKids_map (fun _ => ()) n n.kids (by simp)
  have e2 := setKids_map (fun _ => ()) m m.kids (by simp)
  rw [setKids_kids] at e1 e2
  rw [← e1, ← e2]
  exact setKids_congr hs hk _ _

theorem pmap_eq_map (f : κ → κ') (n : NodeF κ) : n.pmap (fun k _ => f k) = n.map f := by
  cases n <;> simp [pmap, map]

@[simp] theorem kids_pmap (n : NodeF κ) (f : (k : κ) → k ∈ n.kids → κ') :
    (n.pmap f).kids = n.kids.attach.map fun k => f k.1 k.2 := by
  cases n <;> simp [pmap, kids, List.map_map, Function.comp_def, Vector.toList_map, Vector.toList_attach]

@[simp] theorem kidSorts_pmap (n : NodeF κ) (f : (k : κ) → k ∈ n.kids → κ') : (n.pmap f).kidSorts = n.kidSorts := by
  cases n <;> simp [pmap, kidSorts, Vector.toList_map, Vector.toList_attach]

@[simp] theorem sort_pmap (n : NodeF κ) (f : (k : κ) → k ∈ n.kids → κ') : (n.pmap f).sort = n.sort := by
  cases n <;> rfl

theorem map_eq_setKids (f : κ → κ') (n : NodeF κ) : n.map f = n.setKids (n.kids.map f) (by simp) := by
  have := map_setKids f n n.kids rfl
  rw [setKids_kids] at this
  exact this

@[simp] theorem setKids_shape (n : NodeF κ) (ks : List κ') (h : ks.length = n.kids.length) :
    (n.setKids ks h).map (fun _ => ()) = n.map (fun _ => ()) := by
  rw [map_setKids, map_eq_setKids (fun _ => ()) n]
  exact setKids_congr rfl (by simp [List.map_const', h]) _ _

theorem mem_wants_of_mem {n : NodeF κ} {k : κ} (h : k ∈ n.kids) : ∃ o, (k, o) ∈ n.wants := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have hs : i < n.kidSorts.length := by rw [kidSorts_length]; exact hi
  exact ⟨n.kidSorts[i], List.mem_iff_getElem.2 ⟨i, by simp [wants]; omega, by simp [wants]⟩⟩

/-- The call a node is, if it is one: the only node that reads a child in another model. -/
def call? : NodeF κ → Option (SmtSort × κ × Array κ)
  | call s b as => some (s, b, as)
  | _ => none

/-- The literal a node is, if it is one. -/
def lit? : NodeF κ → Option Lit
  | lit l => some l
  | _ => none

/-- An operator of numbers, text or booleans: its value is of its sort whatever its children are. -/
def isOp : NodeF κ → Bool
  | .lit _ | .not _ | .and .. | .or .. | .eq .. | .lt .. | .le .. | .add .. | .sub .. | .mul .. | .div .. | .mod ..
  | .len _ | .cat .. | .slt .. => true
  | _ => false

/-- Its value is of its children's: it reads no variable and no parameter, and a call reads its body in another model. -/
def isPlain : NodeF κ → Bool
  | .var .. | .param .. | .app .. | .call .. => false
  | _ => true

theorem isPlain_call? {n : NodeF κ} (h : n.isPlain = true) : n.call? = none := by cases n <;> first | rfl | cases h

theorem lit?_some {n : NodeF κ} {l : Lit} (h : n.lit? = some l) : n = lit l := by
  cases n <;> simp [lit?] at h; rw [h]

theorem call?_some {n : NodeF κ} {s : SmtSort} {b : κ} {as : Array κ} (h : n.call? = some (s, b, as)) :
    n = call s b as := by
  cases n <;> simp [call?] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl

theorem call?_body {n : NodeF κ} {s : SmtSort} {b : κ} {as : Array κ} (h : n.call? = some (s, b, as)) :
    b ∈ n.kids := by
  rw [call?_some h]; simp [kids]

theorem call?_arg {n : NodeF κ} {s : SmtSort} {b : κ} {as : Array κ} (h : n.call? = some (s, b, as)) {k : κ}
    (hk : k ∈ as.toList) : k ∈ n.kids := by
  rw [call?_some h]; simp [kids, Array.mem_toList_iff.1 hk]

theorem call?_map (f : κ → κ') (n : NodeF κ) :
    (n.map f).call? = n.call?.map fun p => (p.1, f p.2.1, p.2.2.map f) := by
  cases n <;> rfl

theorem call?_setKids {n : NodeF κ} (h : n.call? = none) (ks : List κ') (hl : ks.length = n.kids.length) :
    (n.setKids ks hl).call? = none := by
  cases n <;> simp_all [call?, setKids]

theorem eval_vals {n : NodeF κ} (h : n.call? = none) (M : SolverModel) (f : κ → SolverModel → Val) :
    (n.map f).eval M = (n.map fun k _ => f k M).eval M := by
  cases n <;> simp [call?] at h <;> simp [map, eval, Function.comp_def, Vector.toList_map]

theorem eval_at {n : NodeF κ} (h : ∀ s i, n ≠ .param s i) (M : SolverModel) (vs : List Val) (f : κ → Val) :
    (n.map fun k _ => f k).eval (M.at vs) = (n.map fun k _ => f k).eval M := by
  cases n <;> first | exact absurd rfl (h _ _) | rfl | simp [map, eval, Function.comp_def, SolverModel.at, Vector.toList_map]

end NodeF

/-- A node of the table: its children are ids. -/
abbrev Node := NodeF Nat

inductive Ask where
  | read {s m : SmtSort} (need : Need s) (road : Road s m) (a : Nat)
  | at (a : Nat) (as : Array Nat)
  deriving DecidableEq, Hashable

/-- One segment of a table: the nodes it adds, ids `start ..< start + nodes.size`, its index, and the answers it
remembers. -/
structure Seg where
  start : Nat
  nodes : Array Node
  index : Std.HashMap Node Nat
  answers : Std.HashMap Ask Nat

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
  | ⟨start, nodes, index, answers⟩, n, k => ⟨start, nodes.push n, index.insert n k, answers⟩

def sizeIn : List Seg → Nat
  | [] => 0
  | g :: _ => g.start + g.nodes.size

def record : Seg → Ask → Nat → Seg
  | ⟨start, nodes, index, answers⟩, q, r => ⟨start, nodes, index, answers.insert q r⟩

def findIn : List Seg → Ask → Option Nat
  | [], _ => none
  | g :: gs, q => match g.answers[q]? with
    | some r => some r
    | none => findIn gs q

theorem findIn_mem : {gs : List Seg} → {q : Ask} → {r : Nat} → findIn gs q = some r →
    ∃ g ∈ gs, g.answers[q]? = some r
  | g :: gs, q, r, h => by
    unfold findIn at h
    split at h
    · rename_i hm; cases h; exact ⟨g, List.mem_cons_self, hm⟩
    · obtain ⟨g', hg', e⟩ := findIn_mem h; exact ⟨g', List.mem_cons_of_mem _ hg', e⟩

def Starts : List Seg → Prop
  | [] => True
  | g :: gs => g.start = sizeIn gs ∧ Starts gs

-- An id past the table has the tree `bool false` (`TermTable.unfold`), so its sort is `bool`.
set_option linter.tazuna.silentDefault false in
def sortIn (get : Nat → Option Node) (j : Nat) : SmtSort := ((get j).map (·.sort)).getD .bool

/-- A node at `i` among `get`: its children come before it, and it is typed as they say. -/
structure Fits (get : Nat → Option Node) (i : Nat) (n : Node) : Prop where
  below : ∀ j ∈ n.kids, j < i
  typed : ∀ p ∈ n.wants, ∀ s, p.2 = some s → ∃ m, get p.1 = some m ∧ m.sort = s

/-- The value at an id, by recursion on ids: a child that does not come before its node, which no table holds, reads as
`false`. Noncomputable on purpose: it reads a shared node once per use, so compiled code reads values through `denM`'s
memo. -/
noncomputable def den (get : Nat → Option Node) (M : SolverModel) (i : Nat) : Val :=
  match get i with
  | none => .bool false
  | some n => (n.map fun j M' => if _ : j < i then den get M' j else .bool false).eval M
termination_by i

def Handle (gs : List Seg) (s : SmtSort) (i : Nat) : Prop := i < sizeIn gs ∧ sortIn (getIn gs) i = s

def Answers (gs : List Seg) (r : Nat) : Ask → Prop
  | @Ask.read _ m w rd a => a < sizeIn gs ∧ Handle gs m r ∧
      ∀ M, w.Asks M (den (getIn gs) M a) → den (getIn gs) M r = Road.val M rd (den (getIn gs) M a)
  | .at a as => a < sizeIn gs ∧ (∀ j ∈ as.toList, j < sizeIn gs) ∧ Handle gs (sortIn (getIn gs) a) r ∧
      ∀ M, den (getIn gs) M r = den (getIn gs) (M.at (as.toList.map (den (getIn gs) M))) a

structure Wf (gs : List Seg) : Prop where
  starts : Starts gs
  fits : ∀ i n, getIn gs i = some n → Fits (getIn gs) i n
  index : ∀ n i, lookupIn gs n = some i ↔ getIn gs i = some n
  answers : ∀ g ∈ gs, ∀ q r, g.answers[q]? = some r → Answers gs r q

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
    getIn (⟨sizeIn gs, #[], {}, {}⟩ :: gs) i = getIn gs i := by
  simp only [getIn]
  split
  · cases h : getIn gs i with
    | none => simp
    | some n => have := getIn_lt hs h; omega
  · rfl

theorem lookupIn_fork (gs : List Seg) (n : Node) : lookupIn (⟨sizeIn gs, #[], {}, {}⟩ :: gs) n = lookupIn gs n := by
  simp [lookupIn]

theorem Fits.congr {get get' : Nat → Option Node} {i : Nat} {n : Node} (he : ∀ j < i, get' j = get j)
    (h : Fits get i n) : Fits get' i n := by
  refine ⟨h.below, fun p hp s hs => ?_⟩
  rw [he p.1 (h.below p.1 (NodeF.mem_wants hp))]
  exact h.typed p hp s hs

theorem Wf.unique {gs : List Seg} (hw : Wf gs) {i j : Nat} {n : Node} (hi : getIn gs i = some n)
    (hj : getIn gs j = some n) : i = j := by
  have := ((hw.index n i).2 hi).symm.trans ((hw.index n j).2 hj)
  simpa using this

theorem den_some {get : Nat → Option Node} {M : SolverModel} {i : Nat} {n : Node} (h : get i = some n)
    (hk : ∀ j ∈ n.kids, j < i) : den get M i = (n.map fun j M' => den get M' j).eval M := by
  rw [den, h]
  exact congrArg (NodeF.eval M) (NodeF.map_congr fun j hj => by simp [hk j hj])

structure Grown (gs gs' : List Seg) : Prop where
  wf : Wf gs
  starts : Starts gs'
  keeps : ∀ i n, getIn gs i = some n → getIn gs' i = some n

theorem Grown.sort {gs gs' : List Seg} (h : Grown gs gs') {i : Nat} (hi : i < sizeIn gs) :
    sortIn (getIn gs') i = sortIn (getIn gs) i := by
  obtain ⟨n, hn⟩ := getIn_of_lt h.wf.starts hi
  simp [sortIn, hn, h.keeps _ _ hn]

theorem Grown.lt {gs gs' : List Seg} (h : Grown gs gs') {i : Nat} (hi : i < sizeIn gs) : i < sizeIn gs' :=
  have ⟨_, hn⟩ := getIn_of_lt h.wf.starts hi
  getIn_lt h.starts (h.keeps _ _ hn)

theorem Grown.handle {gs gs' : List Seg} (h : Grown gs gs') {i : Nat} {s : SmtSort} (hv : Handle gs s i) :
    Handle gs' s i := ⟨h.lt hv.1, by rw [h.sort hv.1]; exact hv.2⟩

theorem Grown.den {gs gs' : List Seg} (h : Grown gs gs') {i : Nat} (hi : i < sizeIn gs) (M : SolverModel) :
    den (getIn gs') M i = den (getIn gs) M i := by
  induction i using Nat.strongRecOn generalizing M with
  | _ i ih =>
    obtain ⟨n, hn⟩ := getIn_of_lt h.wf.starts hi
    have hk := (h.wf.fits i n hn).below
    rw [den_some (h.keeps _ _ hn) hk, den_some hn hk]
    exact congrArg (NodeF.eval M) (NodeF.map_congr fun j hj => funext fun M' => ih j (hk j hj) (Nat.lt_trans (hk j hj) hi) M')

theorem Grown.answers {gs gs' : List Seg} (h : Grown gs gs') {r : Nat} : {q : Ask} → Answers gs r q → Answers gs' r q
  | .read .., ⟨ha, hr, hd⟩ => ⟨h.lt ha, h.handle hr, fun M hM => by
      rw [h.den ha] at hM ⊢; rw [h.den hr.1]; exact hd M hM⟩
  | .at _ as, ⟨ha, has, hr, hd⟩ => ⟨h.lt ha, fun j hj => h.lt (has j hj), by rw [h.sort ha]; exact h.handle hr, fun M => by
      rw [h.den ha, h.den hr.1, hd M, List.map_congr_left fun j hj => h.den (has j hj) M]⟩

theorem Wf.push {g : Seg} {gs : List Seg} (hw : Wf (g :: gs)) {n : Node} (hl : lookupIn (g :: gs) n = none)
    (hf : Fits (getIn (g :: gs)) (sizeIn (g :: gs)) n) :
    Wf (g.push n (sizeIn (g :: gs)) :: gs) := by
  have hs := hw.starts
  have hold : ∀ j < sizeIn (g :: gs), getIn (g.push n (sizeIn (g :: gs)) :: gs) j = getIn (g :: gs) j :=
    fun j hj => by rw [getIn_push]; simp [show j ≠ sizeIn (g :: gs) by omega]
  refine ⟨hs, fun i m h => ?_, fun m i => ?_, fun g' hg' q r e => ?_⟩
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
  · have hgrow : Grown (g :: gs) (g.push n (sizeIn (g :: gs)) :: gs) := ⟨hw, hs, fun i m hm => by
      rw [getIn_push]
      have := getIn_lt hs hm
      simp [show i ≠ sizeIn (g :: gs) by omega, hm]⟩
    refine hgrow.answers ?_
    rcases List.mem_cons.1 hg' with rfl | hm
    · exact hw.answers g List.mem_cons_self q r e
    · exact hw.answers g' (List.mem_cons_of_mem _ hm) q r e

theorem Wf.fork {gs : List Seg} (hw : Wf gs) : Wf (⟨sizeIn gs, #[], {}, {}⟩ :: gs) := by
  have e : getIn (⟨sizeIn gs, #[], {}, {}⟩ :: gs) = getIn gs := funext (getIn_fork hw.starts)
  have hgrow : Grown gs (⟨sizeIn gs, #[], {}, {}⟩ :: gs) := ⟨hw, ⟨rfl, hw.starts⟩, fun i m hm => by rw [e]; exact hm⟩
  refine ⟨hgrow.starts, by rw [e]; exact hw.fits, by rw [e]; simpa [lookupIn_fork] using hw.index,
    fun g' hg' q r en => hgrow.answers ?_⟩
  rcases List.mem_cons.1 hg' with rfl | hm
  · simp at en
  · exact hw.answers g' hm q r en

theorem Wf.record {g : Seg} {gs : List Seg} (hw : Wf (g :: gs)) {q : Ask} {r : Nat} (h : Answers (g :: gs) r q) :
    Wf (g.record q r :: gs) := by
  have hgrow : Grown (g :: gs) (g.record q r :: gs) := ⟨hw, hw.starts, fun _ _ hm => hm⟩
  refine ⟨hw.starts, hw.fits, hw.index, fun g' hg' q' r' e => hgrow.answers ?_⟩
  rcases List.mem_cons.1 hg' with rfl | hm
  · replace e : (g.answers.insert q r)[q']? = some r' := e
    rw [Std.HashMap.getElem?_insert] at e
    split at e
    · rename_i hk; cases e; cases eq_of_beq hk; exact h
    · exact hw.answers g List.mem_cons_self q' r' e
  · exact hw.answers g' (List.mem_cons_of_mem _ hm) q' r' e

end Seg

open Seg

/-- A chain of segments. Older segments are frozen and shared; only the head grows, so a parallel job that forks
gets its own ids, and the ids never depend on job order. -/
structure TermTable where
  of ::
  head : Seg
  rest : List Seg
  wf : Wf (head :: rest)

/-- A handle into a table, valid where `id < size` and `sortAt id = s`. -/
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

/-- `t'` keeps every node of `t` at its id. -/
def Le (t t' : TermTable) : Prop := ∀ i n, t.get? i = some n → t'.get? i = some n

theorem grown {t t' : TermTable} (h : t.Le t') : Seg.Grown t.segs t'.segs := ⟨t.wf, t'.wf.starts, h⟩

def empty : TermTable := ⟨⟨0, #[], {}, {}⟩, [], ⟨⟨rfl, trivial⟩, fun i n h => by simp [getIn] at h, fun n i => by
  simp [getIn, lookupIn], fun g hg q r e => by
    rcases List.mem_cons.1 hg with rfl | hm
    · simp at e
    · cases hm⟩⟩

/-- A table whose new nodes go to a segment of their own, so `t` stays as it is. -/
def fork (t : TermTable) : TermTable := ⟨⟨t.size, #[], {}, {}⟩, t.segs, t.wf.fork⟩

/-- Whether `mk` may add the node: each child is in `t`, at the sort the node wants of it. -/
def accepts (t : TermTable) (n : Node) : Bool :=
  n.wants.all fun p => match t.get? p.1 with
    | some m => p.2.all (m.sort == ·)
    | none => false

theorem get?_lt {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) : i < t.size :=
  getIn_lt t.wf.starts h

theorem get?_of_lt {t : TermTable} {i : Nat} (h : i < t.size) : ∃ n, t.get? i = some n :=
  getIn_of_lt t.wf.starts h

theorem get?_fork (t : TermTable) (i : Nat) : t.fork.get? i = t.get? i := getIn_fork t.wf.starts i

/-- A node's children come before it. -/
theorem below {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) {j : Nat} (hj : j ∈ n.kids) : j < i :=
  (t.wf.fits i n h).below j hj

theorem accepts_fits {t : TermTable} {n : Node} (h : t.accepts n = true) : Fits t.get? t.size n := by
  simp only [accepts, List.all_eq_true] at h
  have hk : ∀ p ∈ n.wants, ∃ m, t.get? p.1 = some m ∧ ∀ s, p.2 = some s → m.sort = s := fun p hp => by
    have := h p hp
    split at this
    · rename_i m hm
      exact ⟨m, hm, fun s hs => by simpa [hs] using this⟩
    · cases this
  refine ⟨fun j hj => ?_, fun p hp s hs => ?_⟩
  · obtain ⟨o, ho⟩ := NodeF.mem_wants_of_mem hj
    obtain ⟨m, hm, -⟩ := hk _ ho
    exact get?_lt hm
  · obtain ⟨m, hm, hs'⟩ := hk p hp
    exact ⟨m, hm, hs' s hs⟩

/-- A node whose children are in `t` at the sorts it wants fits at the end of `t`. -/
theorem fits_of {t : TermTable} {n : Node}
    (h : ∀ p ∈ n.wants, p.1 < t.size ∧ ∀ s, p.2 = some s → t.sortAt p.1 = s) : Fits t.get? t.size n := by
  refine ⟨fun j hj => ?_, fun p hp s hs => ?_⟩
  · obtain ⟨o, ho⟩ := NodeF.mem_wants_of_mem hj
    exact (h _ ho).1
  · obtain ⟨m, hm⟩ := get?_of_lt (h p hp).1
    refine ⟨m, hm, ?_⟩
    have := (h p hp).2 s hs
    simp only [sortAt, sortIn, hm, Option.map_some, Option.getD_some] at this
    exact this

/-- `t` with `n` at id `t.size`. It takes `t` apart first, so the head segment is unshared and grows in place. -/
def push (t : TermTable) (n : Node) (hl : t.lookup n = none) (hf : Fits t.get? t.size n) : TermTable :=
  match t with
  | ⟨g, gs, wf⟩ => ⟨g.push n (sizeIn (g :: gs)), gs, wf.push hl hf⟩

theorem get?_push (t : TermTable) (n : Node) (hl : t.lookup n = none) (hf : Fits t.get? t.size n) (i : Nat) :
    (t.push n hl hf).get? i = if i = t.size then some n else t.get? i := by
  obtain ⟨g, gs, wf⟩ := t
  exact getIn_push g gs n _ i

/-- Intern: the node's id when `t` holds it, else a new id at the head. -/
def mk (t : TermTable) (n : Node) (h : Fits t.get? t.size n) :
    {p : TermTable × Nat // t.Le p.1 ∧ p.1.get? p.2 = some n} :=
  match hl : t.lookup n with
  | some i => ⟨(t, i), fun _ _ h => h, (t.wf.index n i).1 hl⟩
  | none =>
    let k := t.size
    ⟨(t.push n hl h, k), fun i m hm => by
      have := get?_lt hm
      rw [get?_push]; simp [show i ≠ t.size by omega, hm],
      by rw [get?_push]; simp [k]⟩

/-- What interning adds is the node interned. -/
theorem mk_get {t : TermTable} {n : Node} {h : Fits t.get? t.size n} {i : Nat} {m : Node} (hm : (t.mk n h).1.1.get? i = some m) :
    t.get? i = some m ∨ m = n := by
  unfold mk at hm
  split at hm
  · exact .inl hm
  · rw [get?_push] at hm
    split at hm
    · cases hm; exact .inr rfl
    · exact .inl hm

theorem sortAt_get {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) : t.sortAt i = n.sort := by
  simp [sortAt, sortIn, h]

/-- The children's trees of a node of `t`, each at its id's sort, are the trees the node wants. -/
theorem typed_of {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) {f : Nat → Σ s, Term s}
    (hf : ∀ j ∈ n.kids, (f j).1 = t.sortAt j) : (n.map f).Typed := by
  intro p hp s hs
  rw [NodeF.wants_map, List.mem_map] at hp
  obtain ⟨⟨j, o⟩, hjo, rfl⟩ := hp
  dsimp only at hs ⊢
  obtain ⟨m, hm, ms⟩ := (t.wf.fits i n h).typed _ hjo _ hs
  rw [hf j (NodeF.mem_wants hjo), sortAt_get hm, ms]

theorem typed_pmap {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n)
    {f : (j : Nat) → j ∈ n.kids → Σ s, Term s} (hf : ∀ j hj, (f j hj).1 = t.sortAt j) : (n.pmap f).Typed := by
  intro p hp s hs
  simp only [NodeF.wants, NodeF.kids_pmap, NodeF.kidSorts_pmap, List.zip_map_left, List.mem_map] at hp
  obtain ⟨⟨k, o⟩, hko, rfl⟩ := hp
  have hw : (k.1, o) ∈ n.wants := by
    have := List.mem_map_of_mem (f := Prod.map Subtype.val id) hko
    rwa [← List.zip_map_left, List.attach_map_subtype_val] at this
  obtain ⟨m, hm, ms⟩ := (t.wf.fits i n h).typed _ hw _ hs
  show (f k.1 k.2).1 = s
  rw [hf, sortAt_get hm, ms]

/-- The tree at an id, at the id's sort. Noncomputable on purpose, so no compiled code unfolds a DAG into a tree by
accident. -/
noncomputable def unfoldS (t : TermTable) (i : Nat) : {p : Σ s, Term s // p.1 = t.sortAt i} :=
  match h : t.get? i with
  | none => ⟨⟨.bool, .bool false⟩, by simp [sortAt, sortIn, h]⟩
  | some n =>
    ⟨⟨(n.pmap fun j _ => (t.unfoldS j).1).sort, (n.pmap fun j _ => (t.unfoldS j).1).tree
      (typed_pmap h fun j _ => (t.unfoldS j).2)⟩, (NodeF.sort_pmap _ _).trans (sortAt_get h).symm⟩
termination_by i
decreasing_by all_goals exact below h ‹_›

/-- The tree at an id. -/
noncomputable def unfold (t : TermTable) (i : Nat) : Σ s, Term s := (t.unfoldS i).1

noncomputable def den (t : TermTable) (M : SolverModel) (i : Nat) : Val := Seg.den t.get? M i

theorem unfold_fst (t : TermTable) (i : Nat) : (t.unfold i).1 = t.sortAt i := (t.unfoldS i).2

theorem typed_unfold {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) : (n.map t.unfold).Typed :=
  typed_of h fun j _ => unfold_fst t j

theorem unfold_none {t : TermTable} {i : Nat} (h : t.get? i = none) : t.unfold i = ⟨.bool, .bool false⟩ := by
  rw [unfold, unfoldS]; split <;> simp_all

theorem sigma_tree {m m' : NodeF (Σ s, Term s)} (e : m = m') (h : m.Typed) (h' : m'.Typed) :
    (⟨m.sort, m.tree h⟩ : Σ s, Term s) = ⟨m'.sort, m'.tree h'⟩ := by
  subst e; rfl

theorem unfold_get {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) :
    t.unfold i = ⟨(n.map t.unfold).sort, (n.map t.unfold).tree (typed_unfold h)⟩ := by
  rw [unfold, unfoldS]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i n' h'
    rw [h] at h'; cases h'
    exact sigma_tree (NodeF.pmap_eq_map _ _) _ _

theorem den_none {t : TermTable} {M : SolverModel} {i : Nat} (h : t.get? i = none) : t.den M i = .bool false := by
  rw [den, Seg.den, h]

theorem den_get {t : TermTable} {M : SolverModel} {i : Nat} {n : Node} (h : t.get? i = some n) :
    t.den M i = (n.map fun j M' => t.den M' j).eval M := Seg.den_some h fun _ => below h

theorem unfold_le {t t' : TermTable} (hle : t.Le t') {i : Nat} (hi : i < t.size) : t'.unfold i = t.unfold i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    obtain ⟨n, h⟩ := get?_of_lt hi
    rw [unfold_get (hle i n h), unfold_get h]
    exact sigma_tree (NodeF.map_congr fun j hj => ih j (below h hj) (by have := below h hj; omega)) _ _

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
    rw [unfold_get hn, unfold_get hm] at h
    have hp := congrArg (fun x : Σ s, Term s => x.2.node) h
    simp only [NodeF.node_tree] at hp
    have hnm : n = m := NodeF.ext (by simpa using congrArg (NodeF.map fun _ => ()) hp) (by
      have := congrArg NodeF.kids hp
      simp only [NodeF.kids_map] at this
      exact map_inj (fun a ha b hb e => ih a (below hn ha) (by have := below hn ha; omega)
        (by have := below hm hb; omega) e) this)
    subst hnm
    exact t.wf.unique hn hm

/-- The value at an id is its tree's SMT-LIB meaning. -/
theorem den_eq (t : TermTable) (M : SolverModel) (i : Nat) : t.den M i = (t.unfold i).2.denote M := by
  induction i using Nat.strongRecOn generalizing M with
  | _ i ih =>
    cases h : t.get? i with
    | none =>
      rw [unfold_none h, den_none h]; rfl
    | some n =>
      rw [den_get h, unfold_get h]
      simp only [NodeF.tree_denote, NodeF.map_map]
      congr 1
      exact NodeF.map_congr fun j hj => funext fun M' => ih j (below h hj) M'

/-- The node at `i`, as the table stores it: its children are ids below `i` (`node_below`). -/
def node (t : TermTable) (i : Nat) (hi : i < t.size) : Node :=
  (t.get? i).get (Option.isSome_iff_exists.2 (get?_of_lt hi))

theorem get?_node {t : TermTable} {i : Nat} (hi : i < t.size) : t.get? i = some (t.node i hi) := by
  simp [node]

theorem node_eq {t : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) (hi : i < t.size) : t.node i hi = n := by
  simpa [get?_node hi] using h

theorem node_below {t : TermTable} {i : Nat} (hi : i < t.size) {j : Nat} (hj : j ∈ (t.node i hi).kids) : j < i :=
  below (get?_node hi) hj

theorem wants_sorts {t T : TermTable} {i : Nat} {n : Node} (h : t.get? i = some n) (hle : t.Le T) :
    ∀ p ∈ n.wants, ∀ s, p.2 = some s → T.sortAt p.1 = s := fun p hp s hs => by
  obtain ⟨m, hm, e⟩ := (t.wf.fits i n h).typed p hp s hs
  rw [sortAt_get (hle _ _ hm), e]

theorem typed_node {t : TermTable} {i : Nat} (hi : i < t.size) : ((t.node i hi).map t.unfold).Typed :=
  typed_unfold (get?_node hi)

theorem unfold_node {t : TermTable} {i : Nat} (hi : i < t.size) :
    t.unfold i = ⟨((t.node i hi).map t.unfold).sort, ((t.node i hi).map t.unfold).tree (typed_node hi)⟩ :=
  unfold_get (get?_node hi)

theorem den_node {t : TermTable} {i : Nat} (hi : i < t.size) (M : SolverModel) :
    t.den M i = ((t.node i hi).map fun j M' => t.den M' j).eval M :=
  den_get (get?_node hi)

theorem den_le {t t' : TermTable} (hle : t.Le t') (M : SolverModel) {i : Nat} (hi : i < t.size) :
    t'.den M i = t.den M i := by
  rw [den_eq, den_eq, unfold_le hle hi]

theorem Le.refl (t : TermTable) : t.Le t := fun _ _ h => h

theorem Le.trans {t t' t'' : TermTable} (h₁ : t.Le t') (h₂ : t'.Le t'') : t.Le t'' := fun i n h => h₂ i n (h₁ i n h)

theorem Le.lt {t t' : TermTable} (h : t.Le t') {i : Nat} (hi : i < t.size) : i < t'.size :=
  have ⟨_, hn⟩ := get?_of_lt hi
  get?_lt (h _ _ hn)

theorem le_fork (t : TermTable) : t.Le t.fork := fun i n h => by rw [get?_fork]; exact h

theorem empty_le (t : TermTable) : TermTable.empty.Le t := fun i n h => by simp [empty, get?] at h

theorem sortAt_eq (t : TermTable) (i : Nat) : t.sortAt i = (t.unfold i).1 := (unfold_fst t i).symm

theorem sortAt_le {t t' : TermTable} (hle : t.Le t') {i : Nat} (hi : i < t.size) : t'.sortAt i = t.sortAt i := by
  rw [sortAt_eq, unfold_le hle hi, ← sortAt_eq]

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

def find? (t : TermTable) (q : Ask) : Option { r : Nat // Answers t.segs r q } :=
  match h : findIn t.segs q with
  | some r => some ⟨r, have ⟨g, hg, e⟩ := findIn_mem h; t.wf.answers g hg q r e⟩
  | none => none

def record (t : TermTable) (q : Ask) (r : Nat) (h : Answers t.segs r q) : { t' : TermTable // t.Le t' } :=
  match t with
  | ⟨g, gs, wf⟩ => ⟨⟨g.record q r, gs, wf.record h⟩, fun _ _ hn => hn⟩

end TermTable

/-- An explicit in-run memo: each value it holds is related by `R` to its key. `R` and not a function, so that the
memo of a noncomputable function (`TermTable.den`) compiles: a relation is erased. -/
structure IdMemo (κ α : Type) [BEq κ] [Hashable κ] (R : κ → α → Prop) where
  vals : Std.HashMap κ α
  ok : ∀ k a, vals[k]? = some a → R k a

/-- A memo of `f`: each value it holds is `f`'s at its id. -/
abbrev EqMemo {α : Type} (f : Nat → α) := IdMemo Nat α fun i a => a = f i

namespace IdMemo

variable {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] {R R' : κ → α → Prop}

def empty : IdMemo κ α R := ⟨{}, by intro k a h; simp at h⟩

def find? (m : IdMemo κ α R) (k : κ) : Option {a // R k a} :=
  match h : m.vals[k]? with
  | some a => some ⟨a, m.ok k a h⟩
  | none => none

/-- `m` with `a` at `k`. -/
def set (m : IdMemo κ α R) (k : κ) (a : α) (h : R k a) : IdMemo κ α R :=
  ⟨m.vals.insert k a, by
    intro j b hj
    rw [Std.HashMap.getElem?_insert] at hj
    split at hj
    · rename_i e; cases hj; exact eq_of_beq e ▸ h
    · exact m.ok j b hj⟩

/-- `m` under a weaker relation, as a memo follows its table to one that keeps it: the map is kept. -/
def weaken (m : IdMemo κ α R) (h : ∀ k a, R k a → R' k a) : IdMemo κ α R' := ⟨m.vals, fun k a e => h k a (m.ok k a e)⟩

end IdMemo

namespace TermTable

/-- An explicit memo of `den M` over ids. -/
abbrev DenMemo (t : TermTable) (M : SolverModel) := EqMemo (t.den M)

mutual
/-- `den M i`, read through the memo `m` and recorded in it: a shared node is read once, and of `and`, `or` and `ite` no more than
decides them. A `call`'s body is read in its arguments' model, with a memo of its own. -/
def denM (t : TermTable) (M : SolverModel) (i : Nat) (hi : i < t.size) (m : t.DenMemo M) :
    {v // v = t.den M i} × t.DenMemo M :=
  match m.find? i with
  | some v => (v, m)
  | none =>
    let r : {v // v = t.den M i} × t.DenMemo M := match hn : t.node i hi with
    | .and a b =>
      have ha : a < i := node_below hi (by simp [hn, NodeF.kids])
      have hb : b < i := node_below hi (by simp [hn, NodeF.kids])
      have hd : t.den M i = .bool ((t.den M a).toBool && (t.den M b).toBool) := by rw [den_node hi, hn]; rfl
      let (x, m) := t.denM M a (Nat.lt_trans ha hi) m
      if hx : x.1.toBool then
        let (y, m) := t.denM M b (Nat.lt_trans hb hi) m
        (⟨.bool y.1.toBool, by simp only [hd, ← x.2, hx, y.2, Bool.true_and]⟩, m)
      else (⟨.bool false, by rw [hd, ← x.2]; simp [hx]⟩, m)
    | .or a b =>
      have ha : a < i := node_below hi (by simp [hn, NodeF.kids])
      have hb : b < i := node_below hi (by simp [hn, NodeF.kids])
      have hd : t.den M i = .bool ((t.den M a).toBool || (t.den M b).toBool) := by rw [den_node hi, hn]; rfl
      let (x, m) := t.denM M a (Nat.lt_trans ha hi) m
      if hx : x.1.toBool then (⟨.bool true, by rw [hd, ← x.2, hx]; rfl⟩, m)
      else
        let (y, m) := t.denM M b (Nat.lt_trans hb hi) m
        (⟨.bool y.1.toBool, by simp only [hd, ← x.2, hx, y.2, Bool.false_or]⟩, m)
    | .ite _ c a b =>
      have hc : c < i := node_below hi (by simp [hn, NodeF.kids])
      have ha : a < i := node_below hi (by simp [hn, NodeF.kids])
      have hb : b < i := node_below hi (by simp [hn, NodeF.kids])
      have hd : t.den M i = if (t.den M c).toBool then t.den M a else t.den M b := by rw [den_node hi, hn]; rfl
      let (x, m) := t.denM M c (Nat.lt_trans hc hi) m
      if hx : x.1.toBool then
        let (y, m) := t.denM M a (Nat.lt_trans ha hi) m
        (⟨y.1, by rw [hd, ← x.2, ite_eq_left hx, y.2]⟩, m)
      else
        let (y, m) := t.denM M b (Nat.lt_trans hb hi) m
        (⟨y.1, by rw [hd, ← x.2, ite_eq_right hx, y.2]⟩, m)
    | _ =>
      let n := t.node i hi
      match hc : n.call? with
      | some (_, b, args) =>
        have hb : b < i := node_below hi (NodeF.call?_body hc)
        let (xs, m) := t.densM M i hi (args.toList.attachWith _ fun _ hk => node_below hi (NodeF.call?_arg hc hk)) m
        (⟨(t.denM (M.at xs.1) b (Nat.lt_trans hb hi) .empty).1.1, by
          rw [(t.denM (M.at xs.1) b (Nat.lt_trans hb hi) .empty).1.2, xs.2, List.attachWith_map_val, den_node hi,
            show t.node i hi = _ from NodeF.call?_some hc]
          simp only [NodeF.map, NodeF.eval, Array.toList_map, List.map_map]
          rfl⟩, m)
      | none =>
        let (xs, m) := t.densM M i hi (n.kids.attachWith _ fun _ => node_below hi) m
        (⟨(n.setKids (xs.1.map fun v _ => v) (by simp [xs.2])).eval M, by
          rw [den_node hi, NodeF.eval_vals hc, NodeF.map_eq_setKids]
          congr 2
          rw [xs.2]
          simp [Function.comp_def]⟩, m)
    (r.1, r.2.set i r.1.1 r.1.2)
termination_by (i, 1, 0)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (by assumption)
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

/-- `denM` of each of `xs`, left to right. -/
def densM (t : TermTable) (M : SolverModel) (i : Nat) (hi : i < t.size) (xs : List {j // j < i}) (m : t.DenMemo M) :
    {vs // vs = xs.map fun x => t.den M x.1} × t.DenMemo M :=
  match xs with
  | [] => (⟨[], rfl⟩, m)
  | x :: xs =>
    let (v, m) := t.denM M x.1 (Nat.lt_trans x.2 hi) m
    let (vs, m) := t.densM M i hi xs m
    (⟨v.1 :: vs.1, by rw [v.2, vs.2]; rfl⟩, m)
termination_by (i, 0, xs.length)
decreasing_by
  · exact Prod.Lex.left _ _ x.2
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

/-- `den M i`, as compiled code reads it. -/
def denOf (t : TermTable) (M : SolverModel) (i : Nat) : Val :=
  if hi : i < t.size then (t.denM M i hi .empty).1.1 else .bool false

@[simp] theorem denOf_eq (t : TermTable) (M : SolverModel) (i : Nat) : t.denOf M i = t.den M i := by
  unfold denOf
  split
  · exact (t.denM M i _ .empty).1.2
  · rename_i hi
    exact (den_none (by cases h : t.get? i with
      | none => rfl
      | some n => exact absurd (get?_lt h) hi)).symm

/-- Whether all of `xs` hold in `M`, up to the first that does not. -/
def allHold (t : TermTable) (M : SolverModel) : (xs : List (Tm .bool)) → (∀ x ∈ xs, x.id < t.size) → t.DenMemo M → Bool
  | [], _, _ => true
  | x :: xs, h, m =>
    let r := t.denM M x.id (h x (.head _)) m
    r.1.1.toBool && t.allHold M xs (fun y hy => h y (.tail _ hy)) r.2

theorem allHold_iff (t : TermTable) (M : SolverModel) : (xs : List (Tm .bool)) → (h : ∀ x ∈ xs, x.id < t.size) → (m : t.DenMemo M) →
    (t.allHold M xs h m = true ↔ ∀ x ∈ xs, (t.den M x.id).toBool = true)
  | [], _, _ => by simp [allHold]
  | x :: xs, h, m => by
    rw [allHold, Bool.and_eq_true, allHold_iff t M xs, (t.denM M x.id _ m).1.2, List.forall_mem_cons]

end TermTable

end Tazuna.Smt
