import Tazuna.Ir.Str
import Std.Data.HashMap

/-! The SMT-LIB terms tazuna sends to a solver, and what each means in a model (`Term.denote`). The solver is any that
reads standard SMT-LIB 2.6 with the theories of Ints and Strings and declared datatypes; `denote` states the
meaning those standards give each operation, so the theorems about the encoding hold for every model a solver may
return. Where the standard leaves a value open (dividing by zero, a selector applied to another constructor), the
model chooses it. -/

namespace Tazuna.Smt

/-- A sort (`Sort` is a Lean keyword): Int, Bool, String, or the `i`-th datatype a script declares. -/
inductive SmtSort where
  | int
  | bool
  | str
  | dt (i : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A datatype: its constructors, each with the sorts of its fields. A datatype refers only to datatypes declared
before it, so none is recursive. Names are generated: a datatype is `D<l>` by its number `l` in the script
(`DatatypeNames`), its constructor `k` is `D<l>_<k>`, and that constructor's field `j` is selected by `D<l>_<k>_<j>`. -/
structure Datatype where
  ctors : List (List SmtSort)
deriving DecidableEq, Repr, Inhabited

/-- A value in a model. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : Str)
  | ctor (d k : Nat) (args : List Val)
deriving Repr, Inhabited

/-- The sort of a value: a constructor's is its datatype. -/
def Val.sort : Val → SmtSort
  | .int _ => .int
  | .bool _ => .bool
  | .str _ => .str
  | .ctor d _ _ => .dt d

mutual
def Val.beq : Val → Val → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .str a, .str b => a.1 == b.1
  | .ctor d k as, .ctor d' k' bs => d == d' && k == k' && Val.beqs as bs
  | _, _ => false
def Val.beqs : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => Val.beq a b && Val.beqs as bs
  | _, _ => false
end

instance : BEq Val := ⟨Val.beq⟩

def Val.toBool : Val → Bool
  | .bool b => b
  | _ => false

def Val.toInt : Val → Int
  | .int n => n
  | _ => 0

def Val.toStr : Val → Str
  | .str s => s
  | _ => default

/-- A model: the value of each variable, and the values the standard leaves open. -/
structure Model where
  vars : Nat → Val
  /-- `(div a 0)` and `(mod a 0)`, which SMT-LIB leaves to the model. -/
  divZero : Int → Int
  modZero : Int → Int
  /-- A selector applied to a value of another constructor, which SMT-LIB leaves to the model. -/
  selOther : Nat → Nat → Nat → Val → Val
  /-- The value of each definition `s<i>`; a model of a script gives each the value of its body. -/
  defs : Nat → Val
  /-- Each function `u<f>` the script declares, from Ints to an Int. -/
  funs : Nat → List Int → Int

mutual
/-- The value is one of the sort `s` in a script declaring the datatypes `dts`: an Int, a Bool, a string of SMT-LIB's
domain, or a constructor of the datatype with fields of their sorts. -/
def Val.InSort (dts : List Datatype) : SmtSort → Val → Prop
  | .int, .int _ | .bool, .bool _ => True
  | .str, .str _ => True
  | .dt i, .ctor e k vs => e = i ∧ ∃ fs, (dts[i]?.bind (·.ctors[k]?)) = some fs ∧ Val.InSorts dts fs vs
  | _, _ => False
def Val.InSorts (dts : List Datatype) : List SmtSort → List Val → Prop
  | [], [] => True
  | s :: ss, v :: vs => Val.InSort dts s v ∧ Val.InSorts dts ss vs
  | _, _ => False
end

/-- The sort of field `j` of constructor `k` of datatype `d`. -/
def fieldSort? (dts : List Datatype) (d k j : Nat) : Option SmtSort := (dts[d]?.bind (·.ctors[k]?)).bind (·[j]?)

/-- A selector applied to a value of another constructor gives a value of its field's sort, wherever that sort holds
one: SMT-LIB 2.6 leaves the value open but keeps it in the sort (Definition 8 and Remark 11), and a solver accepts only
datatypes whose sorts hold values (Section 4.2.3), so every field sort of a script it answers does. -/
def SelectorSorted (dts : List Datatype) (M : Model) : Prop :=
  ∀ d k j s v, fieldSort? dts d k j = some s → (∃ w, Val.InSort dts s w) → Val.InSort dts s (M.selOther d k j v)

/-- The model's values are those of an SMT-LIB structure for the datatypes `dts` and the variables' sorts `vars`: each
variable holds a value of its sort, the items of a collection's free slots included, and each selector on another
constructor gives one of its field's sort (`SelectorSorted`). `Unsat` lists the model's other values. -/
def WellSorted (dts : List Datatype) (vars : List SmtSort) (M : Model) : Prop :=
  (∀ n σ, vars[n]? = some σ → Val.InSort dts σ (M.vars n)) ∧ SelectorSorted dts M

/-- A term as a script writes it: a term the encoding built (`Term`) with each shared term replaced by a reference to
its definition (`Term.extract`), or a value a solver's model reads back. -/
inductive STerm where
  | var (n : Nat)
  | int (n : Int)
  | str (s : Str)
  | bool (b : Bool)
  | not (a : STerm)
  | and (a b : STerm)
  | or (a b : STerm)
  | ite (c a b : STerm)
  | eq (a b : STerm)
  | lt (a b : STerm)
  | le (a b : STerm)
  | add (a b : STerm)
  | sub (a b : STerm)
  | mul (a b : STerm)
  | div (a b : STerm)
  | mod (a b : STerm)
  | len (a : STerm)
  | cat (a b : STerm)
  | slt (a b : STerm)
  | ctor (d k : Nat) (args : List STerm)
  | is (d k : Nat) (a : STerm)
  | sel (d k j : Nat) (a : STerm)
  /-- The definition `s<i>` a script makes of a shared term. -/
  | ref (i : Nat)
  | app (f : Nat) (args : List STerm)
deriving Repr, Inhabited

-- As `Term.denote`.
set_option linter.tazuna.silentDefault false in
mutual
/-- What a script term means in a model: as `Term.denote`, with a reference denoting its definition's value. -/
def STerm.denote (M : Model) : STerm → Val
  | .var n => M.vars n
  | .int n => .int n
  | .str s => .str s
  | .bool b => .bool b
  | .not a => .bool !(a.denote M).toBool
  | .and a b => .bool ((a.denote M).toBool && (b.denote M).toBool)
  | .or a b => .bool ((a.denote M).toBool || (b.denote M).toBool)
  | .ite c a b => if (c.denote M).toBool then a.denote M else b.denote M
  | .eq a b => .bool (a.denote M == b.denote M)
  | .lt a b => .bool (decide ((a.denote M).toInt < (b.denote M).toInt))
  | .le a b => .bool (decide ((a.denote M).toInt ≤ (b.denote M).toInt))
  | .add a b => .int ((a.denote M).toInt + (b.denote M).toInt)
  | .sub a b => .int ((a.denote M).toInt - (b.denote M).toInt)
  | .mul a b => .int ((a.denote M).toInt * (b.denote M).toInt)
  | .div a b =>
    let x := (a.denote M).toInt
    let y := (b.denote M).toInt
    .int (if y = 0 then M.divZero x else x / y)
  | .mod a b =>
    let x := (a.denote M).toInt
    let y := (b.denote M).toInt
    .int (if y = 0 then M.modZero x else x % y)
  | .len a => .int (a.denote M).toStr.1.length
  | .cat a b => .str ((a.denote M).toStr ++ (b.denote M).toStr)
  | .slt a b => .bool (decide ((a.denote M).toStr.1 < (b.denote M).toStr.1))
  | .ctor d k args => .ctor d k (STerm.denotes M args)
  | .is d k a => .bool (match a.denote M with
    | .ctor d' k' _ => d' == d && k' == k
    | _ => false)
  | .sel d k j a => match a.denote M with
    | .ctor d' k' vs => if d' = d ∧ k' = k then vs[j]?.getD default else M.selOther d k j (.ctor d' k' vs)
    | v => M.selOther d k j v
  | .ref i => M.defs i
  | .app f args => .int (M.funs f ((STerm.denotes M args).map Val.toInt))
def STerm.denotes (M : Model) : List STerm → List Val
  | [] => []
  | t :: ts => t.denote M :: STerm.denotes M ts
end

/-- A function from Ints to an Int that a script declares and leaves to the model, with its number of arguments in
its type: the abstract variant's `str.++` and `str.len` (`Script.absWith`). -/
inductive UFn : Nat → Type
  | cat : UFn 2
  | len : UFn 1

/-- The function's number `f` in a script, which names it `u<f>`. -/
def UFn.num {n : Nat} : UFn n → Nat
  | .cat => 0
  | .len => 1

/-- Every function, in the order of its number. -/
def UFn.all : List (Σ n, UFn n) := [⟨2, .cat⟩, ⟨1, .len⟩]

mutual
/-- A term the encoding builds, with the sort it has in its type, so no term of the wrong sort can be built where an
operation takes one. Variable `n` is the constant `v<n>` a script declares. An Int literal below zero is written
`(- n)`; negation is `(- 0 a)`. A script holds these terms only through `Term.extract`, which turns each shared term
into a reference to its definition (`STerm`). -/
inductive Term : SmtSort → Type where
  | var {s : SmtSort} (n : Nat) : Term s
  | int (n : Int) : Term .int
  | str (x : Str) : Term .str
  | bool (b : Bool) : Term .bool
  | not (a : Term .bool) : Term .bool
  | and (a b : Term .bool) : Term .bool
  | or (a b : Term .bool) : Term .bool
  | ite {s : SmtSort} (c : Term .bool) (a b : Term s) : Term s
  | eq {s : SmtSort} (a b : Term s) : Term .bool
  | lt (a b : Term .int) : Term .bool
  | le (a b : Term .int) : Term .bool
  | add (a b : Term .int) : Term .int
  | sub (a b : Term .int) : Term .int
  | mul (a b : Term .int) : Term .int
  /-- SMT-LIB's `div` and `mod`: Euclidean, so the remainder is never negative. -/
  | div (a b : Term .int) : Term .int
  | mod (a b : Term .int) : Term .int
  /-- `str.len`: the number of characters, which are code points up to U+2FFFF. -/
  | len (a : Term .str) : Term .int
  /-- `str.++`. -/
  | cat (a b : Term .str) : Term .str
  /-- `str.<`: lexicographic order on code points. -/
  | slt (a b : Term .str) : Term .bool
  /-- Constructor `k` of datatype `d`. -/
  | ctor (d k : Nat) (args : List (Σ s, Term s)) : Term (.dt d)
  /-- `(_ is D<d>_<k>)`: whether the value is built by constructor `k`. -/
  | is (d k : Nat) (a : Term (.dt d)) : Term .bool
  /-- Field `j` of constructor `k` of datatype `d`. -/
  | sel {s : SmtSort} (d k j : Nat) (a : Term (.dt d)) : Term s
  /-- `(u<f> args)`: a function from Ints to an Int that the script declares and leaves to the model, an
  uninterpreted function. -/
  | app {n : Nat} (f : UFn n) (args : IntArgs n) : Term .int
  /-- `t`, which a script defines once however often it occurs (`Term.share` builds it), at its sort. `h` is a hash
  of `t` that finds repeats quickly; it never decides one. -/
  | shared {s : SmtSort} (h : UInt64) (t : Term s) : Term s
/-- The `n` Int arguments of an uninterpreted function. -/
inductive IntArgs : Nat → Type where
  | nil : IntArgs 0
  | cons {n : Nat} (a : Term .int) (as : IntArgs n) : IntArgs (n + 1)
end

instance {s : SmtSort} : Inhabited (Term s) := ⟨.var 0⟩

namespace Term

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value.
set_option linter.tazuna.silentDefault false in
mutual
/-- The term's value in the model. -/
def denote (M : Model) {s : SmtSort} : Term s → Val
  | .var n => M.vars n
  | .int n => .int n
  | .str x => .str x
  | .bool b => .bool b
  | .not a => .bool !(a.denote M).toBool
  | .and a b => .bool ((a.denote M).toBool && (b.denote M).toBool)
  | .or a b => .bool ((a.denote M).toBool || (b.denote M).toBool)
  | .ite c a b => if (c.denote M).toBool then a.denote M else b.denote M
  | .eq a b => .bool (a.denote M == b.denote M)
  | .lt a b => .bool (decide ((a.denote M).toInt < (b.denote M).toInt))
  | .le a b => .bool (decide ((a.denote M).toInt ≤ (b.denote M).toInt))
  | .add a b => .int ((a.denote M).toInt + (b.denote M).toInt)
  | .sub a b => .int ((a.denote M).toInt - (b.denote M).toInt)
  | .mul a b => .int ((a.denote M).toInt * (b.denote M).toInt)
  | .div a b =>
    let x := (a.denote M).toInt
    let y := (b.denote M).toInt
    .int (if y = 0 then M.divZero x else x / y)
  | .mod a b =>
    let x := (a.denote M).toInt
    let y := (b.denote M).toInt
    .int (if y = 0 then M.modZero x else x % y)
  | .len a => .int (a.denote M).toStr.1.length
  | .cat a b => .str ((a.denote M).toStr ++ (b.denote M).toStr)
  | .slt a b => .bool (decide ((a.denote M).toStr.1 < (b.denote M).toStr.1))
  | .ctor d k args => .ctor d k (Term.denotes M args)
  | .is d k a => .bool (match a.denote M with
    | .ctor d' k' _ => d' == d && k' == k
    | _ => false)
  | .sel d k j a => match a.denote M with
    | .ctor d' k' vs => if d' = d ∧ k' = k then vs[j]?.getD default else M.selOther d k j (.ctor d' k' vs)
    | v => M.selOther d k j v
  | .shared _ t => t.denote M
  | .app f args => .int (M.funs f.num ((args.denotes M).map Val.toInt))
def denotes (M : Model) : List (Σ s, Term s) → List Val
  | [] => []
  | ⟨_, t⟩ :: ts => t.denote M :: Term.denotes M ts
def _root_.Tazuna.Smt.IntArgs.denotes (M : Model) {n : Nat} : IntArgs n → List Val
  | .nil => []
  | .cons a as => a.denote M :: as.denotes M
end

@[simp] theorem denotes_eq_map (M : Model) : (ts : List (Σ s, Term s)) → Term.denotes M ts = ts.map (·.2.denote M)
  | [] => rfl
  | ⟨_, t⟩ :: ts => by simp only [Term.denotes, denotes_eq_map M ts, List.map_cons]

/-- The variable's number, when the term is a variable. -/
def varNum? {s : SmtSort} : Term s → Option Nat
  | .var n => some n
  | _ => none

theorem varNum?_denote (M : Model) {s : SmtSort} {t : Term s} {n : Nat} (h : t.varNum? = some n) :
    t.denote M = M.vars n := by
  cases t <;> simp_all [varNum?, Term.denote]

/-- The term at a sort equal to its own. -/
def cast {s s' : SmtSort} (h : s = s') (t : Term s) : Term s' := h ▸ t

/-- `t` times `k`, as one literal when `t` is one. -/
def scale (t : Term .int) (k : Int) : Term .int := match t with
  | .int n => .int (n * k)
  | t => .mul t (.int k)

@[simp] theorem denote_cast (M : Model) {s s' : SmtSort} (h : s = s') (t : Term s) : (t.cast h).denote M = t.denote M := by
  subst h; rfl

@[simp] theorem denote_scale (M : Model) (t : Term .int) (k : Int) :
    (t.scale k).denote M = .int ((t.denote M).toInt * k) := by
  unfold scale; split <;> simp [Term.denote, Val.toInt]


mutual
/-- A hash of the term that reads a shared term's stored hash instead of its body, so it costs the term's size up to
the shared terms in it. -/
def hash0 {s : SmtSort} : Term s → UInt64
  | .var n => mixHash 1 (hash n)
  | .int n => mixHash 2 (hash n)
  | .str x => mixHash 3 (hash x.1)
  | .bool b => mixHash 4 (hash b)
  | .not a => mixHash 5 a.hash0
  | .len a => mixHash 17 a.hash0
  | .and a b => mixHash 6 (mixHash a.hash0 b.hash0)
  | .or a b => mixHash 7 (mixHash a.hash0 b.hash0)
  | .eq a b => mixHash 9 (mixHash a.hash0 b.hash0)
  | .lt a b => mixHash 10 (mixHash a.hash0 b.hash0)
  | .le a b => mixHash 11 (mixHash a.hash0 b.hash0)
  | .add a b => mixHash 12 (mixHash a.hash0 b.hash0)
  | .sub a b => mixHash 13 (mixHash a.hash0 b.hash0)
  | .mul a b => mixHash 14 (mixHash a.hash0 b.hash0)
  | .div a b => mixHash 15 (mixHash a.hash0 b.hash0)
  | .mod a b => mixHash 16 (mixHash a.hash0 b.hash0)
  | .cat a b => mixHash 18 (mixHash a.hash0 b.hash0)
  | .slt a b => mixHash 23 (mixHash a.hash0 b.hash0)
  | .ite c a b => mixHash 8 (mixHash c.hash0 (mixHash a.hash0 b.hash0))
  | .ctor d k args => mixHash 19 (mixHash (hash (d, k)) (Term.hash0s args))
  | .is d k a => mixHash 20 (mixHash (hash (d, k)) a.hash0)
  | .sel d k j a => mixHash 21 (mixHash (hash (d, k, j)) a.hash0)
  | .shared h _ => h
  | .app f args => mixHash 24 (mixHash (hash f.num) args.hash0s)
def hash0s : List (Σ s, Term s) → UInt64
  | [] => 23
  | ⟨_, t⟩ :: ts => mixHash t.hash0 (Term.hash0s ts)
def _root_.Tazuna.Smt.IntArgs.hash0s {n : Nat} : IntArgs n → UInt64
  | .nil => 23
  | .cons a as => mixHash a.hash0 as.hash0s
end

/-- `t`, marked so that a script defines it once and refers to it wherever it recurs. The encoding marks each value
it may use more than once, so a script grows with the operations, not with the tree of their terms. -/
def share {s : SmtSort} : Term s → Term s
  | .var n => .var n
  | .int n => .int n
  | .str x => .str x
  | .bool b => .bool b
  | .shared h t => .shared h t
  | t => .shared t.hash0 t

@[simp] theorem denote_share (M : Model) {s : SmtSort} (t : Term s) : t.share.denote M = t.denote M := by
  cases t <;> simp only [share, Term.denote]


mutual
/-- Equality of terms with their sorts (`eq_of_beq`). Deriving `DecidableEq` fails for a nested inductive, so it is
written out; sorts are compared where the constructor leaves them free and the arguments do not fix them. -/
def beq {s s' : SmtSort} : Term s → Term s' → Bool
  | @Term.var s a, @Term.var s' b => s == s' && a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .bool a, .bool b => a == b
  | .not a, .not b | .len a, .len b => a.beq b
  | .and a b, .and c d | .or a b, .or c d | .lt a b, .lt c d | .le a b, .le c d
  | .add a b, .add c d | .sub a b, .sub c d | .mul a b, .mul c d | .div a b, .div c d | .mod a b, .mod c d
  | .cat a b, .cat c d | .slt a b, .slt c d => a.beq c && b.beq d
  | .eq a b, .eq c d => a.beq c && b.beq d
  | .ite a b c, .ite a' b' c' => a.beq a' && b.beq b' && c.beq c'
  | .ctor d k as, .ctor d' k' bs => d == d' && k == k' && Term.beqs as bs
  | .app f as, .app f' bs => f.num == f'.num && as.beqs bs
  | .is d k a, .is d' k' b => d == d' && k == k' && a.beq b
  | @Term.sel s d k j a, @Term.sel s' d' k' j' b => s == s' && d == d' && k == k' && j == j' && a.beq b
  | @Term.shared s h a, @Term.shared s' h' b => s == s' && h == h' && a.beq b
  | _, _ => false
def beqs : List (Σ s, Term s) → List (Σ s, Term s) → Bool
  | [], [] => true
  | ⟨_, a⟩ :: as, ⟨_, b⟩ :: bs => a.beq b && Term.beqs as bs
  | _, _ => false
def _root_.Tazuna.Smt.IntArgs.beqs {n m : Nat} : IntArgs n → IntArgs m → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => a.beq b && as.beqs bs
  | _, _ => false
end

mutual
theorem beq_refl {s : SmtSort} : (t : Term s) → t.beq t = true
  | .var _ | .int _ | .str _ | .bool _ => by simp [Term.beq]
  | .not a | .len a => by simp [Term.beq, beq_refl a]
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .cat a b | .slt a b => by simp [Term.beq, beq_refl a, beq_refl b]
  | .ite a b c => by simp [Term.beq, beq_refl a, beq_refl b, beq_refl c]
  | .ctor _ _ as => by simp [Term.beq, beqs_refl as]
  | .app _ as => by simp [Term.beq, IntArgs.beqs_refl as]
  | .is _ _ a | .sel _ _ _ a | .shared _ a => by simp [Term.beq, beq_refl a]
theorem beqs_refl : (ts : List (Σ s, Term s)) → Term.beqs ts ts = true
  | [] => rfl
  | ⟨_, t⟩ :: ts => by simp [Term.beqs, beq_refl t, beqs_refl ts]
theorem _root_.Tazuna.Smt.IntArgs.beqs_refl {n : Nat} : (as : IntArgs n) → as.beqs as = true
  | .nil => rfl
  | .cons a as => by simp [IntArgs.beqs, beq_refl a, IntArgs.beqs_refl as]
end

theorem _root_.Tazuna.Smt.UFn.eq_of_num {n m : Nat} {f : UFn n} {g : UFn m} (h : f.num = g.num) :
    (⟨n, f⟩ : Σ n, UFn n) = ⟨m, g⟩ := by
  cases f <;> cases g <;> simp_all [UFn.num]

mutual
theorem eq_of_beq {s s' : SmtSort} : (a : Term s) → (b : Term s') → a.beq b = true →
    (⟨s, a⟩ : Σ s, Term s) = ⟨s', b⟩
  | .var _, b, h | .int _, b, h | .str _, b, h | .bool _, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    all_goals simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
    all_goals obtain ⟨rfl, rfl⟩ := h; rfl
  | .not a, b, h | .len a, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    all_goals simp only [Term.beq] at h; have e := eq_of_beq a _ h; obtain ⟨-, ⟨⟩⟩ := Sigma.mk.inj e; rfl
  | .and a c, b, h | .or a c, b, h | .eq a c, b, h | .lt a c, b, h | .le a c, b, h | .add a c, b, h
  | .sub a c, b, h | .mul a c, b, h | .div a c, b, h | .mod a c, b, h | .cat a c, b, h
  | .slt a c, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    all_goals
      simp only [Term.beq, Bool.and_eq_true] at h
      have e1 := eq_of_beq a _ h.1; have e2 := eq_of_beq c _ h.2
      obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj e1
      obtain ⟨-, ⟨⟩⟩ := Sigma.mk.inj e2; rfl
  | .ite x a c, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true] at h
    have e1 := eq_of_beq x _ h.1.1; have e2 := eq_of_beq a _ h.1.2; have e3 := eq_of_beq c _ h.2
    obtain ⟨-, ⟨⟩⟩ := Sigma.mk.inj e1
    obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj e2
    obtain ⟨-, ⟨⟩⟩ := Sigma.mk.inj e3; rfl
  | .ctor d k as, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rw [eq_of_beqs as _ h]
  | .app f as, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
    have e2 := IntArgs.eq_of_beqs as _ h.2
    obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj (UFn.eq_of_num h.1)
    obtain ⟨-, ⟨⟩⟩ := Sigma.mk.inj e2; rfl
  | .is d k a, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
    have e := eq_of_beq a _ h.2
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    obtain ⟨-, ⟨⟩⟩ := Sigma.mk.inj e; rfl
  | .sel d k j a, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
    have e := eq_of_beq a _ h.2
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, -⟩ := h
    obtain ⟨-, ⟨⟩⟩ := Sigma.mk.inj e; rfl
  | .shared g a, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
    have e := eq_of_beq a _ h.2
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    obtain ⟨-, ⟨⟩⟩ := Sigma.mk.inj e; rfl
theorem eq_of_beqs : (as bs : List (Σ s, Term s)) → Term.beqs as bs = true → as = bs
  | [], [], _ => rfl
  | ⟨_, a⟩ :: as, ⟨_, b⟩ :: bs, h => by
    simp only [Term.beqs, Bool.and_eq_true] at h; rw [eq_of_beq a b h.1, eq_of_beqs as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Term.beqs] at h
theorem _root_.Tazuna.Smt.IntArgs.eq_of_beqs {n m : Nat} : (as : IntArgs n) → (bs : IntArgs m) → as.beqs bs = true →
    (⟨n, as⟩ : Σ n, IntArgs n) = ⟨m, bs⟩
  | .nil, .nil, _ => rfl
  | .cons a as, .cons b bs, h => by
    simp only [IntArgs.beqs, Bool.and_eq_true] at h
    have e1 := eq_of_beq a b h.1; have e2 := IntArgs.eq_of_beqs as bs h.2
    obtain ⟨-, ⟨⟩⟩ := Sigma.mk.inj e1
    obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj e2; rfl
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by simp [IntArgs.beqs] at h
end

mutual
/-- `Term.beq` that answers at once wherever two shared terms below are the same object in memory, with its
equality to `Term.beq` carried along. Encodings build equal shared terms as separate objects, and comparing them as
trees costs time exponential in how deeply shared terms nest. -/
def beqS {s s' : SmtSort} : (a : Term s) → (b : Term s') → {r : Bool // r = a.beq b}
  | @Term.shared s h a, @Term.shared s' h' b => ⟨s == s' && h == h' &&
      (if e : s = s' then withPtrEq (e ▸ a) b (fun _ => (beqS a b).1)
        (fun p => by subst e; subst p; rw [(beqS a a).2]; exact beq_refl a) else false),
    by by_cases e : s = s' <;> simp [Term.beq, withPtrEq, (beqS a b).2, e]⟩
  | .not a, .not b => ⟨(beqS a b).1, by simp [Term.beq, (beqS a b).2]⟩
  | .len a, .len b => ⟨(beqS a b).1, by simp [Term.beq, (beqS a b).2]⟩
  | .and a b, .and c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .or a b, .or c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .eq a b, .eq c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .lt a b, .lt c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .le a b, .le c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .add a b, .add c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .sub a b, .sub c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .mul a b, .mul c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .div a b, .div c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .mod a b, .mod c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .cat a b, .cat c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .slt a b, .slt c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [Term.beq, (beqS a c).2, (beqS b d).2]⟩
  | .ite a b c, .ite a' b' c' => ⟨(beqS a a').1 && (beqS b b').1 && (beqS c c').1,
    by simp [Term.beq, (beqS a a').2, (beqS b b').2, (beqS c c').2]⟩
  | .ctor d k as, .ctor d' k' bs => ⟨d == d' && k == k' && (beqsS as bs).1, by simp [Term.beq, (beqsS as bs).2]⟩
  | .app f as, .app f' bs => ⟨f.num == f'.num && (as.beqsS bs).1, by simp [Term.beq, (as.beqsS bs).2]⟩
  | .is d k a, .is d' k' b => ⟨d == d' && k == k' && (beqS a b).1, by simp [Term.beq, (beqS a b).2]⟩
  | @Term.sel s d k j a, @Term.sel s' d' k' j' b => ⟨s == s' && d == d' && k == k' && j == j' && (beqS a b).1,
    by simp [Term.beq, (beqS a b).2]⟩
  | a, b => ⟨a.beq b, rfl⟩
def beqsS : (as bs : List (Σ s, Term s)) → {r : Bool // r = Term.beqs as bs}
  | ⟨_, a⟩ :: as, ⟨_, b⟩ :: bs => ⟨(beqS a b).1 && (beqsS as bs).1, by simp [Term.beqs, (beqS a b).2, (beqsS as bs).2]⟩
  | as, bs => ⟨Term.beqs as bs, rfl⟩
def _root_.Tazuna.Smt.IntArgs.beqsS {n m : Nat} : (as : IntArgs n) → (bs : IntArgs m) → {r : Bool // r = as.beqs bs}
  | .cons a as, .cons b bs => ⟨(beqS a b).1 && (as.beqsS bs).1, by simp [IntArgs.beqs, (beqS a b).2, (as.beqsS bs).2]⟩
  | as, bs => ⟨as.beqs bs, rfl⟩
end

def beqFast {s s' : SmtSort} (a : Term s) (b : Term s') : Bool := (beqS a b).1

/-- Compiled code compares terms with `beqFast` (`csimp`, as the printer's `print_eq_printFast`). -/
@[csimp] theorem beq_eq_beqFast : @Term.beq = @Term.beqFast := by
  funext s s' a b; exact (beqS a b).2.symm

/-- Equality of terms (`Term.beq`) that answers at once when both are the same object in memory, as a repeated shared
term is. -/
def same {s s' : SmtSort} (a : Term s) (b : Term s') : Bool :=
  if e : s = s' then withPtrEq (e ▸ a) b (fun _ => a.beq b) (fun p => by subst e; subst p; exact beq_refl a)
  else a.beq b

theorem eq_of_same {s s' : SmtSort} {a : Term s} {b : Term s'} (h : a.same b = true) :
    (⟨s, a⟩ : Σ s, Term s) = ⟨s', b⟩ := by
  have e : a.same b = a.beq b := by unfold same; split <;> rfl
  exact eq_of_beq a b (e ▸ h)

end Term

/-! Reading terms with sharing. `Term.denote` follows the tree, so a term whose shared parts nest (an unrolled run's
states, each read by the next step) costs time exponential in the nesting. `Term.evalC` gives each shared term its
value once, kept by the stored hash and confirmed by `Term.same`, as extraction does; `evalC_ok` proves it is
`Term.denote`, and `denote_eq_denoteFast` makes compiled code use it (`csimp`, as the printer's
`print_eq_printFast`). -/

/-- What is kept of shared terms, by the shared term's hash, each entry confirmed by `Term.same`: the caches of
evaluating, coding and abstracting terms with sharing. -/
abbrev SharedMap (α : Type) := Std.HashMap UInt64 (List ((Σ s, Term s) × α))

/-- Every entry of the map is a shared term with what `P` says it keeps of it. -/
def SharedMap.Ok {α : Type} (P : (Σ s, Term s) → α → Prop) (c : SharedMap α) : Prop :=
  ∀ (h : UInt64) (l : List ((Σ s, Term s) × α)), c[h]? = some l → ∀ p ∈ l, P p.1 p.2

def SharedMap.find? {α : Type} {s : SmtSort} (c : SharedMap α) (h : UInt64) (t : Term s) : Option α :=
  match c[h]? with
  | some l => (l.find? fun p => p.1.2.same t).map (·.2)
  | none => none

def SharedMap.add {α : Type} {s : SmtSort} (c : SharedMap α) (h : UInt64) (t : Term s) (a : α) : SharedMap α :=
  match c[h]? with
  | some l => c.insert h ((⟨s, t⟩, a) :: l)
  | none => c.insert h [(⟨s, t⟩, a)]

section
variable {α : Type} {P : (Σ s, Term s) → α → Prop} {c : SharedMap α}

theorem SharedMap.find?_ok (hc : c.Ok P) {h : UInt64} {s : SmtSort} {t : Term s} {a : α} (hf : c.find? h t = some a) :
    P ⟨s, t⟩ a := by
  unfold SharedMap.find? at hf
  split at hf
  · rename_i l hl
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
    have hs : p.1.2.same t = true := by simpa using List.find?_some hp
    rw [← Term.eq_of_same hs]
    exact hc h l hl p (List.mem_of_find?_eq_some hp)
  · cases hf

theorem SharedMap.add_ok (hc : c.Ok P) (h : UInt64) {s : SmtSort} {t : Term s} {a : α} (ht : P ⟨s, t⟩ a) :
    (c.add h t a).Ok P := by
  intro h' l hl p hp
  unfold SharedMap.add at hl
  by_cases hh : h = h'
  · subst hh
    split at hl
    · rename_i l0 heq
      simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hl
      subst hl
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ht
      · exact hc h l0 heq p hp
    · simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hl
      subst hl
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ht
      · cases hp
  · split at hl <;> simp [Std.HashMap.getElem?_insert, hh] at hl <;> exact hc h' l hl p hp

theorem SharedMap.ok_empty : ({} : SharedMap α).Ok P := by
  intro h l hl; simp at hl

end

/-- Values of shared terms already evaluated. -/
abbrev EvalCache := SharedMap Val

/-- Every value in the cache is its term's in the model. -/
abbrev EvalCache.Ok (M : Model) (c : EvalCache) : Prop := SharedMap.Ok (fun t w => w = t.2.denote M) c

namespace Term

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value, as
-- in `Term.denote`.
set_option linter.tazuna.silentDefault false in
mutual
/-- The term's value (`Term.denote`), with each shared term evaluated once. -/
def evalC (M : Model) {s : SmtSort} : Term s → EvalCache → Val × EvalCache
  | .shared h t, c => match c.find? h t with
    | some w => (w, c)
    | none => let (w, c) := t.evalC M c; (w, c.add h t w)
  | .var n, c => (M.vars n, c)
  | .int n, c => (.int n, c)
  | .str s, c => (.str s, c)
  | .bool b, c => (.bool b, c)
  | .not a, c => let (x, c) := a.evalC M c; (.bool !x.toBool, c)
  | .len a, c => let (x, c) := a.evalC M c; (.int x.toStr.1.length, c)
  | .is d k a, c => let (x, c) := a.evalC M c
    (.bool (match x with | .ctor d' k' _ => d' == d && k' == k | _ => false), c)
  | .sel d k j a, c => let (x, c) := a.evalC M c
    (match x with
      | .ctor d' k' vs => if d' = d ∧ k' = k then vs[j]?.getD default else M.selOther d k j (.ctor d' k' vs)
      | v => M.selOther d k j v, c)
  | .and a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.bool (x.toBool && y.toBool), c)
  | .or a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.bool (x.toBool || y.toBool), c)
  | .eq a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.bool (x == y), c)
  | .lt a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.bool (decide (x.toInt < y.toInt)), c)
  | .le a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.bool (decide (x.toInt ≤ y.toInt)), c)
  | .add a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.int (x.toInt + y.toInt), c)
  | .sub a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.int (x.toInt - y.toInt), c)
  | .mul a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.int (x.toInt * y.toInt), c)
  | .div a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c
    (.int (if y.toInt = 0 then M.divZero x.toInt else x.toInt / y.toInt), c)
  | .mod a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c
    (.int (if y.toInt = 0 then M.modZero x.toInt else x.toInt % y.toInt), c)
  | .cat a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.str (x.toStr ++ y.toStr), c)
  | .slt a b, c => let (x, c) := a.evalC M c; let (y, c) := b.evalC M c; (.bool (decide (x.toStr.1 < y.toStr.1)), c)
  | .ite a b e, c => let (x, c) := a.evalC M c; if x.toBool then b.evalC M c else e.evalC M c
  | .ctor d k args, c => let (xs, c) := Term.evalsC M args c; (.ctor d k xs, c)
  | .app f args, c => let (xs, c) := args.evalsC M c; (.int (M.funs f.num (xs.map Val.toInt)), c)
def evalsC (M : Model) : List (Σ s, Term s) → EvalCache → List Val × EvalCache
  | [], c => ([], c)
  | ⟨_, t⟩ :: ts, c => let (x, c) := t.evalC M c; let (xs, c) := Term.evalsC M ts c; (x :: xs, c)
def _root_.Tazuna.Smt.IntArgs.evalsC (M : Model) {n : Nat} : IntArgs n → EvalCache → List Val × EvalCache
  | .nil, c => ([], c)
  | .cons t ts, c => let (x, c) := t.evalC M c; let (xs, c) := ts.evalsC M c; (x :: xs, c)
end

mutual
theorem evalC_ok (M : Model) {s : SmtSort} : (t : Term s) → (c : EvalCache) → c.Ok M →
    (t.evalC M c).1 = t.denote M ∧ (t.evalC M c).2.Ok M
  | .shared h t, c, hc => by
    unfold Term.evalC
    split
    · rename_i w hf; have e := SharedMap.find?_ok hc hf; exact ⟨e, hc⟩
    · have ih := evalC_ok M t c hc
      refine ⟨by simp [Term.denote, ih.1], ?_⟩
      simp only
      rw [ih.1]
      exact SharedMap.add_ok ih.2 h rfl
  | .var _, c, hc | .int _, c, hc | .str _, c, hc | .bool _, c, hc => ⟨rfl, hc⟩
  | .not a, c, hc | .len a, c, hc | .is _ _ a, c, hc | .sel _ _ _ a, c, hc => by
    have ih := evalC_ok M a c hc
    simp only [Term.evalC, Term.denote, ih.1]
    exact ⟨by first | rfl | trivial, ih.2⟩
  | .and a b, c, hc | .or a b, c, hc | .eq a b, c, hc | .lt a b, c, hc | .le a b, c, hc | .add a b, c, hc
  | .sub a b, c, hc | .mul a b, c, hc | .div a b, c, hc | .mod a b, c, hc | .cat a b, c, hc
  | .slt a b, c, hc => by
    have ha := evalC_ok M a c hc
    have hb := evalC_ok M b _ ha.2
    simp only [Term.evalC, Term.denote, ha.1, hb.1]
    exact ⟨by first | rfl | trivial, hb.2⟩
  | .ite a b e, c, hc => by
    have ha := evalC_ok M a c hc
    simp only [Term.evalC, Term.denote, ha.1]
    split
    · exact evalC_ok M b _ ha.2
    · exact evalC_ok M e _ ha.2
  | .ctor d k args, c, hc => by
    have h := evalsC_ok M args c hc
    simp only [Term.evalC, Term.denote, h.1]
    exact ⟨by first | rfl | trivial, h.2⟩
  | .app f args, c, hc => by
    have h := IntArgs.evalsC_ok M args c hc
    simp only [Term.evalC, Term.denote, h.1]
    exact ⟨by first | rfl | trivial, h.2⟩
theorem evalsC_ok (M : Model) : (ts : List (Σ s, Term s)) → (c : EvalCache) → c.Ok M →
    (Term.evalsC M ts c).1 = Term.denotes M ts ∧ (Term.evalsC M ts c).2.Ok M
  | [], c, hc => ⟨rfl, hc⟩
  | ⟨_, t⟩ :: ts, c, hc => by
    have ht := evalC_ok M t c hc
    have hs := evalsC_ok M ts _ ht.2
    simp only [Term.evalsC, Term.denotes, ht.1, hs.1]
    exact ⟨by first | rfl | trivial, hs.2⟩
theorem _root_.Tazuna.Smt.IntArgs.evalsC_ok (M : Model) {n : Nat} : (ts : IntArgs n) → (c : EvalCache) → c.Ok M →
    (ts.evalsC M c).1 = ts.denotes M ∧ (ts.evalsC M c).2.Ok M
  | .nil, c, hc => ⟨rfl, hc⟩
  | .cons t ts, c, hc => by
    have ht := evalC_ok M t c hc
    have hs := IntArgs.evalsC_ok M ts _ ht.2
    simp only [IntArgs.evalsC, IntArgs.denotes, ht.1, hs.1]
    exact ⟨by first | rfl | trivial, hs.2⟩
end

/-- The term's value, each shared term in it evaluated once. -/
def denoteFast (M : Model) {s : SmtSort} (t : Term s) : Val := (t.evalC M {}).1

/-- Compiled code evaluates terms with sharing: a model read off an unrolled run's states costs their size as
definitions, not as trees. The theorems are about `Term.denote`, which this makes the code compute. -/
@[csimp] theorem denote_eq_denoteFast : @Term.denote = @Term.denoteFast := by
  funext M s t
  exact (evalC_ok M t {} SharedMap.ok_empty).1.symm

end Term

end Tazuna.Smt
