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
(`DtNames`), its constructor `k` is `D<l>_<k>`, and that constructor's field `j` is selected by `D<l>_<k>_<j>`. -/
structure Datatype where
  ctors : List (List SmtSort)
deriving DecidableEq, Repr, Inhabited

/-- A term the encoding builds. Variable `n` is the constant `v<n>` a script declares. An Int literal below zero is
written `(- n)`; negation is `(- 0 a)`. A script holds these terms only through `TTerm.extract`, which turns each shared
term into a reference to its definition (`STerm`). -/
inductive Term where
  | var (n : Nat)
  | int (n : Int)
  | str (s : Str)
  | bool (b : Bool)
  | not (a : Term)
  | and (a b : Term)
  | or (a b : Term)
  | ite (c a b : Term)
  | eq (a b : Term)
  | lt (a b : Term)
  | le (a b : Term)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  /-- SMT-LIB's `div` and `mod`: Euclidean, so the remainder is never negative. -/
  | div (a b : Term)
  | mod (a b : Term)
  /-- `str.len`: the number of characters, which are code points up to U+2FFFF. -/
  | len (a : Term)
  /-- `str.++`. -/
  | cat (a b : Term)
  /-- `str.<`: lexicographic order on code points. -/
  | slt (a b : Term)
  /-- Constructor `k` of datatype `d`. -/
  | ctor (d k : Nat) (args : List Term)
  /-- `(_ is D<d>_<k>)`: whether the value is built by constructor `k`. -/
  | is (d k : Nat) (a : Term)
  /-- Field `j` of constructor `k` of datatype `d`. -/
  | sel (d k j : Nat) (a : Term)
  /-- `t`, of sort `s`, which a script defines once however often it occurs (`Term.share` builds it), so its
  definition's sort is the one its builder typed it at. `h` is a hash of `t` that finds repeats quickly; it never
  decides one. -/
  | shared (s : SmtSort) (h : UInt64) (t : Term)
  /-- `(u<f> args)`: a function from Ints to an Int that the script declares and leaves to the model, an
  uninterpreted function. -/
  | app (f : Nat) (args : List Term)
deriving Repr, Inhabited

mutual
/-- Equality of terms. Deriving `DecidableEq` fails for a nested inductive, so it is written out. -/
def Term.beq : Term → Term → Bool
  | .var a, .var b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .bool a, .bool b => a == b
  | .not a, .not b | .len a, .len b => a.beq b
  | .and a b, .and c d | .or a b, .or c d | .eq a b, .eq c d | .lt a b, .lt c d | .le a b, .le c d
  | .add a b, .add c d | .sub a b, .sub c d | .mul a b, .mul c d | .div a b, .div c d | .mod a b, .mod c d
  | .cat a b, .cat c d | .slt a b, .slt c d => a.beq c && b.beq d
  | .ite a b c, .ite a' b' c' => a.beq a' && b.beq b' && c.beq c'
  | .ctor d k as, .ctor d' k' bs => d == d' && k == k' && Term.beqs as bs
  | .app f as, .app f' bs => f == f' && Term.beqs as bs
  | .is d k a, .is d' k' b => d == d' && k == k' && a.beq b
  | .sel d k j a, .sel d' k' j' b => d == d' && k == k' && j == j' && a.beq b
  | .shared s h a, .shared s' h' b => s == s' && h == h' && a.beq b
  | _, _ => false
def Term.beqs : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Term.beqs as bs
  | _, _ => false
end

mutual
theorem Term.beq_refl : (t : Term) → t.beq t = true
  | .var _ | .int _ | .str _ | .bool _ => by simp [Term.beq]
  | .not a | .len a => by simp [Term.beq, Term.beq_refl a]
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .cat a b | .slt a b => by simp [Term.beq, Term.beq_refl a, Term.beq_refl b]
  | .ite a b c => by simp [Term.beq, Term.beq_refl a, Term.beq_refl b, Term.beq_refl c]
  | .ctor _ _ as | .app _ as => by simp [Term.beq, Term.beqs_refl as]
  | .is _ _ a | .sel _ _ _ a | .shared _ _ a => by simp [Term.beq, Term.beq_refl a]
theorem Term.beqs_refl : (ts : List Term) → Term.beqs ts ts = true
  | [] => rfl
  | t :: ts => by simp [Term.beqs, Term.beq_refl t, Term.beqs_refl ts]
end

mutual
theorem Term.eq_of_beq : (a b : Term) → a.beq b = true → a = b
  | .var _, b, h | .int _, b, h | .str _, b, h | .bool _, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    all_goals simp only [Term.beq, beq_iff_eq] at h; rw [h]
  | .not a, b, h | .len a, b, h => by
    cases b <;> try (simp [Term.beq] at h; done)
    all_goals simp only [Term.beq] at h; rw [Term.eq_of_beq a _ h]
  | .and a b, e, h | .or a b, e, h | .eq a b, e, h | .lt a b, e, h | .le a b, e, h | .add a b, e, h
  | .sub a b, e, h | .mul a b, e, h | .div a b, e, h | .mod a b, e, h | .cat a b, e, h
  | .slt a b, e, h => by
    cases e <;> try (simp [Term.beq] at h; done)
    all_goals simp only [Term.beq, Bool.and_eq_true] at h; rw [Term.eq_of_beq a _ h.1, Term.eq_of_beq b _ h.2]
  | .ite a b c, e, h => by
    cases e <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true] at h
    rw [Term.eq_of_beq a _ h.1.1, Term.eq_of_beq b _ h.1.2, Term.eq_of_beq c _ h.2]
  | .ctor d k as, e, h => by
    cases e <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, Term.eq_of_beqs as _ h.2]
  | .app f as, e, h => by
    cases e <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, Term.eq_of_beqs as _ h.2]
  | .is d k a, e, h => by
    cases e <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, Term.eq_of_beq a _ h.2]
  | .sel d k j a, e, h => by
    cases e <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, Term.eq_of_beq a _ h.2]
  | .shared s g a, e, h => by
    cases e <;> try (simp [Term.beq] at h; done)
    simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, Term.eq_of_beq a _ h.2]
theorem Term.eq_of_beqs : (as bs : List Term) → Term.beqs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Term.beqs, Bool.and_eq_true] at h; rw [Term.eq_of_beq a b h.1, Term.eq_of_beqs as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Term.beqs] at h
end

mutual
/-- A hash of the term that reads a shared term's stored hash instead of its body, so it costs the term's size up to
the shared terms in it. -/
def Term.hash0 : Term → UInt64
  | .var n => mixHash 1 (hash n)
  | .int n => mixHash 2 (hash n)
  | .str s => mixHash 3 (hash s.1)
  | .bool b => mixHash 4 (hash b)
  | .not a => mixHash 5 a.hash0
  | .and a b => mixHash 6 (mixHash a.hash0 b.hash0)
  | .or a b => mixHash 7 (mixHash a.hash0 b.hash0)
  | .ite c a b => mixHash 8 (mixHash c.hash0 (mixHash a.hash0 b.hash0))
  | .eq a b => mixHash 9 (mixHash a.hash0 b.hash0)
  | .lt a b => mixHash 10 (mixHash a.hash0 b.hash0)
  | .le a b => mixHash 11 (mixHash a.hash0 b.hash0)
  | .add a b => mixHash 12 (mixHash a.hash0 b.hash0)
  | .sub a b => mixHash 13 (mixHash a.hash0 b.hash0)
  | .mul a b => mixHash 14 (mixHash a.hash0 b.hash0)
  | .div a b => mixHash 15 (mixHash a.hash0 b.hash0)
  | .mod a b => mixHash 16 (mixHash a.hash0 b.hash0)
  | .len a => mixHash 17 a.hash0
  | .cat a b => mixHash 18 (mixHash a.hash0 b.hash0)
  | .slt a b => mixHash 23 (mixHash a.hash0 b.hash0)
  | .ctor d k args => mixHash 19 (mixHash (hash (d, k)) (Term.hash0s args))
  | .is d k a => mixHash 20 (mixHash (hash (d, k)) a.hash0)
  | .sel d k j a => mixHash 21 (mixHash (hash (d, k, j)) a.hash0)
  | .shared _ h _ => h
  | .app f args => mixHash 24 (mixHash (hash f) (Term.hash0s args))
def Term.hash0s : List Term → UInt64
  | [] => 23
  | t :: ts => mixHash t.hash0 (Term.hash0s ts)
end

/-- `t`, marked so that a script defines it once and refers to it wherever it recurs. The encoding marks each value
it may use more than once, so a script grows with the operations, not with the tree of their terms. -/
def Term.share (s : SmtSort) (t : Term) : Term :=
  match t with
  | .var _ | .int _ | .str _ | .bool _ | .shared .. => t
  | t => .shared s t.hash0 t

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
def Val.InSrt (dts : List Datatype) : SmtSort → Val → Prop
  | .int, .int _ | .bool, .bool _ => True
  | .str, .str _ => True
  | .dt i, .ctor e k vs => e = i ∧ ∃ fs, (dts[i]?.bind (·.ctors[k]?)) = some fs ∧ Val.InSrts dts fs vs
  | _, _ => False
def Val.InSrts (dts : List Datatype) : List SmtSort → List Val → Prop
  | [], [] => True
  | s :: ss, v :: vs => Val.InSrt dts s v ∧ Val.InSrts dts ss vs
  | _, _ => False
end

/-- The sort of field `j` of constructor `k` of datatype `d`. -/
def fieldSort? (dts : List Datatype) (d k j : Nat) : Option SmtSort := (dts[d]?.bind (·.ctors[k]?)).bind (·[j]?)

/-- A selector applied to a value of another constructor gives a value of its field's sort, wherever that sort holds
one: SMT-LIB 2.6 leaves the value open but keeps it in the sort (Definition 8 and Remark 11), and a solver accepts only
datatypes whose sorts hold values (Section 4.2.3), so every field sort of a script it answers does. -/
def SelSorted (dts : List Datatype) (M : Model) : Prop :=
  ∀ d k j s v, fieldSort? dts d k j = some s → (∃ w, Val.InSrt dts s w) → Val.InSrt dts s (M.selOther d k j v)

/-- The model's values are those of an SMT-LIB structure for the datatypes `dts` and the variables' sorts `vars`: each
variable holds a value of its sort, the items of a collection's free slots included, and each selector on another
constructor gives one of its field's sort (`SelSorted`). `Unsat` lists the model's other values. -/
def WellSorted (dts : List Datatype) (vars : List SmtSort) (M : Model) : Prop :=
  (∀ n σ, vars[n]? = some σ → Val.InSrt dts σ (M.vars n)) ∧ SelSorted dts M

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value.
set_option linter.tazuna.silentDefault false in
mutual
def Term.denote (M : Model) : Term → Val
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
  | .ctor d k args => .ctor d k (Term.denotes M args)
  | .is d k a => .bool (match a.denote M with
    | .ctor d' k' _ => d' == d && k' == k
    | _ => false)
  | .sel d k j a => match a.denote M with
    | .ctor d' k' vs => if d' = d ∧ k' = k then vs[j]?.getD default else M.selOther d k j (.ctor d' k' vs)
    | v => M.selOther d k j v
  | .shared _ _ t => t.denote M
  | .app f args => .int (M.funs f ((Term.denotes M args).map Val.toInt))
def Term.denotes (M : Model) : List Term → List Val
  | [] => []
  | t :: ts => t.denote M :: Term.denotes M ts
end

/-- A term as a script writes it: a term the encoding built (`Term`) with each shared term replaced by a reference to
its definition (`TTerm.extract`), or a value a solver's model reads back. -/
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

@[simp] theorem Term.denote_share (M : Model) (s : SmtSort) (t : Term) : (t.share s).denote M = t.denote M := by
  unfold Term.share; split <;> simp [Term.denote]

/-- `t` times `k`, as one literal when `t` is one. -/
def Term.scale (t : Term) (k : Int) : Term := match t with
  | .int n => .int (n * k)
  | t => .mul t (.int k)

/-- A function from Ints to an Int that a script declares and leaves to the model, with its number of arguments in
its type: the abstract variant's `str.++` and `str.len` (`Script.absWith`). -/
inductive UFn : Nat → Type
  | cat : UFn 2
  | len : UFn 1

/-- The function's number `f` in a script, which names it `u<f>`. -/
def UFn.num {n : Nat} : UFn n → Nat
  | .cat => 0
  | .len => 1

/-- The number of arguments of each function, by its number. -/
def UFn.arities : List Nat := [2, 1]

mutual
/-- A term with the sort it has in its type, so no term of the wrong sort can be built where an operation takes one. -/
inductive TTerm : SmtSort → Type where
  | var {s : SmtSort} (n : Nat) : TTerm s
  | int (n : Int) : TTerm .int
  | str (x : Str) : TTerm .str
  | bool (b : Bool) : TTerm .bool
  | not (a : TTerm .bool) : TTerm .bool
  | and (a b : TTerm .bool) : TTerm .bool
  | or (a b : TTerm .bool) : TTerm .bool
  | ite {s : SmtSort} (c : TTerm .bool) (a b : TTerm s) : TTerm s
  | eq {s : SmtSort} (a b : TTerm s) : TTerm .bool
  | lt (a b : TTerm .int) : TTerm .bool
  | le (a b : TTerm .int) : TTerm .bool
  | add (a b : TTerm .int) : TTerm .int
  | sub (a b : TTerm .int) : TTerm .int
  | mul (a b : TTerm .int) : TTerm .int
  | div (a b : TTerm .int) : TTerm .int
  | mod (a b : TTerm .int) : TTerm .int
  | len (a : TTerm .str) : TTerm .int
  | cat (a b : TTerm .str) : TTerm .str
  | slt (a b : TTerm .str) : TTerm .bool
  | ctor (d k : Nat) (args : List (Σ s, TTerm s)) : TTerm (.dt d)
  | is (d k : Nat) (a : TTerm (.dt d)) : TTerm .bool
  | sel {s : SmtSort} (d k j : Nat) (a : TTerm (.dt d)) : TTerm s
  | app {n : Nat} (f : UFn n) (args : IntArgs n) : TTerm .int
  | shared {s : SmtSort} (h : UInt64) (t : TTerm s) : TTerm s
/-- The `n` Int arguments of an uninterpreted function. -/
inductive IntArgs : Nat → Type where
  | nil : IntArgs 0
  | cons {n : Nat} (a : TTerm .int) (as : IntArgs n) : IntArgs (n + 1)
end

instance {s : SmtSort} : Inhabited (TTerm s) := ⟨.var 0⟩

mutual
/-- The untyped term: the sort erased. The theorems state meaning on it (`Term.denote`); compiled code never erases
(it is noncomputable), as erasing repeats a shared term at every occurrence, in time exponential in how deeply shared
terms nest. -/
@[simp] noncomputable def TTerm.raw {s : SmtSort} : TTerm s → Term
  | .var n => .var n
  | .int n => .int n
  | .str x => .str x
  | .bool b => .bool b
  | .not a => .not a.raw
  | .and a b => .and a.raw b.raw
  | .or a b => .or a.raw b.raw
  | .ite c a b => .ite c.raw a.raw b.raw
  | .eq a b => .eq a.raw b.raw
  | .lt a b => .lt a.raw b.raw
  | .le a b => .le a.raw b.raw
  | .add a b => .add a.raw b.raw
  | .sub a b => .sub a.raw b.raw
  | .mul a b => .mul a.raw b.raw
  | .div a b => .div a.raw b.raw
  | .mod a b => .mod a.raw b.raw
  | .len a => .len a.raw
  | .cat a b => .cat a.raw b.raw
  | .slt a b => .slt a.raw b.raw
  | .ctor d k args => .ctor d k (TTerm.raws args)
  | .is d k a => .is d k a.raw
  | .sel d k j a => .sel d k j a.raw
  | .app f args => .app f.num args.raws
  | @TTerm.shared s h t => .shared s h t.raw
noncomputable def TTerm.raws : List (Σ s, TTerm s) → List Term
  | [] => []
  | ⟨_, t⟩ :: ts => t.raw :: TTerm.raws ts
noncomputable def IntArgs.raws {n : Nat} : IntArgs n → List Term
  | .nil => []
  | .cons a as => a.raw :: as.raws
end

namespace TTerm

@[simp] theorem raws_eq : (ts : List (Σ s, TTerm s)) → TTerm.raws ts = ts.map (·.2.raw)
  | [] => rfl
  | ⟨_, t⟩ :: ts => by simp only [TTerm.raws, raws_eq ts, List.map_cons]

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value, as
-- in `Term.denote`.
set_option linter.tazuna.silentDefault false in
mutual
/-- The term's value in the model, as `Term.denote` gives its erasure (`raw_denote`). -/
def denote (M : Model) {s : SmtSort} : TTerm s → Val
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
  | .ctor d k args => .ctor d k (TTerm.denotes M args)
  | .is d k a => .bool (match a.denote M with
    | .ctor d' k' _ => d' == d && k' == k
    | _ => false)
  | .sel d k j a => match a.denote M with
    | .ctor d' k' vs => if d' = d ∧ k' = k then vs[j]?.getD default else M.selOther d k j (.ctor d' k' vs)
    | v => M.selOther d k j v
  | .shared _ t => t.denote M
  | .app f args => .int (M.funs f.num ((args.denotes M).map Val.toInt))
def denotes (M : Model) : List (Σ s, TTerm s) → List Val
  | [] => []
  | ⟨_, t⟩ :: ts => t.denote M :: TTerm.denotes M ts
def _root_.Tazuna.Smt.IntArgs.denotes (M : Model) {n : Nat} : IntArgs n → List Val
  | .nil => []
  | .cons a as => a.denote M :: as.denotes M
end

@[simp] theorem denotes_eq_map (M : Model) : (ts : List (Σ s, TTerm s)) → TTerm.denotes M ts = ts.map (·.2.denote M)
  | [] => rfl
  | ⟨_, t⟩ :: ts => by simp only [TTerm.denotes, denotes_eq_map M ts, List.map_cons]

mutual
@[simp] theorem raw_denote (M : Model) {s : SmtSort} : (t : TTerm s) → t.raw.denote M = t.denote M
  | .var _ | .int _ | .str _ | .bool _ => rfl
  | .not a | .len a | .is _ _ a | .sel _ _ _ a | .shared _ a => by
    simp only [TTerm.raw, Term.denote, TTerm.denote, raw_denote M a]
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .cat a b
  | .slt a b => by simp only [TTerm.raw, Term.denote, TTerm.denote, raw_denote M a, raw_denote M b]
  | .ite c a b => by simp only [TTerm.raw, Term.denote, TTerm.denote, raw_denote M c, raw_denote M a, raw_denote M b]
  | .ctor _ _ args => by simp only [TTerm.raw, Term.denote, TTerm.denote, raws_denotes M args]
  | .app _ args => by simp only [TTerm.raw, Term.denote, TTerm.denote, IntArgs.raws_denotes M args]
@[simp] theorem raws_denotes (M : Model) : (ts : List (Σ s, TTerm s)) → Term.denotes M (TTerm.raws ts) = TTerm.denotes M ts
  | [] => rfl
  | ⟨_, t⟩ :: ts => by simp only [TTerm.raws, Term.denotes, TTerm.denotes, raw_denote M t, raws_denotes M ts]
@[simp] theorem _root_.Tazuna.Smt.IntArgs.raws_denotes (M : Model) {n : Nat} : (as : IntArgs n) → Term.denotes M as.raws = as.denotes M
  | .nil => rfl
  | .cons a as => by simp only [IntArgs.raws, Term.denotes, IntArgs.denotes, raw_denote M a, IntArgs.raws_denotes M as]
end

@[simp] theorem map_raw_denotes (M : Model) (ts : List (Σ s, TTerm s)) :
    Term.denotes M (ts.map (·.2.raw)) = ts.map (·.2.denote M) := by
  rw [← raws_eq, raws_denotes, denotes_eq_map]

/-- The term at a sort equal to its own. -/
def cast {s s' : SmtSort} (h : s = s') (t : TTerm s) : TTerm s' := h ▸ t

@[simp] theorem raw_cast {s s' : SmtSort} (h : s = s') (t : TTerm s) : (t.cast h).raw = t.raw := by
  subst h; rfl

/-- `t` times `k`, as one literal when `t` is one. -/
def scale (t : TTerm .int) (k : Int) : TTerm .int := match t with
  | .int n => .int (n * k)
  | t => .mul t (.int k)

@[simp] theorem denote_cast (M : Model) {s s' : SmtSort} (h : s = s') (t : TTerm s) : (t.cast h).denote M = t.denote M := by
  subst h; rfl

@[simp] theorem denote_scale (M : Model) (t : TTerm .int) (k : Int) :
    (t.scale k).denote M = .int ((t.denote M).toInt * k) := by
  unfold scale; split <;> simp [TTerm.denote, Val.toInt]


mutual
/-- `Term.hash0` of the erasure, read off the typed term: a shared term's stored hash ends it. -/
def hash0 {s : SmtSort} : TTerm s → UInt64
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
  | .ctor d k args => mixHash 19 (mixHash (hash (d, k)) (TTerm.hash0s args))
  | .is d k a => mixHash 20 (mixHash (hash (d, k)) a.hash0)
  | .sel d k j a => mixHash 21 (mixHash (hash (d, k, j)) a.hash0)
  | .shared h _ => h
  | .app f args => mixHash 24 (mixHash (hash f.num) args.hash0s)
def hash0s : List (Σ s, TTerm s) → UInt64
  | [] => 23
  | ⟨_, t⟩ :: ts => mixHash t.hash0 (TTerm.hash0s ts)
def _root_.Tazuna.Smt.IntArgs.hash0s {n : Nat} : IntArgs n → UInt64
  | .nil => 23
  | .cons a as => mixHash a.hash0 as.hash0s
end

mutual
theorem hash0_eq {s : SmtSort} : (t : TTerm s) → t.hash0 = t.raw.hash0
  | .var _ | .int _ | .str _ | .bool _ | .shared _ _ => rfl
  | .not a | .len a | .is _ _ a | .sel _ _ _ a => by simp only [TTerm.hash0, TTerm.raw, Term.hash0, hash0_eq a]
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .cat a b | .slt a b => by
    simp only [TTerm.hash0, TTerm.raw, Term.hash0, hash0_eq a, hash0_eq b]
  | .ite c a b => by simp only [TTerm.hash0, TTerm.raw, Term.hash0, hash0_eq c, hash0_eq a, hash0_eq b]
  | .ctor _ _ args => by simp only [TTerm.hash0, TTerm.raw, Term.hash0, hash0s_eq args]
  | .app _ args => by simp only [TTerm.hash0, TTerm.raw, Term.hash0, IntArgs.hash0s_eq args]
theorem hash0s_eq : (ts : List (Σ s, TTerm s)) → TTerm.hash0s ts = Term.hash0s (TTerm.raws ts)
  | [] => rfl
  | ⟨_, t⟩ :: ts => by simp only [TTerm.hash0s, TTerm.raws, Term.hash0s, hash0_eq t, hash0s_eq ts]
theorem _root_.Tazuna.Smt.IntArgs.hash0s_eq {n : Nat} : (as : IntArgs n) → as.hash0s = Term.hash0s as.raws
  | .nil => rfl
  | .cons a as => by simp only [IntArgs.hash0s, IntArgs.raws, Term.hash0s, hash0_eq a, IntArgs.hash0s_eq as]
end

/-- `Term.share` of the term: sharing keeps its sort. -/
def share {s : SmtSort} : TTerm s → TTerm s
  | .var n => .var n
  | .int n => .int n
  | .str x => .str x
  | .bool b => .bool b
  | .shared h t => .shared h t
  | t => .shared t.hash0 t

@[simp] theorem raw_share {s : SmtSort} (t : TTerm s) : t.share.raw = t.raw.share s := by
  cases t <;> simp only [share, TTerm.raw, Term.share, hash0_eq]

@[simp] theorem denote_share (M : Model) {s : SmtSort} (t : TTerm s) : t.share.denote M = t.denote M := by
  cases t <;> simp only [share, TTerm.denote]


mutual
/-- Equality of the erasures (`beq_eq`), read off the typed terms: sorts are compared only where the erasure keeps
them, at shared terms. -/
def beq {s s' : SmtSort} : TTerm s → TTerm s' → Bool
  | .var a, .var b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .bool a, .bool b => a == b
  | .not a, .not b | .len a, .len b => a.beq b
  | .and a b, .and c d | .or a b, .or c d | .lt a b, .lt c d | .le a b, .le c d
  | .add a b, .add c d | .sub a b, .sub c d | .mul a b, .mul c d | .div a b, .div c d | .mod a b, .mod c d
  | .cat a b, .cat c d | .slt a b, .slt c d => a.beq c && b.beq d
  | .eq a b, .eq c d => a.beq c && b.beq d
  | .ite a b c, .ite a' b' c' => a.beq a' && b.beq b' && c.beq c'
  | .ctor d k as, .ctor d' k' bs => d == d' && k == k' && TTerm.beqs as bs
  | .app f as, .app f' bs => f.num == f'.num && as.beqs bs
  | .is d k a, .is d' k' b => d == d' && k == k' && a.beq b
  | .sel d k j a, .sel d' k' j' b => d == d' && k == k' && j == j' && a.beq b
  | @TTerm.shared s h a, @TTerm.shared s' h' b => s == s' && h == h' && a.beq b
  | _, _ => false
def beqs : List (Σ s, TTerm s) → List (Σ s, TTerm s) → Bool
  | [], [] => true
  | ⟨_, a⟩ :: as, ⟨_, b⟩ :: bs => a.beq b && TTerm.beqs as bs
  | _, _ => false
def _root_.Tazuna.Smt.IntArgs.beqs {n m : Nat} : IntArgs n → IntArgs m → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => a.beq b && as.beqs bs
  | _, _ => false
end

mutual
theorem beq_eq {s s' : SmtSort} : (a : TTerm s) → (b : TTerm s') → a.beq b = a.raw.beq b.raw
  | .var _, b | .int _, b | .str _, b | .bool _, b => by cases b <;> simp [TTerm.beq, TTerm.raw, Term.beq]
  | .not a, b | .len a, b => by cases b <;> simp [TTerm.beq, TTerm.raw, Term.beq, beq_eq a]
  | .and a c, b | .or a c, b | .lt a c, b | .le a c, b | .add a c, b | .sub a c, b | .mul a c, b | .div a c, b
  | .mod a c, b | .cat a c, b | .slt a c, b | .eq a c, b => by
    cases b <;> simp [TTerm.beq, TTerm.raw, Term.beq, beq_eq a, beq_eq c]
  | .ite x a c, b => by cases b <;> simp [TTerm.beq, TTerm.raw, Term.beq, beq_eq x, beq_eq a, beq_eq c]
  | .ctor _ _ as, b => by cases b <;> simp [TTerm.beq, TTerm.raw, Term.beq, beqs_eq as]
  | .app _ as, b => by cases b <;> simp [TTerm.beq, TTerm.raw, Term.beq, IntArgs.beqs_eq as]
  | .is _ _ a, b | .sel _ _ _ a, b | .shared _ a, b => by cases b <;> simp [TTerm.beq, TTerm.raw, Term.beq, beq_eq a]
theorem beqs_eq : (as bs : List (Σ s, TTerm s)) → TTerm.beqs as bs = Term.beqs (TTerm.raws as) (TTerm.raws bs)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | ⟨_, a⟩ :: as, ⟨_, b⟩ :: bs => by simp only [TTerm.beqs, TTerm.raws, Term.beqs, beq_eq a b, beqs_eq as bs]
theorem _root_.Tazuna.Smt.IntArgs.beqs_eq {n m : Nat} : (as : IntArgs n) → (bs : IntArgs m) → as.beqs bs = Term.beqs as.raws bs.raws
  | .nil, .nil => rfl
  | .nil, .cons _ _ => rfl
  | .cons _ _, .nil => rfl
  | .cons a as, .cons b bs => by simp only [IntArgs.beqs, IntArgs.raws, Term.beqs, beq_eq a b, IntArgs.beqs_eq as bs]
end

theorem beq_refl {s : SmtSort} (a : TTerm s) : a.beq a = true := by rw [beq_eq]; exact Term.beq_refl _

mutual
/-- `TTerm.beq` that answers at once wherever two shared terms below are the same object in memory, with its
equality to `TTerm.beq` carried along. Encodings build equal shared terms as separate objects, and comparing them as
trees costs time exponential in how deeply shared terms nest. -/
def beqS {s s' : SmtSort} : (a : TTerm s) → (b : TTerm s') → {r : Bool // r = a.beq b}
  | @TTerm.shared s h a, @TTerm.shared s' h' b => ⟨s == s' && h == h' &&
      (if e : s = s' then withPtrEq (e ▸ a) b (fun _ => (beqS a b).1)
        (fun p => by subst e; subst p; rw [(beqS a a).2]; exact beq_refl a) else false),
    by by_cases e : s = s' <;> simp [TTerm.beq, withPtrEq, (beqS a b).2, e]⟩
  | .not a, .not b => ⟨(beqS a b).1, by simp [TTerm.beq, (beqS a b).2]⟩
  | .len a, .len b => ⟨(beqS a b).1, by simp [TTerm.beq, (beqS a b).2]⟩
  | .and a b, .and c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .or a b, .or c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .eq a b, .eq c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .lt a b, .lt c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .le a b, .le c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .add a b, .add c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .sub a b, .sub c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .mul a b, .mul c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .div a b, .div c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .mod a b, .mod c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .cat a b, .cat c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .slt a b, .slt c d => ⟨(beqS a c).1 && (beqS b d).1, by simp [TTerm.beq, (beqS a c).2, (beqS b d).2]⟩
  | .ite a b c, .ite a' b' c' => ⟨(beqS a a').1 && (beqS b b').1 && (beqS c c').1,
    by simp [TTerm.beq, (beqS a a').2, (beqS b b').2, (beqS c c').2]⟩
  | .ctor d k as, .ctor d' k' bs => ⟨d == d' && k == k' && (beqsS as bs).1, by simp [TTerm.beq, (beqsS as bs).2]⟩
  | .app f as, .app f' bs => ⟨f.num == f'.num && (as.beqsS bs).1, by simp [TTerm.beq, (as.beqsS bs).2]⟩
  | .is d k a, .is d' k' b => ⟨d == d' && k == k' && (beqS a b).1, by simp [TTerm.beq, (beqS a b).2]⟩
  | .sel d k j a, .sel d' k' j' b => ⟨d == d' && k == k' && j == j' && (beqS a b).1,
    by simp [TTerm.beq, (beqS a b).2]⟩
  | a, b => ⟨a.beq b, rfl⟩
def beqsS : (as bs : List (Σ s, TTerm s)) → {r : Bool // r = TTerm.beqs as bs}
  | ⟨_, a⟩ :: as, ⟨_, b⟩ :: bs => ⟨(beqS a b).1 && (beqsS as bs).1, by simp [TTerm.beqs, (beqS a b).2, (beqsS as bs).2]⟩
  | as, bs => ⟨TTerm.beqs as bs, rfl⟩
def _root_.Tazuna.Smt.IntArgs.beqsS {n m : Nat} : (as : IntArgs n) → (bs : IntArgs m) → {r : Bool // r = as.beqs bs}
  | .cons a as, .cons b bs => ⟨(beqS a b).1 && (as.beqsS bs).1, by simp [IntArgs.beqs, (beqS a b).2, (as.beqsS bs).2]⟩
  | as, bs => ⟨as.beqs bs, rfl⟩
end

def beqFast {s s' : SmtSort} (a : TTerm s) (b : TTerm s') : Bool := (beqS a b).1

/-- Compiled code compares terms with `beqFast` (`csimp`, as the printer's `print_eq_printFast`). -/
@[csimp] theorem beq_eq_beqFast : @TTerm.beq = @TTerm.beqFast := by
  funext s s' a b; exact (beqS a b).2.symm

/-- Equality of the erasures that answers at once when both are the same object in memory, as a repeated shared term
is. -/
def same {s s' : SmtSort} (a : TTerm s) (b : TTerm s') : Bool :=
  if e : s = s' then withPtrEq (e ▸ a) b (fun _ => a.beq b) (fun p => by subst e; subst p; exact beq_refl a)
  else a.beq b

theorem raw_eq_of_same {s s' : SmtSort} {a : TTerm s} {b : TTerm s'} (h : a.same b = true) : a.raw = b.raw := by
  have e : a.same b = a.beq b := by unfold same; split <;> rfl
  exact Term.eq_of_beq _ _ ((beq_eq a b) ▸ e ▸ h)

theorem denote_eq_of_raw (M : Model) {s s' : SmtSort} {a : TTerm s} {b : TTerm s'} (h : a.raw = b.raw) :
    a.denote M = b.denote M := by
  rw [← raw_denote, ← raw_denote, h]

end TTerm

/-! Reading terms with sharing. `Term.denote` follows the tree, so a term whose shared parts nest (an unrolled run's
states, each read by the next step) costs time exponential in the nesting. `TTerm.evalC` gives each shared term its
value once, kept by the stored hash and confirmed by `TTerm.same`, as extraction does; `evalC_ok` proves it is
`Term.denote` of the erasure, and `denote_eq_denoteFast` makes compiled code use it (`csimp`, as the printer's
`print_eq_printFast`). -/

/-- What is kept of shared terms, by the shared term's hash, each entry confirmed by `TTerm.same`: the caches of
evaluating, coding and abstracting terms with sharing. -/
abbrev SharedMap (α : Type) := Std.HashMap UInt64 (List ((Σ s, TTerm s) × α))

/-- Every entry of the map is a shared term with what `P` says it keeps of its erasure. -/
def SharedMap.Ok {α : Type} (P : Term → α → Prop) (c : SharedMap α) : Prop :=
  ∀ (h : UInt64) (l : List ((Σ s, TTerm s) × α)), c[h]? = some l → ∀ p ∈ l, P p.1.2.raw p.2

def SharedMap.find? {α : Type} {s : SmtSort} (c : SharedMap α) (h : UInt64) (t : TTerm s) : Option α :=
  match c[h]? with
  | some l => (l.find? fun p => p.1.2.same t).map (·.2)
  | none => none

def SharedMap.add {α : Type} {s : SmtSort} (c : SharedMap α) (h : UInt64) (t : TTerm s) (a : α) : SharedMap α :=
  match c[h]? with
  | some l => c.insert h ((⟨s, t⟩, a) :: l)
  | none => c.insert h [(⟨s, t⟩, a)]

section
variable {α : Type} {P : Term → α → Prop} {c : SharedMap α}

theorem SharedMap.find?_ok (hc : c.Ok P) {h : UInt64} {s : SmtSort} {t : TTerm s} {a : α} (hf : c.find? h t = some a) :
    P t.raw a := by
  unfold SharedMap.find? at hf
  split at hf
  · rename_i l hl
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
    have hs : p.1.2.same t = true := by simpa using List.find?_some hp
    rw [← TTerm.raw_eq_of_same hs]
    exact hc h l hl p (List.mem_of_find?_eq_some hp)
  · cases hf

theorem SharedMap.add_ok (hc : c.Ok P) (h : UInt64) {s : SmtSort} {t : TTerm s} {a : α} (ht : P t.raw a) :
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
abbrev EvalCache.Ok (M : Model) (c : EvalCache) : Prop := SharedMap.Ok (fun t w => w = t.denote M) c

namespace TTerm

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value, as
-- in `Term.denote`.
set_option linter.tazuna.silentDefault false in
mutual
/-- The term's value, as `Term.denote` gives its erasure, with each shared term evaluated once. -/
def evalC (M : Model) {s : SmtSort} : TTerm s → EvalCache → Val × EvalCache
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
  | .ctor d k args, c => let (xs, c) := TTerm.evalsC M args c; (.ctor d k xs, c)
  | .app f args, c => let (xs, c) := args.evalsC M c; (.int (M.funs f.num (xs.map Val.toInt)), c)
def evalsC (M : Model) : List (Σ s, TTerm s) → EvalCache → List Val × EvalCache
  | [], c => ([], c)
  | ⟨_, t⟩ :: ts, c => let (x, c) := t.evalC M c; let (xs, c) := TTerm.evalsC M ts c; (x :: xs, c)
def _root_.Tazuna.Smt.IntArgs.evalsC (M : Model) {n : Nat} : IntArgs n → EvalCache → List Val × EvalCache
  | .nil, c => ([], c)
  | .cons t ts, c => let (x, c) := t.evalC M c; let (xs, c) := ts.evalsC M c; (x :: xs, c)
end

mutual
theorem evalC_ok (M : Model) {s : SmtSort} : (t : TTerm s) → (c : EvalCache) → c.Ok M →
    (t.evalC M c).1 = t.denote M ∧ (t.evalC M c).2.Ok M
  | .shared h t, c, hc => by
    unfold TTerm.evalC
    split
    · rename_i w hf; exact ⟨(SharedMap.find?_ok hc hf).trans (raw_denote M t), hc⟩
    · have ih := evalC_ok M t c hc
      refine ⟨by simp [TTerm.denote, ih.1], ?_⟩
      simp only
      rw [ih.1]
      exact SharedMap.add_ok ih.2 h (raw_denote M t).symm
  | .var _, c, hc | .int _, c, hc | .str _, c, hc | .bool _, c, hc => ⟨rfl, hc⟩
  | .not a, c, hc | .len a, c, hc | .is _ _ a, c, hc | .sel _ _ _ a, c, hc => by
    have ih := evalC_ok M a c hc
    simp only [TTerm.evalC, TTerm.denote, ih.1]
    exact ⟨by first | rfl | trivial, ih.2⟩
  | .and a b, c, hc | .or a b, c, hc | .eq a b, c, hc | .lt a b, c, hc | .le a b, c, hc | .add a b, c, hc
  | .sub a b, c, hc | .mul a b, c, hc | .div a b, c, hc | .mod a b, c, hc | .cat a b, c, hc
  | .slt a b, c, hc => by
    have ha := evalC_ok M a c hc
    have hb := evalC_ok M b _ ha.2
    simp only [TTerm.evalC, TTerm.denote, ha.1, hb.1]
    exact ⟨by first | rfl | trivial, hb.2⟩
  | .ite a b e, c, hc => by
    have ha := evalC_ok M a c hc
    simp only [TTerm.evalC, TTerm.denote, ha.1]
    split
    · exact evalC_ok M b _ ha.2
    · exact evalC_ok M e _ ha.2
  | .ctor d k args, c, hc => by
    have h := evalsC_ok M args c hc
    simp only [TTerm.evalC, TTerm.denote, h.1]
    exact ⟨by first | rfl | trivial, h.2⟩
  | .app f args, c, hc => by
    have h := IntArgs.evalsC_ok M args c hc
    simp only [TTerm.evalC, TTerm.denote, h.1]
    exact ⟨by first | rfl | trivial, h.2⟩
theorem evalsC_ok (M : Model) : (ts : List (Σ s, TTerm s)) → (c : EvalCache) → c.Ok M →
    (TTerm.evalsC M ts c).1 = TTerm.denotes M ts ∧ (TTerm.evalsC M ts c).2.Ok M
  | [], c, hc => ⟨rfl, hc⟩
  | ⟨_, t⟩ :: ts, c, hc => by
    have ht := evalC_ok M t c hc
    have hs := evalsC_ok M ts _ ht.2
    simp only [TTerm.evalsC, TTerm.denotes, ht.1, hs.1]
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
def denoteFast (M : Model) {s : SmtSort} (t : TTerm s) : Val := (t.evalC M {}).1

/-- Compiled code evaluates terms with sharing: a model read off an unrolled run's states costs their size as
definitions, not as trees. The theorems are about `TTerm.denote`, which this makes the code compute. -/
@[csimp] theorem denote_eq_denoteFast : @TTerm.denote = @TTerm.denoteFast := by
  funext M s t
  exact (evalC_ok M t {} SharedMap.ok_empty).1.symm

end TTerm

end Tazuna.Smt
