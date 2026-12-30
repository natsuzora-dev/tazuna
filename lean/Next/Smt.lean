import Next.Gleam

/-! The language a question is written in, and what it means. It knows nothing of specs.

A quantifier and an aggregate are nodes like any other, and each binds one variable, named by how
many binders stand outside it. An **array keyed by any sort** is a function symbol of one argument:
the solver reads it as an uninterpreted function, which needs no theory of arrays and no
extensionality, and a value of this language then holds no function, so a reading of it is an
ordinary inductive value. -/

namespace Tazuna.Smt

/-- A sort. Text is the solver's own sequence of code points, so `string.length` is exact. -/
inductive Srt where
  | int | bool | str
  /-- a declared datatype: a custom type, a list, a table and a bag each become one. -/
  | dt (name : String)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A constant of the question. -/
structure Sym where
  name : String
  srt : Srt
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A function symbol: what a table's `has` and `at`, and a bag's items, are read through. One
argument for each container it sits inside, so a table of tables is one symbol of two arguments. A
constant is one of no arguments. -/
structure FSym where
  name : String
  dom : List Srt
  cod : Srt
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `mk d k`: constructor `k` of datatype `d`. `fld d k j`: its field `j`. `tst d k`: whether a
value is that constructor. -/
inductive SOp where
  | add | sub | mul | tdiv | tmod | le | lt | eq | and | or | not | imp | ite
  | strLen | strApp
  | mk (d : String) (k : Nat)
  | fld (d : String) (k : Nat) (j : Nat)
  | tst (d : String) (k : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

inductive Exp where
  /-- the variable the binder with this many binders outside it bound -/
  | bnd (level : Nat) (s : Srt)
  | sym (y : Sym)
  | int (n : Int)
  | bool (b : Bool)
  | txt (s : String)
  /-- a function symbol at its arguments: one entry of an array -/
  | at (f : FSym) (args : List Exp)
  | app (o : SOp) (args : List Exp)
  /-- `pool` names where the search draws its instances from. It is a hint; the meaning ignores it.
  -/
  | all (level : Nat) (s : Srt) (pool : String) (body : Exp)
  | ex (level : Nat) (s : Srt) (pool : String) (body : Exp)
  /-- **The aggregate.** Over the values of the sort that `cond` holds for, the sum of `amount`.
      `size` and `count` are this with `amount` one. -/
  | agg (level : Nat) (s : Srt) (pool : String) (cond : Exp) (amount : Exp)
  /-- The least `key` over the values of the sort that `cond` holds for; zero where there is no
      least one. `max_by` is this with the key's sign turned round. -/
  | least (level : Nat) (s : Srt) (pool : String) (cond : Exp) (key : Exp)
  /-- The one value of the sort that `cond` holds for; junk where there is not exactly one. -/
  | theOne (level : Nat) (s : Srt) (pool : String) (cond : Exp)
  deriving Inhabited

/-- The constructors of each datatype, each as the sorts of its fields. -/
abbrev Sig := String → List (List Srt)

/-- A value of this language. It holds no function, since an array is a function symbol. -/
inductive SVal where
  | num (n : Int)
  | tf (b : Bool)
  | txt (s : String)
  | dat (d : String) (k : Nat) (fs : List SVal)

instance : Inhabited SVal := ⟨.num 0⟩

namespace SVal

def toInt : SVal → Int | .num n => n | _ => 0
def toBool : SVal → Bool | .tf b => b | _ => false
def toStr : SVal → String | .txt s => s | _ => ""

mutual

/-- Equality of values. The solver's own equality, which is what a sort's `=` means. -/
def eqv : SVal → SVal → Bool
  | .num a, .num c => a == c
  | .tf a, .tf c => a == c
  | .txt a, .txt c => a == c
  | .dat d k fs, .dat e j gs => d == e && k == j && eqvL fs gs
  | _, _ => false

def eqvL : List SVal → List SVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqv x y && eqvL xs ys
  | _, _ => false

end

/-- The field a constructor's place names. -/
def field : List SVal → Nat → SVal
  | [], _ => default
  | x :: _, 0 => x
  | _ :: xs, n + 1 => field xs n

end SVal

mutual

/-- A value belongs to a sort. -/
def SVal.Has (sig : Sig) : SVal → Srt → Prop
  | .num _, .int => True
  | .tf _, .bool => True
  | .txt _, .str => True
  | .dat d k fs, .dt e => d = e ∧ ∃ ss, (sig d)[k]? = some ss ∧ SVal.HasL sig fs ss
  | _, _ => False

def SVal.HasL (sig : Sig) : List SVal → List Srt → Prop
  | [], [] => True
  | v :: vs, s :: ss => SVal.Has sig v s ∧ SVal.HasL sig vs ss
  | _, _ => False

end

/-- **A reading.** Every constant and every function symbol holds a value of its own sort, where the
sort has one. A signature may declare a datatype no value belongs to, as a custom type without a
constructor is; were a symbol of it asked for a value too, there would be no reading at all, and
what holds in every reading would say nothing. -/
structure Interp where
  sig : Sig
  val : Sym → SVal
  app : FSym → List SVal → SVal
  wfVal : ∀ y, (∃ v, SVal.Has sig v y.srt) → (val y).Has sig y.srt
  wfApp : ∀ f xs, (∃ v, SVal.Has sig v f.cod) → (app f xs).Has sig f.cod

/-- What each bound variable holds. -/
abbrev Asn := Nat → SVal

/-- The assignment with one level set. -/
def Asn.set (ρ : Asn) (l : Nat) (v : SVal) : Asn := fun m => if m = l then v else ρ m

theorem Asn.set_self (ρ : Asn) (l : Nat) (v : SVal) : ρ.set l v l = v := by simp [Asn.set]

theorem Asn.set_other (ρ : Asn) {l m : Nat} (v : SVal) (h : m ≠ l) : ρ.set l v m = ρ m := by
  simp [Asn.set, h]

/-- What an operator does. Where a node is ill-sorted the answer is junk but fixed; `check` lets no
such node into a question. -/
def sop : SOp → List SVal → SVal
  | .add, [a, b] => .num (a.toInt + b.toInt)
  | .sub, [a, b] => .num (a.toInt - b.toInt)
  | .mul, [a, b] => .num (a.toInt * b.toInt)
  | .tdiv, [a, b] => .num (Gleam.div a.toInt b.toInt)
  | .tmod, [a, b] => .num (Gleam.mod a.toInt b.toInt)
  | .le, [a, b] => .tf (decide (a.toInt ≤ b.toInt))
  | .lt, [a, b] => .tf (decide (a.toInt < b.toInt))
  | .eq, [a, b] => .tf (a.eqv b)
  | .and, [a, b] => .tf (a.toBool && b.toBool)
  | .or, [a, b] => .tf (a.toBool || b.toBool)
  | .not, [a] => .tf (!a.toBool)
  | .imp, [a, b] => .tf (!a.toBool || b.toBool)
  | .ite, [c, a, b] => if c.toBool then a else b
  | .strLen, [a] => .num (Gleam.length a.toStr)
  | .strApp, [a, b] => .txt (a.toStr ++ b.toStr)
  | .mk d k, args => .dat d k args
  | .fld _ k j, [a] => match a with
      | .dat _ m fs => if k == m then SVal.field fs j else default
      | _ => default
  | .tst d k, [a] => match a with
      | .dat e m _ => .tf (d == e && k == m)
      | _ => .tf false
  | _, _ => default

/-- A value that says whether a proposition holds. -/
noncomputable def boolVal (P : Prop) : SVal := .tf (@decide P (Classical.propDecidable P))

theorem boolVal_true {P : Prop} (h : P) : (boolVal P).toBool = true := by
  simp [boolVal, SVal.toBool, h]

theorem of_boolVal {P : Prop} (h : (boolVal P).toBool = true) : P := by
  simpa [boolVal, SVal.toBool] using h

/-! ## Summing over the values a condition holds for

The aggregate is exact: it is the sum over every value of the sort the condition holds for. Where
those are finitely many, that is the sum of any list of them; where they are not, there is no sum
and the answer is zero. A reading in which a spec's tables are finite always has such a list, and
`eval_sound` reads it off the value the same term computes. -/

/-- `xs` lists the values `P` holds for, each once. -/
def Enumerates (P : SVal → Prop) (xs : List SVal) : Prop :=
  xs.Nodup ∧ ∀ x, P x ↔ x ∈ xs

theorem perm_sum : ∀ {xs ys : List Int}, xs.Perm ys → xs.sum = ys.sum := by
  intro xs ys h
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Enumerates.perm {P : SVal → Prop} {xs ys : List SVal}
    (hx : Enumerates P xs) (hy : Enumerates P ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hx.1 hy.1).2 fun a => (hx.2 a).symm.trans (hy.2 a)

open Classical in
/-- The sum of `f` over the values `P` holds for. -/
noncomputable def sumOver (P : SVal → Prop) (f : SVal → Int) : Int :=
  if h : ∃ xs, Enumerates P xs then ((h.choose).map f).sum else 0

theorem sumOver_eq {P : SVal → Prop} {f : SVal → Int} {xs : List SVal} (h : Enumerates P xs) :
    sumOver P f = (xs.map f).sum := by
  unfold sumOver
  split
  next h₂ => exact perm_sum ((h₂.choose_spec.perm h).map f)
  next h₂ => exact absurd ⟨xs, h⟩ h₂

open Classical in
/-- The least `k` over the values `P` holds for: the one that is reached and that nothing falls
below. Where there is none, zero. -/
noncomputable def leastOver (P : SVal → Prop) (k : SVal → Int) : Int :=
  if h : ∃ m, (∃ v, P v ∧ k v = m) ∧ ∀ v, P v → m ≤ k v then h.choose else 0

theorem leastOver_eq {P : SVal → Prop} {k : SVal → Int} {m : Int}
    (hm : (∃ v, P v ∧ k v = m) ∧ ∀ v, P v → m ≤ k v) : leastOver P k = m := by
  unfold leastOver
  split
  next h₂ =>
    obtain ⟨⟨v', hv', hkv'⟩, hlo'⟩ := h₂.choose_spec
    obtain ⟨v, hv, hkv⟩ := hm.1
    have h1 : m ≤ h₂.choose := hkv' ▸ hm.2 v' hv'
    have h2 : h₂.choose ≤ m := hkv ▸ hlo' v hv
    omega
  next h₂ => exact absurd ⟨m, hm⟩ h₂

open Classical in
/-- The one value `P` holds for, where there is exactly one; junk otherwise. -/
noncomputable def theOnly (P : SVal → Prop) : SVal :=
  if h : ∃ v, P v ∧ ∀ w, P w → w = v then h.choose else default

theorem theOnly_eq {P : SVal → Prop} {v : SVal} (hv : P v) (hu : ∀ w, P w → w = v) :
    theOnly P = v := by
  unfold theOnly
  split
  next h₂ => exact hu _ h₂.choose_spec.1
  next h₂ => exact absurd ⟨v, hv, hu⟩ h₂

/-! ## The meaning of a formula -/

mutual

/-- **What a formula says**, under a reading and an assignment of its bound variables. A quantifier
reads over every value of its sort, so this is not a program; the search has its own reader, which
nothing is trusted to. -/
noncomputable def evalE (I : Interp) (ρ : Asn) : Exp → SVal
  | .bnd l _ => ρ l
  | .sym y => I.val y
  | .int n => .num n
  | .bool b => .tf b
  | .txt s => .txt s
  | .at f as => I.app f (evalEL I ρ as)
  | .app o args => sop o (evalEL I ρ args)
  | .all l s _ body =>
      boolVal (∀ v : SVal, v.Has I.sig s → (evalE I (ρ.set l v) body).toBool = true)
  | .ex l s _ body =>
      boolVal (∃ v : SVal, v.Has I.sig s ∧ (evalE I (ρ.set l v) body).toBool = true)
  | .agg l s _ cond amount =>
      .num (sumOver (fun v => v.Has I.sig s ∧ (evalE I (ρ.set l v) cond).toBool = true)
        (fun v => (evalE I (ρ.set l v) amount).toInt))
  | .least l s _ cond key =>
      .num (leastOver (fun v => v.Has I.sig s ∧ (evalE I (ρ.set l v) cond).toBool = true)
        (fun v => (evalE I (ρ.set l v) key).toInt))
  | .theOne l s _ cond =>
      theOnly (fun v => v.Has I.sig s ∧ (evalE I (ρ.set l v) cond).toBool = true)

noncomputable def evalEL (I : Interp) (ρ : Asn) : List Exp → List SVal
  | [] => []
  | a :: as => evalE I ρ a :: evalEL I ρ as

end

/-- A formula is true under a reading. -/
def Holds (I : Interp) (ρ : Asn) (e : Exp) : Prop := (evalE I ρ e).toBool = true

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
def isLit (b : Bool) : Exp → Bool
  | .bool x => x == b
  | _ => false

def andS (a b : Exp) : Exp :=
  if isLit true a then b else if isLit true b then a
  else if isLit false a || isLit false b then .bool false else .app .and [a, b]

def orS (a b : Exp) : Exp :=
  if isLit false a then b else if isLit false b then a
  else if isLit true a || isLit true b then .bool true else .app .or [a, b]

/-- Whether a formula can be told to be a condition from its outermost node. -/
def isCond : Exp → Bool
  | .bool _ | .all .. | .ex .. => true
  | .sym y => y.srt == .bool
  | .at f _ => f.cod == .bool
  | .app o [_] => match o with | .not | .tst _ _ => true | _ => false
  | .app o [_, _] => match o with | .le | .lt | .eq | .and | .or | .imp => true | _ => false
  | _ => false

def negS (a : Exp) : Exp :=
  if isLit true a then .bool false else if isLit false a then .bool true
  else match a with
    | .app .not [x] => if isCond x then x else .app .not [a]
    | _ => .app .not [a]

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

mutual

def beq : Exp → Exp → Bool
  | .bnd i s, .bnd j t => i == j && s == t
  | .sym a, .sym b => a == b
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .txt a, .txt b => a == b
  | .at f a, .at g b => f == g && beqL a b
  | .app o a, .app p b => o == p && beqL a b
  | .all i s c a, .all j t d b => i == j && s == t && c == d && beq a b
  | .ex i s c a, .ex j t d b => i == j && s == t && c == d && beq a b
  | .agg i s c a x, .agg j t d b y => i == j && s == t && c == d && beq a b && beq x y
  | .least i s c a x, .least j t d b y => i == j && s == t && c == d && beq a b && beq x y
  | .theOne i s c a, .theOne j t d b => i == j && s == t && c == d && beq a b
  | _, _ => false

def beqL : List Exp → List Exp → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqL xs ys
  | _, _ => false

end

mutual

def hash64 : Exp → UInt64
  | .bnd i s => mixHash 11 (mixHash (Hashable.hash i) (Hashable.hash s))
  | .sym y => mixHash 13 (Hashable.hash y)
  | .int n => mixHash 17 (Hashable.hash n)
  | .bool b => mixHash 19 (Hashable.hash b)
  | .txt s => mixHash 23 (Hashable.hash s)
  | .at f a => mixHash (mixHash 29 (Hashable.hash f)) (hash64L a)
  | .app o args => mixHash (mixHash 31 (Hashable.hash o)) (hash64L args)
  | .all i s c b => mixHash (mixHash 37 (Hashable.hash (i, s, c))) (hash64 b)
  | .ex i s c b => mixHash (mixHash 41 (Hashable.hash (i, s, c))) (hash64 b)
  | .agg i s c b x => mixHash (mixHash 43 (Hashable.hash (i, s, c))) (mixHash (hash64 b) (hash64 x))
  | .least i s c b x =>
      mixHash (mixHash 47 (Hashable.hash (i, s, c))) (mixHash (hash64 b) (hash64 x))
  | .theOne i s c b => mixHash (mixHash 53 (Hashable.hash (i, s, c))) (hash64 b)

def hash64L : List Exp → UInt64
  | [] => 7
  | x :: xs => mixHash (hash64 x) (hash64L xs)

end

mutual

/-- How many nodes a formula is built of. -/
def nodes : Exp → Nat
  | .bnd .. | .sym _ | .int _ | .bool _ | .txt _ => 1
  | .at _ a => 1 + nodesL a
  | .app _ args => 1 + nodesL args
  | .all _ _ _ b | .ex _ _ _ b => 1 + nodes b
  | .agg _ _ _ c a => 1 + nodes c + nodes a
  | .least _ _ _ c a => 1 + nodes c + nodes a
  | .theOne _ _ _ c => 1 + nodes c

def nodesL : List Exp → Nat
  | [] => 0
  | x :: xs => nodes x + nodesL xs

end

end Exp

instance : BEq Exp := ⟨Exp.beq⟩
instance : Hashable Exp := ⟨Exp.hash64⟩

namespace Exp

mutual

/-- Every subexpression, equal ones once: what a formula would cost if every part that comes up
more than once were given a name. -/
def distinct : Std.HashSet Exp → Exp → Std.HashSet Exp
  | acc, e =>
    if acc.contains e then acc else
      let acc := acc.insert e
      match e with
      | .at _ args => distinctL acc args
      | .app _ args => distinctL acc args
      | .all _ _ _ b | .ex _ _ _ b | .theOne _ _ _ b => distinct acc b
      | .agg _ _ _ c a | .least _ _ _ c a => distinct (distinct acc c) a
      | _ => acc
  termination_by _ e => sizeOf e

def distinctL : Std.HashSet Exp → List Exp → Std.HashSet Exp
  | acc, [] => acc
  | acc, x :: xs => distinctL (distinct acc x) xs
  termination_by _ xs => sizeOf xs

end

/-- How many subexpressions there are once equal ones are counted once. -/
def shared (e : Exp) : Nat := (distinct ∅ e).size

end Exp

/-! ## The short ways of writing a formula say what the long ones say

`andS` and the rest leave out what is already settled. A reader of a question sees the short form, so
each is proved to say what the form it stands for says. -/

theorem evalE_app1 (I : Interp) (ρ : Asn) (o : SOp) (a : Exp) :
    evalE I ρ (.app o [a]) = sop o [evalE I ρ a] := by simp [evalE, evalEL]

theorem evalE_app2 (I : Interp) (ρ : Asn) (o : SOp) (a b : Exp) :
    evalE I ρ (.app o [a, b]) = sop o [evalE I ρ a, evalE I ρ b] := by simp [evalE, evalEL]

theorem evalE_app3 (I : Interp) (ρ : Asn) (o : SOp) (a b c : Exp) :
    evalE I ρ (.app o [a, b, c]) = sop o [evalE I ρ a, evalE I ρ b, evalE I ρ c] := by
  simp [evalE, evalEL]

theorem toBool_of_isLit {b : Bool} {e : Exp} (h : Exp.isLit b e = true) (I : Interp)
    (ρ : Asn) : (evalE I ρ e).toBool = b := by
  match e with
  | .bool x => simp only [Exp.isLit, beq_iff_eq] at h; subst h; simp [evalE, SVal.toBool]
  | .bnd .. | .sym _ | .int _ | .txt _ | .at .. | .app .. | .all .. | .ex .. | .agg ..
  | .least .. | .theOne .. => simp [Exp.isLit] at h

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
    rcases h' with h' | h' <;> rw [toBool_of_isLit h' I ρ] <;> simp [evalE, SVal.toBool]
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
    rcases h' with h' | h' <;> rw [toBool_of_isLit h' I ρ] <;> simp [evalE, SVal.toBool]
  · simp [evalE_app2, sop, SVal.toBool]

theorem evalE_negS (I : Interp) (ρ : Asn) (a : Exp) :
    (evalE I ρ (Exp.negS a)).toBool = !(evalE I ρ a).toBool := by
  unfold Exp.negS
  split
  · rename_i h; rw [toBool_of_isLit h I ρ]; simp [evalE, SVal.toBool]
  split
  · rename_i _ h; rw [toBool_of_isLit h I ρ]; simp [evalE, SVal.toBool]
  split
  · split <;> simp_all [evalE_app1, sop, SVal.toBool]
  · simp [evalE_app1, sop, SVal.toBool]

theorem evalE_impS (I : Interp) (ρ : Asn) (a b : Exp) :
    (evalE I ρ (Exp.impS a b)).toBool = (!(evalE I ρ a).toBool || (evalE I ρ b).toBool) := by
  unfold Exp.impS
  split
  · rename_i h
    have h' : Exp.isLit false a = true ∨ Exp.isLit true b = true := by simpa using h
    rcases h' with h' | h' <;> rw [toBool_of_isLit h' I ρ] <;> simp [evalE, SVal.toBool]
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

/-- What `isCond` tells is so: the value is a truth value. -/
theorem isCond_tf (I : Interp) (ρ : Asn) {e : Exp} (h : Exp.isCond e = true) :
    ∃ b, evalE I ρ e = .tf b := by
  have ofHas : ∀ {v : SVal}, v.Has I.sig .bool → ∃ b, v = .tf b := fun {v} hv => by
    cases v <;> simp_all [SVal.Has]
  match e with
  | .bool b => exact ⟨b, by simp [evalE]⟩
  | .all .. | .ex .. => rw [evalE]; exact ⟨_, rfl⟩
  | .sym y =>
    have hy : y.srt = .bool := by simpa [Exp.isCond] using h
    simpa [evalE] using ofHas (hy ▸ I.wfVal y ⟨.tf true, by rw [hy, SVal.Has]; trivial⟩)
  | .at f as =>
    have hf : f.cod = .bool := by simpa [Exp.isCond] using h
    simpa [evalE] using ofHas (hf ▸ I.wfApp f _ ⟨.tf true, by rw [hf, SVal.Has]; trivial⟩)
  | .app o [a] =>
    rw [evalE_app1]
    cases o <;> simp [Exp.isCond] at h
    · exact ⟨_, rfl⟩
    · simp only [sop]; split <;> exact ⟨_, rfl⟩
  | .app o [a, b] =>
    rw [evalE_app2]
    cases o <;> simp [Exp.isCond] at h <;> exact ⟨_, rfl⟩
  | .app _ [] | .app _ (_ :: _ :: _ :: _) | .bnd .. | .int _ | .txt _ | .agg .. | .least ..
  | .theOne .. => simp [Exp.isCond] at h

end Tazuna.Smt
