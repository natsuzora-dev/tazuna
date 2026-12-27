import Tazuna.Ir.Str
import Std.Data.HashMap

namespace Tazuna.Smt

/-- A sort (`Sort` is a Lean keyword): Int, Bool, String, or the `i`-th datatype a script declares. -/
inductive SmtSort where
  | int
  | bool
  | str
  | dt (i : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A datatype refers only to datatypes declared before it, so none is recursive. -/
structure Datatype where
  ctors : List (List SmtSort)
deriving DecidableEq, Repr, Inhabited

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : Str)
  | ctor (d k : Nat) (args : List Val)
deriving Inhabited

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

structure SolverModel where
  vars : Nat → Val
  divZero : Int → Int
  modZero : Int → Int
  /-- What field `j` of constructor `k` of datatype `d` reads as where another constructor built the value. -/
  selOther : Nat → Nat → Nat → Val
  defs : Nat → Val
  funs : Nat → List Int → Int
  /-- The arguments of the call whose body is read. -/
  params : Nat → Val
  /-- The `k`-th function a script defines, at its arguments. -/
  calls : Nat → List Val → Val
  /-- The values a function's text binds with `let`. -/
  lets : Nat → Val

-- A body reads no parameter past its call's arguments: the solver rejects a call of another arity.
set_option linter.tazuna.silentDefault false in
/-- The model a call's body is read in: its parameters are the call's arguments. -/
def SolverModel.at (M : SolverModel) (vs : List Val) : SolverModel := { M with params := fun i => vs.getD i default }

theorem SolverModel.at_params {vs : List Val} {j : Nat} {v : Val} (M : SolverModel) (h : vs[j]? = some v) :
    (M.at vs).params j = v := by
  simp [SolverModel.at, List.getD_eq_getElem?_getD, h]

/-- The value a selector gives: the field of a value built by its constructor, and the model's choice otherwise.
SMT-LIB 2.6 leaves a selector applied to another constructor open (Definition 8 and Remark 11), so a model that
chooses one value for each selector is a model. -/
def SolverModel.sel (M : SolverModel) (d k j : Nat) (v : Val) : Val :=
  match v with
  | .ctor d' k' vs => if h : d' = d ∧ k' = k ∧ j < vs.length then vs[j] else M.selOther d k j
  | _ => M.selOther d k j

theorem SolverModel.sel_self (M : SolverModel) {d k j : Nat} {vs : List Val} (h : j < vs.length) :
    M.sel d k j (.ctor d k vs) = vs[j] := by
  simp [SolverModel.sel, h]

@[simp] theorem SolverModel.sel_ctor (M : SolverModel) {d k j : Nat} {vs : List Val} :
    M.sel d k j (.ctor d k vs) = vs[j]?.elim (M.selOther d k j) id := by
  by_cases h : j < vs.length
  · simp [SolverModel.sel, h]
  · simp [SolverModel.sel, h]

mutual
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

def fieldSort? (dts : List Datatype) (d k j : Nat) : Option SmtSort := (dts[d]?.bind (·.ctors[k]?)).bind (·[j]?)

/-- A selector applied to a value of another constructor gives a value of its field's sort, wherever that sort holds
one: SMT-LIB 2.6 leaves the value open but keeps it in the sort (Definition 8 and Remark 11), and a solver accepts only
datatypes whose sorts hold values (Section 4.2.3), so every field sort of a script it answers does. -/
def SelectorSorted (dts : List Datatype) (M : SolverModel) : Prop :=
  ∀ d k j s, fieldSort? dts d k j = some s → (∃ w, Val.InSort dts s w) → Val.InSort dts s (M.selOther d k j)

def WellSorted (dts : List Datatype) (vars : List SmtSort) (M : SolverModel) : Prop :=
  (∀ n σ, vars[n]? = some σ → Val.InSort dts σ (M.vars n)) ∧ SelectorSorted dts M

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
  | ref (i : Nat)
  | app (f : Nat) (args : List STerm)
  | param (i : Nat)
  | call (k : Nat) (args : List STerm)
  | lref (i : Nat)
deriving Inhabited

mutual
def STerm.denote (M : SolverModel) : STerm → Val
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
  | .sel d k j a => M.sel d k j (a.denote M)
  | .ref i => M.defs i
  | .app f args => .int (M.funs f ((STerm.denotes M args).map Val.toInt))
  | .param i => M.params i
  | .call k args => M.calls k (STerm.denotes M args)
  | .lref i => M.lets i
def STerm.denotes (M : SolverModel) : List STerm → List Val
  | [] => []
  | t :: ts => t.denote M :: STerm.denotes M ts
end

inductive UFn : Nat → Type
  | cat : UFn 2
  | len : UFn 1

def UFn.num {n : Nat} : UFn n → Nat
  | .cat => 0
  | .len => 1

def UFn.all : List (Σ n, UFn n) := [⟨2, .cat⟩, ⟨1, .len⟩]

mutual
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
  | len (a : Term .str) : Term .int
  | cat (a b : Term .str) : Term .str
  /-- `str.<`: lexicographic order on code points. -/
  | slt (a b : Term .str) : Term .bool
  | ctor (d k : Nat) (args : List (Σ s, Term s)) : Term (.dt d)
  | is (d k : Nat) (a : Term (.dt d)) : Term .bool
  | sel {s : SmtSort} (d k j : Nat) (a : Term (.dt d)) : Term s
  | app {n : Nat} (f : UFn n) (args : IntArgs n) : Term .int
  /-- The `i`-th argument of the call whose body the term is part of. -/
  | param {s : SmtSort} (i : Nat) : Term s
  /-- `body` read at `args`, which a script defines once however often it is called (`define-fun` with
  parameters): its `param i` is the `i`-th argument. -/
  | call {s : SmtSort} (body : Term s) (args : List (Σ s, Term s)) : Term s
inductive IntArgs : Nat → Type where
  | nil : IntArgs 0
  | cons {n : Nat} (a : Term .int) (as : IntArgs n) : IntArgs (n + 1)
end


namespace Term

mutual
def denote (M : SolverModel) {s : SmtSort} : Term s → Val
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
  | .sel d k j a => M.sel d k j (a.denote M)
  | .app f args => .int (M.funs f.num ((args.denotes M).map Val.toInt))
  | .param i => M.params i
  | .call b args => b.denote (M.at (Term.denotes M args))
def denotes (M : SolverModel) : List (Σ s, Term s) → List Val
  | [] => []
  | ⟨_, t⟩ :: ts => t.denote M :: Term.denotes M ts
def _root_.Tazuna.Smt.IntArgs.denotes (M : SolverModel) {n : Nat} : IntArgs n → List Val
  | .nil => []
  | .cons a as => a.denote M :: as.denotes M
end

@[simp] theorem denotes_eq_map (M : SolverModel) : (ts : List (Σ s, Term s)) → Term.denotes M ts = ts.map (·.2.denote M)
  | [] => rfl
  | ⟨_, t⟩ :: ts => by simp only [Term.denotes, denotes_eq_map M ts, List.map_cons]

def cast {s s' : SmtSort} (h : s = s') (t : Term s) : Term s' := h ▸ t

end Term

end Tazuna.Smt
