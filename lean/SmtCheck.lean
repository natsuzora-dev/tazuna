import SmtCheck.Sizes

open Tazuna Tazuna.Ir Tazuna.Smt

/-- Runs `f` in a fresh temporary directory as the working directory, so `build/tazuna` lies inside it. -/
def inTempDir {α : Type} (f : System.FilePath → IO α) : IO α := IO.FS.withTempDir fun dir => do
  let cwd ← IO.currentDir
  IO.Process.setCurrentDir dir
  try f dir finally IO.Process.setCurrentDir cwd

def Tazuna.Smt.Solver.runScript (s : Solver) (script : AnyScript) : IO Answer := do
  let q := script.2.keyed s.header
  match ← s.runText (q.text ()) with
  | .ok out => return (Answer.parse out q.shows).named q.names.back
  | .error a => return a

def Tazuna.Smt.Solver.run (s : Solver) (script : TreeScript) : IO Answer := do s.runScript (← IO.ofExcept script.toScript)

def optI : Ty := Ty.option .int
abbrev shape : Ty := .adt (.declared shapeName) []

/-- A value holding it twice is one z3 prints with a `let` unless its header says otherwise. -/
def ten : Ty := .tuple [.int, .int, .int, .int, .int, .int, .int, .int, .int, .int]
def tenE : E ten := .tuple (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) (.cons (.int 4) (.cons (.int 5)
  (.cons (.int 6) (.cons (.int 7) (.cons (.int 8) (.cons (.int 9) (.cons (.int 10) .nil)))))))))) default
def tru : E Ty.bool := .bool true
def some5 : E optI := .ctor ⟨0, by decide⟩ (.cons (.int 5) .nil) default
def none' : E optI := .ctor ⟨1, by decide⟩ .nil default

def guarded (o : E optI) : E .int :=
  .case o
    (.guarded (.ctor ⟨0, by decide⟩ (.cons .bind .nil)) (.bin .gt (.var .here) (.int 3) default)
      (.bin .mul (.var .here) (.int 2) default)
      (.cons (.ctor ⟨0, by decide⟩ (.cons .bind .nil)) (.var .here)
        (.cons (.ctor ⟨1, by decide⟩ .nil) (.int 0) .nil)))
    ⟨10, rfl⟩ default

def circle : E shape := ctorOf altsAt_shape ⟨1, by decide⟩ (.cons (.int 7) .nil)
def square : E shape := ctorOf altsAt_shape ⟨0, by decide⟩ (.cons (.int 3) (.cons (.str (str! "sq")) .nil))

def b3 : E (.bag .int) :=
  .call (.prim .bagFromList [.int] rfl default) (.cons (.list (.cons (.int 1) (.cons (.int 2) (.cons (.int 2) .nil))) default) .nil)
def bagOp (p : Prim) (r : Ty) (h : p.ok T [.int] = true) (hty : p.ty.inst [.int] = .fn [.bag .int, .fn [.int] Ty.bool] r)
    (b : E (.bag .int)) (body : Expr T 0 [.int] Ty.bool) : E r :=
  .call (hty ▸ (ExprAt.prim p [.int] h default : E (p.ty.inst [.int])) : E (.fn [.bag .int, .fn [.int] Ty.bool] r))
    (.cons b (.cons (ExprAt.lam (ps := [.int]) body) .nil))
def bagSum (b : E (.bag .int)) (body : Expr T 0 [.int] .int) : E .int :=
  .call (.prim .bagSum [.int] rfl default) (.cons b (.cons (.lam body) .nil))
def bagMap (b : E (.bag .int)) (r : Ty) (h : Prim.bagMap.ok T [.int, r] = true) (body : Expr T 0 [.int] r) : E (.bag r) :=
  .call (.prim .bagMap [.int, r] h default) (.cons b (.cons (.lam body) .nil))
def bagContains (t : Ty) (h : Prim.bagContains.ok T [t] = true) (b : E (.bag t)) (x : E t) : E Ty.bool :=
  .call (.prim .bagContains [t] h default) (.cons b (.cons x .nil))
def bagSize (t : Ty) (h : Prim.bagSize.ok T [t] = true) (b : E (.bag t)) : E .int := .call (.prim .bagSize [t] h default) (.cons b .nil)
def minBy (b : E (.bag .int)) (body : Expr T 0 [.int] .int) : E (Ty.result .int Ty.pickError) :=
  .call (.prim .bagMinBy [.int] rfl default) (.cons b (.cons (.lam body) .nil))
def maxBy (b : E (.bag .int)) (body : Expr T 0 [.int] .int) : E (Ty.result .int Ty.pickError) :=
  .call (.prim .bagMaxBy [.int] rfl default) (.cons b (.cons (.lam body) .nil))
def b0 : E (.bag .int) := .call (.prim .bagFromList [.int] rfl default) (.cons (.list .nil default) .nil)
def bagOf (xs : List Int) : E (.bag .int) :=
  .call (.prim .bagFromList [.int] rfl default) (.cons (.list (xs.foldr (fun x r => .cons (.int x) r) .nil) default) .nil)
def isTwo : Expr T 0 [.int] Ty.bool := .bin (.eq rfl) (.var .here) (.int 2) default
def bigger : Expr T 0 [.int] Ty.bool := .bin .gt (.var .here) (.int 1) default
def t2 : E (.table .int .str) :=
  let pair (k : Int) (v : Str) : Expr T 0 [] (.tuple [.int, .str]) := .tuple (.cons (.int k) (.cons (.str v) .nil)) default
  .call (.prim .tableFromList [.int, .str] rfl default)
    (.cons (.list (.cons (pair 1 (str! "a")) (.cons (pair 1 (str! "c")) .nil)) default) .nil)
def tableAnyV (t : E (.table .int .str)) (v : Str) : E Ty.bool :=
  .call (.prim .tableAny [.int, .str] rfl default)
    (.cons t (.cons (.lam (.bin (.eq rfl) (.var (.there .here)) (.str v) default)) .nil))
def tableSize (t : E (.table .int .str)) : E .int := .call (.prim .tableSize [.int, .str] rfl default) (.cons t .nil)

theorem vDigits (n : Nat) : inDomain s!"v{n}" = true := by
  simp only [inDomain, List.all_eq_true, decide_eq_true_eq]
  intro c hc
  rw [String.toList_append] at hc
  rcases List.mem_append.1 hc with h | h
  · rw [show (toString "v").toList = ['v'] from rfl, List.mem_singleton] at h
    subst h; decide
  · have hd := Nat.isDigit_of_mem_toDigits (c := c) (b := 10) (n := n) (by decide) (by decide)
      (by simpa [toString, Nat.repr] using h)
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have : c.toNat ≤ '9'.toNat := hd.2
    unfold maxChar; simp at this ⊢; omega

def inserts : Nat → E (.table .int .str)
  | 0 => .call (.prim .tableNew [.int, .str] rfl default) .nil
  | n + 1 => .call (.prim .tableInsert [.int, .str] rfl default)
    (.cons (inserts n) (.cons (.int (n % 3)) (.cons (.str ⟨s!"v{n}", vDigits n⟩) .nil)))
def doubling : Nat → (Γ : List Ty) → Expr T 0 Γ .int
  | 0, _ => .int 1
  | n + 1, Γ => .let_ (doubling n Γ) (.bin .add (.var .here) (.var .here) default)

def tableKeys (t : E (.table .int .str)) : E (.bag .int) := .call (.prim .tableKeys [.int, .str] rfl default) (.cons t .nil)
def tableValues (t : E (.table .int .str)) : E (.bag .str) := .call (.prim .tableValues [.int, .str] rfl default) (.cons t .nil)
def tableBang (t : E (.table .int .str)) : E (.table .int .str) :=
  .call (.prim .tableMap [.int, .str, .str] rfl default)
    (.cons t (.cons (.lam (.bin .concat (.var (.there .here)) (.str (str! "!")) default)) .nil))
def b2 : E (.bag .int) :=
  .call (.prim .bagFromList [.int] rfl default) (.cons (.list (.cons (.int 1) (.cons (.int 5) .nil)) default) .nil)

def tableOf (kvs : List (Int × Str)) : E (.table .int .str) :=
  let pair (k : Int) (v : Str) : Expr T 0 [] (.tuple [.int, .str]) := .tuple (.cons (.int k) (.cons (.str v) .nil)) default
  .call (.prim .tableFromList [.int, .str] rfl default) (.cons (.list (kvs.foldr (fun (k, v) r => .cons (pair k v) r) .nil) default) .nil)
def tableGet (t : E (.table .int .str)) (k : Int) : E (Ty.result .str Ty.nil) :=
  .call (.prim .tableGet [.int, .str] rfl default) (.cons t (.cons (.int k) .nil))
def refOk (t : E (.table .int .str)) (k : Int) : E (Ty.result .str .str) :=
  .call (.prim .tableLookup [.int, .str, .str, .str] rfl default) (.cons t (.cons (.int k) (.cons (.str (str! "no"))
    (.cons (.lam (.ctor ⟨0, by decide⟩ (.cons (.var .here) .nil) default)) .nil))))

def twoOrNone (o : E optI) : E (.list .int) :=
  .case o
    (.cons (.ctor ⟨0, by decide⟩ (.cons .bind .nil))
      (.list (.cons (.var .here) (.cons (.bin .add (.var .here) (.int 1) default) .nil)) default)
      (.cons (.ctor ⟨1, by decide⟩ .nil) (.list .nil default) .nil))
    ⟨10, rfl⟩ default

def okList (o : E optI) : E (Ty.result (.list .int) .str) :=
  .ctor ⟨0, by decide⟩ (.cons (twoOrNone o) .nil) default

def tableOfCase (o : E optI) : E (.table .int .str) :=
  let pair (k : Int) (v : Str) : Expr T 0 [] (.tuple [.int, .str]) := .tuple (.cons (.int k) (.cons (.str v) .nil)) default
  .call (.prim .tableFromList [.int, .str] rfl default)
    (.cons (.case o
      (.cons (.ctor ⟨0, by decide⟩ (.cons .wild .nil))
        (.list (.cons (pair 1 (str! "a")) (.cons (pair 2 (str! "b")) (.cons (pair 1 (str! "c")) .nil))) default)
        (.cons (.ctor ⟨1, by decide⟩ .nil) (.list (.cons (pair 4 (str! "d")) .nil) default) .nil))
      ⟨10, rfl⟩ default) .nil)

def recT : Ty := .adt (.declared recName) []
theorem comparable_rec : recT.comparable T = true := by simp [recT, altsAt_rec, Alt.tys]
def recOf (t : E (.table .int .str)) (n : Int) : E recT := ctorOf altsAt_rec ⟨0, by decide⟩ (.cons t (.cons (.int n) .nil))
def someBag (b : E (.bag .int)) : E (Ty.option (.bag .int)) := .ctor ⟨0, by decide⟩ (.cons b .nil) default
def noBag : E (Ty.option (.bag .int)) := .ctor ⟨1, by decide⟩ .nil default

def eqCases : List (String × (t : Ty) × E t) :=
  [ ("== on records ignores table order", ⟨Ty.bool, .bin (.eq comparable_rec) (recOf (tableOf [(1, str! "a"), (2, str! "b")]) 3)
      (recOf (tableOf [(2, str! "b"), (1, str! "a")]) 3) default⟩),
    ("== on records compares table values", ⟨Ty.bool, .bin (.eq comparable_rec) (recOf (tableOf [(1, str! "a"), (2, str! "b")]) 3)
      (recOf (tableOf [(2, str! "c"), (1, str! "a")]) 3) default⟩),
    ("== on records compares other fields", ⟨Ty.bool, .bin (.eq comparable_rec) (recOf (tableOf [(1, str! "a")]) 3)
      (recOf (tableOf [(1, str! "a")]) 4) default⟩),
    ("== on Options of bags ignores order", ⟨Ty.bool, .bin (.eq rfl) (someBag b3) (someBag (bagOf [2, 1, 2])) default⟩),
    ("!= on Options of bags across variants", ⟨Ty.bool, .bin (.ne rfl) (someBag b3) noBag default⟩),
    ("== on None of bags", ⟨Ty.bool, .bin (.eq rfl) noBag noBag default⟩),
    ("== on tuples holding bags", ⟨Ty.bool, .bin (.eq rfl) (.tuple (.cons b3 (.cons (.int 1) .nil)) default)
      (.tuple (.cons (bagOf [2, 2, 1]) (.cons (.int 1) .nil)) default) default⟩),
    ("== on bags of bags", ⟨Ty.bool, .bin (.eq rfl)
      (.call (.prim .bagFromList [.bag .int] rfl default) (.cons (.list (.cons b3 (.cons b2 .nil)) default) .nil))
      (.call (.prim .bagFromList [.bag .int] rfl default) (.cons (.list (.cons b2 (.cons (bagOf [2, 1, 2]) .nil)) default) .nil)) default⟩) ]

def listCases : List (String × (t : Ty) × E t) :=
  [ ("a list keeps its order", ⟨.list .int, .list (.cons (.int 3) (.cons (.int 1) (.cons (.int 2) .nil))) default⟩),
    ("the longer branch of a list case", ⟨.list .int, twoOrNone some5⟩),
    ("the empty branch of a list case", ⟨.list .int, twoOrNone none'⟩),
    ("a list inside a constructor", ⟨Ty.result (.list .int) .str, okList some5⟩),
    ("a bag from a list case", ⟨.bag .int, .call (.prim .bagFromList [.int] rfl default) (.cons (twoOrNone some5) .nil)⟩),
    ("a table from the longer list", ⟨.table .int .str, tableOfCase some5⟩),
    ("a table from the shorter list", ⟨.table .int .str, tableOfCase none'⟩) ]

def cases : List (String × (t : Ty) × E t) :=
  [ ("truncating division", ⟨.int, .bin .div (.int (-7)) (.int 2) default⟩),
    ("division by a negative", ⟨.int, .bin .div (.int 7) (.int (-2)) default⟩),
    ("division by zero", ⟨.int, .bin .div (.int 7) (.int 0) default⟩),
    ("remainder of a negative", ⟨.int, .bin .mod (.int (-7)) (.int 2) default⟩),
    ("remainder by a negative", ⟨.int, .bin .mod (.int 7) (.int (-2)) default⟩),
    ("remainder by zero", ⟨.int, .bin .mod (.int 7) (.int 0) default⟩),
    ("negation", ⟨.int, .neg (.bin .mul (.int 3) (.int 4) default)⟩),
    ("let", ⟨.int, .let_ (.int 5) (.bin .add (.var .here) (.var .here) default)⟩),
    ("comparison", ⟨Ty.bool, .bin .and (.bin .lt (.int 1) (.int 2) default) (.not (.bin .ge (.int 1) (.int 2) default)) default⟩),
    ("string escapes", ⟨.str, .bin .concat (.str (str! "quote \" backslash \\ ")) (.str (str! "tab\tnewline\né 😀")) default⟩),
    ("string equality", ⟨Ty.bool, .bin (.ne rfl) (.str (str! "a")) (.str (str! "b")) default⟩),
    ("Bool literal", ⟨Ty.bool, .bin .or (.not tru) tru default⟩),
    ("Option constructor", ⟨optI, some5⟩),
    ("== on Options", ⟨Ty.bool, .bin (.eq rfl) some5 none' default⟩),
    ("guard taken", ⟨.int, guarded some5⟩),
    ("guard not taken", ⟨.int, guarded (.ctor ⟨0, by decide⟩ (.cons (.int 2) .nil) default)⟩),
    ("no clause binds", ⟨.int, guarded none'⟩),
    ("shared field of another variant", ⟨.int, .field "id" 0 (by rw [altsAt_shape]; decide) circle default⟩),
    ("tuple index", ⟨.str, .index (.tuple (.cons (.int 1) (.cons (.str (str! "a")) .nil)) default) ⟨1, by decide⟩ default⟩),
    ("tuple value", ⟨.tuple [.int, Ty.bool], .tuple (.cons (.int 1) (.cons tru .nil)) default⟩),
    ("a value that repeats a large part", ⟨.tuple [ten, ten], .tuple (.cons tenE (.cons tenE .nil)) default⟩),
    ("record update", ⟨.adt (.declared pairName) [],
      .update altsAt_pair (ctorOf altsAt_pair ⟨0, by decide⟩ (.cons (.int 1) (.cons (.str (str! "a")) .nil)))
        (.keep (.set (.str (str! "b")) .nil)) default⟩),
    ("lambda call", ⟨.int, .call (.lam (.bin .add (.var .here) (.var (.there .here)) default)) (.cons (.int 2) (.cons (.int 40) .nil))⟩),
    ("case on a record", ⟨.str, .case square
      (.cons (patOf altsAt_shape ⟨0, by decide⟩ (.cons .wild (.cons .bind .nil))) (.var .here)
        (.cons (patOf altsAt_shape ⟨1, by decide⟩ (.cons .wild .nil)) (.str (str! "circle")) .nil))
      ⟨10, by simp [shape_patOf, Shape.covers, altsAt_shape, Pats.shapes, Pat.shape]; rfl⟩ default⟩),
    ("length counts code points", ⟨.int, .call (.prim .length [] rfl default) (.cons (.str (str! "e\u0301😀a")) .nil)⟩),
    ("require rejects", ⟨Ty.result .int .str, .call (.prim .require [.int, .str] rfl default)
      (.cons (.bin .lt (.int 2) (.int 1) default) (.cons (.str (str! "no"))
        (.cons (.lam (.ctor ⟨0, by decide⟩ (.cons (.int 1) .nil) default)) .nil)))⟩),
    ("bag size counts occurrences", ⟨.int, .call (.prim .bagSize [.int] rfl default) (.cons b3 .nil)⟩),
    ("bag count", ⟨.int, bagOp .bagCount .int rfl rfl b3 isTwo⟩),
    ("bag filter", ⟨.int, .call (.prim .bagSize [.int] rfl default) (.cons (bagOp .bagFilter (.bag .int) rfl rfl b3 bigger) .nil)⟩),
    ("bag any", ⟨Ty.bool, bagOp .bagAny Ty.bool rfl rfl b3 isTwo⟩),
    ("bag sum counts occurrences", ⟨.int, bagSum b3 (.bin .mul (.var .here) (.int 10) default)⟩),
    ("min by picks the one least key", ⟨Ty.result .int Ty.pickError, minBy b3 (.var .here)⟩),
    ("max by reports a tie", ⟨Ty.result .int Ty.pickError, maxBy b3 (.var .here)⟩),
    ("max by with a negated key", ⟨Ty.result .int Ty.pickError, maxBy b3 (.neg (.var .here))⟩),
    ("min by of an empty bag", ⟨Ty.result .int Ty.pickError, minBy b0 (.var .here)⟩),
    ("bag map keeps occurrences", ⟨.int, bagSum (bagMap b3 .int rfl (.bin .mul (.var .here) (.int 10) default)) (.var .here)⟩),
    ("bag map transforms items", ⟨Ty.bool, .bin .and (bagContains .int rfl (bagMap b3 .int rfl (.bin .mul (.var .here) (.int 10) default)) (.int 20))
      (.not (bagContains .int rfl (bagMap b3 .int rfl (.bin .mul (.var .here) (.int 10) default)) (.int 2))) default⟩),
    ("bag contains", ⟨Ty.bool, .bin .and (.call (.prim .bagContains [.int] rfl default) (.cons b3 (.cons (.int 2) .nil)))
      (.not (.call (.prim .bagContains [.int] rfl default) (.cons b3 (.cons (.int 5) .nil)))) default⟩),
    ("bag all", ⟨Ty.bool, bagOp .bagAll Ty.bool rfl rfl b3 bigger⟩),
    ("table from list replaces a key", ⟨.int, tableSize t2⟩),
    ("table keeps the last value", ⟨Ty.bool, .bin .and (tableAnyV t2 (str! "c")) (.not (tableAnyV t2 (str! "a"))) default⟩),
    ("table remove", ⟨.int, tableSize (.call (.prim .tableRemove [.int, .str] rfl default) (.cons t2 (.cons (.int 1) .nil)))⟩),
    ("table insert into new", ⟨.int, tableSize (.call (.prim .tableInsert [.int, .str] rfl default)
      (.cons (.call (.prim .tableNew [.int, .str] rfl default) .nil) (.cons (.int 5) (.cons (.str (str! "x")) .nil))))⟩),
    ("table keys", ⟨Ty.bool, .bin .and (bagContains .int rfl (tableKeys t2) (.int 1)) (.bin (.eq rfl) (bagSize .int rfl (tableKeys t2)) (.int 1) default) default⟩),
    ("table values", ⟨Ty.bool, .bin .and (bagContains .str rfl (tableValues t2) (.str (str! "c"))) (.not (bagContains .str rfl (tableValues t2) (.str (str! "a")))) default⟩),
    ("table map keeps keys", ⟨Ty.result .str Ty.nil, tableGet (tableBang t2) 1⟩),
    ("== on bags ignores order", ⟨Ty.bool, .bin (.eq rfl) b3 (bagOf [2, 1, 2]) default⟩),
    ("== on bags counts occurrences", ⟨Ty.bool, .bin (.eq rfl) b3 (bagOf [1, 1, 2]) default⟩),
    ("!= on bags of other sizes", ⟨Ty.bool, .bin (.ne rfl) b3 (bagOf [1, 2]) default⟩),
    ("bag map equals its image", ⟨Ty.bool, .bin (.eq rfl) (bagMap b3 .int rfl (.bin .mul (.var .here) (.int 10) default)) (bagOf [20, 10, 20]) default⟩),
    ("== on tables", ⟨Ty.bool, .bin (.eq rfl) t2 (tableOf [(1, str! "c")]) default⟩),
    ("== on tables compares values", ⟨Ty.bool, .bin (.eq rfl) t2 (tableOf [(1, str! "a")]) default⟩),
    ("!= on tables of other sizes", ⟨Ty.bool, .bin (.ne rfl) t2 (tableOf [(1, str! "c"), (2, str! "d")]) default⟩),
    ("table get finds the key", ⟨Ty.result .str Ty.nil, tableGet t2 1⟩),
    ("table get misses a key", ⟨Ty.result .str Ty.nil, tableGet t2 5⟩),
    ("ref continues with the value", ⟨Ty.result .str .str, refOk t2 1⟩),
    ("ref rejects a missing key", ⟨Ty.result .str .str, refOk t2 5⟩),
    ("twelve inserts share their tables", ⟨Ty.bool, tableAnyV (inserts 12) (str! "v11")⟩),
    ("forty lets share their values", ⟨.int, doubling 40 []⟩),
    ("require passes", ⟨Ty.result .int .str, .call (.prim .require [.int, .str] rfl default)
      (.cons (.bin .lt (.int 1) (.int 2) default) (.cons (.str (str! "no"))
        (.cons (.lam (.ctor ⟨0, by decide⟩ (.cons (.int 1) .nil) default)) .nil)))⟩) ]

def reslots : Ty → Nat
  | .bag .bool => 2
  | .bag .str => 4
  | _ => 3

def reslotted : List (String × (t : Ty) × E t) :=
  [ ("map into fewer slots", ⟨.int, bagSize Ty.bool rfl (bagMap b2 Ty.bool rfl (.bin .gt (.var .here) (.int 1) default))⟩),
    ("map into fewer slots keeps items", ⟨Ty.bool, bagContains Ty.bool rfl (bagMap b2 Ty.bool rfl (.bin .gt (.var .here) (.int 1) default)) tru⟩),
    ("values into more slots", ⟨Ty.bool, bagContains .str rfl (tableValues t2) (.str (str! "c"))⟩) ]

def reslotOverflows : List (String × (t : Ty) × E t) :=
  [ ("map past the target's slots", ⟨.int, bagSize Ty.bool rfl (bagMap b3 Ty.bool rfl (.bin .gt (.var .here) (.int 1) default))⟩) ]

def overflows : List (String × (t : Ty) × E t) :=
  [ ("bag insert past the slots", ⟨.int, .call (.prim .bagSize [.int] rfl default)
      (.cons (.call (.prim .bagInsert [.int] rfl default) (.cons b3 (.cons (.int 7) .nil))) .nil)⟩),
    ("table insert past the slots", ⟨.int, tableSize (.call (.prim .tableInsert [.int, .str] rfl default)
      (.cons (tableOf [(1, str! "a")]) (.cons (.int 3) (.cons (.str (str! "d")) .nil))))⟩) ]

ctor_names Term

-- Developer tool: the solver check counts term kinds in test scripts; no verdict reads it.
set_option linter.tazuna.partialDef false in
mutual
partial def kindsIn {s : SmtSort} (t : Term s) : List String :=
  t.ctorName :: match t with
    | .not a => kindsIn a
    | .len a => kindsIn a
    | .is _ _ a => kindsIn a
    | .sel _ _ _ a => kindsIn a
    | .and a b | .or a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b => kindsIn a ++ kindsIn b
    | .cat a b | .slt a b => kindsIn a ++ kindsIn b
    | .eq a b => kindsIn a ++ kindsIn b
    | .ite c a b => kindsIn c ++ kindsIn a ++ kindsIn b
    | .ctor _ _ args => args.flatMap fun a => kindsIn a.2
    | .app _ args => kindsInArgs args
    | .call b args => kindsIn b ++ args.flatMap fun a => kindsIn a.2
    | .var _ | .int _ | .str _ | .bool _ | .param _ => []
partial def kindsInArgs {n : Nat} : IntArgs n → List String
  | .nil => []
  | .cons a as => kindsIn a ++ kindsInArgs as
end

def rowDatatypes : List Datatype :=
  [⟨[[.int, .str], []]⟩, ⟨[[.dt 0]]⟩, ⟨[List.replicate 10 .int]⟩, ⟨[[.dt 2, .dt 2]]⟩]

def tenT : Term (.dt 2) := .ctor 2 0 ((List.range 10).map fun i => ⟨.int, .int (i + 1 : Nat)⟩)

def topStr : Str := ⟨String.singleton (Char.ofNat 0x2FFFF), by decide⟩

def termRows : List (String × Σ s, Term s) :=
  let A (n : Int) (s : Str) : Term (.dt 0) := .ctor 0 0 [⟨.int, .int n⟩, ⟨.str, .str s⟩]
  let sq : Term .int := Term.mul (.param 1) (.param 1)
  let f : Term .int := .add (.add (.param 0) sq) sq
  let g : Term .str := .ite (.is 0 0 (.param 0)) (.sel 0 0 1 (.param 0)) (.str (str! "none"))
  let h : Term .int := .call f [⟨.int, .param 0⟩, ⟨.int, .int 1⟩]
  [ ("a negative literal", ⟨.int, .int (-3)⟩),
    ("add, sub, mul", ⟨.int, .mul (.sub (.int 2) (.int 9)) (.add (.int (-3)) (.int 1))⟩),
    ("div of a negative is Euclidean", ⟨.int, .div (.int (-7)) (.int 2)⟩),
    ("div by a negative", ⟨.int, .div (.int 7) (.int (-2))⟩),
    ("div of a negative by a negative", ⟨.int, .div (.int (-7)) (.int (-2))⟩),
    ("mod of a negative is never negative", ⟨.int, .mod (.int (-7)) (.int 2)⟩),
    ("mod by a negative", ⟨.int, .mod (.int 7) (.int (-2))⟩),
    ("lt and le at equal values", ⟨.bool, .and (.le (.int 2) (.int 2)) (.not (.lt (.int 2) (.int 2)))⟩),
    ("or, ite", ⟨.bool, .or (.bool false) (.ite (.bool false) (.bool false) (.bool true))⟩),
    ("escapes and characters above U+FFFF", ⟨.str,
      .cat (.str (str! "quote \" backslash \\ tab\tnewline\n")) (.cat (.str (str! "é 😀 ")) (.str topStr))⟩),
    ("len counts code points", ⟨.int, .add (.len (.str (str! "e\u0301😀a"))) (.len (.str topStr))⟩),
    ("str.< orders code points", ⟨.bool, .and (.slt (.str (str! "\uFFFF")) (.str (str! "😀")))
      (.and (.slt (.str (str! "ab")) (.str (str! "abc"))) (.not (.slt (.str (str! "b")) (.str (str! "a")))))⟩),
    ("eq on strings and on datatypes", ⟨.bool, .and (.not (.eq (.str (str! "a")) (.str (str! "b"))))
      (.and (.eq (A 1 (str! "x")) (A 1 (str! "x"))) (.not (.eq (A 1 (str! "x")) (A 1 (str! "y")))))⟩),
    ("a field of a nested constructor, negative", ⟨.dt 1, .ctor 1 0 [⟨_, A (-3) (str! "x")⟩]⟩),
    ("a constructor without fields", ⟨.dt 0, .ctor 0 1 []⟩),
    ("is and sel", ⟨.int, .ite (.is 0 1 (A 4 (str! "x"))) (.int 0) (.sel 0 0 0 (A 4 (str! "x")))⟩),
    ("a datatype numbered apart from its index", ⟨.dt 3, .ctor 3 0 [⟨_, tenT⟩, ⟨_, tenT⟩]⟩),
    ("a term used twice", ⟨.int, .add (Term.add (.int 20) (.int 1)) (Term.add (.int 20) (.int 1))⟩),
    ("an uninterpreted function", ⟨.int, .add (Term.app .len (.cons (.int 1) .nil)) (.int 1)⟩),
    ("a defined function called twice, a let in its body", ⟨.int,
      .add (.call f [⟨.int, .int 3⟩, ⟨.int, .int 4⟩]) (.call f [⟨.int, .int (-1)⟩, ⟨.int, .int 2⟩])⟩),
    ("a defined function over a datatype", ⟨.str, .cat (.call g [⟨.dt 0, A 1 (str! "x")⟩]) (.call g [⟨.dt 0, .ctor 0 1 []⟩])⟩),
    ("a defined function calling another", ⟨.int, .call h [⟨.int, .int 5⟩]⟩) ]

def rowModel : SolverModel := { modelOf [] with funs := fun _ _ => 7 }

def termCheck (solver : Solver) : IO Bool := do
  let asserts : List (Term .bool) :=
    .eq (Term.app .len (.cons (.int 1) .nil)) (.int 7) :: termRows.zipIdx.map fun ((_, t), i) => .eq (.var i) t.2
  let mut ok := true
  for k in Term.ctorNames do
    unless (asserts.flatMap (kindsIn ·)).contains k do IO.println s!"smt-check: terms: no row uses {k}"; ok := false
  let script : TreeScript :=
    { datatypes := rowDatatypes, vars := termRows.map (·.2.1), abstract := true, asserts, shows := List.range termRows.length }
  match ← solver.run script with
  | .sat vs =>
    for ((name, t), i) in termRows.zipIdx do
      unless vs.lookup i == some (t.2.denote rowModel) do
        IO.println s!"smt-check: terms, {name}: the solver says {repr (vs.lookup i)}"; ok := false
  | a => IO.println s!"smt-check: terms: {repr a}"; ok := false
  return ok

def bagsAndTables (n : Nat) : Ty → Nat
  | .list _ => 0
  | _ => n

def termsIn {t : TermTable} (xs : List (TmIn t .bool)) : TmsIn .bool t :=
  ⟨xs.map (·.tm), fun _ h => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; exact x.valid⟩

/-- The assertions `body` builds in a table of their own, with the variables `vars`, the first shown. -/
def tableScript (L : Layout T) (vars : List SmtSort) (body : BuildE TermTable.empty (TmsIn .bool)) :
    Except String (Layout T × AnyScript) := do
  let some dts := L.datatypes? T | throw "no datatypes"
  let asserts ← enc body.val
  pure (L, ← Script.ofNodes dts vars false [0] body.tab asserts.val)

/-- The slots of a type: `base`'s, or more where a list literal of `lits` is longer. -/
def listSlots (base : Ty → Nat) (lits : List (Ty × Nat)) (t : Ty) : Nat := max (base t) (longestLit lits t)

def scriptOf (slots : Ty → Nat) {t : Ty} (e : E t) : Except String (Layout T × AnyScript) := do
  let L : Layout T := (LayoutTypes.addTys (fun _ => []) T { count := listSlots slots (e.collect litsV) } (e.collect tysV)).bare
  let some srt := L.sort? t | throw "no sort"
  if h : t.termCoded = true then
    tableScript L [srt] <| .bindE (encode (L := L) (Nat.le_refl 0) e ⟨.nil, nofun⟩ ⟨(), trivial⟩) fun _ c =>
      .ofG ((G.var _ 0).bind fun h1 v => (G.eq v ((c.1.term h).lift h1)).bind fun h2 r =>
        .pure <| termsIn [r, c.2.lift (h1.trans h2)])
  else throw "no term"

def noGlobals {t : Ty} (r : T.GlobalBelow 0 t) : t.den T := (r.2.elim fun k h => Nat.not_lt_zero k h.1).elim

def freshOf (label : Str) : Expr T 0 [.dsl .fresh []] .id :=
  .call (.prim .fresh [] rfl default) (.cons (.var .here) (.cons (.str label) .nil))

def freshScript (step : Nat) (index : Str) : Except String (Layout T × AnyScript) := do
  let L : Layout T := (LayoutTypes.addTys (fun _ => []) T { count := fun _ => 3 } [.id]).bare
  let some srt := L.sort? .id | throw "no sort"
  tableScript L [srt, .int] <| .bindE (.ofG (G.var (L.sort (.dsl .fresh [])) 1)) fun _ source =>
    .bindE (encode (L := L) (Nat.le_refl 0) (freshOf index) ⟨.nil, nofun⟩ (CodeIn.ofTerm (a := .dsl .fresh []) rfl source).single) fun h1 c =>
      .ofG ((G.var _ 0).bind fun h2 v => (G.eq v ((c.1.term rfl).lift h2)).bind fun h3 r =>
        (G.int step).bind fun h4 n => (G.eq (source.lift (by le_chain)) n).bind fun h5 q =>
        .pure <| termsIn [r.lift (h4.trans h5), q, c.2.lift (by le_chain)])

/-- The names and responses' functions of the own requests the service `name`'s layout codes. -/
def ownsOf (s : Steps) (name : String) : Except String (List (String × String)) := do
  let f ← s.service name
  pure (((svcLayout f.lf 2).requests.filterMap fun
    | ⟨_, .own k⟩ => some (k.handle.name, k.site.site.name.global.name)
    | ⟨_, .external _⟩ => none))

def ownKindsCheck (s : Steps) : IO Bool := do
  let mut ok := true
  for (service, want) in [("unsent", [("put_sent", "corpus/steps.put_request")]),
      ("per_send", [("double", "corpus/steps.send_double"), ("increment", "corpus/steps.send_increment")])] do
    let owns ← IO.ofExcept (ownsOf s service)
    unless owns.length == want.length && want.all owns.contains do
      IO.println s!"smt-check: own kinds of {service}: {owns}, want {want}"; ok := false
  return ok

/-- None where the check did not finish in 30 s: its task still runs, so only exiting the process ends it. -/
def reshareCheck (depth : Nat) : IO (Option Bool) := do
  let task := Task.spawn (prio := .dedicated) fun _ => (reshared depth).map fun ⟨t, s⟩ =>
    ((s.written []).printed.scope.defs.size,
      s.asserts.map t.foldsFalse, s.asserts.map (t.denOf rowModel ·.id) == [.bool true])
  let start ← IO.monoMsNow
  while !(← IO.hasFinished task) && (← IO.monoMsNow) - start < 30000 do IO.sleep 10
  unless ← IO.hasFinished task do
    IO.println "smt-check: re-shared chain: did not finish in 30 s (a node read once per use?)"
    return none
  let (defs, constant, valued) ← IO.ofExcept task.get
  if defs != depth + 1 then
    IO.println s!"smt-check: re-shared chain: {defs} definitions, want {depth + 1}"; return some false
  if constant != [false] then
    IO.println "smt-check: re-shared chain: the constant check calls an assertion over a variable false"; return some false
  if !valued then
    IO.println "smt-check: re-shared chain: the assertion does not hold in a model"; return some false
  return some true

def layoutCheck (solver : Solver) : IO Bool := do
  let x := Term.add (.var 0) (.int 1)
  let s : TreeScript := { vars := [.int, .bool], asserts := [.and (.lt x (.int 5)) (.lt (.int 2) x), .not (.var 1)] }
  let want := "(set-option :produce-models true)\n(set-logic ALL)\n(declare-const v0 Int)\n(declare-const v1 Bool)\n" ++
    "(define-fun s0 () Int (+ v0 1))\n(assert (and (< s0 5) (< 2 s0)))\n(assert (not v1))\n(check-sat)\n(get-info :reason-unknown)\n"
  let mut ok := true
  let text := (← IO.ofExcept s.toScript).2.text []
  if text != want then
    IO.println s!"smt-check: layout: printed {repr text}, want {repr want}"; ok := false
  match ← solver.run s with
  | .sat _ => pure ()
  | a => IO.println s!"smt-check: layout: {repr a}, want sat"; ok := false
  return ok

def unknownCheck (solver : Solver) : IO Bool := inTempDir fun _ => do
  let x : Term .int := .var 0
  let hard : TreeScript := { vars := [.int], asserts := [.eq (.mul (.mul x x) x) (.add (.mul x x) (.int 7))] }
  let k ← IO.ofExcept (hard.keyed { solver with resourceLimit := ⟨1, by decide⟩ }.header)
  match ← { solver with resourceLimit := ⟨1, by decide⟩ }.runKeyed k with
  | .solverUnknown .resourceLimit =>
    unless ← (Dir.BuildFile.answer solver.z3.digest (.of k.key)).place.path.pathExists do
      IO.println "smt-check: unknown: the answer was not kept"; return false
  | a => IO.println s!"smt-check: unknown: {repr a}, want unknown"; return false
  match Answer.parse "Segmentation fault\n" [] with
  | .failed _ => return true
  | a => IO.println s!"smt-check: a crash's output read as {repr a}"; return false

/-- z3 gives a string a code point that is no Unicode scalar value where the assertions leave it nothing else: the one
character strictly between U+D7FF and U+E000 is a surrogate, which no Lean string holds. -/
def surrogateCheck (solver : Solver) : IO Bool := do
  let x : Term .str := .var 0
  let script : TreeScript := { vars := [.str], shows := [0], asserts := [.eq (.len x) (.int 1),
    .slt (.str ⟨String.singleton (Char.ofNat 0xD7FF), by decide⟩) x,
    .slt x (.str ⟨String.singleton (Char.ofNat 0xE000), by decide⟩)] }
  match ← solver.run script with
  | .satNoLeanValue => return true
  | a => IO.println s!"smt-check: surrogate: {repr a}, want a model with no Lean value"; return false

/-- A solver at `dir / name` whose z3 runs `script`: a copy of the official z3 passes the hash check and is then
overwritten, as only a file changed after the check stands in for another program. -/
def standIn (solver : Solver) (dir : System.FilePath) (name script : String) : IO Solver := do
  let path := dir / name
  IO.FS.writeBinFile path (← IO.FS.readBinFile solver.z3.path)
  let z3 ← Z3.verified path.toString
  IO.FS.writeFile path script
  IO.setAccessRights path { user := { read := true, write := true, execution := true } }
  return { solver with z3 }

/-- The question whether `g` can hold of a string. -/
def ofString (header : List String) {t : TermTable} (g : TmIn t .bool) : Request :=
  let σ : {σ : Sorts // σ = .of [] [.str]} := ⟨_, rfl⟩
  .of (σ := σ) header (Thunk.mk fun _ => Context.of (.start _ t) [] [] nofun nofun)
    ⟨[], [.str], [.str], .of t ⟨[], [g.tm], fun _ h => List.mem_singleton.1 h ▸ g.valid⟩⟩ [] _ (.refl t) ⟨rfl, rfl, rfl⟩

/-- Asks in stages, and counts the scripts. -/
def askCounting (solver : Solver) (r : Request) : IO (Answer × Nat) :=
  (askStages (m := StateT Nat IO) (fun k => do modify (· + 1); solver.runKeyed k) r).run 0

/-- z3 first chooses the lengths itself, so it says that the empty string may be as long as three. -/
def emptyAndLong (header : List String) : Request :=
  let s := G.var (t := .empty) .str 0
  let empty := G.str (t := s.tab) default
  let isEmpty := G.eq (s.val.lift empty.le) empty.val
  let len := G.len (s.val.lift (empty.le.trans isEmpty.le))
  let three := G.int (t := len.tab) 3
  let long := G.eq (len.val.lift three.le) three.val
  ofString header (G.and (isEmpty.val.lift (len.le.trans (three.le.trans long.le))) long.val).val

/-- Output that does not read as an answer ends the question at its first script, and an unknown whose reason depends on the
machine is not kept. -/
def failClosedCheck (solver : Solver) : IO Bool := inTempDir fun dir => do
  let printing (name reply : String) := standIn solver dir name s!"#!/bin/sh\nprintf '{reply}'\n"
  let mut ok := true
  match ← askCounting (← printing "crashed" "Segmentation fault\\n") (emptyAndLong solver.header) with
  | (.failed _, 1) => pure ()
  | (a, n) => IO.println s!"smt-check: fail closed: a crash came to {repr a} after {n} scripts"; ok := false
  let memout ← printing "memout" "unknown\\n(:reason-unknown \"memout\")\\n"
  let q ← IO.ofExcept (({ vars := [.bool], asserts := [.var 0], shows := [0] } : TreeScript).keyed solver.header)
  match ← memout.runKeyed q with
  | .solverUnknown .other =>
    if ← (Dir.BuildFile.answer memout.z3.digest (.of q.key)).place.path.pathExists then
      IO.println "smt-check: fail closed: an unknown for memout was kept"; ok := false
  | a => IO.println s!"smt-check: fail closed: memout read as {repr a}"; ok := false
  return ok

/-- `Solver.recallStages` gives a question's answer as asking it did, of a question whose first answer has values that do
not hold too. Where an answer file is damaged or missing it gives none, and asking again writes a damaged file anew. -/
def recallCheck (solver : Solver) : IO Bool := inTempDir fun _ => do
  let s := G.var (t := .empty) .str 0
  let empty := G.str (t := s.tab) default
  let isEmpty := G.eq (s.val.lift empty.le) empty.val
  let three := G.int (t := isEmpty.tab) 3
  let no := G.lt three.val three.val
  let ask {t : TermTable} (g : TmIn t .bool) := ofString solver.header g
  let questions := [(ask isEmpty.val, "sat", 1), (ask no.val, "unsat", 1), (emptyAndLong solver.header, "unsat", 2)]
  let cache := Dir.BuildFile.scripts.place.path.withFileName "prove-cache"
  let readBack := solver.recallStages
  let askAsIs := askCounting solver
  let mut ok := true
  for (q, want, scripts) in questions do
    unless (← readBack q).isNone do IO.println s!"smt-check: recall: {want} before it was asked"; ok := false
    let (a, asked) ← askAsIs q
    unless asked == scripts do IO.println s!"smt-check: recall: {want} asked {asked} scripts"; ok := false
    unless (match a with | .sat _ => "sat" | .unsat => "unsat" | _ => "") == want do IO.println s!"smt-check: recall: {want} answered {repr a}"; ok := false
    unless reprStr (← readBack q) == reprStr (some a) do
      IO.println s!"smt-check: recall: {want} read back otherwise"; ok := false
    for (damage, bytes) in [("cut short", "sat".toUTF8), ("not UTF-8", ⟨#[0xFF]⟩)] do
      for file in ← cache.walkDir do
        unless ← file.isDir do IO.FS.writeBinFile file bytes
      unless (← readBack q).isNone do IO.println s!"smt-check: recall: {want} from a file {damage}"; ok := false
      let (again, _) ← askAsIs q
      unless reprStr again == reprStr a && (← readBack q).isSome do
        IO.println s!"smt-check: recall: {want} asked over a file {damage} came to {repr again}"; ok := false
    IO.FS.removeDirAll cache
    unless (← readBack q).isNone do IO.println s!"smt-check: recall: {want} without its file"; ok := false
  return ok

/-- An answer that cannot be replaced, as one that another job reads on Windows, stays and ends no run, and the failed
write leaves no part file. A directory of that name stands in for it: no system renames a file over one. -/
def keepCheck (solver : Solver) : IO Bool := inTempDir fun _ => do
  let q ← IO.ofExcept (({ vars := [.bool], asserts := [.var 0] } : TreeScript).keyed solver.header)
  let path := (Dir.BuildFile.answer solver.z3.digest (.of q.key)).place.path
  IO.FS.createDirAll (path / "held")
  solver.keep q "sat"
  let some dir := path.parent | return false
  let names := (← dir.readDir).map fun e => e.path
  if names == #[path] then return true
  IO.println s!"smt-check: keep: a failed write left {names}"
  return false

/-- On Windows a deleted file keeps its name while another process still holds it, so a script's name is never reused,
even after the script before it was deleted. -/
def scratchCheck : IO Bool := inTempDir fun _ => do
  let first ← Dir.BuildFile.scripts.place.scratch ".smt2" "" pure
  let second ← Dir.BuildFile.scripts.place.scratch ".smt2" "" pure
  if first == second then IO.println s!"smt-check: scratch name {first} was used twice"; return false
  return true

/-- A file whose name fits every platform is written, as the part file it is written through is no longer than its
name, and one whose name or path fits none is refused as too long on every platform, naming the file, before the file
system sees it or a directory is created for it. -/
def writeCheck : IO Bool := inTempDir fun _ => do
  let fits := Dir.generatedFile [String.ofList (List.replicate 250 'a')]
  try fits.write "x"; unless (← IO.FS.readFile fits.path) == "x" do return false
  catch e => IO.println s!"smt-check: writing a file named by 250 characters failed: {e}"; return false
  let d := String.ofList (List.replicate 250 'd')
  let deep := List.replicate 17 d ++ ["x.jsonl"]
  for (what, names) in [("256 characters", [String.ofList (List.replicate 256 'a')]),
      ("100 あ, 300 bytes", [String.ofList (List.replicate 100 'あ')]), ("a path past every platform's limit", deep)] do
    try (Dir.generatedFile names).write "x"; IO.println s!"smt-check: a file named by {what} was written"; return false
    catch e =>
      unless toString e == Dir.pathTooLong ("/".intercalate (Dir.WriteTarget.generated.root.toString :: names)) do
        IO.println s!"smt-check: a file named by {what} failed otherwise than as too long, naming it: {e}"; return false
  if ← (Dir.WriteTarget.generated.root / d).pathExists then
    IO.println "smt-check: a path too long to write had its directories created"; return false
  return true

/-- `WriteTarget.replace` leaves what it is given and nothing else, also where the root is a symbolic link, which stays;
where a file cannot be made, here one below another, it leaves the directory as it was. -/
def replaceCheck : IO Bool := inTempDir fun _ => do
  let root := Dir.WriteTarget.generated.root
  let holds (want : List (String × String)) : IO Bool := do
    let files ← (← root.walkDir).filterM fun p => return !(← p.isDir)
    let found ← files.mapM fun p => return ("/".intercalate (p.components.drop 2), ← IO.FS.readFile p)
    return (found.qsort (·.1 < ·.1)).toList == want
  let mut ok := true
  for linked in [false, true] do
    IO.FS.createDirAll (if linked then "elsewhere/old" else root / "old")
    if linked then
      IO.FS.removeDirAll root
      let _ ← IO.Process.run { cmd := "ln", args := #["-s", "../elsewhere", root.toString] }
    IO.FS.writeFile (root / "old" / "x") "x"
    let failed := (← (Dir.WriteTarget.generated.replace [(["a"], "1"), (["a", "b"], "2")]).toBaseIO) matches .error _
    unless linked || (failed && (← holds [("old/x", "x")])) do
      IO.println "smt-check: replace: a failed write changed the directory"; ok := false
    Dir.WriteTarget.generated.replace [(["s", "a"], "1"), (["s", "b"], "2")]
    unless ← holds [("s/a", "1"), ("s/b", "2")] do IO.println "smt-check: replace left other files"; ok := false
    unless ((← root.symlinkMetadata).type == .symlink) == linked do
      IO.println "smt-check: replace changed a root that is a link"; ok := false
  IO.FS.removeFile root
  IO.FS.writeFile root "mine"
  let refused := (← (Dir.WriteTarget.generated.replace [(["a"], "1")]).toBaseIO) matches .error _
  unless refused && (← IO.FS.readFile root) == "mine" do
    IO.println "smt-check: replace moved a root that is a file"; ok := false
  unless (← ("build/tazuna/staged" : System.FilePath).readDir).isEmpty do
    IO.println "smt-check: replace left files in build"; ok := false
  return ok

/-- The questions of an event step of `name`'s service at 3 slots. -/
def eventQuestions (s : Steps) (name : String) : Except String (List (Option FaultTarget × AnyScript × AnyScript)) := do
  let f ← s.service name
  let L := svcLayout f.lf 3
  let senv ← f.senv L
  let ⟨coded⟩ ← codedOf L f.lf
  stepQuestions f L senv coded (← f.event 0 senv.nT)

def familyQuestions (s : Steps) : Except String (List (String × AnyScript × AnyScript)) := do
  let qs ← eventQuestions s "calm"
  let oqs ← eventQuestions s "open"
  let some (_, bc, bq) := oqs.find? (·.1.isNone) | throw "no bound question"
  let some (_, tc, tq) := qs.find? (·.1 == some (.invariant none "small")) | throw "no question about small"
  pure [("step", tc, tq), ("bound", bc, bq)]

def familyCheck (s : Steps) (solver : Solver) : IO Bool := do
  match familyQuestions s with
  | .error m => IO.println s!"smt-check: question families: {m}"; return false
  | .ok fams =>
    let mut ok := true
    for (name, c, q) in fams do
      for (part, script) in [("context", c), ("question", q)] do
        match ← solver.runScript script with
        | .sat _ => pure ()
        | a => IO.println s!"smt-check: {name} family's {part} is not sat: {repr a}"; ok := false
    return ok

def exprCheck (solver : Solver) : IO Bool := do
  let mut ok := true
  for (slots, list) in [((bagsAndTables 3 : Ty → Nat), cases), ((bagsAndTables 3 : Ty → Nat), listCases),
      ((bagsAndTables 3 : Ty → Nat), eqCases), (reslots, reslotted)] do
    for (name, ⟨t, e⟩) in list do
      match scriptOf slots e with
      | .ok (L, script) =>
        match ← solver.runScript script with
        | .sat vs =>
          let same := match (vs.lookup 0).bind (decodeV L t) with
            | some y => Ty.deq T t y (ExprAt.eval noGlobals e ())
            | none => false
          if !same then
            IO.println s!"smt-check: {name}: the solver's value differs from eval's"; ok := false
        | a => IO.println s!"smt-check: {name}: {repr a}"; ok := false
      | .error m => IO.println s!"smt-check: {name}: {m}"; ok := false
  return ok

def overflowCheck (solver : Solver) : IO Bool := do
  let mut ok := true
  for (slots, list) in [((bagsAndTables 1 : Ty → Nat), overflows), (reslots, reslotOverflows)] do
    for (name, ⟨_, e⟩) in list do
      match scriptOf slots e with
      | .ok (_, script) =>
        match ← solver.runScript script with
        | .unsat => pure ()
        | a => IO.println s!"smt-check: {name}: not unsat: {repr a}"; ok := false
      | .error m => IO.println s!"smt-check: {name}: {m}"; ok := false
  return ok

def freshCheck (solver : Solver) : IO Bool := do
  let mut ok := true
  for (step, index) in [(0, str! ""), (5, str! "order"), (2, str! "a b"), (40, str! "\"")] do
    match freshScript step index with
    | .ok (L, script) =>
      match ← solver.runScript script with
      | .sat vs =>
        let back := ((vs.lookup 0).bind (decodeV (T := T) L .id)).bind (embedV L .id)
        if back.map (·.toTerm.print) != (embedV L .id ((freshOf index).eval noGlobals (step, ()))).map (·.toTerm.print) then
          IO.println s!"smt-check: fresh({step}, {index}): the solver's id differs from eval's"; ok := false
      | a => IO.println s!"smt-check: fresh({step}, {index}): {repr a}"; ok := false
    | .error m => IO.println s!"smt-check: fresh({step}, {index}): {m}"; ok := false
  return ok

def falseCheck (solver : Solver) : IO Bool := do
  match ← solver.run { asserts := [.bool false] } with
  | .unsat => return true
  | a => IO.println s!"smt-check: false is not unsat: {repr a}"; return false

def checks (s : Steps) : List (Solver → IO Bool) :=
  [termCheck, layoutCheck, unknownCheck, surrogateCheck, failClosedCheck, falseCheck, exprCheck, overflowCheck, freshCheck, familyCheck s,
   fun _ => ownKindsCheck s, recallCheck, keepCheck, fun _ => scratchCheck, fun _ => writeCheck, fun _ => replaceCheck]

/-- The answers are checked for the official builds of one Z3 release, so another z3 is never run, here one that
prints that release's version. -/
def otherBuildCheck : IO Bool := IO.FS.withTempDir fun dir => do
  let path := dir / "z3"
  IO.FS.writeFile path s!"#!/bin/sh\necho 'Z3 version {z3Version} - 64 bit'\n"
  IO.setAccessRights path { user := { read := true, write := true, execution := true } }
  match ← (Z3.verified path.toString).toBaseIO with
  | .ok _ => IO.println "smt-check: a z3 that is no official build was accepted"; return false
  | .error e =>
    if (toString e).contains s!"not an official Z3 {z3Version} build" then return true
    IO.println s!"smt-check: a z3 that is no official build was refused without saying so: {e}"
    return false

/-- A z3 that hangs on a question ends the run at the safety net; the net is shortened here, since a test cannot wait
ten minutes. A solver of its own, since the net stops every later question of the solver it trips. -/
def hangCheck (solver : Solver) : IO Bool := IO.FS.withTempDir fun dir => do
  let hung ← standIn { solver with stopped := ← IO.mkRef false, running := ← IO.mkRef 0 } dir "z3"
    "#!/bin/sh\nexec sleep 600\n"
  match ← ({ hung with timeoutMs := 200 } : Solver).runText "(check-sat)" |>.toBaseIO with
  | .ok _ => IO.println "smt-check: a z3 that hangs on a question answered"; return false
  | .error e =>
    if (toString e).contains "safety net" then return true
    IO.println s!"smt-check: a z3 that hangs on a question stopped without naming the safety net: {e}"
    return false

def check (s : Steps) (z3 : String) : IO Bool := do
  let solver ← Solver.new (← Z3.verified z3)
  let mut ok := (← otherBuildCheck) && (← hangCheck solver)
  for c in checks s do
    unless ← c solver do ok := false
  let some reshared ← reshareCheck 40 | IO.Process.exit 1
  return ok && reshared

def readSteps (path : System.FilePath) : IO Steps := do
  IO.ofExcept ((Steps.read (← IO.FS.readFile path)).mapError fun m => s!"smt-check: the step fixtures: {m}")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--sizes", steps] => sizes (← readSteps steps) none
  | ["--sizes", steps, budget] => sizes (← readSteps steps) (some budget)
  | [z3, steps] => let s ← readSteps steps; inTempDir fun _ => return if ← check s z3 then 0 else 1
  | _ =>
    IO.eprintln "usage: smt-check <z3 executable> <step fixtures' IR> | smt-check --sizes <step fixtures' IR> [budget file]"
    return 3
