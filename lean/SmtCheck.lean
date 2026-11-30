import Tazuna.Smt.Step
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.Bounds
import Tazuna.Smt.Solver
import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Commute
import Tazuna.Smt.CommuteOrders
import Tazuna.Smt.Unroll
import Tazuna.Semantics.StepExamples
import Tazuna.Cli.Prove
import Tazuna.Cli.Search

-- Test scaffolding: a value the model leaves out reads as a default that the checks then reject.
set_option linter.tazuna.silentDefault false

/-! Checks what the theorems leave to the solver and to code no theorem covers. The theorems prove the encodings
against `Term.denote`, so a case that compares a model's terms with `eval` or `step` restates a theorem; those were
dropped (run-log 75a). What stays, by class:
- Not proved, the solver: z3 reads every kind of term as `Term.denote` does (`termCheck`), reads the printed text
  (`layoutCheck`), and its answers read back: values of every type (the expression cases), an unknown with its
  reason, a crash as failed (`unknownCheck`), `false` as unsat.
- Not proved, the engine: `encode` accepts each construct, so a spec using it is not refused (the expression cases,
  `fresh`); the layout pairs an own kind with the site that sends it (`ownKindsCheck`, `perSendCheck`); a direct key
  names every input (`directCheck`).
- Non-vacuity: each question family's context and question are sat (`familyCheck`), and a collection past its slots
  is unsat (the overflow cases), so a sort with no value or a condition no model meets would show.
- Sizes: `--sizes` measures the step scripts against lean/sizes-budget.txt, and `reshareCheck` guards a chain that
  is exponential when shared terms are compared as trees.
Usage: smt-check <z3 executable> | smt-check --sizes [budget file]. -/

open Tazuna Tazuna.Ir Tazuna.Smt

abbrev E (t : Ty) := Expr [] [] t

/-- The records `apply` sees. -/
def recsE {Γ : List Ty} {r : Ty} (x : Expr [] Γ (Ty.applyCtx r)) : Expr [] Γ r := .field (ft := r) "records" 0 (by simp) x

def optI : Ty := Ty.option .int
/-- A record with two variants that share an Int field `id` at index 0. -/
def shape : Ty := .adt 8 [] [[.int, .str], [.int]]

/-- A tuple of ten Ints. A value holding it twice is one z3 prints with a `let` unless its header says otherwise. -/
def ten : Ty := .tuple [.int, .int, .int, .int, .int, .int, .int, .int, .int, .int]
def tenE : E ten := .tuple (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) (.cons (.int 4) (.cons (.int 5)
  (.cons (.int 6) (.cons (.int 7) (.cons (.int 8) (.cons (.int 9) (.cons (.int 10) .nil))))))))))
def tru : E Ty.bool := .bool true
def some5 : E optI := .ctor (vs := [[.int], []]) ⟨0, by decide⟩ (.cons (.int 5) .nil)
def none' : E optI := .ctor (vs := [[.int], []]) ⟨1, by decide⟩ .nil

/-- `case o { Some(x) if x > 3 -> x * 2  Some(x) -> x  None -> 0 }` -/
def guarded (o : E optI) : E .int :=
  .case o
    (.guarded (.ctor (vs := [[.int], []]) ⟨0, by decide⟩ (.cons .bind .nil)) (.bin .gt (.var .here) (.int 3))
      (.bin .mul (.var .here) (.int 2))
      (.cons (.ctor (vs := [[.int], []]) ⟨0, by decide⟩ (.cons .bind .nil)) (.var .here)
        (.cons (.ctor (vs := [[.int], []]) ⟨1, by decide⟩ .nil) (.int 0) .nil)))
    ⟨10, rfl⟩

def circle : E shape := .ctor ⟨1, by decide⟩ (.cons (.int 7) .nil)
def square : E shape := .ctor ⟨0, by decide⟩ (.cons (.int 3) (.cons (.str (str! "sq")) .nil))

/-- `bag.from_list([1, 2, 2])` -/
def b3 : E (.bag .int) :=
  .call (.prim .bagFromList [.int] rfl) (.cons (.list (.cons (.int 1) (.cons (.int 2) (.cons (.int 2) .nil)))) .nil)
def bagOp (p : Prim) (r : Ty) (h : p.ok [.int] = true) (hty : p.ty.inst [.int] = .fn [.bag .int, .fn [.int] Ty.bool] r)
    (b : E (.bag .int)) (body : Expr [] [.int] Ty.bool) : E r :=
  .call (hty ▸ (Expr.prim p [.int] h : E (p.ty.inst [.int])) : E (.fn [.bag .int, .fn [.int] Ty.bool] r))
    (.cons b (.cons (Expr.lam (ps := [.int]) body) .nil))
def bagSum (b : E (.bag .int)) (body : Expr [] [.int] .int) : E .int :=
  .call (.prim .bagSum [.int] rfl) (.cons b (.cons (.lam body) .nil))
def bagMap (b : E (.bag .int)) (r : Ty) (h : Prim.bagMap.ok [.int, r] = true) (body : Expr [] [.int] r) : E (.bag r) :=
  .call (.prim .bagMap [.int, r] h) (.cons b (.cons (.lam body) .nil))
def bagContains (t : Ty) (h : Prim.bagContains.ok [t] = true) (b : E (.bag t)) (x : E t) : E Ty.bool :=
  .call (.prim .bagContains [t] h) (.cons b (.cons x .nil))
def bagSize (t : Ty) (h : Prim.bagSize.ok [t] = true) (b : E (.bag t)) : E .int := .call (.prim .bagSize [t] h) (.cons b .nil)
def minBy (b : E (.bag .int)) (body : Expr [] [.int] .int) : E (Ty.result .int Ty.pickError) :=
  .call (.prim .bagMinBy [.int] rfl) (.cons b (.cons (.lam body) .nil))
def maxBy (b : E (.bag .int)) (body : Expr [] [.int] .int) : E (Ty.result .int Ty.pickError) :=
  .call (.prim .bagMaxBy [.int] rfl) (.cons b (.cons (.lam body) .nil))
def b0 : E (.bag .int) := .call (.prim .bagFromList [.int] rfl) (.cons (.list .nil) .nil)
def bagOf (xs : List Int) : E (.bag .int) :=
  .call (.prim .bagFromList [.int] rfl) (.cons (.list (xs.foldr (fun x r => .cons (.int x) r) .nil)) .nil)
def isTwo : Expr [] [.int] Ty.bool := .bin (.eq rfl) (.var .here) (.int 2)
def bigger : Expr [] [.int] Ty.bool := .bin .gt (.var .here) (.int 1)
/-- `table.from_list([#(1, str! "a"), #(1, str! "c")])`: the last pair for key 1 wins. -/
def t2 : E (.table .int .str) :=
  let pair (k : Int) (v : Str) : Expr [] [] (.tuple [.int, .str]) := .tuple (.cons (.int k) (.cons (.str v) .nil))
  .call (.prim .tableFromList [.int, .str] rfl)
    (.cons (.list (.cons (pair 1 (str! "a")) (.cons (pair 1 (str! "c")) .nil))) .nil)
def tableAnyV (t : E (.table .int .str)) (v : Str) : E Ty.bool :=
  .call (.prim .tableAny [.int, .str] rfl)
    (.cons t (.cons (.lam (.bin (.eq rfl) (.var (.there .here)) (.str v))) .nil))
def tableSize (t : E (.table .int .str)) : E .int := .call (.prim .tableSize [.int, .str] rfl) (.cons t .nil)

/-- `n` inserts into a new table, cycling through three keys, so the table stays within its three slots. As trees,
the terms would grow about seventyfold per insert; shared, the script grows by one definition per insert. -/
def inserts : Nat → E (.table .int .str)
  | 0 => .call (.prim .tableNew [.int, .str] rfl) .nil
  | n + 1 => .call (.prim .tableInsert [.int, .str] rfl)
    (.cons (inserts n) (.cons (.int (n % 3)) (.cons (.str (Str.of? s!"v{n}").get!) .nil)))
/-- `let x = 1; let x = x + x; ...`, `n` times: a tree of `2 ^ n` leaves, a script of `n` definitions. -/
def doubling : Nat → (Γ : List Ty) → Expr [] Γ .int
  | 0, _ => .int 1
  | n + 1, Γ => .let_ (doubling n Γ) (.bin .add (.var .here) (.var .here))

def tableKeys (t : E (.table .int .str)) : E (.bag .int) := .call (.prim .tableKeys [.int, .str] rfl) (.cons t .nil)
def tableValues (t : E (.table .int .str)) : E (.bag .str) := .call (.prim .tableValues [.int, .str] rfl) (.cons t .nil)
/-- `table.map(t, fn(k, v) { v <> "!" })` -/
def tableBang (t : E (.table .int .str)) : E (.table .int .str) :=
  .call (.prim .tableMap [.int, .str, .str] rfl)
    (.cons t (.cons (.lam (.bin .concat (.var (.there .here)) (.str (str! "!")))) .nil))
/-- `bag.from_list([1, 5])` -/
def b2 : E (.bag .int) :=
  .call (.prim .bagFromList [.int] rfl) (.cons (.list (.cons (.int 1) (.cons (.int 5) .nil))) .nil)

def tableOf (kvs : List (Int × Str)) : E (.table .int .str) :=
  let pair (k : Int) (v : Str) : Expr [] [] (.tuple [.int, .str]) := .tuple (.cons (.int k) (.cons (.str v) .nil))
  .call (.prim .tableFromList [.int, .str] rfl) (.cons (.list (kvs.foldr (fun (k, v) r => .cons (pair k v) r) .nil)) .nil)
def tableGet (t : E (.table .int .str)) (k : Int) : E (Ty.option .str) :=
  .call (.prim .tableGet [.int, .str] rfl) (.cons t (.cons (.int k) .nil))
/-- `use v <- ref(t, k, "no")` continuing with `Ok(v)`. -/
def refOk (t : E (.table .int .str)) (k : Int) : E (Ty.result .str .str) :=
  .call (.prim .tableLookup [.int, .str, .str, .str] rfl) (.cons t (.cons (.int k) (.cons (.str (str! "no"))
    (.cons (.lam (.ctor (vs := [[.str], [.str]]) ⟨0, by decide⟩ (.cons (.var .here) .nil))) .nil))))

/-- `case o { Some(x) -> [x, x + 1]  None -> [] }`: branches of different lengths share the list's two slots. -/
def twoOrNone (o : E optI) : E (.list .int) :=
  .case o
    (.cons (.ctor (vs := [[.int], []]) ⟨0, by decide⟩ (.cons .bind .nil))
      (.list (.cons (.var .here) (.cons (.bin .add (.var .here) (.int 1)) .nil)))
      (.cons (.ctor (vs := [[.int], []]) ⟨1, by decide⟩ .nil) (.list .nil) .nil))
    ⟨10, rfl⟩

/-- `Ok(twoOrNone(o))`: a list inside a constructor, as a command's `decide` returns its events. -/
def okList (o : E optI) : E (Ty.result (.list .int) .str) :=
  .ctor (vs := [[.list .int], [.str]]) ⟨0, by decide⟩ (.cons (twoOrNone o) .nil)

/-- `table.from_list` of pairs a case chooses, so free slots of the list are skipped. -/
def tableOfCase (o : E optI) : E (.table .int .str) :=
  let pair (k : Int) (v : Str) : Expr [] [] (.tuple [.int, .str]) := .tuple (.cons (.int k) (.cons (.str v) .nil))
  .call (.prim .tableFromList [.int, .str] rfl)
    (.cons (.case o
      (.cons (.ctor (vs := [[.int], []]) ⟨0, by decide⟩ (.cons .wild .nil))
        (.list (.cons (pair 1 (str! "a")) (.cons (pair 2 (str! "b")) (.cons (pair 1 (str! "c")) .nil))))
        (.cons (.ctor (vs := [[.int], []]) ⟨1, by decide⟩ .nil) (.list (.cons (pair 4 (str! "d")) .nil)) .nil))
      ⟨10, rfl⟩) .nil)

/-- A record holding a table and an Int. -/
def recT : Ty := .adt prelude.length [] [[.table .int .str, .int]]
def recOf (t : E (.table .int .str)) (n : Int) : E recT := .ctor ⟨0, by decide⟩ (.cons t (.cons (.int n) .nil))
def someBag (b : E (.bag .int)) : E (Ty.option (.bag .int)) := .ctor (vs := [[.bag .int], []]) ⟨0, by decide⟩ (.cons b .nil)
def noBag : E (Ty.option (.bag .int)) := .ctor (vs := [[.bag .int], []]) ⟨1, by decide⟩ .nil

/-- `==` through the fields of records, Options and tuples that hold tables and bags: the slots of two equal values
may hold their entries in another order. -/
def eqCases : List (String × (t : Ty) × E t) :=
  [ ("== on records ignores table order", ⟨Ty.bool, .bin (.eq rfl) (recOf (tableOf [(1, str! "a"), (2, str! "b")]) 3)
      (recOf (tableOf [(2, str! "b"), (1, str! "a")]) 3)⟩),
    ("== on records compares table values", ⟨Ty.bool, .bin (.eq rfl) (recOf (tableOf [(1, str! "a"), (2, str! "b")]) 3)
      (recOf (tableOf [(2, str! "c"), (1, str! "a")]) 3)⟩),
    ("== on records compares other fields", ⟨Ty.bool, .bin (.eq rfl) (recOf (tableOf [(1, str! "a")]) 3)
      (recOf (tableOf [(1, str! "a")]) 4)⟩),
    ("== on Options of bags ignores order", ⟨Ty.bool, .bin (.eq rfl) (someBag b3) (someBag (bagOf [2, 1, 2]))⟩),
    ("!= on Options of bags across variants", ⟨Ty.bool, .bin (.ne rfl) (someBag b3) noBag⟩),
    ("== on None of bags", ⟨Ty.bool, .bin (.eq rfl) noBag noBag⟩),
    ("== on tuples holding bags", ⟨Ty.bool, .bin (.eq rfl) (.tuple (.cons b3 (.cons (.int 1) .nil)))
      (.tuple (.cons (bagOf [2, 2, 1]) (.cons (.int 1) .nil)))⟩),
    ("== on bags of bags", ⟨Ty.bool, .bin (.eq rfl)
      (.call (.prim .bagFromList [.bag .int] rfl) (.cons (.list (.cons b3 (.cons b2 .nil))) .nil))
      (.call (.prim .bagFromList [.bag .int] rfl) (.cons (.list (.cons b2 (.cons (bagOf [2, 1, 2]) .nil))) .nil))⟩) ]

def listCases : List (String × (t : Ty) × E t) :=
  [ ("a list keeps its order", ⟨.list .int, .list (.cons (.int 3) (.cons (.int 1) (.cons (.int 2) .nil)))⟩),
    ("the longer branch of a list case", ⟨.list .int, twoOrNone some5⟩),
    ("the empty branch of a list case", ⟨.list .int, twoOrNone none'⟩),
    ("a list inside a constructor", ⟨Ty.result (.list .int) .str, okList some5⟩),
    ("a bag from a list case", ⟨.bag .int, .call (.prim .bagFromList [.int] rfl) (.cons (twoOrNone some5) .nil)⟩),
    ("a table from the longer list", ⟨.table .int .str, tableOfCase some5⟩),
    ("a table from the shorter list", ⟨.table .int .str, tableOfCase none'⟩) ]

def cases : List (String × (t : Ty) × E t) :=
  [ ("truncating division", ⟨.int, .bin .div (.int (-7)) (.int 2)⟩),
    ("division by a negative", ⟨.int, .bin .div (.int 7) (.int (-2))⟩),
    ("division by zero", ⟨.int, .bin .div (.int 7) (.int 0)⟩),
    ("remainder of a negative", ⟨.int, .bin .mod (.int (-7)) (.int 2)⟩),
    ("remainder by a negative", ⟨.int, .bin .mod (.int 7) (.int (-2))⟩),
    ("remainder by zero", ⟨.int, .bin .mod (.int 7) (.int 0)⟩),
    ("negation", ⟨.int, .neg (.bin .mul (.int 3) (.int 4))⟩),
    ("let", ⟨.int, .let_ (.int 5) (.bin .add (.var .here) (.var .here))⟩),
    ("comparison", ⟨Ty.bool, .bin .and (.bin .lt (.int 1) (.int 2)) (.not (.bin .ge (.int 1) (.int 2)))⟩),
    ("string escapes", ⟨.str, .bin .concat (.str (str! "quote \" backslash \\ ")) (.str (str! "tab\tnewline\né 😀"))⟩),
    ("string equality", ⟨Ty.bool, .bin (.ne rfl) (.str (str! "a")) (.str (str! "b"))⟩),
    ("Bool literal", ⟨Ty.bool, .bin .or (.not tru) tru⟩),
    ("Option constructor", ⟨optI, some5⟩),
    ("== on Options", ⟨Ty.bool, .bin (.eq rfl) some5 none'⟩),
    ("guard taken", ⟨.int, guarded some5⟩),
    ("guard not taken", ⟨.int, guarded (.ctor (vs := [[.int], []]) ⟨0, by decide⟩ (.cons (.int 2) .nil))⟩),
    ("no clause binds", ⟨.int, guarded none'⟩),
    ("shared field of another variant", ⟨.int, .field "id" 0 (fun fs h => by simp at h; rcases h with rfl | rfl <;> rfl) circle⟩),
    ("tuple index", ⟨.str, .index (.tuple (.cons (.int 1) (.cons (.str (str! "a")) .nil))) ⟨1, by decide⟩⟩),
    ("tuple value", ⟨.tuple [.int, Ty.bool], .tuple (.cons (.int 1) (.cons tru .nil))⟩),
    ("a value that repeats a large part", ⟨.tuple [ten, ten], .tuple (.cons tenE (.cons tenE .nil))⟩),
    ("record update", ⟨.adt 9 [] [[.int, .str]],
      .update (.ctor ⟨0, by decide⟩ (.cons (.int 1) (.cons (.str (str! "a")) .nil))) (.keep (.set (.str (str! "b")) .nil))⟩),
    ("lambda call", ⟨.int, .call (.lam (.bin .add (.var .here) (.var (.there .here)))) (.cons (.int 2) (.cons (.int 40) .nil))⟩),
    ("case on a record", ⟨.str, .case square
      (.cons (.ctor (vs := [[.int, .str], [.int]]) ⟨0, by decide⟩ (.cons .wild (.cons .bind .nil))) (.var .here)
        (.cons (.ctor (vs := [[.int, .str], [.int]]) ⟨1, by decide⟩ (.cons .wild .nil)) (.str (str! "circle")) .nil))
      ⟨10, rfl⟩⟩),
    ("length counts code points", ⟨.int, .call (.prim .length [] rfl) (.cons (.str (str! "e\u0301😀a")) .nil)⟩),
    ("require rejects", ⟨Ty.result .int .str, .call (.prim .require [.int, .str] rfl)
      (.cons (.bin .lt (.int 2) (.int 1)) (.cons (.str (str! "no"))
        (.cons (.lam (.ctor (vs := [[.int], [.str]]) ⟨0, by decide⟩ (.cons (.int 1) .nil))) .nil)))⟩),
    ("bag size counts occurrences", ⟨.int, .call (.prim .bagSize [.int] rfl) (.cons b3 .nil)⟩),
    ("bag count", ⟨.int, bagOp .bagCount .int rfl rfl b3 isTwo⟩),
    ("bag filter", ⟨.int, .call (.prim .bagSize [.int] rfl) (.cons (bagOp .bagFilter (.bag .int) rfl rfl b3 bigger) .nil)⟩),
    ("bag any", ⟨Ty.bool, bagOp .bagAny Ty.bool rfl rfl b3 isTwo⟩),
    ("bag sum counts occurrences", ⟨.int, bagSum b3 (.bin .mul (.var .here) (.int 10))⟩),
    ("min by picks the one least key", ⟨Ty.result .int Ty.pickError, minBy b3 (.var .here)⟩),
    ("max by reports a tie", ⟨Ty.result .int Ty.pickError, maxBy b3 (.var .here)⟩),
    ("max by with a negated key", ⟨Ty.result .int Ty.pickError, maxBy b3 (.neg (.var .here))⟩),
    ("min by of an empty bag", ⟨Ty.result .int Ty.pickError, minBy b0 (.var .here)⟩),
    ("bag map keeps occurrences", ⟨.int, bagSum (bagMap b3 .int rfl (.bin .mul (.var .here) (.int 10))) (.var .here)⟩),
    ("bag map transforms items", ⟨Ty.bool, .bin .and (bagContains .int rfl (bagMap b3 .int rfl (.bin .mul (.var .here) (.int 10))) (.int 20))
      (.not (bagContains .int rfl (bagMap b3 .int rfl (.bin .mul (.var .here) (.int 10))) (.int 2)))⟩),
    ("bag contains", ⟨Ty.bool, .bin .and (.call (.prim .bagContains [.int] rfl) (.cons b3 (.cons (.int 2) .nil)))
      (.not (.call (.prim .bagContains [.int] rfl) (.cons b3 (.cons (.int 5) .nil))))⟩),
    ("bag all", ⟨Ty.bool, bagOp .bagAll Ty.bool rfl rfl b3 bigger⟩),
    ("table from list replaces a key", ⟨.int, tableSize t2⟩),
    ("table keeps the last value", ⟨Ty.bool, .bin .and (tableAnyV t2 (str! "c")) (.not (tableAnyV t2 (str! "a")))⟩),
    ("table remove", ⟨.int, tableSize (.call (.prim .tableRemove [.int, .str] rfl) (.cons t2 (.cons (.int 1) .nil)))⟩),
    ("table insert into new", ⟨.int, tableSize (.call (.prim .tableInsert [.int, .str] rfl)
      (.cons (.call (.prim .tableNew [.int, .str] rfl) .nil) (.cons (.int 5) (.cons (.str (str! "x")) .nil))))⟩),
    ("table keys", ⟨Ty.bool, .bin .and (bagContains .int rfl (tableKeys t2) (.int 1)) (.bin (.eq rfl) (bagSize .int rfl (tableKeys t2)) (.int 1))⟩),
    ("table values", ⟨Ty.bool, .bin .and (bagContains .str rfl (tableValues t2) (.str (str! "c"))) (.not (bagContains .str rfl (tableValues t2) (.str (str! "a"))))⟩),
    ("table map keeps keys", ⟨Ty.option .str, tableGet (tableBang t2) 1⟩),
    ("== on bags ignores order", ⟨Ty.bool, .bin (.eq rfl) b3 (bagOf [2, 1, 2])⟩),
    ("== on bags counts occurrences", ⟨Ty.bool, .bin (.eq rfl) b3 (bagOf [1, 1, 2])⟩),
    ("!= on bags of other sizes", ⟨Ty.bool, .bin (.ne rfl) b3 (bagOf [1, 2])⟩),
    ("bag map equals its image", ⟨Ty.bool, .bin (.eq rfl) (bagMap b3 .int rfl (.bin .mul (.var .here) (.int 10))) (bagOf [20, 10, 20])⟩),
    ("== on tables", ⟨Ty.bool, .bin (.eq rfl) t2 (tableOf [(1, str! "c")])⟩),
    ("== on tables compares values", ⟨Ty.bool, .bin (.eq rfl) t2 (tableOf [(1, str! "a")])⟩),
    ("!= on tables of other sizes", ⟨Ty.bool, .bin (.ne rfl) t2 (tableOf [(1, str! "c"), (2, str! "d")])⟩),
    ("table get finds the key", ⟨Ty.option .str, tableGet t2 1⟩),
    ("table get misses a key", ⟨Ty.option .str, tableGet t2 5⟩),
    ("ref continues with the value", ⟨Ty.result .str .str, refOk t2 1⟩),
    ("ref rejects a missing key", ⟨Ty.result .str .str, refOk t2 5⟩),
    ("twelve inserts share their tables", ⟨Ty.bool, tableAnyV (inserts 12) (str! "v11")⟩),
    ("forty lets share their values", ⟨.int, doubling 40 []⟩),
    ("require passes", ⟨Ty.result .int .str, .call (.prim .require [.int, .str] rfl)
      (.cons (.bin .lt (.int 1) (.int 2)) (.cons (.str (str! "no"))
        (.cons (.lam (.ctor (vs := [[.int], [.str]]) ⟨0, by decide⟩ (.cons (.int 1) .nil))) .nil)))⟩) ]

/-- Slot counts that differ by item type, so maps and keys carry slots into a collection of another count: bags of
Bool get two slots, bags of String four, the rest three. -/
def reslots : Ty → Nat
  | .bag .bool => 2
  | .bag .str => 4
  | _ => 3

def reslotted : List (String × (t : Ty) × E t) :=
  [ ("map into fewer slots", ⟨.int, bagSize Ty.bool rfl (bagMap b2 Ty.bool rfl (.bin .gt (.var .here) (.int 1)))⟩),
    ("map into fewer slots keeps items", ⟨Ty.bool, bagContains Ty.bool rfl (bagMap b2 Ty.bool rfl (.bin .gt (.var .here) (.int 1))) tru⟩),
    ("values into more slots", ⟨Ty.bool, bagContains .str rfl (tableValues t2) (.str (str! "c"))⟩) ]

/-- Mapped items that outgrow the two slots of a bag of Bool. -/
def reslotOverflows : List (String × (t : Ty) × E t) :=
  [ ("map past the target's slots", ⟨.int, bagSize Ty.bool rfl (bagMap b3 Ty.bool rfl (.bin .gt (.var .here) (.int 1)))⟩) ]

/-- Expressions whose collections outgrow their one slot: the condition is false, so the script is unsat. -/
def overflows : List (String × (t : Ty) × E t) :=
  [ ("bag insert past the slots", ⟨.int, .call (.prim .bagSize [.int] rfl)
      (.cons (.call (.prim .bagInsert [.int] rfl) (.cons b3 (.cons (.int 7) .nil))) .nil)⟩),
    ("table insert past the slots", ⟨.int, tableSize (.call (.prim .tableInsert [.int, .str] rfl)
      (.cons (tableOf [(1, str! "a")]) (.cons (.int 3) (.cons (.str (str! "d")) .nil))))⟩) ]

/-- The name of a term's constructor. The match lists every constructor, so a new one fails to build here until it
gets a name, and `termRows` must then hold a row that uses it. -/
def termKind : Term → String
  | .var _ => "var" | .int _ => "int" | .str _ => "str" | .bool _ => "bool" | .not _ => "not" | .and .. => "and"
  | .or .. => "or" | .ite .. => "ite" | .eq .. => "eq" | .lt .. => "lt" | .le .. => "le" | .add .. => "add"
  | .sub .. => "sub" | .mul .. => "mul" | .div .. => "div" | .mod .. => "mod" | .len _ => "len" | .cat .. => "cat"
  | .slt .. => "slt" | .ctor .. => "ctor" | .is .. => "is" | .sel .. => "sel" | .shared .. => "shared"
  | .app .. => "app"

def termKinds : List String :=
  ["var", "int", "str", "bool", "not", "and", "or", "ite", "eq", "lt", "le", "add", "sub", "mul", "div", "mod", "len",
   "cat", "slt", "ctor", "is", "sel", "shared", "app"]

partial def kindsIn (t : Term) : List String :=
  termKind t :: match t with
    | .not a | .len a | .is _ _ a | .sel _ _ _ a | .shared _ a => kindsIn a
    | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b
    | .cat a b | .slt a b => kindsIn a ++ kindsIn b
    | .ite c a b => kindsIn c ++ kindsIn a ++ kindsIn b
    | .ctor _ _ args | .app _ args => args.flatMap kindsIn
    | .var _ | .int _ | .str _ | .bool _ => []

/-- `D0 = A(Int, String) | B`, `D1 = C(D0)`, `D2 = E(Int × 10)`, `D3 = F(D2, D2)`. -/
def rowDatatypes : List Datatype :=
  [⟨[[.int, .str], []]⟩, ⟨[[.dt 0]]⟩, ⟨[List.replicate 10 .int]⟩, ⟨[[.dt 2, .dt 2]]⟩]

def tenT : Term := .ctor 2 0 ((List.range 10).map fun i => .int (i + 1 : Nat))

/-- The code point at the top of the SMT-LIB string domain. -/
def topStr : Str := (Str.of? (String.singleton (Char.ofNat 0x2FFFF))).get!

/-- One row per operator and per sort, with arguments where the solver and `Term.denote` could part: negative
operands of Euclidean `div` and `mod`, characters above U+FFFF, escapes, the code point order of `str.<`, a datatype
numbered apart from its index (the script declares only the datatypes it reads, by first use), a value the solver
prints with a `let`. Division by zero and a selector on another constructor are left to the model (`Model.divZero`,
`Model.selOther`), so no row asks for them. The function `u0` is pinned at 1 to 7, as `rowModel` reads it. -/
def termRows : List (String × Srt × Term) :=
  let A (n : Int) (s : String) : Term := .ctor 0 0 [.int n, .str (Str.of? s).get!]
  [ ("a negative literal", .int, .int (-3)),
    ("add, sub, mul", .int, .mul (.sub (.int 2) (.int 9)) (.add (.int (-3)) (.int 1))),
    ("div of a negative is Euclidean", .int, .div (.int (-7)) (.int 2)),
    ("div by a negative", .int, .div (.int 7) (.int (-2))),
    ("div of a negative by a negative", .int, .div (.int (-7)) (.int (-2))),
    ("mod of a negative is never negative", .int, .mod (.int (-7)) (.int 2)),
    ("mod by a negative", .int, .mod (.int 7) (.int (-2))),
    ("lt and le at equal values", .bool, .and (.le (.int 2) (.int 2)) (.not (.lt (.int 2) (.int 2)))),
    ("or, ite", .bool, .or (.bool false) (.ite (.bool false) (.bool false) (.bool true))),
    ("escapes and characters above U+FFFF", .str,
      .cat (.str (str! "quote \" backslash \\ tab\tnewline\n")) (.cat (.str (str! "é 😀 ")) (.str topStr))),
    ("len counts code points", .int, .add (.len (.str (str! "e\u0301😀a"))) (.len (.str topStr))),
    ("str.< orders code points", .bool, .and (.slt (.str (str! "\uFFFF")) (.str (str! "😀")))
      (.and (.slt (.str (str! "ab")) (.str (str! "abc"))) (.not (.slt (.str (str! "b")) (.str (str! "a")))))),
    ("eq on strings and on datatypes", .bool, .and (.not (.eq (.str (str! "a")) (.str (str! "b"))))
      (.and (.eq (A 1 "x") (A 1 "x")) (.not (.eq (A 1 "x") (A 1 "y"))))),
    ("a field of a nested constructor, negative", .dt 1, .ctor 1 0 [A (-3) "x"]),
    ("a constructor without fields", .dt 0, .ctor 0 1 []),
    ("is and sel", .int, .ite (.is 0 1 (A 4 "x")) (.int 0) (.sel 0 0 0 (A 4 "x"))),
    ("a datatype numbered apart from its index", .dt 3, .ctor 3 0 [tenT, tenT]),
    ("a shared term", .int, .add (Term.add (.int 20) (.int 1)).share (Term.add (.int 20) (.int 1)).share),
    ("an uninterpreted function", .int, .add (.app 0 [.int 1]) (.int 1)) ]

def rowModel : Model := { modelOf [] with funs := fun _ _ => 7 }

/-- One script asserts `v<i>` equal to row `i`'s term, so the solver's answer lists a value per row: each is the one
`Term.denote` gives, and the script uses every kind of term. -/
def termCheck (solver : Solver) : IO Bool := do
  let asserts := .eq (.app 0 [.int 1]) (.int 7) :: termRows.zipIdx.map fun ((_, _, t), i) => .eq (.var i) t
  let mut ok := true
  for k in termKinds do
    unless (asserts.flatMap kindsIn).contains k do IO.println s!"smt-check: terms: no row uses {k}"; ok := false
  let script : Script :=
    { datatypes := rowDatatypes, vars := termRows.map (·.2.1), funs := [1], asserts, shows := List.range termRows.length }
  match ← solver.run script with
  | .sat vs =>
    for ((name, _, t), i) in termRows.zipIdx do
      unless vs.lookup i == some (t.denote rowModel) do
        IO.println s!"smt-check: terms, {name}: the solver says {repr (vs.lookup i)}"; ok := false
  | a => IO.println s!"smt-check: terms: {repr a}"; ok := false
  return ok

/-- `n` slots for every bag and table type, and none beyond its literals for a list: a fixture's lists are built
only by literals. -/
def bagsAndTables (n : Nat) : Ty → Nat
  | .list _ => 0
  | _ => n

/-- The script asking for a variable equal to the expression under its condition. Every collection gets at least its
longest literal's slots. -/
def scriptOf (slots : Ty → Nat) {t : Ty} (e : E t) : Except String (Layout × Script) := do
  let L := Layout.addTys (listSlots slots (Tazuna.Smt.Expr.lits e)) {} (Tazuna.Smt.Expr.tys e)
  match encode L (G := []) () e (), L.srt? t, L.datatypes? with
  | .ok (code, cond), some srt, some dts =>
    let some term := Code.term? t code | throw "no term"
    pure (L, { datatypes := dts, vars := [srt], asserts := [.eq (.var 0) term, cond], shows := [0] })
  | .error r, _, _ => throw s!"no encoding: {repr r}"
  | _, _, _ => throw "no sort"

/-- `fresh(source, index)`, with the source a variable the script fixes, as a step fixes its counter. -/
def freshOf (index : Int) : Expr [] [.dsl .fresh []] .id :=
  .call (.prim .fresh [] rfl) (.cons (.var .here) (.cons (.int index) .nil))

def freshScript (step : Nat) (index : Int) : Except String (Layout × Script) := do
  let L := Layout.addTys (fun _ => 3) {} [.id]
  match encode L (G := []) () (freshOf index) (Term.var 1, ()), L.srt? .id, L.datatypes? with
  | .ok (code, cond), some srt, some dts =>
    pure (L, { datatypes := dts, vars := [srt, .int], asserts := [.eq (.var 0) code, .eq (.var 1) (.int step), cond],
               shows := [0] })
  | .error r, _, _ => throw s!"no encoding: {repr r}"
  | _, _, _ => throw "no sort"

/-! Services and step scripts. They were the fixtures of per-step cases that compared a model's outcome terms with
`step`; those cases restated `step_encode` and are gone. What stays is what the sizes rows measure, the family check
asks and the layout checks read. The query service `s`: records a table of Int to Int, and the query `get` takes a
key from the caller "alice", accepts a positive key, and answers `table.get(ctx.records, key)`. -/

/-- What the layout builder reads of a kept function's source. -/
def funParts {t : Ty} (f : Fun t) : ProgramParts :=
  ⟨Tazuna.Ir.Expr.sites f.defs f.body, Tazuna.Ir.Expr.handles f.body, Tazuna.Smt.Expr.tys f.body,
    Tazuna.Smt.Expr.lits f.body⟩

def effParts {ps : List Ty} {r : Ty} (f : EffectFun ps r) : ProgramParts :=
  ⟨Tazuna.Ir.Expr.sites f.defs f.body, Tazuna.Ir.Expr.handles f.body, Tazuna.Smt.Expr.tys f.body,
    Tazuna.Smt.Expr.lits f.body⟩

def joinParts (ps : List ProgramParts) : ProgramParts :=
  ⟨ps.flatMap (·.sites), ps.flatMap (·.handles), ps.flatMap (·.tys), ps.flatMap (·.lits)⟩

/-- The sources of every function a service keeps, which stand for its program: a case has no loaded program. -/
def svcParts (v : ServiceV) : ProgramParts :=
  joinParts ([funParts v.apply, funParts v.invariants] ++ v.subscribes.map (funParts ·.wrap) ++
    v.commands.flatMap (fun c => [funParts c.accepts, funParts c.decide, funParts c.ensures]) ++
    v.queries.flatMap (fun q => [funParts q.accepts, funParts q.resolve]) ++
    v.machines.flatMap (fun m => [funParts m.instances, funParts m.on] ++ m.timer.toList.map (funParts ·.due) ++
      [effParts m.effect, funParts m.invariants]) ++
    v.reactions.map (effParts ·.react))

/-- The listed origins `[Outside("alice"), Own]` as a spec writes them. -/
def aliceOwnE {G Γ : List Ty} : Expr G Γ (.list (Ty.origin .str)) :=
  .list (.cons (.ctor (i := 12) (args := [.str]) ⟨0, by decide⟩ (.cons (.str (str! "alice")) .nil))
    (.cons (.ctor (i := 12) (args := [.str]) ⟨1, by decide⟩ .nil) .nil))

/-- The layout `prove` builds for the service (`Layout.ofParts`), with `slots` for every bag and table; `extra` is
program code the case writes as terms rather than as the service's functions. -/
def svcLayout (v : ServiceV) (slots : Nat) (extra : ProgramParts := ⟨[], [], [], []⟩) : Layout :=
  Layout.ofParts (joinParts [svcParts v, extra]) v ⟨[], slots, 1⟩

/-- A site as program code: the site, the type of every node of its source and its list literals. -/
def siteParts {Γ : List Ty} {t : Ty} (s : Site Γ t) : ProgramParts :=
  ⟨[⟨Γ, t, s⟩], Tazuna.Ir.Expr.handles s.body, Tazuna.Smt.Expr.tys s.body, Tazuna.Smt.Expr.lits s.body⟩

def recordsT : Ty := .table .int .int
def qctxT : Ty := Ty.queryCtx recordsT .int .str

/-- A step's terms through `encodeStep`, the encoding `step_encode` proves, for the input of the kind `k` built at the
layout's pending table size. -/
def stepOf (k : StepKind) (L : Layout) (P : List AnySite) (v : ServiceV) (S : SymState v)
    (inp : (slots : Nat) → Except String (SymInput v (shapes v) slots)) : Except String (EncodedStep v k) := do
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let senv ← enc (ServiceEnv.of L v (shapes v))
  let i ← inp senv.nT
  if h : i.stepKind = k then return h ▸ (← enc (encodeStep L prelude P v senv S i))
  else throw "the input is of another kind"

/-- The answer at the `k`-th pending shape and the `j`-th pending slot. -/
def answerAt {v : ServiceV} {shs : List (PendingShape v.event)} (k j : Nat) (to value : Term) (slots : Nat) :
    Except String (SymInput v shs slots) :=
  if hk : k < shs.length then
    if hj : j < slots then pure (.answer ⟨k, hk⟩ ⟨j, hj⟩ to value) else throw s!"no pending slot {j}"
  else throw s!"no pending shape {k}"

def acceptsE : E (.fn [.int] Ty.rules) :=
  .lam (.list (.cons (.tuple (.cons (.str (str! "positive")) (.cons (.bin .gt (.var .here) (.int 0)) .nil))) .nil))

def resolveE : E (.fn [qctxT] (Ty.option .int)) :=
  .lam (.call (.prim .tableGet [.int, .int] rfl)
    (.cons (.field (ft := recordsT) "records" 0 (by simp) (.var .here))
      (.cons (.field (ft := .int) "input" 1 (by simp) (.var .here)) .nil)))

def getQ : QueryV recordsT .str :=
  { name := "get", input := .int, output := Ty.option .int, callers := [Step.outside (c := .str) (str! "alice"), Step.own],
    accepts := .closed acceptsE, resolve := .closed resolveE }

def querySvc : ServiceV :=
  { name := "s", records := recordsT, event := .int, caller := .str, init := Builtin.tableEmpty,
    apply := .closed (.lam (recsE (.var .here))), subscribes := [], declares := [], commands := [], queries := [getQ],
    sources := [],
    machines := [], reactions := [], invariants := .closed (.lam (.list .nil)), responses := [], cascade := 0,
    scenarios := [], declared := [] }

/-! The event service `e`: the subscription's value is a key and a value, the records insert it, and the invariant
`small` holds while the table has fewer than three keys. -/

def evT : Ty := .tuple [.int, .int]


def wrapE : E (.fn [evT] evT) := .lam (.var .here)

def applyE : E (.fn [Ty.applyCtx recordsT, evT] recordsT) :=
  .lam (.call (.prim .tableInsert [.int, .int] rfl)
    (.cons (recsE (.var .here)) (.cons (.index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩)
      (.cons (.index (ts := [.int, .int]) (.var (.there .here)) ⟨1, by decide⟩) .nil))))

def invariantsE : E (.fn [recordsT] Ty.rules) :=
  .lam (.list (.cons (.tuple (.cons (.str (str! "small"))
    (.cons (.bin .lt (.call (.prim .tableSize [.int, .int] rfl) (.cons (.var .here) .nil)) (.int 3)) .nil))) .nil))

def eventSvc : ServiceV :=
  { name := "e", records := recordsT, event := evT, caller := .str, init := Builtin.tableEmpty,
    apply := .closed applyE,
    subscribes := [⟨⟨"set", evT, .closed wrapE⟩, some "x"⟩], declares := [], commands := [],
    queries := [], sources := [], machines := [], reactions := [],
    invariants := .closed invariantsE, responses := [], cascade := 0,
    scenarios := [], declared := [] }

def eventI : Fin eventSvc.subscribes.length := ⟨0, by decide⟩

/-- An event step's terms through `encodeStep`. -/
def eventTerms (L : Layout) (P : List AnySite) (v : ServiceV) (i : Fin v.subscribes.length) (S : SymState v)
    (value : Term) : Except String (EventOut v × EncodedStep v .event) := do
  let t ← stepOf .event L P v S (fun _ => pure (.event i value))
  let .event o := t.out
  pure (o, t)

/-! The service `em`: `e` with a machine `calm` whose instances are the records' keys; an instance in state 0 enters
1 on any event, and its invariant `calm` holds below state 1. -/

def evCtxT : Ty := Ty.machineCtx .int .int recordsT

def evOnE : Expr [] [] (.fn [evCtxT, evT] (Ty.next .int)) :=
  let st : Expr [] [evCtxT, evT] .int := .field (ft := .int) "state" 1 (by simp) (.var .here)
  .lam (.case (.bin (.eq rfl) st (.int 0))
    (.cons (.bool true) (.ctor (vs := [[], [.int]]) ⟨1, by decide⟩ (.cons (.int 1) .nil))
      (.cons (.bool false) (.ctor (vs := [[], [.int]]) ⟨0, by decide⟩ .nil) .nil)) ⟨4, rfl⟩)

def evInvE : Expr [] [] (.fn [evCtxT] Ty.rules) :=
  let st : Expr [] [evCtxT] .int := .field (ft := .int) "state" 1 (by simp) (.var .here)
  .lam (.list (.cons (.tuple (.cons (.str (str! "calm")) (.cons (.bin .lt st (.int 1)) .nil))) .nil))

def evM : MachineV recordsT evT :=
  { name := "calm", key := .int, state := .int,
    instances := .closed (.lam (.call (.prim .tableKeys [.int, .int] rfl) (.cons (.var .here) .nil))),
    initial := (0 : Int), on := .closed evOnE,
    timer := some ⟨.closed (.lam (.ctor (vs := [[Ty.timer .int], []]) ⟨1, by decide⟩ .nil)), .lateByAtMost 0⟩,
    effect := .closed (.lam (.ctor (vs := [[Ty.dsl .effect [evT]], []]) ⟨1, by decide⟩ .nil)),
    invariants := .closed evInvE }

def evMSvc : ServiceV := { eventSvc with name := "em", machines := [evM] }

def evMI : Fin evMSvc.subscribes.length := ⟨0, by decide⟩

/-! A command's context, a case on a Bool, the query service with `apply` inserting the event, and the machine
`door`, one instance per key of the records. -/

def cctxT : Ty := Ty.ctx recordsT .int .str

def inputOf : Expr [] [cctxT] .int := .field (ft := .int) "input" 1 (by simp) (.var .here)

def boolCase {Γ : List Ty} {r : Ty} (c : Expr [] Γ Ty.bool) (yes no : Expr [] Γ r) : Expr [] Γ r :=
  .case c (.cons (.bool true) yes
    (.cons (.bool false) no .nil)) ⟨10, rfl⟩

def insertE : E (.fn [Ty.applyCtx recordsT, .int] recordsT) :=
  .lam (.call (.prim .tableInsert [.int, .int] rfl)
    (.cons (recsE (.var .here)) (.cons (.var (.there .here)) (.cons (.var (.there .here)) .nil))))

def insertSvc : ServiceV := { querySvc with apply := .closed insertE, invariants := .closed invariantsE }

def doorM : MachineV recordsT .int :=
  { name := "door", key := .int, state := .int, instances := .closed (.lam (.call (.prim .tableKeys [.int, .int] rfl)
      (.cons (.var .here) .nil))), initial := (0 : Int), on := .closed (.lam (.ctor (vs := [[], [.int]]) ⟨0, by decide⟩ .nil)),
    timer := some ⟨.closed (.lam (.ctor (vs := [[Ty.timer .int], []]) ⟨1, by decide⟩ .nil)), .lateByAtMost 0⟩, effect := .closed (.lam (.ctor (vs := [[Ty.dsl .effect [.int]], []]) ⟨1, by decide⟩ .nil)),
    invariants := .closed (.lam (.list .nil)) }

def effArgs : List Ty := [.int, .int, Ty.nil, Ty.nil]
def answerTyE : Ty := .fn [Ty.result Ty.nil Ty.nil] (.list .int)

abbrev instT : Ty := .point .ms

def addMs {Γ : List Ty} (x : Expr [] Γ instT) (n : Expr [] Γ .int) : Expr [] Γ instT :=
  .call (.prim .instantAdd [] rfl) (.cons x (.cons (.call (.prim .durationMilliseconds [] rfl) (.cons n .nil)) .nil))

/-! Machine invariants over the instance table: `fn(ctx) { [#(case ctx.key == 1 { True -> "one" False -> "other" },
ctx.state < 5)] }`. -/

def invCtxT : Ty := Ty.machineCtx .int .int recordsT

def invM : MachineV recordsT .int :=
  let ctx : Expr [] [invCtxT] invCtxT := .var .here
  let key : Expr [] [invCtxT] .int := .field (ft := .int) "key" 0 (by simp) ctx
  let st : Expr [] [invCtxT] .int := .field (ft := .int) "state" 1 (by simp) ctx
  let one : Expr [] [invCtxT] .bool := .bin (.eq rfl) key (.int 1)
  let small : Expr [] [invCtxT] .bool := .bin .lt st (.int 5)
  { doorM with name := "inv", invariants := .closed (.lam (.list
      (.cons (.tuple (.cons (.str (str! "one")) (.cons (.bin .or (.not one) small) .nil)))
        (.cons (.tuple (.cons (.str (str! "other")) (.cons (.bin .or one small) .nil))) .nil)))) }

/-! A machine whose instances are the records' keys and whose `on` enters 1 from state 0. -/

def reactM : MachineV recordsT .int :=
  let st : Expr [] [invCtxT, .int] .int := .field (ft := .int) "state" 1 (by simp) (.var .here)
  { invM with
    name := "react"
    on := .closed (.lam (.case (.bin (.eq rfl) st (.int 0))
      (.cons (.bool true) (.ctor (vs := [[], [.int]]) ⟨1, by decide⟩ (.cons (.int 1) .nil))
        (.cons (.bool false) (.ctor (vs := [[], [.int]]) ⟨0, by decide⟩ .nil) .nil)) ⟨4, rfl⟩)) }

/-! Machines that start effects: `start` requests `send` with its key plus 1 on entering any state, `due` sets a
timer 1000 ms after each state it enters and fires at most 20 ms late. -/

def startEffectOf (st : Ty) : Expr [] [] (.fn [Ty.machineCtx .int st recordsT] (Ty.option (.dsl .effect [.int]))) :=
  let ctx : Expr [] [Ty.machineCtx .int st recordsT] (Ty.machineCtx .int st recordsT) := .var .here
  let key : Expr [] [Ty.machineCtx .int st recordsT] .int := .field (ft := .int) "key" 0 (by simp) ctx
  let handle : Expr [] [Ty.machineCtx .int st recordsT] (.dsl .externalCommand [.int, Ty.nil, Ty.nil]) :=
    .call (.prim .externalCommand [.int, Ty.nil, Ty.nil] rfl) (.cons (.str (str! "send")) .nil)
  let body : Expr [] [.int] answerTyE := .lam (.list (.cons (.var (.there .here)) .nil))
  let clo : Expr [] [Ty.machineCtx .int st recordsT] (.dsl .closure [answerTyE]) :=
    .close ⟨"m.f3", 7⟩ (.cons key .nil) rfl rfl body
  let req : Expr [] [Ty.machineCtx .int st recordsT] (.dsl .effect [.int]) :=
    .call (.prim .requestCommand effArgs rfl) (.cons handle (.cons (.bin .add key (.int 1)) (.cons clo .nil)))
  .lam (.ctor (vs := [[Ty.dsl .effect [.int]], []]) ⟨0, by decide⟩ (.cons req .nil))

def startEffectE : Expr [] [] (.fn [invCtxT] (Ty.option (.dsl .effect [.int]))) := startEffectOf .int

def startM : MachineV recordsT .int := { reactM with name := "start", effect := .closed startEffectE }

/-- The state of `due`: the instant its timer is due, none before it has one, since no spec can write an instant. -/
abbrev dueT : Ty := Ty.option instT

/-- A machine whose state holds the instant its timer is due: the timer enters the state 1000 ms later, so a clock
line fires each instance at most once. Its keys are the records' keys, and entering a state requests `send` as `start`
does. -/
def dueTimerE : Expr [] [] (.fn [Ty.timerCtx .int dueT recordsT] (Ty.option (Ty.timer dueT))) :=
  let st : Expr [] [Ty.timerCtx .int dueT recordsT] dueT := .field (ft := dueT) "state" 1 (by simp) (.var .here)
  let some' : Expr [] [instT, Ty.timerCtx .int dueT recordsT] (Ty.option (Ty.timer dueT)) :=
    .ctor (vs := [[Ty.timer dueT], []]) ⟨0, by decide⟩
      (.cons (.ctor (vs := [[instT, dueT]]) ⟨0, by decide⟩ (.cons (.var .here)
        (.cons (.ctor (vs := [[instT], []]) ⟨0, by decide⟩ (.cons (addMs (.var .here) (.int 1000)) .nil)) .nil))) .nil)
  .lam (.case st (.cons (.ctor (vs := [[instT], []]) ⟨0, by decide⟩ (.cons .bind .nil)) some'
    (.cons (.ctor (vs := [[instT], []]) ⟨1, by decide⟩ .nil) (.ctor (vs := [[Ty.timer dueT], []]) ⟨1, by decide⟩ .nil)
      .nil)) ⟨4, rfl⟩)

def dueM : MachineV recordsT .int :=
  { name := "due", key := .int, state := dueT, instances := reactM.instances, initial := .inr (.inl ()),
    on := .closed (.lam (.ctor (vs := [[], [dueT]]) ⟨0, by decide⟩ .nil)), timer := some ⟨.closed dueTimerE, .lateByAtMost 20⟩,
    effect := .closed (startEffectOf dueT), invariants := .closed (.lam (.list .nil)) }

/-! The service `w`: it inserts each event's value into its records, keeps the machine `start`, and lists the
external `mail`'s command `send`. The event step's script starts from key 3 in state 0, one request pending at wire
id 2 and next id 40. -/

def wrapIntE : E (.fn [.int] .int) := .lam (.var .here)

def writeSvcOf (m : MachineV recordsT .int) : ServiceV :=
  { insertSvc with name := "w", queries := [], subscribes := [⟨⟨"set", .int, .closed wrapIntE⟩, some "x"⟩],
                   machines := [m], declared := [("mail", .externalCommand "send" .int Ty.nil Ty.nil)] }

def writeSvc : ServiceV := writeSvcOf startM

def writeSites : List AnySite := Tazuna.Ir.Expr.sites .nil startEffectE

def writeShapesOf (m : MachineV recordsT .int) : List (PendingShape (writeSvcOf m).event) := shapes (writeSvcOf m)

def writeShapes : List (PendingShape writeSvc.event) := writeShapesOf startM

def writeLayout (slots : Nat) : Layout := svcLayout writeSvc slots

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the event value, v7 the new pending table, v8
the next id after, v9 the records after, v10 the new instance table. -/
def writeScriptOf (m : MachineV recordsT .int) (L : Layout) (goal : List Term) :
    Except String (Script × List (Slot 2)) := do
  let v := writeSvcOf m
  let shs := writeShapesOf m
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let (o, t) ← eventTerms L writeSites v ⟨0, by simp [v, writeSvcOf]⟩ S (.var 6)
  let d := o.finish.settle.terms.done
  let below ← enc (pendingBelowT L shs S.pending S.nextId)
  let some wf := S.wf L (v := v) shs | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable shs) | throw "no pending sort"
  let some msrt := L.srt? m.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := d.tables.toList | throw "not one machine"
  let some (dp, n) := L.find? (pendingTable shs) | throw "no pending table"
  let some (dt, _) := L.find? (.tuple [Ty.bool, .dsl .fresh [], pendingEntry shs]) | throw "no pending slot"
  pure ({ datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, .int, psrt, .int, rsrt, msrt],
          asserts := [wf, below, t.codes, t.sites, t.cond, .eq (.var 7) o.finish.pending, .eq (.var 8) d.nextId,
            .eq (.var 9) d.records, .eq (.var 10) tbl] ++ goal,
          shows := List.range 11 }, slotsOf dp dt n 2 (.var 4))

def writeScript (slots : Nat) (goal : List Term) : Except String (Script × List (Slot 2)) :=
  writeScriptOf startM (writeLayout slots) goal

/-! A clock line on `w` with the machine `due`: keys 7 and 3 due at 80 and 100, one request pending at wire id 2,
next id 40, now 50; the line at 100 names the timer of key 3. -/

def clockFireSvc : ServiceV := { writeSvcOf dueM with name := "k", cascade := 2 }

def dueSites : List AnySite := Tazuna.Ir.Expr.sites .nil (startEffectOf dueT)

def dueLayout (slots : Nat) : Layout := svcLayout (writeSvcOf dueM) slots

def clockShapes : List (PendingShape clockFireSvc.event) := shapes clockFireSvc

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the line's time, v7 the new pending table, v8
the next id after, v9 the new instance table, v10 the key the line names. -/
def clockFireScript (slots : Nat) (goal : List Term) : Except String (Script × ClockOut clockFireSvc) := do
  let v := clockFireSvc
  let L := dueLayout slots
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let t ← stepOf .clock L dueSites v S (fun _ => pure (.clock (.var 6) (some (⟨0, by decide⟩, .var 10))))
  let .clock o := t.out
  let below ← enc (pendingBelowT L clockShapes S.pending S.nextId)
  let some wf := S.wf L (v := v) clockShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable clockShapes) | throw "no pending sort"
  let some msrt := L.srt? dueM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.finish.settle.terms.done.tables.toList | throw "not one machine"
  pure ({ datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, .int, psrt, .int, msrt, .int],
          asserts := [wf, below, t.codes, t.sites, t.cond, .eq (.var 7) o.finish.pending,
            .eq (.var 8) o.finish.settle.terms.done.nextId, .eq (.var 9) tbl] ++ goal,
          shows := List.range 11 }, o)

/-! A list of events in one step on `w`: from no records and no instances, at now 100 and next id 40 with request
2 pending, the events 3 and 3 run. -/

/-- The service `w`'s layout, in a program that also writes a list literal of `slots` Ints, as a `decide` returning
that many events would: the list's slots are its longest literal. -/
def eventsLayout (slots : Nat) : Layout := svcLayout writeSvc slots ⟨[], [], [], [(.list .int, slots)]⟩

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the event list, v7 the new pending table, v8
the next id after, v9 the records after, v10 the new instance table. -/
def eventsScript (slots : Nat) (goal : List Term) : Except String (Script × List (Slot 2) × List (Slot 1)) := do
  let L := eventsLayout slots
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let (apply, ca) ← enc (writeSvc.apply.code L)
  let (dl, nl, dlt) ← enc (collD L (.list .int) [.int])
  let senv ← enc (ServiceEnv.of L writeSvc writeShapes)
  let (o, c) ← enc (encodeEvents L prelude writeSvc writeShapes senv apply S.now (slotsOf dl dlt nl 1 (.var 6))
    S.records S.machines S.nextId (.int 0))
  let (pT, cp) ← enc (encodePending L writeShapes S.pending o.news)
  let below ← enc (pendingBelowT L writeShapes S.pending S.nextId)
  let some wf := S.wf L (v := writeSvc) writeShapes | throw "no well-formedness"
  let some wfl := wfT L (.list .int) (.var 6) | throw "no list well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable writeShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some lsrt := L.srt? (.list .int) | throw "no list sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.tables.toList | throw "not one machine"
  let some (d, n) := L.find? (pendingTable writeShapes) | throw "no pending table"
  let some (dt, _) := L.find? (.tuple [Ty.bool, .dsl .fresh [], pendingEntry writeShapes]) | throw "no pending slot"
  pure ({ datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, lsrt, psrt, .int, rsrt, msrt],
          asserts := [wf, wfl, below, ca, c, cp, .eq (.var 7) pT, .eq (.var 8) o.nextId, .eq (.var 9) o.records,
            .eq (.var 10) tbl] ++ goal,
          shows := List.range 11 }, slotsOf d dt n 2 (.var 4), slotsOf dl dlt nl 1 (.var 6))

/-! The command `twice` on `w`, whose `decide` accepts any positive input with the events [input, input]. The
command step's script runs alice's `twice 3` from no records, no instances, request 2 pending, next id 40, now 100. -/

def twiceDecideE : E (.fn [cctxT] (Ty.result (.list .int) .str)) :=
  .lam (.ctor (vs := [[.list .int], [.str]]) ⟨0, by decide⟩ (.cons (.list (.cons inputOf (.cons inputOf .nil))) .nil))

def twiceC : CommandV recordsT .int .str :=
  { name := "twice", input := .int, rejection := .str, callers := [Step.outside (c := .str) (str! "alice"), Step.own], accepts := .closed acceptsE,
    decide := .closed twiceDecideE, ensures := .closed (.lam (.list .nil)) }

def twiceSvc : ServiceV := { writeSvc with name := "t", commands := [twiceC] }

def twiceShapes : List (PendingShape twiceSvc.event) := shapes twiceSvc

def twiceLayoutOf (slots : Nat) : Layout := svcLayout twiceSvc slots

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the caller, v7 the input, v8 the new pending
table, v9 the next id after, v10 the records after, v11 the new instance table. -/
def twiceScriptOf (slots : Nat) (goal : List Term) : Except String (Script × List (Slot 2)) := do
  let L := twiceLayoutOf slots
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let t ← stepOf .command L writeSites twiceSvc S (fun _ => pure (.command ⟨0, by decide⟩ (.var 6) (.var 7)))
  let .command o := t.out
  let below ← enc (pendingBelowT L twiceShapes S.pending S.nextId)
  let some wf := S.wf L (v := twiceSvc) twiceShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable twiceShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let d := o.finish.settle.terms.done
  let [tbl] := d.tables.toList | throw "not one machine"
  let some (dp, n) := L.find? (pendingTable twiceShapes) | throw "no pending table"
  let some (dt, _) := L.find? (.tuple [Ty.bool, .dsl .fresh [], pendingEntry twiceShapes]) | throw "no pending slot"
  pure ({ datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, .str, .int, psrt, .int, rsrt, msrt],
          asserts := [wf, below, t.codes, t.sites, t.cond, .eq (.var 8) o.finish.pending, .eq (.var 9) d.nextId,
            .eq (.var 10) d.records, .eq (.var 11) tbl] ++ goal,
          shows := List.range 12 }, slotsOf dp dt n 2 (.var 4))

/-! An answer on `w`: key 3 in the records and its instance in state 0, at now 100 and next id 40. Request 2 in
slot 0 is the instance's `send`, whose `on_answer` captured key 3; the answer is Ok to 2. -/

def answerMLayoutOf (slots : Nat) : Layout := svcLayout writeSvc slots

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the answer, v7 the new pending table, v8 the
next id after, v9 the records after, v10 the new instance table. -/
def answerMScriptOf (slots : Nat) (goal : List Term) : Except String (Script × Term) := do
  let L := answerMLayoutOf slots
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let t ← stepOf .answer L writeSites writeSvc S (answerAt 0 0 (.int 2) (.var 6))
  let .answer o := t.out
  let below ← enc (pendingBelowT L writeShapes S.pending S.nextId)
  let some wf := S.wf L (v := writeSvc) writeShapes | throw "no well-formedness"
  let some wfa := wfT L (answerTy Ty.nil Ty.nil) (.var 6) | throw "no answer well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable writeShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some asrt := L.srt? (answerTy Ty.nil Ty.nil) | throw "no answer sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let d := o.finish.settle.terms.done
  let [tbl] := d.tables.toList | throw "not one machine"
  pure ({ datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, asrt, psrt, .int, rsrt, msrt],
          asserts := [wf, wfa, below, t.codes, t.sites, t.cond, o.hit, .eq (.var 7) o.finish.pending, .eq (.var 8) d.nextId,
            .eq (.var 9) d.records, .eq (.var 10) tbl] ++ goal,
          shows := List.range 11 }, o.hit)

/-! The handle of the own command `put`. -/

def putHandleE {Γ : List Ty} : Expr [] Γ (.dsl .command [recordsT, .int, .str, .int, .str]) :=
  .call (.prim .command [recordsT, .int, .str, .int, .str] rfl)
    (.cons (.str (str! "put")) (.cons aliceOwnE
      (.cons (.close ⟨"m.f20", 1⟩ .nil rfl rfl acceptsE)
        (.cons (.close ⟨"m.f20", 2⟩ .nil rfl rfl twiceDecideE)
          (.cons (.close ⟨"m.f20", 3⟩ .nil rfl rfl (.lam (.list .nil) : E (.fn [cctxT, recordsT] Ty.rules))) .nil)))))

/-! An own command's internal step: `twice` runs as an own effect whose `on_answer` captured 5 and returns [5] on
any answer, from the state of the command step. -/

def answerFiveE : Expr [] [.int] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list (.cons (.var (.there .here)) .nil))

def answerFive : Site [.int] (.fn [Ty.result Ty.nil .str] (.list .int)) := ⟨⟨"m.f22", 1⟩, [], .nil, rfl, rfl, answerFiveE⟩

def internalLayoutOf (slots : Nat) : Layout := svcLayout twiceSvc slots (siteParts answerFive)

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 unused (an own step runs as `Own`), v7 the
input, v8 the records after, v9 the next id after, v10 the instance table after, then per new request slot its flag
and id. -/
def internalScriptOf (slots : Nat) (goal : List Term) : Except String (Script × Nat) := do
  let L := internalLayoutOf slots
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let (cc, cx) ← enc (CommandCode.of L twiceC)
  let (apply, ca) ← enc (twiceSvc.apply.code L)
  let some ks := callerTerms L rfl twiceC.callers | throw "no caller terms"
  let senv ← enc (ServiceEnv.of L twiceSvc twiceShapes)
  let some five := Code.ofTerm? .int (.int 5) | throw "no capture code"
  let (o, cond) ← enc (encodeOwnCommand L prelude twiceSvc twiceShapes senv twiceC cc answerFive (five, ()) apply
    ks S.records S.now S.fresh S.nextId (.int 0) (← enc (ownOriginT L .str)) (.var 7) S.machines)
  let below ← enc (pendingBelowT L twiceShapes S.pending S.nextId)
  let some wf := S.wf L (v := twiceSvc) twiceShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable twiceShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.answered.tables.toList | throw "not one machine"
  let news := o.decided.after.news ++ o.answered.news
  let slots := news.zipIdx.flatMap fun (sl, j) => [.eq (.var (11 + 2 * j)) sl.flag, .eq (.var (12 + 2 * j)) sl.id]
  pure ({ datatypes := dts,
          vars := [rsrt, .int, .int, .int, psrt, msrt, .str, .int, rsrt, .int, msrt] ++
            (news.map fun _ => [Srt.bool, .int]).flatten,
          asserts := [wf, below, cx, ca, cond, .eq (.var 8) o.answered.records, .eq (.var 9) o.answered.nextId,
            .eq (.var 10) tbl] ++ slots ++ goal,
          shows := List.range (11 + 2 * news.length) }, news.length)

/-! The own query `next`, which answers its input plus one, and an `on_answer` that returns the answer as the one
event. -/

def nextResolveE : E (.fn [qctxT] .int) :=
  .lam (.bin .add (.field (ft := .int) "input" 1 (by simp) (.var .here)) (.int 1))

def nextQ : QueryV recordsT .str :=
  { name := "next", input := .int, output := .int, callers := [Step.outside (c := .str) (str! "alice"), Step.own], accepts := .closed acceptsE,
    resolve := .closed nextResolveE }

def answerIsEventE : Expr [] [] (.fn [.int] (.list .int)) := .lam (.list (.cons (.var .here) .nil))

def answerIsEvent : Site [] (.fn [.int] (.list .int)) := ⟨⟨"m.f23", 1⟩, [], .nil, rfl, rfl, answerIsEventE⟩

/-! An own effect's internal step: the service lists `twice` and `next`, and the layout has two own kinds, `twice`
and `next`, and a third, `twice` answered at a site the program lacks. -/

def dispSvc : ServiceV := { twiceSvc with name := "o", queries := [nextQ] }

def dispShapes : List (PendingShape dispSvc.event) := shapes dispSvc

def dispSites : List AnySite := writeSites ++ [⟨[.int], _, answerFive⟩, ⟨[], _, answerIsEvent⟩]

def twiceKey : OwnKey := .command .int "twice" .str .int .str ⟨answerFive.site, [.int]⟩
def nextKey : OwnKey := .query .int "next" .str .int .int ⟨answerIsEvent.site, []⟩
/-- The service `o`'s layout, in a program that writes the `on_answer` sites the effects name, with the own kinds
`twice` and `next` added by hand: the effects are terms of the case, not of a function the service keeps, so
the builder makes none of them. `dead` adds own kinds no handle makes. -/
def dispLayoutOf (slots : Nat) (dead : List OwnKey := []) : Layout :=
  let L := svcLayout dispSvc slots (joinParts [siteParts answerFive, siteParts answerIsEvent,
    ⟨[], [], [Ty.nil, Ty.result Ty.nil .str, .tuple [.int], .tuple []], []⟩])
  Layout.addTys (fun _ => slots) { L with owns := L.owns ++ [twiceKey, nextKey] ++ dead } []

/-- v0..v5 the state, v6 the effect, v7 the records after, v8 the next id after, v9 the instance table after, v10 the
fault, v11 the fresh counter after, then per new request slot its flag and id. -/
def dispScriptOf (slots : Nat) (effect : Layout → Except Refusal Term) (goal : List Term) (dead : List OwnKey := [])
    (live : Option (List SiteId) := none) : Except String (Script × Nat × OwnStepOut dispSvc) := do
  let L := dispLayoutOf slots dead
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let (apply, ca) ← enc (dispSvc.apply.code L)
  let senv ← enc (ServiceEnv.of L dispSvc dispShapes)
  let eff ← enc (effect L)
  let ⟨o, cond, codes⟩ ← enc (encodeOwnStep L prelude dispSites live dispSvc dispShapes senv apply S.records S.now
    S.fresh S.nextId (.int 0) (.var 6) S.machines)
  let below ← enc (pendingBelowT L dispShapes S.pending S.nextId)
  let some wf := S.wf L (v := dispSvc) dispShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable dispShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some esrt := L.srt? (.dsl .effect [.int]) | throw "no effect sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.terms.done.tables.toList | throw "not one machine"
  let news := o.terms.done.news
  let slots := news.zipIdx.flatMap fun (sl, j) => [.eq (.var (12 + 2 * j)) sl.flag, .eq (.var (13 + 2 * j)) sl.id]
  pure ({ datatypes := dts,
          vars := [rsrt, .int, .int, .int, psrt, msrt, esrt, rsrt, .int, msrt, .bool, .int] ++
            (news.map fun _ => [Srt.bool, .int]).flatten,
          asserts := [wf, below, ca, codes, cond, .eq (.var 6) eff, .eq (.var 7) o.terms.done.records,
            .eq (.var 8) o.terms.done.nextId, .eq (.var 9) tbl, .eq (.var 10) o.terms.fault,
            .eq (.var 11) o.terms.fresh] ++ slots ++ goal,
          shows := List.range (12 + 2 * news.length) }, news.length, o)

/-! The cascade: the own queue holds alice's `twice 3` (5 captured) and her `next 3`, at places 0 and 1. -/

/-- v0..v5 the state, v6 the records after, v7 the next id after, v8 the instance table after, v9 whether an internal
step faults, v10 whether a place past the bound is occupied, v11 the fresh counter after, then per new request slot
its flag and id. -/
def cascadeTermsOf (slots fuel : Nat) (effects : List (Layout → Except Refusal Term)) (goal : List Term) :
    Except String (Script × Nat × SettleOut dispSvc) := do
  let L := dispLayoutOf slots
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let (apply, ca) ← enc (dispSvc.apply.code L)
  let senv ← enc (ServiceEnv.of L dispSvc dispShapes)
  let effs ← effects.mapM fun f => enc (f L)
  let queue : List OwnSlot := effs.zipIdx.map fun (e, j) => ⟨tt, .int j, e⟩
  let t : StepTerms dispSvc := ⟨.bool false, ⟨S.records, S.machines, S.nextId, [], [], .int effs.length, []⟩, S.fresh⟩
  let ⟨o, cond, codes⟩ ← enc (encodeSettle L prelude dispSites none dispSvc dispShapes senv apply (effs.headD tt) S.now
    fuel 0 queue t)
  let below ← enc (pendingBelowT L dispShapes S.pending S.nextId)
  let some wf := S.wf L (v := dispSvc) dispShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable dispShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.terms.done.tables.toList | throw "not one machine"
  let news := o.terms.done.news
  let slots := news.zipIdx.flatMap fun (sl, j) => [.eq (.var (12 + 2 * j)) sl.flag, .eq (.var (13 + 2 * j)) sl.id]
  pure ({ datatypes := dts,
          vars := [rsrt, .int, .int, .int, psrt, msrt, rsrt, .int, msrt, .bool, .bool, .int] ++
            (news.map fun _ => [Srt.bool, .int]).flatten,
          asserts := [wf, below, ca, codes, cond, .eq (.var 6) o.terms.done.records, .eq (.var 7) o.terms.done.nextId,
            .eq (.var 8) tbl, .eq (.var 9) o.terms.fault, .eq (.var 10) o.over, .eq (.var 11) o.terms.fresh] ++ slots ++
            goal,
          shows := List.range (12 + 2 * news.length) }, news.length, o)

/-! The service `c`: `w` with the command `put` (`twice` renamed) and the reaction `once`, which queues alice's
`put (ev + 10)`, answered with no events, for an event below 5. Its event step starts from no records, no instances,
request 2 pending, next id 40, fresh 7 and now 100. -/

def onceBodyE : Expr [] [] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list .nil)

def onceSite : Site [] (.fn [Ty.result Ty.nil .str] (.list .int)) := ⟨⟨"m.f24", 1⟩, [], .nil, rfl, rfl, onceBodyE⟩

def oncePutE : Expr [] [Ty.reactionCtx recordsT, .int] (.dsl .effect [.int]) :=
  let ev : Expr [] [Ty.reactionCtx recordsT, .int] .int := .var (.there .here)
  let clo : Expr [] [Ty.reactionCtx recordsT, .int] (.dsl .closure [.fn [Ty.result Ty.nil .str] (.list .int)]) :=
    .close ⟨"m.f24", 1⟩ .nil rfl rfl onceBodyE
  .call (.prim .sendCommand [recordsT, .int, .str, .int, .str] rfl)
    (.cons putHandleE (.cons (.bin .add ev (.int 10)) (.cons clo .nil)))

def onceE : Expr [] [] (.fn [Ty.reactionCtx recordsT, .int] (.list (.dsl .effect [.int]))) :=
  .lam (boolCase (.bin .lt (.var (.there .here)) (.int 5)) (.list (.cons oncePutE .nil)) (.list .nil))

def cascSvc (cascade : Int) : ServiceV :=
  { writeSvc with name := "c", commands := [{ twiceC with name := "put" }], reactions := [⟨"once", .closed onceE⟩],
                  cascade := cascade }

def cascShapes (cascade : Int) : List (PendingShape (cascSvc cascade).event) := shapes (cascSvc cascade)

def cascSites : List AnySite := writeSites ++ [⟨[], _, onceSite⟩]

def onceKey : OwnKey := .command .int "put" .str .int .str ⟨⟨"m.f24", 1⟩, []⟩

def cascLayout (cascade : Int) (slots : Nat) : Layout := svcLayout (cascSvc cascade) slots

/-- The builder's own kinds are the handles a function of the step makes, each with the `on_answer` sites that
function writes: `once` sends `put` with its site, so `put` at that site is the only kind, even with `twice` listed
too and other sites of the same type in the program. -/
def unsentSvc : ServiceV := { cascSvc 1 with commands := [{ twiceC with name := "put" }, twiceC] }

def ownKindsCheck : IO Bool := do
  let owns := (svcLayout unsentSvc 2 (siteParts answerFive)).owns
  if owns.length == 1 && owns.all (·.same onceKey) then return true
  IO.println s!"smt-check: own kinds: {owns.length} kinds, not put at once's site alone"
  return false

/-! Own kinds per send: the reaction `both` sends `dbl` and `inc`, two commands of one type, each with its own
`on_answer`, naming each handle by a call of the global that makes it, as a loaded program does. Each kind pairs a
send's handle with that send's site, so the layout has two own kinds where pairing every handle the reaction makes
with every site it writes had four. -/

def cmdHandleTy : Ty := .dsl .command [recordsT, .int, .str, .int, .str]

def namedHandleE {G : List Ty} (n : Str) (line : Nat) : Expr G [] (.fn [] cmdHandleTy) :=
  .lam (.call (.prim .command [recordsT, .int, .str, .int, .str] rfl)
    (.cons (.str n) (.cons aliceOwnE
      (.cons (.close ⟨s!"m.f{line}", 1⟩ .nil rfl rfl (.lam (.list .nil) : Expr G [] (.fn [.int] Ty.rules)))
        (.cons (.close ⟨s!"m.f{line}", 2⟩ .nil rfl rfl
          (.lam (.ctor (vs := [[.list .int], [.str]]) ⟨0, by decide⟩ (.cons (.list .nil) .nil)) :
            Expr G [] (.fn [cctxT] (Ty.result (.list .int) .str))))
          (.cons (.close ⟨s!"m.f{line}", 3⟩ .nil rfl rfl (.lam (.list .nil) : Expr G [] (.fn [cctxT, recordsT] Ty.rules)))
            .nil))))))

abbrev bothG : List Ty := [.fn [] cmdHandleTy, .fn [] cmdHandleTy]

def bothDefs : Defs bothG := .snoc (.snoc .nil _ (namedHandleE (str! "dbl") 30)) _ (namedHandleE (str! "inc") 31)

def sendFromE (h : Var bothG (.fn [] cmdHandleTy)) (line : Nat) :
    Expr bothG [Ty.reactionCtx recordsT, .int] (.dsl .effect [.int]) :=
  .call (.prim .sendCommand [recordsT, .int, .str, .int, .str] rfl)
    (.cons (.call (.global h) .nil) (.cons (.int 1)
      (.cons (.close ⟨s!"m.f{line}", 1⟩ .nil rfl rfl (.lam (.list .nil) :
        Expr bothG [] (.fn [Ty.result Ty.nil .str] (.list .int)))) .nil)))

def bothE : Expr bothG [] (.fn [Ty.reactionCtx recordsT, .int] (.list (.dsl .effect [.int]))) :=
  .lam (.list (.cons (sendFromE (.there .here) 34) (.cons (sendFromE .here 35) .nil)))

def bothSvc : ServiceV :=
  { cascSvc 1 with commands := [{ twiceC with name := "dbl" }, { twiceC with name := "inc" }],
                   reactions := [⟨"both", ⟨⟨"m.f33", 1⟩, _, bothDefs, [], (), rfl, rfl, bothE⟩⟩] }

def perSendCheck : IO Bool := do
  let owns := (svcLayout bothSvc 2).owns
  let dbl : OwnKey := .command .int "dbl" .str .int .str ⟨⟨"m.f34", 1⟩, []⟩
  let inc : OwnKey := .command .int "inc" .str .int .str ⟨⟨"m.f35", 1⟩, []⟩
  if owns.length == 2 && owns.any (·.same dbl) && owns.any (·.same inc) then return true
  IO.println s!"smt-check: own kinds per send: {owns.length} kinds, not dbl and inc each at its send's site"
  return false

/-- v0..v5 the state, v6 the event value, v7 the records after, v8 the fresh counter after, v9 the next id after, v10
the pending table after, v11 the instance table after. -/
def cascEventTermsOf (cascade : Int) (slots : Nat) (goal : List Term) :
    Except String (Script × FinishOut (cascSvc cascade)) := do
  let v := cascSvc cascade
  let shs := cascShapes cascade
  let L := cascLayout cascade slots
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let (o, t) ← eventTerms L cascSites v ⟨0, by simp [v, cascSvc, writeSvc, writeSvcOf]⟩ S (.var 6)
  let fo := o.finish
  let below ← enc (pendingBelowT L shs S.pending S.nextId)
  let some wf := S.wf L (v := v) shs | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable shs) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let d := fo.settle.terms.done
  let [tbl] := d.tables.toList | throw "not one machine"
  let script : Script :=
    { datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, .int, rsrt, .int, .int, psrt, msrt],
      asserts := [wf, below, t.codes, t.cond, t.sites, .eq (.var 7) d.records, .eq (.var 8) fo.settle.terms.fresh,
        .eq (.var 9) d.nextId, .eq (.var 10) fo.pending, .eq (.var 11) tbl] ++ goal }
  pure (script, fo)

/-! The machine `tick`: `due` whose effect, for a key below 10, is alice's `put (key + 10)` answered with no events,
in the service `c` without its reaction. The line at 100 fires keys 7 and 3. -/

def tickCtxT : Ty := Ty.machineCtx .int dueT recordsT

def tickEffectE : Expr [] [] (.fn [tickCtxT] (Ty.option (.dsl .effect [.int]))) :=
  let ctx : Expr [] [tickCtxT] tickCtxT := .var .here
  let key : Expr [] [tickCtxT] .int := .field (ft := .int) "key" 0 (by simp) ctx
  let clo : Expr [] [tickCtxT] (.dsl .closure [.fn [Ty.result Ty.nil .str] (.list .int)]) :=
    .close ⟨"m.f24", 1⟩ .nil rfl rfl onceBodyE
  let put : Expr [] [tickCtxT] (.dsl .effect [.int]) :=
    .call (.prim .sendCommand [recordsT, .int, .str, .int, .str] rfl)
      (.cons putHandleE (.cons (.bin .add key (.int 10)) (.cons clo .nil)))
  .lam (boolCase (.bin .lt key (.int 10)) (.ctor (vs := [[Ty.dsl .effect [.int]], []]) ⟨0, by decide⟩ (.cons put .nil))
    (.ctor (vs := [[Ty.dsl .effect [.int]], []]) ⟨1, by decide⟩ .nil))

def tickM : MachineV recordsT .int := { dueM with name := "tick", effect := .closed tickEffectE }

def tickSvc (cascade : Int) : ServiceV := { cascSvc cascade with name := "tk", machines := [tickM], reactions := [] }

/-- The service `tk`'s sites: those of its functions, as its program has. -/
def tickSites (cascade : Int) : List AnySite := (svcParts (tickSvc cascade)).sites

def tickShapes (cascade : Int) : List (PendingShape (tickSvc cascade).event) := shapes (tickSvc cascade)

def tickLayout (cascade : Int) (slots : Nat) : Layout := svcLayout (tickSvc cascade) slots

/-- v0..v5 the state, v6 the line's time, v7 the records after, v8 the fresh counter after, v9 the next id after, v10
the pending table after, v11 the instance table after, v12 whether the line's timer is found, v13 the key it names. -/
def tickClockTermsOf (cascade : Int) (slots : Nat) (goal : List Term) :
    Except String (Script × ClockOut (tickSvc cascade)) := do
  let v := tickSvc cascade
  let shs := tickShapes cascade
  let L := tickLayout cascade slots
  let enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"
  let S := SymState.vars 0
  let t ← stepOf .clock L (tickSites cascade) v S (fun _ => pure (.clock (.var 6) (some (⟨0, Nat.zero_lt_succ _⟩, .var 13))))
  let .clock o := t.out
  let below ← enc (pendingBelowT L shs S.pending S.nextId)
  let some wf := S.wf L (v := v) shs | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable shs) | throw "no pending sort"
  let some msrt := L.srt? tickM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let d := o.finish.settle.terms.done
  let [tbl] := d.tables.toList | throw "not one machine"
  pure ({ datatypes := dts,
          vars := [rsrt, .int, .int, .int, psrt, msrt, .int, rsrt, .int, .int, psrt, msrt, .bool, .int],
          asserts := [wf, below, t.codes, t.sites, t.cond, .eq (.var 7) d.records, .eq (.var 8) o.finish.settle.terms.fresh,
            .eq (.var 9) d.nextId, .eq (.var 10) o.finish.pending, .eq (.var 11) tbl, .eq (.var 12) o.found] ++ goal,
          shows := List.range 14 }, o)

/-- A chain of `depth` levels where each level builds the same shared term twice as two objects, each over both
copies of the level below: what an encoder does when it shares a term at each use instead of where it is built.
Comparing the two copies as trees takes time exponential in depth. Its script has one definition per level, and it
holds a string and declares the id datatype, so what the solver reads codes names and strings in it (`Script.sent`,
`Script.absWith`). -/
def reshared (depth : Nat) : Script :=
  let level (p : Term × Term) : Term × Term := ((Term.and p.1 p.2).share, (Term.and p.2 p.1).share)
  let base := Term.eq (.var 0) (.str (str! "a"))
  let (a, b) := (List.range depth).foldl (fun p _ => level p) (base, base)
  { datatypes := [idDatatype], vars := [.str], asserts := [.and a b] }

/-- Prints `reshared depth`, with one definition per level, and builds what the solver reads for it with and without
names as codes, with strings as codes too: none may compare the copies as trees, which is exponential in depth and at
40 levels never ends. Its size is the sizes budget's row; here a guard of 30 seconds, far above the milliseconds it
takes, only stops a hang, after which the process exits at once (the work still runs), so it runs last. -/
def reshareCheck (depth : Nat) : IO Bool := do
  let task := Task.spawn (prio := .dedicated) fun _ =>
    let s := reshared depth
    (match s.written [] with
      | some p => p.defs.entries.size
      | none => 0, ((s.sent (some 0)).absWith (s.sent (some 0)).lits |>.isSome,
        (s.sent none).absWith (s.sent none).lits |>.isSome))
  let start ← IO.monoMsNow
  while !(← IO.hasFinished task) && (← IO.monoMsNow) - start < 30000 do IO.sleep 10
  unless ← IO.hasFinished task do
    IO.println "smt-check: re-shared chain: did not finish in 30 s (shared copies compared as trees?)"
    IO.Process.exit 1
  let (defs, coded, plain) := task.get
  if defs != depth then
    IO.println s!"smt-check: re-shared chain: {defs} definitions, want {depth}"; return false
  if !coded || !plain then
    IO.println s!"smt-check: re-shared chain: no abstract variant (with codes {coded}, without {plain})"; return false
  return true

/-- A script prints a list's items one space apart inside its parentheses, as solvers print, and a shared term once
as a definition; the solver answers the printed script. -/
def layoutCheck (solver : Solver) : IO Bool := do
  let x := (Term.add (.var 0) (.int 1)).share
  let s : Script := { vars := [.int, .bool], asserts := [.and (.lt x (.int 5)) (.lt (.int 2) x), .not (.var 1)] }
  let want := "(set-option :produce-models true)\n(set-logic ALL)\n(declare-const v0 Int)\n(declare-const v1 Bool)\n" ++
    "(define-fun s0 () Int (+ v0 1))\n(assert (and (< s0 5) (< 2 s0)))\n(assert (not v1))\n(check-sat)\n(get-info :reason-unknown)\n"
  let mut ok := true
  if s.text [] != some want then
    IO.println s!"smt-check: layout: printed {repr (s.text [])}, want {repr want}"; ok := false
  match ← solver.run s with
  | .sat _ => pure ()
  | a => IO.println s!"smt-check: layout: {repr a}, want sat"; ok := false
  return ok

/-- An unknown answer carries the solver's reason and is kept in the cache, as the resource limit decides it on every
machine; output that does not read is a failed answer, never kept. -/
def unknownCheck (solver : Solver) : IO Bool := IO.FS.withTempDir fun dir => do
  let x := Term.var 0
  let hard : Script := { vars := [.int], asserts := [.eq (.mul (.mul x x) x) (.add (.mul x x) (.int 7))] }
  let some k := hard.keyed { solver with rlimit := 1 }.header | IO.println "smt-check: unknown: no text"; return false
  match ← { solver with rlimit := 1 }.runKeyed dir k with
  | .solverUnknown r =>
    if r.isEmpty then IO.println "smt-check: unknown: no reason"; return false
    unless ← (dir / (k.key ++ ".answer")).pathExists do
      IO.println "smt-check: unknown: the answer was not kept"; return false
  | a => IO.println s!"smt-check: unknown: {repr a}, want unknown"; return false
  match Answer.parse "Segmentation fault\n" with
  | .failed _ => return true
  | a => IO.println s!"smt-check: a crash's output read as {repr a}"; return false

/-- prove's direct keys (`Solver.ask`, `directKey`). The second ask has the first one's key and another script, and
no solver: it reads the first answer, as a direct key answers without building the script, which is why the key must
name every input. With the engine's digest or the IR's changed, the key is another one, so the new script is asked. -/
def directCheck (solver : Solver) : IO Bool := IO.FS.withTempDir fun tmp => do
  let dir := tmp / "cache"
  let sat : Script := { vars := [.bool], asserts := [.var 0], shows := [0] }
  let unsat : Script := { vars := [.bool], asserts := [.var 0, .not (.var 0)] }
  let inputs (engine ir : String) : List String := [engine, "z3 version"] ++ solver.header ++ [ir]
  let name := ["target", "s", "g", "step"]
  let cases : List (String × Solver × List String × Script × Bool) := [
    ("first", solver, inputs "engine" "ir", sat, true),
    ("same inputs", { solver with path := "/nonexistent/z3" }, inputs "engine" "ir", unsat, true),
    ("another engine", solver, inputs "engine 2" "ir", unsat, false),
    ("another spec", solver, inputs "engine" "ir 2", unsat, false)]
  let mut ok := true
  for (what, s, ins, script, wantSat) in cases do
    match ← s.ask dir (directKey ins name) none script with
    | .ok (.sat _) => if !wantSat then IO.println s!"smt-check: direct key, {what}: sat, want unsat"; ok := false
    | .ok .unsat => if wantSat then IO.println s!"smt-check: direct key, {what}: unsat, want sat"; ok := false
    | .ok a => IO.println s!"smt-check: direct key, {what}: {repr a}"; ok := false
    | .error m => IO.println s!"smt-check: direct key, {what}: {m}"; ok := false
  return ok

/-! The commute service `p` keeps rows of `#(key, value)`, and alice's own commands are `ins k`, which inserts
`#(k, k)`, `set k`, which writes `#(0, k)`, and `cap k`, which inserts `#(k, k)` and ensures at most one row. -/

def commuteOnAnswer : Site [] (.fn [Ty.result Ty.nil .str] (.list evT)) := ⟨⟨"m.f31", 1⟩, [], .nil, rfl, rfl, .lam (.list .nil)⟩

/-- `Ok([#(key, input)])`, the key from the input. -/
def rowDecideE (key : Expr [] [cctxT] .int) : E (.fn [cctxT] (Ty.result (.list evT) .str)) :=
  .lam (.ctor (vs := [[.list evT], [.str]]) ⟨0, by decide⟩
    (.cons (.list (.cons (.tuple (.cons key (.cons inputOf .nil))) .nil)) .nil))

def atMostOneE : E (.fn [cctxT, recordsT] Ty.rules) :=
  .lam (.list (.cons (.tuple (.cons (.str (str! "one"))
    (.cons (.bin .le (.call (.prim .tableSize [.int, .int] rfl) (.cons (.var (.there .here)) .nil)) (.int 1)) .nil))) .nil))

def rowC (name : String) (key : Expr [] [cctxT] .int) (ens : E (.fn [cctxT, recordsT] Ty.rules)) :
    CommandV recordsT evT .str :=
  { name := name, input := .int, rejection := .str, callers := [Step.outside (c := .str) (str! "alice"), Step.own], accepts := .closed (.lam (.list .nil)),
    decide := .closed (rowDecideE key), ensures := .closed ens }

def noRulesE : E (.fn [recordsT] Ty.rules) := .lam (.list .nil)

def noEnsuresE : E (.fn [cctxT, recordsT] Ty.rules) := .lam (.list .nil)

def commuteCommands : List (CommandV recordsT evT .str) :=
  [rowC "ins" inputOf noEnsuresE, rowC "set" (.int 0) noEnsuresE, rowC "cap" inputOf atMostOneE]

def commuteSvc : ServiceV :=
  { eventSvc with name := "p", subscribes := [], invariants := .closed noRulesE, commands := commuteCommands }

def commuteKey (name : String) : OwnKey := .command evT name .str .int .str ⟨commuteOnAnswer.site, []⟩

def commuteSites : List AnySite := (svcParts commuteSvc).sites ++ [⟨[], _, commuteOnAnswer⟩]

/-- A service's layout with alice's three own kinds added by hand: no function of the service queues them. -/
def commuteLayoutFor (v : ServiceV) (slots : Nat) : Layout :=
  let L := svcLayout v slots (joinParts [siteParts commuteOnAnswer,
    ⟨[], [], [Ty.nil, Ty.result Ty.nil .str, .tuple []], []⟩])
  Layout.addTys (fun _ => slots) { effects := L.effects, owns := L.owns ++ ["ins", "set", "cap"].map commuteKey }
    (L.types.map (·.1))

def commuteLayoutOf (slots : Nat) : Layout := commuteLayoutFor commuteSvc slots

/-- The own kind at the place `k` of a fixture's layout. -/
def ownPlace (L : Layout) (e : Ty) (k : Nat) : Except String (OwnPlace L e) :=
  if h : k < (L.ownsOf e).length then .ok ⟨k, h⟩ else .error s!"no own kind {k}"

/-- The target question of the commute target `k1`, `k2` of the service `p` at `slots`. -/
def commuteTarget (slots k1 k2 : Nat) : Except String Script := do
  let L := commuteLayoutOf slots
  let senv ← (ServiceEnv.of L commuteSvc (shapes commuteSvc)).mapError fun r => s!"no step environment: {repr r}"
  let (_, tq) ← (commuteQuestions L prelude commuteSites commuteSvc senv (← ownPlace L _ k1) (← ownPlace L _ k2)).mapError
    fun r => s!"no questions: {repr r}"
  pure tq.script

/-! The service `p` with a reaction that sends requests: `echo` asks `mail` to `send` the event's key. -/

def reqCtxT : Ty := Ty.reactionCtx recordsT

def reqAnswerE : Expr [] [.int] (.fn [Ty.result Ty.nil Ty.nil] (.list evT)) := .lam (.list .nil)

/-- A request to `mail`'s `send` with the input `input`, whose `on_answer` captures the event's key. -/
def reqSendE (input : Expr [] [reqCtxT, evT] .int) : Expr [] [reqCtxT, evT] (.dsl .effect [evT]) :=
  let key : Expr [] [reqCtxT, evT] .int := .index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩
  let handle : Expr [] [reqCtxT, evT] (.dsl .externalCommand [.int, Ty.nil, Ty.nil]) :=
    .call (.prim .externalCommand [.int, Ty.nil, Ty.nil] rfl) (.cons (.str (str! "send")) .nil)
  let clo : Expr [] [reqCtxT, evT] (.dsl .closure [.fn [Ty.result Ty.nil Ty.nil] (.list evT)]) :=
    .close ⟨"m.f32", 1⟩ (.cons key .nil) rfl rfl reqAnswerE
  .call (.prim .requestCommand [evT, .int, Ty.nil, Ty.nil] rfl) (.cons handle (.cons input (.cons clo .nil)))

def echoE : Expr [] [] (.fn [reqCtxT, evT] (.list (.dsl .effect [evT]))) :=
  .lam (.list (.cons (reqSendE (.index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩)) .nil))

def reqSvc (name : String) (react : Expr [] [] (.fn [reqCtxT, evT] (.list (.dsl .effect [evT])))) : ServiceV :=
  { commuteSvc with name := name, reactions := [⟨name, .closed react⟩],
                    declared := [("mail", .externalCommand "send" .int Ty.nil Ty.nil)] }

def reqSites (v : ServiceV) : List AnySite := (svcParts v).sites ++ [⟨[], _, commuteOnAnswer⟩]

/-- The target question of the commute target (`ins`, `ins`) of the service `echo` at `slots`. -/
def reqTarget (slots : Nat) : Except String Script := do
  let v := reqSvc "echo" echoE
  let L := commuteLayoutFor v slots
  let senv ← (ServiceEnv.of L v (shapes v)).mapError fun r => s!"no step environment: {repr r}"
  let k ← ownPlace L v.event 0
  let (_, tq) ← (commuteQuestions L prelude (reqSites v) v senv k k).mapError fun r => s!"no questions: {repr r}"
  pure tq.script

/-! Every question family can be sat (a sort with no value, or a context no model meets, would make every question of
the family unsat whatever it asked). For each family, a question of a real layout is sat, and so are the assertions it shares with every question
of its family, the context it asks about: an input kind's step question (the event of the service `em` breaks
`small`) and its bound question (without `small`, the event of `e` inserts a fourth key into three slots) after the well-formed state, its
wire ids and the input's case; a commute question (`set`, `set`) after the state, its names and the two variant tests; a
timer question (`back`) after the well-formed context. A context that no model meets would make each of its family's
questions unsat for free. -/

/-- A question of each family, with the context every question of its family shares kept apart. The cover family
asks the step family's questions (`Cover.lean` reads `questions`), so it has none of its own. -/
def familyQuestions : Except String (List (String × TypedScript)) := do
  let v := evMSvc
  let L := svcLayout v 3
  let senv ← (ServiceEnv.of L v (shapes v)).mapError fun r => s!"no step environment: {repr r}"
  let inp : SymInput v (shapes v) senv.nT := .event evMI (.var (stateWidth v))
  let (_, qs) ← (questions L prelude [] v senv inp).mapError fun r => s!"no questions: {repr r}"
  let ov : ServiceV := { eventSvc with name := "open", invariants := .closed noRulesE }
  let oL := svcLayout ov 3
  let osenv ← (ServiceEnv.of oL ov (shapes ov)).mapError fun r => s!"no step environment: {repr r}"
  let (_, oqs) ← (questions oL prelude [] ov osenv (.event eventI (.var 5))).mapError fun r => s!"no questions: {repr r}"
  let some bound := oqs.find? (·.target.isNone) | throw "no bound question"
  let some target := qs.find? (·.target == some (.invariant none "small")) | throw "no question about small"
  let pL := commuteLayoutOf 3
  let psenv ← (ServiceEnv.of pL commuteSvc (shapes commuteSvc)).mapError fun r => s!"no commute step environment: {repr r}"
  let pk ← ownPlace pL _ 1
  let (_, pq) ← (commuteQuestions pL prelude commuteSites commuteSvc psenv pk pk).mapError fun r => s!"no commute questions: {repr r}"
  pure [("step", target.ask), ("bound", bound.ask), ("commute", pq)]

def familyCheck (solver : Solver) : IO Bool := do
  match familyQuestions with
  | .error m => IO.println s!"smt-check: question families: {m}"; return false
  | .ok fams =>
    let mut ok := true
    for (name, q) in fams do
      for (part, script) in [("context", q.contextScript), ("question", q.script)] do
        match ← solver.run script with
        | .sat _ => pure ()
        | a => IO.println s!"smt-check: {name} family's {part} is not sat: {repr a}"; ok := false
    return ok

/-! The unrolled run of the example service `sum` (Semantics/StepExamples). -/

/-- The unrolled run of `d` inputs with the goal its steps give as its last assertion. -/
def unroll (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v)) (d : Nat)
    (goal : List (UnrollStep v senv.nT) → Except Refusal Term) : Except Refusal (Unrolled v senv.nT) := do
  let B ← unrollBase L T P v senv (List.replicate d none)
  pure (B.withGoal (← goal B.steps))

def check (z3 : String) : IO Bool := do
  let solver : Solver := { path := z3 }
  let mut ok := true
  for (slots, list) in [((bagsAndTables 3 : Ty → Nat), cases), ((bagsAndTables 3 : Ty → Nat), listCases),
      ((bagsAndTables 3 : Ty → Nat), eqCases), (reslots, reslotted)] do
    for (name, ⟨t, e⟩) in list do
      match scriptOf slots e with
      | .ok (L, script) =>
        match ← solver.run script with
        | .sat vs =>
          -- The value read back decodes (T3) to a value `==` to what eval computes.
          let same := match (vs.lookup 0).bind (decodeV L t) with
            | some y => Ty.deq t y (Expr.eval (G := []) .nil () e ())
            | none => false
          if !same then
            IO.println s!"smt-check: {name}: the solver's value differs from eval's"; ok := false
        | a => IO.println s!"smt-check: {name}: {repr a}"; ok := false
      | .error m => IO.println s!"smt-check: {name}: {m}"; ok := false
  for (slots, list) in [((bagsAndTables 1 : Ty → Nat), overflows), (reslots, reslotOverflows)] do
    for (name, ⟨_, e⟩) in list do
      match scriptOf slots e with
      | .ok (_, script) =>
        match ← solver.run script with
        | .unsat => pure ()
        | a => IO.println s!"smt-check: {name}: not unsat: {repr a}"; ok := false
      | .error m => IO.println s!"smt-check: {name}: {m}"; ok := false
  for (step, index) in [(0, 0), (5, -3), (2, 7), (40, -1)] do
    match freshScript step index with
    | .ok (L, script) =>
      match ← solver.run script with
      | .sat vs =>
        let back := ((vs.lookup 0).bind (decodeV L .id)).bind (embedV L .id)
        if back.map (·.print) != (embedV L .id ((freshOf index).eval (G := []) .nil () (step, ()))).map (·.print) then
          IO.println s!"smt-check: fresh({step}, {index}): the solver's id differs from eval's"; ok := false
      | a => IO.println s!"smt-check: fresh({step}, {index}): {repr a}"; ok := false
    | .error m => IO.println s!"smt-check: fresh({step}, {index}): {m}"; ok := false
  unless ← familyCheck solver do ok := false
  unless ← ownKindsCheck do ok := false
  unless ← perSendCheck do ok := false
  unless ← unknownCheck solver do ok := false
  unless ← layoutCheck solver do ok := false
  unless ← directCheck solver do ok := false
  unless ← termCheck solver do ok := false
  match ← solver.run { asserts := [.bool false] } with
  | .unsat => pure ()
  | a => IO.println s!"smt-check: false is not unsat: {repr a}"; ok := false
  -- Last: its hang guard ends the process.
  unless ← reshareCheck 40 do ok := false
  return ok

/-- A script's size as the solver reads it: the number of applications in its declarations, definitions of shared
terms and assertions, without the fixed lines that ask for the answer, its reason and the values. -/
def nodes (s : Script) : Nat :=
  ((s.written []).map fun p => p.parts.head ++ p.parts.body).getD "" |>.foldl (fun n c => if c == '(' then n + 1 else n) 0

/-- The unrolled run of `sum` at depth `d` with no goal: each state is one shared term, which keeps it linear in `d`. -/
def unrolledSum (d : Nat) : Except String Script := do
  let v := StepExamples.svc
  let L := svcLayout v 3
  let senv ← (ServiceEnv.of L v (shapes v)).mapError fun r => s!"no step environment: {repr r}"
  let u ← (unroll L prelude (svcParts v).sites v senv d fun _ => pure tt).mapError fun r => s!"no unrolling: {repr r}"
  pure u.ask.script

/-- The step scripts whose sizes are measured, each as a function of the slots (or the bound, or the levels). -/
def sizeRows : List (String × (Nat → Except String Script)) :=
  let queue : List (Layout → Except Refusal Term) :=
    [fun L => ownT L twiceKey (.int 3) [.int 5], fun L => ownT L nextKey (.int 3) []]
  [("event", fun k => (·.1) <$> writeScript k []),
   ("event list", fun k => (·.1) <$> eventsScript k []),
   ("command", fun k => (·.1) <$> twiceScriptOf k []),
   ("answer", fun k => (·.1) <$> answerMScriptOf k []),
   ("clock", fun k => (·.1) <$> clockFireScript k []),
   ("own command step", fun k => (·.1) <$> internalScriptOf k []),
   ("own effect step (2 kinds)", fun k => (·.1) <$> dispScriptOf k queue[0]! []),
   ("cascade of 2", fun k => (·.1) <$> cascadeTermsOf k 2 queue []),
   ("cascade at 3 slots (bound, not slots)", fun k => (·.1) <$> cascadeTermsOf 3 k queue []),
   ("event with a cascade of 1", fun k => (·.1) <$> cascEventTermsOf 1 k []),
   ("event with a cascade at 3 slots (bound, not slots)", fun k => (·.1) <$> cascEventTermsOf k 3 []),
   ("clock whose timers queue own commands (bound 2)", fun k => (·.1) <$> tickClockTermsOf 2 k []),
   ("commute question (insert, capped insert)", fun k => commuteTarget k 0 2),
   ("commute question (insert, insert) sending requests", reqTarget),
   ("re-shared chain (levels, not slots)", fun k => pure (reshared k)),
   ("unrolled run of sum (depth, not slots)", unrolledSum)]

/-- Prints the step scripts' sizes at 2, 4, 8 and 16, one row each. With a budget file, whose rows have the same form,
a size above its budget, a row without a budget or a budget without a row fails: the size of what the solver reads is
part of what a change must explain. A row stops at its first size over budget, since a term that is no longer shared
can grow exponentially and the larger scripts would not finish. -/
def sizes (budget : Option System.FilePath) : IO UInt32 := do
  let budgets ← match budget with
    | none => pure []
    | some path => pure <| ((← IO.FS.lines path).toList.filter (· != "")).map fun l =>
      match l.splitOn ": " with
      | [name, ns] => (name, ns.splitOn "/" |>.map String.toNat?)
      | _ => (l, [])
  let mut ok := true
  for (name, f) in sizeRows do
    let bs := budgets.lookup name
    if budget.isSome && bs.isNone then IO.println s!"smt-check: {name} has no budget"; ok := false
    let mut cells := #[]
    for (k, i) in [2, 4, 8, 16].zipIdx do
      match f k, (bs.getD [])[i]?.join with
      | .error m, _ => cells := cells.push s!"({m})"; ok := false
      | .ok s, b =>
        let n := nodes s
        cells := cells.push (toString n)
        if let some b := b then
          if n > b then IO.println s!"smt-check: {name} at {k} has {n} nodes, over its budget of {b}"; ok := false; break
        else if bs.isSome then IO.println s!"smt-check: {name} at {k} has no budget"; ok := false
    IO.println s!"{name}: {"/".intercalate cells.toList}"
  for (name, _) in budgets do
    unless sizeRows.any (·.1 == name) do IO.println s!"smt-check: the budget of {name} measures no row"; ok := false
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--sizes"] => sizes none
  | ["--sizes", budget] => sizes (some budget)
  | [z3] => return if ← check z3 then 0 else 1
  | _ => IO.eprintln "usage: smt-check <z3 executable> | smt-check --sizes [budget file]"; return 3
