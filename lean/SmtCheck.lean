import Tazuna.Smt.Solver
import SmtCheck.Sizes

/-! Checks what the theorems leave to the solver and to code no theorem covers. The theorems prove the encodings
against `Term.denote`, so a case that compares a model's terms with `eval` or `step` restates a theorem; those were
dropped. What stays, by class:
- Not proved, the solver: z3 reads every kind of term as `Term.denote` does (`termCheck`), reads the printed text
  (`layoutCheck`), and its answers read back: values of every type (the expression cases), an unknown with its
  reason, a crash as failed (`unknownCheck`), a surrogate in a string as a model with no Lean value
  (`surrogateCheck`), `false` as unsat. Output that is not an answer decides nothing (`failClosedCheck`).
- Not proved, the engine: `encode` accepts each construct, so a spec using it meets no encoding gap (the expression cases,
  `fresh`); the layout pairs an own kind with the site that sends it (`ownKindsCheck`, `perSendCheck`); a direct key
  names every input (`directCheck`).
- Non-vacuity: each question family's context and question are sat (`familyCheck`), and a collection past its slots
  is unsat (the overflow cases), so a sort with no value or a condition no model meets would show.
- Sizes: `--sizes` measures the step scripts against lean/sizes-budget.txt, and `reshareCheck` guards a chain that
  is exponential when shared terms are compared as trees.
Usage: smt-check <z3 executable> | smt-check --sizes [budget file]. -/

open Tazuna Tazuna.Ir Tazuna.Smt

/-- Runs one script and reads the answer, with no cache; a script without text reads as failed. -/
def Tazuna.Smt.Solver.run (s : Solver) (script : Script) : IO Answer := do
  let some p := script.written s.header | return .failed noText
  match ← s.runText p.parts.text with
  | .ok out => return (Answer.parse out p.script.shows).named p.names.back
  | .error a => return a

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
/-- `table.map_values(t, fn(k, v) { v <> "!" })` -/
def tableBang (t : E (.table .int .str)) : E (.table .int .str) :=
  .call (.prim .tableMap [.int, .str, .str] rfl)
    (.cons t (.cons (.lam (.bin .concat (.var (.there .here)) (.str (str! "!")))) .nil))
/-- `bag.from_list([1, 5])` -/
def b2 : E (.bag .int) :=
  .call (.prim .bagFromList [.int] rfl) (.cons (.list (.cons (.int 1) (.cons (.int 5) .nil))) .nil)

def tableOf (kvs : List (Int × Str)) : E (.table .int .str) :=
  let pair (k : Int) (v : Str) : Expr [] [] (.tuple [.int, .str]) := .tuple (.cons (.int k) (.cons (.str v) .nil))
  .call (.prim .tableFromList [.int, .str] rfl) (.cons (.list (kvs.foldr (fun (k, v) r => .cons (pair k v) r) .nil)) .nil)
def tableGet (t : E (.table .int .str)) (k : Int) : E (Ty.result .str Ty.nil) :=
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
    ("table map keeps keys", ⟨Ty.result .str Ty.nil, tableGet (tableBang t2) 1⟩),
    ("== on bags ignores order", ⟨Ty.bool, .bin (.eq rfl) b3 (bagOf [2, 1, 2])⟩),
    ("== on bags counts occurrences", ⟨Ty.bool, .bin (.eq rfl) b3 (bagOf [1, 1, 2])⟩),
    ("!= on bags of other sizes", ⟨Ty.bool, .bin (.ne rfl) b3 (bagOf [1, 2])⟩),
    ("bag map equals its image", ⟨Ty.bool, .bin (.eq rfl) (bagMap b3 .int rfl (.bin .mul (.var .here) (.int 10))) (bagOf [20, 10, 20])⟩),
    ("== on tables", ⟨Ty.bool, .bin (.eq rfl) t2 (tableOf [(1, str! "c")])⟩),
    ("== on tables compares values", ⟨Ty.bool, .bin (.eq rfl) t2 (tableOf [(1, str! "a")])⟩),
    ("!= on tables of other sizes", ⟨Ty.bool, .bin (.ne rfl) t2 (tableOf [(1, str! "c"), (2, str! "d")])⟩),
    ("table get finds the key", ⟨Ty.result .str Ty.nil, tableGet t2 1⟩),
    ("table get misses a key", ⟨Ty.result .str Ty.nil, tableGet t2 5⟩),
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
def termRows : List (String × SmtSort × Term) :=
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

/-- `fresh(source, label)`, with the source a variable the script fixes, as a step fixes its counter. -/
def freshOf (label : Str) : Expr [] [.dsl .fresh []] .id :=
  .call (.prim .fresh [] rfl) (.cons (.var .here) (.cons (.str label) .nil))

def freshScript (step : Nat) (index : Str) : Except String (Layout × Script) := do
  let L := Layout.addTys (fun _ => 3) {} [.id]
  match encode L (G := []) () (freshOf index) (Term.var 1, ()), L.srt? .id, L.datatypes? with
  | .ok (code, cond), some srt, some dts =>
    pure (L, { datatypes := dts, vars := [srt, .int], asserts := [.eq (.var 0) code, .eq (.var 1) (.int step), cond],
               shows := [0] })
  | .error r, _, _ => throw s!"no encoding: {repr r}"
  | _, _, _ => throw "no sort"

/-- The builder's own kinds are the handles a function of the step makes, each with the `on_answer` sites that
function writes: `once` sends `put` with its site, so `put` at that site is the only kind, even with `twice` listed
too. -/
def unsentSvc : ServiceV := { cascSvc 1 with declares := [.command { twiceC with name := "put" }, .command twiceC] }

def ownKindsCheck : IO Bool := do
  let owns := (svcLayout unsentSvc 2).owns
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
      (.cons (.close ⟨s!"m.f{line}", 1, ""⟩ .nil rfl rfl (.lam (.list .nil) : Expr G [] (.fn [.int] Ty.rules)))
        (.cons (.close ⟨s!"m.f{line}", 2, ""⟩ .nil rfl rfl
          (.lam (.ctor (vs := [[.list .int], [.str]]) ⟨0, by decide⟩ (.cons (.list .nil) .nil)) :
            Expr G [] (.fn [cctxT] (Ty.result (.list .int) .str))))
          (.cons (.close ⟨s!"m.f{line}", 3, ""⟩ .nil rfl rfl (.lam (.list .nil) : Expr G [] (.fn [cctxT, recordsT] Ty.rules)))
            .nil))))))

abbrev bothG : List Ty := [.fn [] cmdHandleTy, .fn [] cmdHandleTy]

def bothDefs : Defs bothG := .snoc (.snoc .nil _ (namedHandleE (str! "dbl") 30)) _ (namedHandleE (str! "inc") 31)

def sendFromE (h : Var bothG (.fn [] cmdHandleTy)) (line : Nat) :
    Expr bothG [Ty.reactionContext recordsT, .int] (.dsl .effect [.int]) :=
  .call (.prim .sendCommand [recordsT, .int, .str, .int, .str] rfl)
    (.cons (.call (.global h) .nil) (.cons (.int 1)
      (.cons (.close ⟨s!"m.f{line}", 1, ""⟩ .nil rfl rfl (.lam (.list .nil) :
        Expr bothG [] (.fn [Ty.result Ty.nil .str] (.list .int)))) .nil)))

def bothE : Expr bothG [] (.fn [Ty.reactionContext recordsT, .int] (.list (.dsl .effect [.int]))) :=
  .lam (.list (.cons (sendFromE (.there .here) 34) (.cons (sendFromE .here 35) .nil)))

def bothSvc : ServiceV :=
  { cascSvc 1 with declares := [.command { twiceC with name := "dbl" }, .command { twiceC with name := "inc" }],
                   reactions := [⟨"both", ⟨⟨[], ⟨⟨"m.f33", 1, ""⟩, _, bothDefs, rfl, bothE⟩, ()⟩, rfl, rfl⟩⟩] }

def perSendCheck : IO Bool := do
  let owns := (svcLayout bothSvc 2).owns
  let dbl : OwnKey := .command .int "dbl" .str .int .str ⟨⟨"m.f34", 1, ""⟩, []⟩
  let inc : OwnKey := .command .int "inc" .str .int .str ⟨⟨"m.f35", 1, ""⟩, []⟩
  if owns.length == 2 && owns.any (·.same dbl) && owns.any (·.same inc) then return true
  IO.println s!"smt-check: own kinds per send: {owns.length} kinds, not dbl and inc each at its send's site"
  return false

/-- Prints `reshared depth`, with one definition per level, and builds its abstract variant, with strings as codes:
neither may compare the copies as trees, which is exponential in depth and at
40 levels never ends. Its size is the sizes budget's row; here a guard of 30 seconds, far above the milliseconds it
takes, only stops a hang, after which the process exits at once (the work still runs), so it runs last. -/
def reshareCheck (depth : Nat) : IO Bool := do
  let task := Task.spawn (prio := .dedicated) fun _ =>
    let s := (reshared depth).shared
    (match s.written [] with
      | some p => p.defs.entries.size
      | none => 0, (s.absWith s.lits).isSome)
  let start ← IO.monoMsNow
  while !(← IO.hasFinished task) && (← IO.monoMsNow) - start < 30000 do IO.sleep 10
  unless ← IO.hasFinished task do
    IO.println "smt-check: re-shared chain: did not finish in 30 s (shared copies compared as trees?)"
    IO.Process.exit 1
  let (defs, abs) := task.get
  if defs != depth then
    IO.println s!"smt-check: re-shared chain: {defs} definitions, want {depth}"; return false
  if !abs then
    IO.println "smt-check: re-shared chain: no abstract variant"; return false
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

/-- An unknown answer names the resource limit where it ran out and is kept in the cache, as the resource limit decides it on every
machine; output that does not read is a failed answer, never kept. -/
def unknownCheck (solver : Solver) : IO Bool := IO.FS.withTempDir fun dir => do
  let x := Term.var 0
  let hard : Script := { vars := [.int], asserts := [.eq (.mul (.mul x x) x) (.add (.mul x x) (.int 7))] }
  let some k := hard.keyed { solver with resourceLimit := 1 }.header | IO.println "smt-check: unknown: no text"; return false
  match ← { solver with resourceLimit := 1 }.runKeyed dir k with
  | .solverUnknown .resourceLimit =>
    unless ← (dir / (k.key ++ ".answer")).pathExists do
      IO.println "smt-check: unknown: the answer was not kept"; return false
  | a => IO.println s!"smt-check: unknown: {repr a}, want unknown"; return false
  match Answer.parse "Segmentation fault\n" [] with
  | .failed _ => return true
  | a => IO.println s!"smt-check: a crash's output read as {repr a}"; return false

/-- z3 gives a string a code point that is no Unicode scalar value where the assertions leave it nothing else: the one
character strictly between U+D7FF and U+E000 is a surrogate, which no Lean string holds. -/
def surrogateCheck (solver : Solver) : IO Bool := do
  let x := Term.var 0
  let script : Script := { vars := [.str], shows := [0], asserts := [.eq (.len x) (.int 1),
    .slt (.str ⟨String.singleton (Char.ofNat 0xD7FF), by decide⟩) x,
    .slt x (.str ⟨String.singleton (Char.ofNat 0xE000), by decide⟩)] }
  match ← solver.run script with
  | .satNoLeanValue => return true
  | a => IO.println s!"smt-check: surrogate: {repr a}, want a model with no Lean value"; return false

/-- Output the solver prints that is not z3's ordinary answer decides nothing, and nothing machine-dependent is kept:
a crash of the abstract variant or of a confirmation is the answer (`Solver.overApprox`), so it never makes the exact
script answer instead, and an unknown for a reason the machine may cause is reported but not kept. Each case runs a
stand-in solver that prints the reply. -/
def failClosedCheck (_ : Solver) : IO Bool := IO.FS.withTempDir fun dir => do
  let fake (name reply : String) : IO Solver := do
    let path := dir / name
    -- A script whose text asserts a negation is the confirmation; it gets `reply`, the variant a sat answer.
    Smt.writeWhole path s!"#!/bin/sh\nif grep -q 'not' \"$2\"; then printf '{reply}'; \
      else printf 'sat\\n(:reason-unknown \"\")\\n((v0 true))\\n'; fi\n"
    IO.setAccessRights path { user := { read := true, write := true, execution := true } }
    return { path := path.toString }
  let header := ({ path := "" } : Solver).header
  let some abs := ({ vars := [.bool], asserts := [.var 0], shows := [0] } : Script).keyed header
    | IO.println "smt-check: fail closed: no text"; return false
  let some conf := ({ vars := [.bool], asserts := [.not (.not (.var 0))], shows := [0] } : Script).keyed header
    | IO.println "smt-check: fail closed: no text"; return false
  let mut ok := true
  let crashed ← fake "crashed" "Segmentation fault\\n"
  let asked (s : Solver) (abs : Keyed) (cache : String) : IO Asked :=
    s.overApprox (dir / cache) [] [.bool] [] abs (fun _ => some conf) (pure .notAsked)
  match ← asked crashed conf "variant" with
  | .answered (.failed _) _ => pure ()
  | _ => IO.println "smt-check: fail closed: a crashed variant let the exact script answer"; ok := false
  match ← asked crashed abs "confirmation" with
  | .answered (.failed _) _ => pure ()
  | _ => IO.println "smt-check: fail closed: a crashed confirmation let the exact script answer"; ok := false
  let memout ← fake "memout" "unknown\\n(:reason-unknown \"memout\")\\n"
  match ← memout.runKeyed (dir / "memout-cache") conf with
  | .solverUnknown .other =>
    if ← (dir / "memout-cache" / (conf.key ++ ".answer")).pathExists then
      IO.println "smt-check: fail closed: an unknown for memout was kept"; ok := false
  | a => IO.println s!"smt-check: fail closed: memout read as {repr a}"; ok := false
  return ok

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
    match ← s.ask dir (directKey ins name) script with
    | .ok (.sat _) => if !wantSat then IO.println s!"smt-check: direct key, {what}: sat, want unsat"; ok := false
    | .ok .unsat => if wantSat then IO.println s!"smt-check: direct key, {what}: unsat, want sat"; ok := false
    | .ok a => IO.println s!"smt-check: direct key, {what}: {repr a}"; ok := false
    | .error m => IO.println s!"smt-check: direct key, {what}: {m}"; ok := false
  return ok

/-! Every question family can be sat (a sort with no value, or a context no model meets, would make every question of
the family unsat whatever it asked). For each family, a question of a real layout is sat, and so are the assertions it shares with every question
of its family, the context it asks about: an input kind's step question (the event of the service `em` breaks
`small`) and its bound question (without `small`, the event of `e` inserts a fourth key into three slots) after the well-formed state, its
wire ids and the input's case; a commute question (`set`, `set`) after the state, its names and the two variant tests.
A context that no model meets would make each of its family's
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
  let (_, oqs) ← (questions oL prelude [] ov osenv (.event eventI (.var (stateWidth ov)))).mapError fun r => s!"no questions: {repr r}"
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

/-- Each expression case's value, read back from the solver and decoded (`decode_run`), is `==` to what `eval` computes. -/
def exprCheck (solver : Solver) : IO Bool := do
  let mut ok := true
  for (slots, list) in [((bagsAndTables 3 : Ty → Nat), cases), ((bagsAndTables 3 : Ty → Nat), listCases),
      ((bagsAndTables 3 : Ty → Nat), eqCases), (reslots, reslotted)] do
    for (name, ⟨t, e⟩) in list do
      match scriptOf slots e with
      | .ok (L, script) =>
        match ← solver.run script with
        | .sat vs =>
          let same := match (vs.lookup 0).bind (decodeV L t) with
            | some y => Ty.deq t y (Expr.eval (G := []) .nil () e ())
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
        match ← solver.run script with
        | .unsat => pure ()
        | a => IO.println s!"smt-check: {name}: not unsat: {repr a}"; ok := false
      | .error m => IO.println s!"smt-check: {name}: {m}"; ok := false
  return ok

def freshCheck (solver : Solver) : IO Bool := do
  let mut ok := true
  for (step, index) in [(0, str! ""), (5, str! "order"), (2, str! "a b"), (40, str! "\"")] do
    match freshScript step index with
    | .ok (L, script) =>
      match ← solver.run script with
      | .sat vs =>
        let back := ((vs.lookup 0).bind (decodeV L .id)).bind (embedV L .id)
        if back.map (·.toTerm.print) != (embedV L .id ((freshOf index).eval (G := []) .nil () (step, ()))).map (·.toTerm.print) then
          IO.println s!"smt-check: fresh({step}, {index}): the solver's id differs from eval's"; ok := false
      | a => IO.println s!"smt-check: fresh({step}, {index}): {repr a}"; ok := false
    | .error m => IO.println s!"smt-check: fresh({step}, {index}): {m}"; ok := false
  return ok

def falseCheck (solver : Solver) : IO Bool := do
  match ← solver.run { asserts := [.bool false] } with
  | .unsat => return true
  | a => IO.println s!"smt-check: false is not unsat: {repr a}"; return false

/-- Every check, run in this order. The re-shared chain is last: its hang guard ends the process. -/
def checks : List (Solver → IO Bool) :=
  [termCheck, layoutCheck, unknownCheck, surrogateCheck, failClosedCheck, falseCheck, exprCheck, overflowCheck, freshCheck, familyCheck,
   fun _ => ownKindsCheck, fun _ => perSendCheck, directCheck, fun _ => reshareCheck 40]

def check (z3 : String) : IO Bool := do
  let mut ok := true
  for c in checks do
    unless ← c { path := z3 } do ok := false
  return ok

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--sizes"] => sizes none
  | ["--sizes", budget] => sizes (some budget)
  | [z3] => return if ← check z3 then 0 else 1
  | _ => IO.eprintln "usage: smt-check <z3 executable> | smt-check --sizes [budget file]"; return 3
