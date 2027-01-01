import Tazuna.Core.Value
import Tazuna.Core.Write

/-! What the built-ins do at their edges, each as a closed term read over values. -/

namespace Tazuna.Core
namespace Examples

/-- The term is worth this value, as the language's own `==` says. -/
private def gives {t : Ty} (e : Term [] t) (v : Val) : Bool := Val.eqvAt t (run e PUnit.unit) v

/-- No spec writes an instant, so the ones here come in from the context. -/
private def gives2 {a b t : Ty} (e : Term [a, b] t) (x y v : Val) : Bool :=
  Val.eqvAt t (run e (x, y, PUnit.unit)) v

private def day (n : Int) : Term [] .date := Term.op .dateFromEpochDay (Term.args1 (.int n))

@[reducible] private def Point : Ty :=
  .data "Point" (.cons "Point" (.cons (some "x") .int (.cons (some "y") .int .nil)) .nil)

private def point (x y : Int) : Term [] Point := Term.rcd (Term.args2 (.int x) (.int y))

/-! ## Whole numbers: Gleam's edges -/

#guard gives (Term.op .div (Term.args2 (.int (-7)) (.int 2))) (.n (-3))
#guard gives (Term.op .mod (Term.args2 (.int (-7)) (.int 2))) (.n (-1))
#guard gives (Term.op .div (Term.args2 (.int 7) (.int (-2)))) (.n (-3))
#guard gives (Term.op .mod (Term.args2 (.int 7) (.int (-2)))) (.n 1)
#guard gives (Term.op .div (Term.args2 (.int 7) (.int 0))) (.n 0)
#guard gives (Term.op .mod (Term.args2 (.int 7) (.int 0))) (.n 0)

/-! ## Text: code points, not graphemes -/

-- "e" and U+0301 COMBINING ACUTE ACCENT are one grapheme and two code points.
#guard gives (Term.op .strLength (Term.args1 (.str str!"e\u0301"))) (.n 2)
#guard gives (Term.op .strLength (Term.args1 (.str str!"😀"))) (.n 1)
#guard gives (Term.op .strLength (Term.args1 (.str str!""))) (.n 0)
#guard gives (Term.op .strAppend (Term.args2 (.str str!"ab") (.str str!"c"))) (.s str!"abc")
#guard gives (Term.same (.str str!"a") (.str str!"a")) (.b true)
#guard gives (Term.same (.str str!"a") (.str str!"b")) (.b false)

/-! ## Time and dates: which way round the difference runs -/

#guard gives2 (a := .instant) (b := .instant)
  (Term.op .instantDiff (Term.args2 Term.v0 Term.v1)) (.n 10) (.n 3) (.n (-7))
#guard gives2 (a := .instant) (b := .instant)
  (Term.op .instantIsBefore (Term.args2 Term.v0 Term.v1)) (.n 3) (.n 3) (.b false)
#guard gives2 (a := .instant) (b := .duration)
  (Term.op .instantAdd (Term.args2 Term.v0 Term.v1)) (.n 3) (.n 4) (.n 7)
#guard gives (Term.op .dateDaysBetween (Term.args2 (day 5) (day 2))) (.n (-3))
#guard gives (Term.op .dateDaysBetween (Term.args2 (day 2) (day 5))) (.n 3)
#guard gives (Term.op .dateAddDays (Term.args2 (day 5) (.int (-6)))) (.n (-1))
#guard gives (day 0) (.n 0)
#guard gives (Term.same (day 5) (Term.op .dateAddDays (Term.args2 (day 2) (.int 3)))) (.b true)
#guard gives (Term.op .durationDays (Term.args1 (.int 1))) (.n 86400000)
#guard gives (Term.op .durationHours (Term.args1 (.int 1))) (.n 3600000)
#guard gives (Term.op .durationAdd (Term.args2
  (Term.op .durationMinutes (Term.args1 (.int 1)))
  (Term.op .durationSeconds (Term.args1 (.int 1))))) (.n 61000)

/-! ## Ids: where one comes from, and nothing else -/

private def made (label : Gleam.Str) : Term [.fresh] .id := Term.op (.newId label) (Term.args1 Term.v0)
private def inStep3 {t : Ty} (e : Term [.fresh] t) (v : Val) : Bool := Val.eqvAt t (run e (.n 3, PUnit.unit)) v

#guard inStep3 (made str!"task") (.id (.made 3 str!"task"))
#guard inStep3 (Term.same (made str!"task") (made str!"task")) (.b true)
#guard inStep3 (Term.same (made str!"task") (made str!"mail")) (.b false)

/-! ## Tables -/

private def empt : Term [] (.table .int .str) := Term.op (.tableNew .int .str rfl) .nil

private def ins (t : Term [] (.table .int .str)) (k : Int) (v : Gleam.Str) :
    Term [] (.table .int .str) :=
  Term.op (.tableInsert .int .str rfl) (Term.args3 t (.int k) (.str v))

private def size (t : Term [] (.table .int .str)) : Term [] .int :=
  Term.op (.tableSize .int .str rfl) (Term.args1 t)

private def get (t : Term [] (.table .int .str)) (k : Int) : Term [] (.res .str .nil) :=
  Term.op (.tableGet .int .str rfl) (Term.args2 t (.int k))

-- A key written twice keeps one row, and the later value wins.
#guard gives (size (ins (ins empt 1 str!"a") 1 str!"b")) (.n 1)
#guard gives (get (ins (ins empt 1 str!"a") 1 str!"b") 1) (.con 0 [.s str!"b"])
#guard gives (get empt 1) (.con 1 [.con 0 []])
#guard gives (size (Term.op (.tableDelete .int .str rfl) (Term.args2 (ins empt 1 str!"a") (.int 1)))) (.n 0)

-- `from_list`: a later pair replaces the value of an earlier one.
#guard gives (size (Term.op (.tableFromList .int .str rfl) (Term.args1 (Term.listOf
  [Term.pair_ (.int 1) (.str str!"a"), Term.pair_ (.int 1) (.str str!"b")])))) (.n 1)
#guard gives (get (Term.op (.tableFromList .int .str rfl) (Term.args1 (Term.listOf
  [Term.pair_ (.int 1) (.str str!"a"), Term.pair_ (.int 1) (.str str!"b")]))) 1) (.con 0 [.s str!"b"])

-- `merge`: the second table's value wins, and the keys of both are there.
#guard gives (size (Term.op (.tableMerge .int .str rfl)
  (Term.args2 (ins (ins empt 1 str!"a") 2 str!"b") (ins empt 2 str!"c")))) (.n 2)
#guard gives (get (Term.op (.tableMerge .int .str rfl)
  (Term.args2 (ins (ins empt 1 str!"a") 2 str!"b") (ins empt 2 str!"c"))) 2) (.con 0 [.s str!"c"])

-- Two tables with the same rows are equal, whichever order they were written in.
#guard gives (Term.same (ins (ins empt 1 str!"a") 2 str!"b") (ins (ins empt 2 str!"b") 1 str!"a")) (.b true)
#guard gives (Term.same (ins empt 1 str!"a") (ins empt 1 str!"b")) (.b false)
#guard gives (Term.same (ins empt 1 str!"a") empt) (.b false)

-- A table keyed by a custom type.
private def pointTable : Term [] (.table Point .int) :=
  Term.op (.tableInsert Point .int rfl) (Term.args3
    (Term.op (.tableInsert Point .int rfl)
      (Term.args3 (Term.op (.tableNew Point .int rfl) .nil) (point 1 2) (.int 7)))
    (point 1 2) (.int 8))

#guard gives (Term.op (.tableSize Point .int rfl) (Term.args1 pointTable)) (.n 1)
#guard gives (Term.op (.tableGet Point .int rfl) (Term.args2 pointTable (point 1 2))) (.con 0 [.n 8])
#guard gives (Term.op (.tableGet Point .int rfl) (Term.args2 pointTable (point 2 1))) (.con 1 [.con 0 []])

-- The walking built-ins.
private def three : Term [] (.table .int .str) := ins (ins (ins empt 1 str!"a") 2 str!"") 3 str!"c"

#guard gives (Term.op1 (.tableAll .int .str rfl) (Term.args1 three)
  (Term.ne Term.v1 (.str str!""))) (.b false)
#guard gives (Term.op1 (.tableAny .int .str rfl) (Term.args1 three)
  (Term.same Term.v1 (.str str!""))) (.b true)
#guard gives (Term.op1 (.tableCount .int .str rfl) (Term.args1 three)
  (Term.ne Term.v1 (.str str!""))) (.n 2)
#guard gives (Term.op (.tableSize .int .str rfl) (Term.args1
  (Term.op1 (.tableFilter .int .str rfl) (Term.args1 three) (Term.ne Term.v1 (.str str!""))))) (.n 2)
#guard gives (Term.op (.tableGet .int .int rfl) (Term.args2
  (Term.op1 (.tableMapValues .int .str .int rfl) (Term.args1 three)
    (Term.op .strLength (Term.args1 Term.v1))) (.int 3))) (.con 0 [.n 1])
#guard gives (Term.op (.bagSize .int) (Term.args1
  (Term.op (.tableKeys .int .str rfl) (Term.args1 three)))) (.n 3)
#guard gives (Term.op (.bagContains .str) (Term.args2
  (Term.op (.tableValues .int .str rfl) (Term.args1 three)) (.str str!"c"))) (.b true)

/-! ## Bags: how often an item is there, and no order -/

private def bagOf (xs : List Int) : Term [] (.bag .int) :=
  Term.op (.bagFromList .int) (Term.args1 (Term.listOf (xs.map fun n => Term.int n)))

#guard gives (Term.same (bagOf [1, 2, 2]) (bagOf [2, 2, 1])) (.b true)
#guard gives (Term.same (bagOf [1, 2, 2]) (bagOf [1, 1, 2])) (.b false)
#guard gives (Term.same (bagOf [1, 2]) (bagOf [1, 2, 2])) (.b false)
#guard gives (Term.same (bagOf []) (bagOf [])) (.b true)
#guard gives (Term.op (.bagSize .int) (Term.args1
  (Term.op (.bagInsert .int) (Term.args2 (bagOf [1, 1]) (.int 1))))) (.n 3)
#guard gives (Term.op1 (.bagSum .int) (Term.args1 (bagOf [1, 2, 3])) Term.v0) (.n 6)
#guard gives (Term.op1 (.bagCount .int) (Term.args1 (bagOf [1, 2, 3]))
  (Term.lt (.int 1) Term.v0)) (.n 2)
#guard gives (Term.op1 (.bagAll .int) (Term.args1 (bagOf [])) (.bool false)) (.b true)
#guard gives (Term.op1 (.bagAny .int) (Term.args1 (bagOf [])) (.bool true)) (.b false)

-- `min_by` and `max_by` pick one item or say why they cannot.
#guard gives (Term.op1 (.bagMinBy .int) (Term.args1 (bagOf [3, 1, 2])) Term.v0) (.con 0 [.n 1])
#guard gives (Term.op1 (.bagMaxBy .int) (Term.args1 (bagOf [3, 1, 2])) Term.v0) (.con 0 [.n 3])
#guard gives (Term.op1 (.bagMinBy .int) (Term.args1 (bagOf [])) Term.v0) (.con 1 [.con 0 []])
#guard gives (Term.op1 (.bagMinBy .int) (Term.args1 (bagOf [1, 1])) Term.v0) (.con 1 [.con 1 []])
-- Two items of one key tie even where another item is further away.
#guard gives (Term.op1 (.bagMinBy .int) (Term.args1 (bagOf [1, 1, 5])) Term.v0) (.con 1 [.con 1 []])

/-! ## Lists -/

#guard gives (Term.op (.listLength .int) (Term.args1 (Term.listOf [Term.int 1, Term.int 2]))) (.n 2)
#guard gives (Term.op (.listContains .int) (Term.args2
  (Term.listOf [Term.int 1, Term.int 2]) (.int 2))) (.b true)
#guard gives (Term.op1 (.listSum .int) (Term.args1 (Term.listOf [Term.int 1, Term.int 2]))
  Term.v0) (.n 3)
#guard gives (Term.op1 (.listAll .int) (Term.args1 (Term.listOf [Term.int 1, Term.int 2]))
  (Term.lt (.int 0) Term.v0)) (.b true)
#guard gives (Term.op1 (.listAny .int) (Term.args1 (Term.listOf ([] : List (Term [] .int))))
  (.bool true)) (.b false)
#guard gives (Term.op (.listLength .str) (Term.args1
  (Term.op1 (.listMap .int .str) (Term.args1 (Term.listOf [Term.int 1])) (.str str!"x")))) (.n 1)

/-! ## The forms -/

-- `case` reads a field; `&&` and `||` do not run the arm they do not take.
#guard gives (Term.field 1 (point 4 5)) (.n 5)
#guard gives (Term.and (.bool false) (.bool true)) (.b false)
#guard gives (Term.imp (.bool false) (.bool false)) (.b true)
#guard gives (Term.or (.bool true) (.bool false)) (.b true)
#guard gives (Term.same (point 1 2) (point 1 2)) (.b true)
#guard gives (Term.same (point 1 2) (point 1 3)) (.b false)
#guard gives (.let_ (Term.int 2) (Term.add Term.v0 Term.v0)) (.n 4)

end Examples
end Tazuna.Core
