import Next.Ask.Agree
import Next.Ask.Question
import Next.Smt.Examples
import Next.Ask.Size

/-! A service that holds lists of any length: `Table(Id, List(Line))` in its state and `List(Line)`
in its events. Each handler and rule is asked of a state nobody wrote down, read on small values,
and its cost counted. -/

namespace Tazuna.Ask
namespace Stock

open Tazuna.Core Tazuna.Smt Tazuna.Ask.Agree

/-! ## The types -/

@[reducible] def Line : Ty :=
  .data "Line" (.cons "Line" (.cons (some "item") .id (.cons (some "amount") .int .nil)) .nil)

@[reducible] def Lines : Ty := .list Line

/-- How many of each item are left, and who holds what. -/
@[reducible] def Data : Ty :=
  .data "Data" (.cons "Data" (.cons (some "left") (.table .id .int)
    (.cons (some "orders") (.table .id Lines) .nil)) .nil)

@[reducible] def Ev : Ty :=
  .data "Event" (.cons "Delivered" (.cons (some "lines") Lines .nil)
    (.cons "OrderTaken" (.cons (some "order") .id (.cons (some "lines") Lines .nil)) .nil))

@[reducible] def Reserved : Ty :=
  .data "Reserved" (.cons "Reserved" (.cons (some "order") .id (.cons (some "item") .id
    (.cons (some "amount") .int .nil))) .nil)

/-! ## The service -/

variable {ctx : List Ty}

private def item (l : Term ctx Line) : Term ctx .id := Term.field 0 l
private def amount (l : Term ctx Line) : Term ctx .int := Term.field 1 l
private def left (d : Term ctx Data) : Term ctx (.table .id .int) := Term.field 0 d
private def orders (d : Term ctx Data) : Term ctx (.table .id Lines) := Term.field 1 d
private def fst {a b} (x : Term ctx (Two a b)) : Term ctx a := Term.field 0 x
private def snd {a b} (x : Term ctx (Two a b)) : Term ctx b := Term.field 1 x
private def bagOf (x : Term ctx Lines) : Term ctx (.bag Line) :=
  Term.op (.bagFromList Line) (Term.args1 x)
private def mkData (l : Term ctx (.table .id .int)) (o : Term ctx (.table .id Lines)) :
    Term ctx Data := Term.rcd (Term.args2 l o)

/-- `amount_of(lines, item)`. -/
def amountOf (lines : Term ctx Lines) (i : Term ctx .id) : Term ctx .int :=
  Term.op1 (.bagSum Line) (Term.args1 (bagOf lines))
    (.ite (Term.same (item Term.v0) i.wk) (amount Term.v0) (.int 0))

/-- `apply(data, event)`. -/
def applyT : Fn (Two Data Ev) Data :=
  .case (snd Term.v0)
    (.cons
      (.let_ (Term.op (.tableFromList .id .int rfl) (Term.args1
          (Term.op1 (.listMap Line (.pair .id .int)) (Term.args1 Term.v0)
            (Term.pair_ (item Term.v0) (.int 0)))))
        (.let_ (Term.op (.tableMerge .id .int rfl) (Term.args2 Term.v0 (left (fst Term.v2))))
          (.let_ (Term.op1 (.tableMapValues .id .int .int rfl) (Term.args1 Term.v0)
              (Term.add Term.v1 (amountOf Term.v4 Term.v0)))
            (mkData Term.v0 (orders (fst Term.v4))))))
      (.cons
        (.let_ (Term.op1 (.tableMapValues .id .int .int rfl) (Term.args1 (left (fst Term.v2)))
            (Term.minus Term.v1 (amountOf Term.v3 Term.v0)))
          (mkData Term.v0 (Term.op (.tableInsert .id Lines rfl)
            (Term.args3 (orders (fst Term.v3)) Term.v1 Term.v2))))
        .nil))

def noAmountBelowOne : Fn Lines .bool :=
  Term.op1 (.listAll Line) (Term.args1 Term.v0) (Term.le (.int 1) (amount Term.v0))

/-- `order`: every line finds enough left. -/
def isEnough : Fn (Two Data Lines) .bool :=
  Term.op1 (.listAll Line) (Term.args1 (snd Term.v0))
    (.case (Term.op (.tableGet .id .int rfl) (Term.args2 (left (fst Term.v1)) (item Term.v0)))
      (.cons (Term.le (amountOf (snd Term.v2) (item Term.v1)) Term.v0)
        (.cons (.bool false) .nil)))

/-- `tell_reserved`: one message for each line of an order. -/
def tellReserved : Fn Ev (.bag Reserved) :=
  .case Term.v0
    (.cons (Term.op (.bagFromList Reserved) (Term.args1 (Term.listOf [])))
      (.cons (Term.op1 (.bagMap Line Reserved) (Term.args1 (bagOf Term.v1))
        (Term.rcd (Term.args3 Term.v1 (item Term.v0) (amount Term.v0)))) .nil))

def neverLessThanNothing : Fn Data .bool :=
  Term.op1 (.tableAll .id .int rfl) (Term.args1 (left Term.v0)) (Term.le (.int 0) Term.v1)

/-- A list inside a table's value. -/
def noEmptyOrder : Fn Data .bool :=
  Term.op1 (.tableAll .id Lines rfl) (Term.args1 (orders Term.v0))
    (Term.and (Term.lt (.int 0) (Term.op (.listLength Line) (Term.args1 Term.v1)))
      (Term.at1 noAmountBelowOne Term.v1))

/-- A list inside an event of the past: each order taken is held as it was written. -/
def ordersAreHeld : Fn (Two Data (.bag Ev)) .bool :=
  Term.op1 (.bagAll Ev) (Term.args1 (snd Term.v0))
    (.case Term.v0
      (.cons (.bool true)
        (.cons (Term.same
          (Term.op (.tableGet .id Lines rfl) (Term.args2 (orders (fst Term.v3)) Term.v0))
          (Term.ok_ Term.v1)) .nil)))

/-! ## On small values -/

private def i0 : Val := .id (.outside 0)
private def i1 : Val := .id (.outside 1)
private def o0 : Val := .id (.outside 2)
private def o1 : Val := .id (.made 7 str!"order")
private def line (i : Val) (n : Int) : Val := .con 0 [i, .n n]
private def data (l : List (Val × Int)) (o : List (Val × List Val)) : Val :=
  .con 0 [.tbl (l.map fun e => (e.1, .n e.2)), .tbl (o.map fun e => (e.1, .lst e.2))]
private def delivered (ls : List Val) : Val := .con 0 [.lst ls]
private def taken (o : Val) (ls : List Val) : Val := .con 1 [o, .lst ls]

private def someLines : List (List Val) :=
  [[], [line i0 1], [line i1 0], [line i0 2, line i1 1], [line i0 1, line i0 2],
    [line i1 1, line i0 1, line i1 3]]
private def someData : List Val :=
  [data [] [], data [(i0, 3)] [], data [(i0, 2), (i1, 1)] [(o0, [line i0 1])],
    data [(i1, -1)] [(o0, []), (o1, [line i0 1, line i0 2])]]
private def someEvents : List Val :=
  someLines.map delivered ++ someLines.map (taken o1)

#guard Val.eqvAt Data
  (run applyT (two (data [(i0, 3)] []) (delivered [line i1 1, line i0 1, line i1 3]), PUnit.unit))
  (data [(i0, 4), (i1, 4)] [])
#guard answersAgree applyT
  ((someData.take 3).flatMap fun d => (someEvents.drop 3).map (two d))
#guard answersAgree tellReserved someEvents
#guard someLines.all fun ls => agrees noAmountBelowOne (.lst ls)
#guard someData.all fun d => someLines.all fun ls => agrees isEnough (two d (.lst ls))
#guard someData.all (agrees neverLessThanNothing)
#guard someData.all (agrees noEmptyOrder)
#guard someData.all fun d => someEvents.all fun e => someEvents.all fun e' =>
  agrees ordersAreHeld (two d (.bag [e, e']))

-- Two events of which neither constructor is known, and one that is either of two built here.
#guard someEvents.all fun e => someEvents.all fun e' =>
  agrees (Term.same (fst Term.v0) (snd Term.v0) : Fn (Two Ev Ev) _) (two e e')
#guard someLines.all fun ls => someEvents.all fun e =>
  agrees (Term.same (.ite (Term.lt (Term.op (.listLength Line) (Term.args1 (fst Term.v0))) (.int 2))
      (Term.inj 0 rfl (Term.args1 (fst Term.v0)))
      (Term.inj 1 rfl (Term.args2 (Term.op (.newId str!"order") (Term.args1 (fst (snd Term.v0)))) (fst Term.v0))))
    (snd (snd Term.v0)) : Fn (Two Lines (Two .fresh Ev)) _) (two (.lst ls) (two (.n 7) e))

/-! ## What a question costs -/

private def dataS : Shape Data := unknown ⟨"data", [], []⟩ Data
private def linesS : Shape Lines := unknown ⟨"lines", [], []⟩ Lines
private def orderS : Shape .id := unknown ⟨"order", [], []⟩ .id
private def pairS {a b : Ty} (x : Shape a) (y : Shape b) : Shape (Two a b) :=
  .con 0 rfl (.cons x (.cons y .nil))
private def asked {a t : Ty} (f : Fn a t) (x : Shape a) : Shape t := ask f 0 (x, PUnit.unit)

private def afterDelivered : Shape Data :=
  asked applyT (pairS dataS (.con 0 rfl (.cons linesS .nil)))
private def afterTaken : Shape Data :=
  asked applyT (pairS dataS (.con 1 rfl (.cons orderS (.cons linesS .nil))))

private def cost (e : Exp) : Nat × Nat := (e.nodes, e.shared)

#guard (Shape.nodes 0 dataS, Shape.nodes 0 afterDelivered, Shape.nodes 0 afterTaken) == (15, 55, 51)
#guard cost (asked isEnough (pairS dataS linesS)).toExp == (41, 25)
#guard cost (asked neverLessThanNothing afterDelivered).toExp == (48, 25)
#guard cost (asked neverLessThanNothing afterTaken).toExp == (29, 20)
#guard cost (asked noEmptyOrder afterTaken).toExp == (45, 25)
#guard cost (asked ordersAreHeld (unknown ⟨"x", [], []⟩ _)).toExp == (44, 27)

-- What a sum here is over is seen to be finite.
#guard [asked neverLessThanNothing afterDelivered, asked neverLessThanNothing afterTaken,
  asked isEnough (pairS dataS linesS)].all (Smt.Examples.finite ·.toExp == (1, 1))

/-! ## A question answered

A delivery of any number of lines leaves no item below zero. Its sum has no bound, and the picks say
of it only that a sum below zero is over something below zero. -/

private abbrev unknowns : Unknowns := [("data", Data), ("lines", Lines)]
private def dataV : Term unknowns.tys Data := Term.v0
private def linesV : Term unknowns.tys Lines := Term.v1
private def delivery : Term unknowns.tys Data := Term.at1 applyT
  (Term.rcd (Term.args2 dataV (Term.inj 0 rfl (Term.args1 linesV))))

private def linesAreMore : Term unknowns.tys .bool := Term.at1 noAmountBelowOne linesV

private def neverBelow (ps : List (Term unknowns.tys .bool)) : List Exp :=
  unknowns.question (Term.at1 neverLessThanNothing dataV :: ps)
    (Term.at1 neverLessThanNothing delivery)

private def steps : List (Work → List Pick) :=
  [Smt.Examples.reachAll, Smt.Examples.atReached, Smt.Examples.reachAll, Smt.Examples.atReached]

/-- How many commands a script has, where it has a text. -/
private def written (cs : List Command) : Option Nat := (text cs).map fun _ => cs.length

-- z3 answers `unsat`. Without the last step, or where the lines may hold less than nothing, `sat`.
#guard written (Smt.Examples.after (neverBelow [linesAreMore]) steps).script == some 173
#guard written (Smt.Examples.after (neverBelow [linesAreMore]) (steps.take 3)).script == some 161
#guard written (Smt.Examples.after (neverBelow []) steps).script == some 147

end Stock
end Tazuna.Ask
