import Next.Core
import Next.Prove.Question

/-! Every question of a stock: a delivery and an order of any number of lines, against rules that add
up lists inside a table and lists inside the past. -/

namespace Tazuna.Prove.Stock

open Tazuna.Core Tazuna.Ask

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

@[reducible] def Past : Ty := .bag Ev

structure Spec where
  name : String := "stock"
  /-- an order needs enough for all its lines of an item, not just for each -/
  sumsLines : Bool := true
  deliverIsMore : Bool := true
  orderIsMore : Bool := true
  /-- where an item was there and comes again, what was there stays -/
  leftWins : Bool := true
  newItems : Bool := true
  tellsAmount : Bool := true
  /-- where the mistake has to show, and nowhere else: written down before it was run -/
  foreseen : List (String × String) := []

def mistakes : List Spec :=
  [{ name := "each line is checked alone", sumsLines := false
     foreseen := [("order", "never less than nothing")] },
   { name := "a delivery may take away", deliverIsMore := false
     foreseen := [("deliver", "never less than nothing")] },
   { name := "an order may be of less than nothing", orderIsMore := false
     foreseen := [("order", "no order holds less than one")] },
   { name := "a delivery forgets what was there", leftWins := false
     foreseen := [("deliver", "left is what came less what went")] },
   { name := "a new item gets no row", newItems := false
     foreseen := [("deliver", "each item told of has a row")] },
   { name := "one of each line is told", tellsAmount := false
     foreseen := [("order", "what is told adds up")] }]

variable {ctx : List Ty} (sp : Spec)

def item (l : Term ctx Line) : Term ctx .id := Term.field 0 l
def amount (l : Term ctx Line) : Term ctx .int := Term.field 1 l
def left (d : Term ctx Data) : Term ctx (.table .id .int) := Term.field 0 d
def orders (d : Term ctx Data) : Term ctx (.table .id Lines) := Term.field 1 d

def eachLine (lines : Term ctx Lines) (f : Term (Line :: ctx) .bool) : Term ctx .bool :=
  Term.op1 (.listAll Line) (Term.args1 lines) f

def each (p : Term ctx Past) (f : Term (Ev :: ctx) .bool) : Term ctx .bool :=
  Term.op1 (.bagAll Ev) (Term.args1 p) f

/-- `amount_of(lines, item)`. -/
def amountOf (lines : Term ctx Lines) (i : Term ctx .id) : Term ctx .int :=
  Term.op1 (.bagSum Line) (Term.args1 (Term.op (.bagFromList Line) (Term.args1 lines)))
    (.ite (Term.same (item Term.v0) i.wk) (amount Term.v0) (.int 0))

def apply (d : Term ctx Data) (e : Term ctx Ev) : Term ctx Data :=
  let new : Term (Lines :: ctx) (.table .id .int) :=
    Term.op (.tableFromList .id .int rfl) (Term.args1
      (Term.op1 (.listMap Line (.pair .id .int)) (Term.args1 Term.v0)
        (Term.pair_ (item Term.v0) (.int 0))))
  let old := left d.wk
  let all := if !sp.newItems then old
    else Term.op (.tableMerge .id .int rfl) (if sp.leftWins then Term.args2 new old else Term.args2 old new)
  .case e
    (.cons
      (Term.rcd (Term.args2
        (Term.op1 (.tableMapValues .id .int .int rfl) (Term.args1 all)
          (Term.add Term.v1 (amountOf Term.v2 Term.v0)))
        (orders d.wk)))
      (.cons
        (Term.rcd (Term.args2
          (Term.op1 (.tableMapValues .id .int .int rfl) (Term.args1 (left d.wk2))
            (Term.minus Term.v1 (amountOf Term.v3 Term.v0)))
          (Term.op (.tableInsert .id Lines rfl) (Term.args3 (orders d.wk2) Term.v0 Term.v1))))
        .nil))

def noneBelowOne (lines : Term ctx Lines) : Term ctx .bool :=
  eachLine lines (Term.le (.int 1) (amount Term.v0))

/-- `order`: every line finds enough left. -/
def isEnough (d : Term ctx Data) (lines : Term ctx Lines) : Term ctx .bool :=
  eachLine lines
    (.case (Term.op (.tableGet .id .int rfl) (Term.args2 (left d.wk) (item Term.v0)))
      (.cons (Term.le (if sp.sumsLines then amountOf lines.wk2 (item Term.v1) else amount Term.v1) Term.v0)
        (.cons (.bool false) .nil)))

def told (order : Term ctx .id) (lines : Term ctx Lines) : Term ctx (.bag Reserved) :=
  Term.op1 (.bagMap Line Reserved) (Term.args1 (Term.op (.bagFromList Line) (Term.args1 lines)))
    (Term.rcd (Term.args3 order.wk (item Term.v0) (if sp.tellsAmount then amount Term.v0 else .int 1)))

/-- What the past adds up to for an item: what came, less what went. -/
def cameLessWent (p : Term ctx Past) (i : Term ctx .id) : Term ctx .int :=
  Term.minus
    (Term.op1 (.bagSum Ev) (Term.args1 p)
      (.case Term.v0 (.cons (amountOf Term.v0 i.wk2) (.cons (.int 0) .nil))))
    (Term.op1 (.bagSum Ev) (Term.args1 p)
      (.case Term.v0 (.cons (.int 0) (.cons (amountOf Term.v1 i.wk3) .nil))))

def rules (d : Term ctx Data) (p : Term ctx Past) : List (String × Term ctx .bool) :=
  let hasRow {ctx} (d : Term ctx Data) (l : Term ctx Line) : Term ctx .bool :=
    Term.ne (Term.op (.tableGet .id .int rfl) (Term.args2 (left d) (item l))) (Term.err_ Term.nilV)
  [("never less than nothing", Term.op1 (.tableAll .id .int rfl) (Term.args1 (left d))
      (Term.le (.int 0) Term.v1)),
    ("no order holds less than one", Term.op1 (.tableAll .id Lines rfl) (Term.args1 (orders d))
      (noneBelowOne Term.v1)),
    ("each order taken is held", each p
      (.case Term.v0 (.cons (.bool true) (.cons
        (Term.same (Term.op (.tableGet .id Lines rfl) (Term.args2 (orders d.wk3) Term.v0))
          (Term.ok_ Term.v1)) .nil)))),
    ("each item told of has a row", each p
      (.case Term.v0 (.cons (eachLine Term.v0 (hasRow d.wk3 Term.v0))
        (.cons (eachLine Term.v1 (hasRow d.wk3.wk Term.v0)) .nil)))),
    ("left is what came less what went", Term.op1 (.tableAll .id .int rfl) (Term.args1 (left d))
      (Term.same Term.v1 (cameLessWent p.wk2 Term.v0)))]

abbrev state : Unknowns := [("data", Data), ("past", Past), ("fresh", .fresh), ("lines", Lines)]

def questions : List Question :=
  let d : Term state.tys Data := Term.v0
  let p : Term state.tys Past := Term.v1
  let lines : Term state.tys Lines := Term.v3
  let order : Term state.tys .id := Term.op (.newId str!"order") (Term.args1 Term.v2)
  let isNew : List (Term state.tys .bool) :=
    [Term.op1 (.tableAll .id Lines rfl) (Term.args1 (orders d)) (Term.ne Term.v0 order.wk2),
      each p (.case Term.v0 (.cons (.bool true) (.cons (Term.ne Term.v0 order.wk3) .nil)))]
  let writes (move : String) (extra : List (Term state.tys .bool)) (e : Term state.tys Ev)
      (more : List (String × Term state.tys .bool)) : List Question :=
    (rules (apply sp d e) (Term.op (.bagInsert Ev) (Term.args2 p e)) ++ more).map fun (rule, goal) =>
      { move, rule, us := state, goal, premises := isNew ++ (rules d p).map (·.2) ++ extra }
  writes "deliver" (if sp.deliverIsMore then [noneBelowOne lines] else [])
    (Term.inj 0 rfl (Term.args1 lines)) [] ++
  writes "order" ((if sp.orderIsMore then [noneBelowOne lines] else []) ++ [isEnough sp d lines])
    (Term.inj 1 rfl (Term.args2 order lines))
    [("what is told adds up", eachLine lines (Term.same (amountOf lines.wk (item Term.v0))
      (Term.op1 (.bagSum Reserved) (Term.args1 (told sp order.wk lines.wk))
        (.ite (Term.same (Term.field 1 Term.v0) (item Term.v1)) (Term.field 2 Term.v0) (.int 0)))))]

#guard (questions {}).length == 11

/-- A question with as many stocks beside it, of which it needs nothing: what the rules of a service cost
a question that they do not matter to. -/
def beside (q : Question) : Nat → Question
  | 0 => q
  | n + 1 =>
    let q := beside q n
    { q with
      us := (s!"stock{n}", Data) :: (s!"events{n}", Past) :: q.us
      premises := q.premises.map (·.wk.wk) ++ (rules Term.v0 Term.v1).map (·.2)
      goal := q.goal.wk.wk }

end Tazuna.Prove.Stock
