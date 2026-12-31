import Next.Questions.Samples.Write

/-! One command with many lines: an order takes all of them or none. -/

namespace Tazuna.Questions.Stock

open Tazuna.Core Tazuna.Meaning

@[reducible] def Line : Ty := .record "Line" (.cons (some "item") .id (.cons (some "amount") .int .nil))
@[reducible] def Lines : Ty := .list Line
@[reducible] def Reserved : Ty := .record "Reserved"
  (.cons (some "order") .id (.cons (some "item") .id (.cons (some "amount") .int .nil)))
@[reducible] def topics : Topics := [⟨"reservations", Reserved⟩]
@[reducible] def reservations : topics.One := ⟨0, by decide⟩
@[reducible] def Data : Ty := .record "Data"
  (.cons (some "left") (.table .id .int) (.cons (some "orders") (.table .id Lines) .nil))
@[reducible] def Event : Ty := .data "Event"
  (.cons "Delivered" (.cons (some "lines") Lines .nil)
  (.cons "OrderTaken" (.cons (some "order") .id (.cons (some "lines") Lines .nil)) .nil))
@[reducible] def Caller : Ty := .data "Caller" (.cons "Shop" .nil .nil)
@[reducible] def Refusal : Ty := .data "Refusal" (.cons "NotEnough" .nil .nil)

variable {ctx : List Ty}

def left (d : Term ctx Data) : Term ctx (.table .id .int) := Term.field 0 d
def orders (d : Term ctx Data) : Term ctx (.table .id Lines) := Term.field 1 d
def itemOf (l : Term ctx Line) : Term ctx .id := Term.field 0 l
def amount (l : Term ctx Line) : Term ctx .int := Term.field 1 l
def amountOf (lines : Term ctx Lines) (item : Term ctx .id) : Term ctx .int :=
  bagSum (bagFrom lines) fun l => .ite (Term.same (itemOf l) item.wk) (amount l) (.int 0)

structure Mistakes where
  looksAtOneLine : Bool := false
  anyAmount : Bool := false
  takesNothing : Bool := false
  promisesOneItem : Bool := false

variable (m : Mistakes)

def isShop {a : Ty} : Term [.ask Caller a] .bool := fn1 fun x => Term.same (who x) (Term.inj 0 rfl .nil)
def noAmountBelowOne : Rule [Lines] :=
  ⟨"no_amount_below_one", Term.op1 (.listAll Line) (Term.args1 Term.v0) (Term.le (.int 1) (amount Term.v0))⟩

def apply : Term [Data, Event] Data := fn2 fun d e => .case e
  (on1 (fun lines =>
    let new := Term.op (.tableFromList .id .int rfl) 
      (Term.args1 (listMap lines fun l => Term.pair_ (itemOf l) (.int 0)))
    let all := Term.op (.tableMerge .id .int rfl) (Term.args2 new (left d))
    Term.rcd (Term.args2 (rowsMap all fun item n => Term.add n (amountOf lines item)) (orders d)))
  (on2 (fun order lines => Term.rcd (Term.args2
    (if m.takesNothing then left d else rowsMap (left d) fun item n => Term.minus n (amountOf lines item))
    (rowPut (orders d) order lines))) .nil))

def service : Service topics where
  name := "stock"
  data := Data
  event := Event
  start := Term.rcd (Term.args2 rows0 rows0)
  apply := apply m
  commands := [
    { name := "deliver", caller := Caller, payload := Lines, refusal := Refusal, allows := isShop
      requires := if m.anyAmount then [] else [noAmountBelowOne]
      events := tree fun _ ask _ => .leaf (.ok [Term.inj 0 rfl (Term.args1 (what ask))]), ensures := [] },
    { name := "order", caller := Caller, payload := Lines, refusal := Refusal, allows := isShop
      requires := [noAmountBelowOne]
      events := tree fun d ask step => .ite
        (eachIn (what ask) fun l => .case (rowOf (left d) (itemOf l))
          (on1 (fun n => if m.looksAtOneLine then Term.le (amount l) n
            else Term.le (amountOf (what ask) (itemOf l)) n) (on1 (fun _ => no) .nil)))
        (.leaf (.ok [Term.inj 1 rfl (Term.args2 (newId str!"order" step) (what ask))]))
        (.leaf (.error (Term.inj 0 rfl .nil)))
      ensures := [] }]
  outputs := [{
    topic := reservations
    promises := if m.promisesOneItem then [⟨"an_order_reserves_one_item", fn3 fun x _ past => Term.not
      (said past reservations fun y => Term.and (Term.same (Term.field 0 x) (Term.field 0 y))
        (Term.ne (Term.field 1 x : Term _ .id) (Term.field 1 y)))⟩] else []
    messages := fn1 fun e => .case e (.cons (Term.bagOf []) (on2 (fun order lines =>
      bagMap (bagFrom lines) fun l => Term.rcd (Term.args3 order (itemOf l) (amount l))) .nil)) }]
  always := [⟨"never_less_than_nothing", fn2 fun d _ => rowsAll (left d) fun _ n => Term.le (.int 0) n⟩]

def spec (m : Mistakes := {}) : Spec := { topics := topics, services := [service m], externals := [] }

#guard (unfit spec).isEmpty

end Tazuna.Questions.Stock
