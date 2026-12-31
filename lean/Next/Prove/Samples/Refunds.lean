import Next.Core
import Next.Prove.Question

/-! Every question of a till: what was taken for an order and what was given back, with rules that hold
a row against sums over the past, a total against the table and against the past, and count both. -/

namespace Tazuna.Prove.Refunds

open Tazuna.Core Tazuna.Ask

@[reducible] def Row : Ty :=
  .data "Row" (.cons "Row" (.cons (some "taken") .int (.cons (some "back") .int .nil)) .nil)

@[reducible] def Data : Ty :=
  .data "Data" (.cons "Data" (.cons (some "rows") (.table .id Row)
    (.cons (some "all_back") .int .nil)) .nil)

@[reducible] def Ev : Ty :=
  .data "Event" (.cons "Taken" (.cons (some "order") .id (.cons (some "amount") .int .nil))
    (.cons "Refunded" (.cons (some "order") .id (.cons (some "amount") .int .nil))
      (.cons "Forgotten" (.cons (some "order") .id .nil) .nil)))

@[reducible] def Past : Ty := .bag Ev

structure Spec where
  name : String := "refunds"
  /-- no more is given back than was taken -/
  checks : Bool := true
  counts : Bool := true
  /-- an order may be forgotten, its row with it -/
  forgets : Bool := false
  most : Int := 5
  /-- where the mistake has to show, and nowhere else: written down before it was run -/
  foreseen : List (String × String) := []

def mistakes : List Spec :=
  [{ name := "nothing is checked", checks := false
     foreseen := [("refund", "never more back than taken"), ("refund", "the past gives no more back than it took")] },
   { name := "the total is not counted", counts := false
     foreseen := [("refund", "the total is that of the rows"), ("refund", "the total is that of the past")] },
   { name := "an order is forgotten", forgets := true
     foreseen := [("forget", "each order told of has a row"), ("forget", "the total is that of the rows"),
       ("forget", "as many rows as were taken")] },
   { name := "at most four", most := 4
     foreseen := [("take", "at most so many")] }]

variable {ctx : List Ty} (sp : Spec)

def rows (d : Term ctx Data) : Term ctx (.table .id Row) := Term.field 0 d
def allBack (d : Term ctx Data) : Term ctx .int := Term.field 1 d
def taken (r : Term ctx Row) : Term ctx .int := Term.field 0 r
def back (r : Term ctx Row) : Term ctx .int := Term.field 1 r
def mkData (r : Term ctx (.table .id Row)) (n : Term ctx .int) : Term ctx Data := Term.rcd (Term.args2 r n)
def get (d : Term ctx Data) (o : Term ctx .id) : Term ctx (.res Row .nil) :=
  Term.op (.tableGet .id Row rfl) (Term.args2 (rows d) o)
def size (d : Term ctx Data) : Term ctx .int := Term.op (.tableSize .id Row rfl) (Term.args1 (rows d))

def eachRow (d : Term ctx Data) (f : Term (.id :: Row :: ctx) .bool) : Term ctx .bool :=
  Term.op1 (.tableAll .id Row rfl) (Term.args1 (rows d)) f

def each (p : Term ctx Past) (f : Term (Ev :: ctx) .bool) : Term ctx .bool :=
  Term.op1 (.bagAll Ev) (Term.args1 p) f

def apply (d : Term ctx Data) (e : Term ctx Ev) : Term ctx Data :=
  let put {ctx} (d : Term ctx Data) (o : Term ctx .id) (r : Term ctx Row) : Term ctx (.table .id Row) :=
    Term.op (.tableInsert .id Row rfl) (Term.args3 (rows d) o r)
  .case e
    (.cons (mkData (put d.wk2 Term.v0 (Term.rcd (Term.args2 Term.v1 (.int 0)))) (allBack d.wk2))
      (.cons
        (.case (get d.wk2 Term.v0)
          (.cons (mkData
              (put d.wk3 Term.v1 (Term.rcd (Term.args2 (taken Term.v0) (Term.add (back Term.v0) Term.v2))))
              (if sp.counts then Term.add (allBack d.wk3) Term.v2 else allBack d.wk3))
            (.cons d.wk3 .nil)))
        (.cons (mkData (Term.op (.tableDelete .id Row rfl) (Term.args2 (rows d.wk) Term.v0)) (allBack d.wk))
          .nil)))

/-- What was taken for an order, or given back, by the past. -/
def sumOf (p : Term ctx Past) (refunds : Bool) (o : Term ctx .id) : Term ctx .int :=
  let one : Term (.id :: .int :: Ev :: ctx) .int := .ite (Term.same Term.v0 o.wk3) Term.v1 (.int 0)
  let no : Term (.id :: .int :: Ev :: ctx) .int := .int 0
  Term.op1 (.bagSum Ev) (Term.args1 p)
    (.case Term.v0 (.cons (if refunds then no else one) (.cons (if refunds then one else no)
      (.cons (.int 0) .nil))))

def isTaken (e : Term ctx Ev) : Term ctx .bool :=
  .case e (.cons (.bool true) (.cons (.bool false) (.cons (.bool false) .nil)))

def rules (d : Term ctx Data) (p : Term ctx Past) : List (String × Term ctx .bool) :=
  let hasRow {ctx} (d : Term ctx Data) (o : Term ctx .id) : Term ctx .bool :=
    Term.ne (get d o) (Term.err_ Term.nilV)
  let taken1 : Term (.id :: .int :: Ev :: ctx) .bool :=
    Term.same (Term.op1 (.bagCount Ev) (Term.args1 p.wk3)
      (.case Term.v0 (.cons (Term.same Term.v0 Term.v3) (.cons (.bool false) (.cons (.bool false) .nil)))))
      (.int 1)
  [("a row says what was taken and given back", eachRow d (Term.and
      (Term.same (taken Term.v1) (sumOf p.wk2 false Term.v0))
      (Term.same (back Term.v1) (sumOf p.wk2 true Term.v0)))),
    ("each order told of has a row", each p (.case Term.v0
      (.cons (hasRow d.wk3 Term.v0) (.cons (hasRow d.wk3 Term.v0) (.cons (.bool true) .nil))))),
    ("the total is that of the rows", Term.same (allBack d)
      (Term.op1 (.bagSum Row) (Term.args1 (Term.op (.tableValues .id Row rfl) (Term.args1 (rows d))))
        (back Term.v0))),
    ("the total is that of the past", Term.same (allBack d)
      (Term.op1 (.bagSum Ev) (Term.args1 p)
        (.case Term.v0 (.cons (.int 0) (.cons Term.v1 (.cons (.int 0) .nil)))))),
    ("as many rows as were taken", Term.same (size d)
      (Term.op1 (.bagCount Ev) (Term.args1 p) (isTaken Term.v0))),
    ("at most so many", Term.le (size d) (.int sp.most)),
    ("taken once", each p (.case Term.v0
      (.cons taken1 (.cons (.bool true) (.cons (.bool true) .nil))))),
    ("never more back than taken", eachRow d (Term.le (back Term.v1) (taken Term.v1)))]

abbrev state : Unknowns := [("data", Data), ("past", Past), ("order", .id), ("amount", .int)]

def questions : List Question :=
  let d : Term state.tys Data := Term.v0
  let p : Term state.tys Past := Term.v1
  let o : Term state.tys .id := Term.v2
  let a : Term state.tys .int := Term.v3
  let writes (move : String) (extra : List (Term state.tys .bool)) (e : Term state.tys Ev)
      (more : Term state.tys Data → Term state.tys Past → List (String × Term state.tys .bool)) :
      List Question :=
    let d' := apply sp d e
    let p' := Term.op (.bagInsert Ev) (Term.args2 p e)
    (rules sp d' p' ++ more d' p').map fun (rule, goal) =>
      { move, rule, us := state, goal, premises := (rules sp d p).map (·.2) ++ extra }
  let there {ctx} (d : Term ctx Data) (o : Term ctx .id) := Term.ne (get d o) (Term.err_ Term.nilV)
  writes "take" [Term.not (there d o), Term.lt (.int 0) a, Term.lt (size d) (.int 5)]
    (Term.inj 0 rfl (Term.args2 o a))
    (fun d' _ => [("one row more", Term.same (size d') (Term.add (size d) (.int 1)))]) ++
  writes "refund" ([there d o, Term.lt (.int 0) a] ++ if sp.checks then
      [.case (get d o) (.cons (Term.le (Term.add (back Term.v0) a.wk) (taken Term.v0)) (.cons (.bool false) .nil))]
      else [])
    (Term.inj 1 rfl (Term.args2 o a))
    (fun _ p' => [("the past gives no more back than it took", Term.le (sumOf p' true o) (sumOf p' false o))]) ++
  if sp.forgets then writes "forget" [there d o] (Term.inj 2 rfl (Term.args1 o)) (fun _ _ => []) else []

#guard (questions {}).length == 18

end Tazuna.Prove.Refunds
