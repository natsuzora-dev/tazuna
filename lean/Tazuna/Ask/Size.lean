import Tazuna.Ask.Question
import Tazuna.Smt.Examples

/-! How large what is asked is, and how long its script. `eval_sound` says that it means what it has to; that
none of it is built twice, or once for each way through a `case`, only a count says.

A measure of a shape is no meaning: a table's answer and a bag's items are read at one key and one item, since
there is no other way to count what a function holds. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

def partsNodes {a : Ty} (d : Nat) (f : Nat → Shape a → Nat) : Parts a → Nat
  | .nil => 0
  | .cons (.one c x) ps => 1 + c.nodes + f d x + partsNodes d f ps
  | .cons (.over s _ c x) ps =>
      1 + (c (d + 1) (.bnd d s)).nodes + f (d + 1) (x (d + 1) (.bnd d s)) + partsNodes d f ps

def itemsNodes {a : Ty} (f : Shape a → Nat) : Items a → Nat
  | .nil => 0
  | .cons x xs => f x + itemsNodes f xs

mutual

/-- How many nodes a shape is built of. A settled constructor's condition is not counted. -/
def Shape.nodes : {t : Ty} → Nat → Shape t → Nat
  | .atom _, _, x => x.toExp.nodes
  | .data _ _, _, .opaque _ e => e.nodes
  | .data _ _, d, .data es => Entries.nodes d es
  | .list _, d, x =>
      onList (fun c m n => 1 + c.nodes + m + n) (fun xs => 1 + itemsNodes (Shape.nodes d) xs)
        (fun m a => 1 + m.nodes + Shape.nodes (d + 1) (a (d + 1) (.bnd d .int))) x
  | .table k _, d, x =>
      onTable (fun h a => 1 + (h (d + 1) (.bnd d (srtOf k))).nodes
        + Shape.nodes (d + 1) (a (d + 1) (.bnd d (srtOf k)))) x
  | .bag _, d, x => onBag (fun ps => 1 + partsNodes d (fun n y => Shape.nodes n y) ps) x

def Entries.nodes : {cs : Ctors} → Nat → Entries cs → Nat
  | .nil, _, _ => 0
  | .cons _ _ _, d, .absent es => Entries.nodes d es
  | .cons _ _ _, d, .present c args es =>
      1 + (if Exp.isLit true c then 0 else c.nodes) + FieldShapes.nodes d args + Entries.nodes d es

def FieldShapes.nodes : {fs : Fields} → Nat → FieldShapes fs → Nat
  | .nil, _, _ => 0
  | .cons _ _ _, d, .cons x xs => Shape.nodes d x + FieldShapes.nodes d xs

end

namespace Size

variable {ctx : List Ty}

private def x_ (t : Ty) : Shape t := unknown ⟨"x", [], []⟩ t
private def asked {a t : Ty} (f : Term [a] t) (x : Shape a) : Shape t := ask f 0 (x, PUnit.unit)
/-- The parts, and how many are left where equal ones are counted once. -/
private def cost (e : Exp) : Nat × Nat := (e.nodes, e.shared)

/-! ## A `let` is asked once, however often it is used

Each of forty `let`s uses the one before twice, so read as a tree the answer has 2 ^ 40 leaves. -/

/-- `let x = x + x`, this many times. -/
private def doubled {ctx : List Ty} : Nat → Term (.int :: ctx) .int
  | 0 => Term.v0
  | n + 1 => .let_ (Term.add Term.v0 Term.v0) (doubled n)

/-- `let t = table.map_values(t, fn(_, v) { v + v })`, this many times. -/
private def doubledRows {ctx : List Ty} : Nat → Term (.table .int .int :: ctx) (.table .int .int)
  | 0 => Term.v0
  | n + 1 => .let_ (Term.op1 (.tableMapValues .int .int .int rfl) (Term.args1 Term.v0)
      (Term.add Term.v1 Term.v1)) (doubledRows n)

/-- How many nodes stand on the way down through the first arguments. -/
private def leftDepth (e : Exp) : Nat :=
  let depths := e.graph.nodes.foldl (init := #[]) fun (acc : Array Nat) n => acc.push <|
    match n with
    | .app _ (a :: _) => acc[a]?.elim 0 (· + 1)
    | _ => 0
  depths[e.root]?.elim 0 id

#guard leftDepth (asked (doubled 40) (x_ .int)).toExp == 40
#guard match asked (doubledRows 40) (x_ (.table .int .int)) with
  | .table _ at_ => leftDepth (at_ 0 (.int 7)).toExp == 40
  | _ => false

/-! ## A `case` is followed once, and a value has at most one entry for each constructor -/

@[reducible] private def Rows : Ty := .table .int .int

/-- `let r = case r { Ok(k) -> table.get(t, k)  Error(_) -> table.get(t, n) }`, this many times. -/
private def lookedUp {ctx : List Ty} (t : Var ctx Rows) : Nat → Term (.res .int .nil :: ctx) (.res .int .nil)
  | 0 => Term.v0
  | n + 1 =>
      let get := fun {c} (t : Var c Rows) (k : Term c .int) => Term.op (.tableGet .int .int rfl) (Term.args2 (.var t) k)
      .let_ (.case Term.v0 (.cons (get (.there (.there t)) Term.v0)
        (.cons (get (.there (.there t)) (.int n)) .nil))) (lookedUp (.there t) n)

private def lookup (n : Nat) : Term [Rows] (.res .int .nil) := .let_ (Term.ok_ (.int 0)) (lookedUp .here n)

private def entries {cs : Ctors} : Entries cs → Nat
  | .nil => 0
  | .absent es => entries es
  | .present _ _ es => entries es + 1

#guard [1, 2, 4, 8, 16].all fun n => entries (entriesOf (asked (lookup n) (x_ Rows))) == 2
#guard [1, 2, 4, 6].map (fun n => (asked (lookup n) (x_ Rows)).toExp.shared) == [7, 11, 25, 39]

private abbrev rowsU : Unknowns := [("t", Rows)]

private def broken (us : Unknowns) (ps : List (Term us.tys .bool)) (g : Term us.tys .bool) : List Exp :=
  us.facts :: ps.map us.formula ++ [Exp.negS (us.formula g)]

/-- The script that asks whether the look-ups end at `Ok(0)`: one line for each part used, however many ways
lead to it. -/
private def lookupScript (n : Nat) : List Command :=
  Smt.script (broken rowsU [] (Term.same (lookup n) (Term.ok_ (.int 0)))) []

#guard [1, 2, 4, 8, 16].map (fun n => (lookupScript n).length) == [9, 13, 25, 49, 97]
#guard (Smt.text (lookupScript 16)).any (·.length < 4000)

/-! ## Lists of any length and sums over them

How many of each item are left, and an event that brings more or takes some away. -/

@[reducible] private def Line : Ty := .record "Line" (.cons (some "item") .id (.cons (some "amount") .int .nil))
@[reducible] private def Lines : Ty := .list Line
@[reducible] private def Left : Ty := .table .id .int
@[reducible] private def Ev : Ty :=
  .data "Event" (.cons "Delivered" (.cons none Lines .nil) (.cons "Taken" (.cons none Lines .nil) .nil))

private def amountOf (lines : Term ctx Lines) (i : Term ctx .id) : Term ctx .int :=
  Term.op1 (.bagSum Line) (Term.args1 (Term.op (.bagFromList Line) (Term.args1 lines)))
    (.ite (Term.same (Term.field 0 Term.v0) i.wk) (Term.field 1 Term.v0) (.int 0))

private def apply (left : Term ctx Left) (e : Term ctx Ev) : Term ctx Left :=
  .case e (.cons
    (.let_ (Term.op (.tableFromList .id .int rfl) (Term.args1
        (Term.op1 (.listMap Line (.pair .id .int)) (Term.args1 Term.v0) (Term.pair_ (Term.field 0 Term.v0) (.int 0)))))
      (Term.op1 (.tableMapValues .id .int .int rfl)
        (Term.args1 (Term.op (.tableMerge .id .int rfl) (Term.args2 Term.v0 left.wk2)))
        (Term.add Term.v1 (amountOf Term.v3 Term.v0))))
    (.cons (Term.op1 (.tableMapValues .id .int .int rfl) (Term.args1 left.wk)
      (Term.minus Term.v1 (amountOf Term.v2 Term.v0))) .nil))

private def neverBelow (left : Term ctx Left) : Term ctx .bool :=
  Term.op1 (.tableAll .id .int rfl) (Term.args1 left) (Term.le (.int 0) Term.v1)

private abbrev U : Unknowns := [("left", Left), ("event", Ev), ("next", Ev), ("last", Ev)]

/-- After so many events, none known to be a delivery. -/
private def after (n : Nat) : Term U.tys Left := ([Term.v1, Term.v2, Term.v3].take n).foldl apply Term.v0
private def askedU {t : Ty} (e : Term U.tys t) : Shape t := ask e 0 U.shapes

/-- A script's commands, once each `all` and each sum is reached twice, where it has a text. -/
private def written (n : Nat) : Option Nat :=
  let S := (Smt.Examples.after (broken U [neverBelow Term.v0] (neverBelow (after n)))
    [Smt.Examples.reachAll, Smt.Examples.atReached, Smt.Examples.reachAll, Smt.Examples.atReached]).script
  (Smt.text S).map fun _ => S.length

-- Counted once each, an event adds as much as the one before, though the tree of it grows by a factor.
#guard [1, 2, 3].map (fun n => (cost (askedU (neverBelow (after n))).toExp)) == [(81, 40), (248, 71), (624, 102)]
#guard [1, 2, 3].map written == [some 173, some 269, some 365]
-- What a sum here is over is seen to be finite.
#guard [1, 2, 3].all fun n => Smt.Examples.finite (askedU (neverBelow (after n))).toExp == (2 * n, 2 * n)

end Size
end Tazuna.Ask
