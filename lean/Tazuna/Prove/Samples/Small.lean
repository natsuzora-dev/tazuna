import Tazuna.Core
import Tazuna.Questions.Question

/-! Small questions, one for each thing a rule may be about, each with the answer it must get. They are
of no service: a search that only fits the services would show here. -/

namespace Tazuna.Prove.Small

open Tazuna.Core Tazuna.Ask

inductive Must where
  | hold
  | break
  /-- the premises are a contradiction, so it holds of nothing -/
  | vacuous
  /-- what the search is known not to settle -/
  | giveUp
  deriving BEq

structure Case where
  name : String
  must : Must
  question : Questions.Question

private def nothing : Service [] :=
  { name := "small", data := .bool, event := .bool, start := .bool false, apply := Term.v1 }

private def q (name : String) (must : Must) (us : Unknowns) (premises : List (Term us.tys .bool))
    (goal : Term us.tys .bool) : Case :=
  ⟨name, must, { cause := .step nothing [] .clock, rule := ⟨.service 0, .always name⟩, claim := .of fun _ => goal
                 setup := { us, given := fun _ => Questions.inEveryRun premises } }⟩

variable {ctx : List Ty}

private abbrev Nums : Ty := .list .int
private abbrev Bag : Ty := .bag .int
private abbrev Tab : Ty := .table .id .int
private abbrev Tree : Ty := .table .id Nums

private def n (k : Int) : Term ctx .int := .int k
private def len (x : Term ctx Nums) : Term ctx .int := Term.op (.listLength .int) (Term.args1 x)
private def sum (x : Term ctx Nums) (f : Term (.int :: ctx) .int) : Term ctx .int :=
  Term.op1 (.listSum .int) (Term.args1 x) f
private def every (x : Term ctx Nums) (f : Term (.int :: ctx) .bool) : Term ctx .bool :=
  Term.op1 (.listAll .int) (Term.args1 x) f
private def some_ (x : Term ctx Nums) (f : Term (.int :: ctx) .bool) : Term ctx .bool :=
  Term.op1 (.listAny .int) (Term.args1 x) f
private def cons (a : Term ctx .int) (x : Term ctx Nums) : Term ctx Nums :=
  Term.op (.listCons .int) (Term.args2 a x)
private def bcount (x : Term ctx Bag) (f : Term (.int :: ctx) .bool) : Term ctx .int :=
  Term.op1 (.bagCount .int) (Term.args1 x) f
private def bsize (x : Term ctx Bag) : Term ctx .int := Term.op (.bagSize .int) (Term.args1 x)
private def ball (x : Term ctx Bag) (f : Term (.int :: ctx) .bool) : Term ctx .bool :=
  Term.op1 (.bagAll .int) (Term.args1 x) f
private def tsize (x : Term ctx Tab) : Term ctx .int := Term.op (.tableSize .id .int rfl) (Term.args1 x)
private def tcount (x : Term ctx Tab) (f : Term (.id :: .int :: ctx) .bool) : Term ctx .int :=
  Term.op1 (.tableCount .id .int rfl) (Term.args1 x) f
private def tall (x : Term ctx Tab) (f : Term (.id :: .int :: ctx) .bool) : Term ctx .bool :=
  Term.op1 (.tableAll .id .int rfl) (Term.args1 x) f
private def tsum (x : Term ctx Tab) (f : Term (.int :: ctx) .int) : Term ctx .int :=
  Term.op1 (.bagSum .int) (Term.args1 (Term.op (.tableValues .id .int rfl) (Term.args1 x))) f
private def ins (x : Term ctx Tab) (k : Term ctx .id) (v : Term ctx .int) : Term ctx Tab :=
  Term.op (.tableInsert .id .int rfl) (Term.args3 x k v)
private def del (x : Term ctx Tab) (k : Term ctx .id) : Term ctx Tab :=
  Term.op (.tableDelete .id .int rfl) (Term.args2 x k)
private def get (x : Term ctx Tab) (k : Term ctx .id) : Term ctx (.res .int .nil) :=
  Term.op (.tableGet .id .int rfl) (Term.args2 x k)
private def missing : Term ctx (.res .int .nil) := Term.err_ Term.nilV

private abbrev one : Unknowns := [("x", Nums), ("a", .int)]
private abbrev bags : Unknowns := [("b", Bag), ("a", .int)]
private abbrev tabs : Unknowns := [("t", Tab), ("k", .id), ("a", .int)]

private def x : Term one.tys Nums := Term.v0
private def a : Term one.tys .int := Term.v1
private def b : Term bags.tys Bag := Term.v0
private def c : Term bags.tys .int := Term.v1
private def t : Term tabs.tys Tab := Term.v0
private def k : Term tabs.tys .id := Term.v1
private def v : Term tabs.tys .int := Term.v2

private abbrev Told : Ty := .pair .id .int
private abbrev both : Unknowns := [("t", Tab), ("p", .bag Told)]
private abbrev two : Unknowns := [("t", Tab), ("u", Tab)]

private def toldSum {ctx} (p : Term ctx (.bag Told)) (f : Term (Told :: ctx) .int) : Term ctx .int :=
  Term.op1 (.bagSum Told) (Term.args1 p) f

def cases : List Case := [
  -- numbers and text
  q "a number is not its next" .hold one [] (Term.ne a (Term.add a (n 1))),
  q "a square is not two" .hold one [Term.le (n 0) a, Term.le a (n 2)]
    (Term.ne (Term.op .mul (Term.args2 a a)) (n 2)),
  q "text put together is as long" .hold [("s", .str), ("r", .str)] []
    (Term.same (Term.op .strLength (Term.args1 (Term.op .strAppend (Term.args2 Term.v0 Term.v1))))
      (Term.add (Term.op .strLength (Term.args1 Term.v0)) (Term.op .strLength (Term.args1 Term.v1)))),
  -- lists
  q "all positive, so the sum is not below zero" .hold one [every x (Term.lt (n 0) Term.v0)]
    (Term.le (n 0) (sum x Term.v0)),
  q "all positive, so the sum is at least the length" .hold one [every x (Term.lt (n 0) Term.v0)]
    (Term.le (len x) (sum x Term.v0)),
  q "the sum is below the length" .break one [every x (Term.lt (n 0) Term.v0)]
    (Term.lt (sum x Term.v0) (len x)),
  q "one in front adds itself" .hold one [] (Term.same (sum (cons a x) Term.v0) (Term.add a (sum x Term.v0))),
  q "one in front holds with the rest" .hold one [every x (Term.le (n 1) Term.v0), Term.le (n 1) a]
    (every (cons a x) (Term.le (n 1) Term.v0)),
  q "some in the longer list, so in the shorter" .break one [some_ (cons a x) (Term.same Term.v0 (n 7))]
    (some_ x (Term.same Term.v0 (n 7))),
  q "two of three are alike" .break [("x", Nums)] [Term.le (n 3) (len Term.v0)]
    (Term.op1 (.listAny .int) (Term.args1 Term.v0)
      (Term.lt (n 1) (Term.op1 (.listSum .int) (Term.args1 Term.v1)
        (.ite (Term.same Term.v0 Term.v1) (n 1) (n 0))))),
  q "a list that is another has its sum" .hold [("x", Nums), ("y", Nums)] [Term.same Term.v0 Term.v1]
    (Term.same (sum Term.v0 Term.v0) (sum Term.v1 Term.v0)),
  q "lists of one sum are the same" .break [("x", Nums), ("y", Nums)]
    [Term.same (sum Term.v0 Term.v0) (sum Term.v1 Term.v0)] (Term.same Term.v0 Term.v1),
  q "a map that doubles doubles the sum" .hold one []
    (Term.same (sum (Term.op1 (.listMap .int .int) (Term.args1 x) (Term.add Term.v0 Term.v0)) Term.v0)
      (Term.add (sum x Term.v0) (sum x Term.v0))),
  q "the sum of all is the sum of two parts" .hold one []
    (Term.same (sum x Term.v0) (Term.add (sum x (.ite (Term.lt Term.v0 (n 0)) Term.v0 (n 0)))
      (sum x (.ite (Term.lt Term.v0 (n 0)) (n 0) Term.v0)))),
  -- bags
  q "one more in a bag" .hold bags [] (Term.same (bsize (Term.op (.bagInsert .int) (Term.args2 b c)))
    (Term.add (bsize b) (n 1))),
  q "some are counted, so there are some" .hold bags [Term.lt (n 0) (bcount b (Term.lt (n 5) Term.v0))]
    (Term.lt (n 0) (bsize b)),
  q "those counted and those not are all" .hold bags []
    (Term.same (bsize b) (Term.add (bcount b (Term.lt (n 5) Term.v0)) (bcount b (Term.le Term.v0 (n 5))))),
  q "ten are in it, so ten are above" .break bags [Term.same (bsize b) (n 10)]
    (Term.same (bcount b (Term.lt (n 5) Term.v0)) (n 10)),
  q "a bag filtered is no larger" .hold bags []
    (Term.le (bsize (Term.op1 (.bagFilter .int) (Term.args1 b) (Term.lt (n 5) Term.v0))) (bsize b)),
  q "none is below the least" .hold bags []
    (.case (Term.op1 (.bagMinBy .int) (Term.args1 b) Term.v0)
      (.cons (ball b.wk (Term.le Term.v1 Term.v0)) (.cons (.bool true) .nil))),
  q "none is above the least" .break bags []
    (.case (Term.op1 (.bagMinBy .int) (Term.args1 b) Term.v0)
      (.cons (ball b.wk (Term.le Term.v0 Term.v1)) (.cons (.bool true) .nil))),
  -- tables
  q "what was put in is got" .hold tabs [] (Term.same (get (ins t k v) k) (Term.ok_ v)),
  q "what was taken out is gone" .hold tabs [] (Term.same (get (del t k) k) missing),
  q "a new row makes it larger" .hold tabs [Term.same (get t k) missing]
    (Term.same (tsize (ins t k v)) (Term.add (tsize t) (n 1))),
  q "any row makes it larger" .break tabs [] (Term.same (tsize (ins t k v)) (Term.add (tsize t) (n 1))),
  q "a new row adds to the sum" .hold tabs [Term.same (get t k) missing]
    (Term.same (tsum (ins t k v) Term.v0) (Term.add (tsum t Term.v0) v)),
  q "rows of one each sum to the size" .hold tabs [tall t (Term.same Term.v1 (n 1))]
    (Term.same (tsum t Term.v0) (tsize t)),
  q "rows of one at least sum to the size" .break tabs [tall t (Term.le (n 1) Term.v1)]
    (Term.same (tsum t Term.v0) (tsize t)),
  q "rows of three kinds are all rows" .hold tabs []
    (Term.same (tsize t) (Term.add (tcount t (Term.lt Term.v1 (n 0)))
      (Term.add (tcount t (Term.same Term.v1 (n 0))) (tcount t (Term.lt (n 0) Term.v1))))),
  q "no two rows of the same number, one goes" .hold tabs
    [tall t (Term.same (tcount t.wk2 (Term.same Term.v1 Term.v3)) (n 1))]
    (tall (del t k) (Term.same (tcount (del t k).wk2 (Term.same Term.v1 Term.v3)) (n 1))),
  q "no two rows of the same number, one comes" .break tabs
    [tall t (Term.same (tcount t.wk2 (Term.same Term.v1 Term.v3)) (n 1)), Term.same (get t k) missing]
    (tall (ins t k v) (Term.same (tcount (ins t k v).wk2 (Term.same Term.v1 Term.v3)) (n 1))),
  q "two in front add themselves" .hold one []
    (Term.same (sum (cons a (cons a x)) Term.v0) (Term.add (Term.add a a) (sum x Term.v0))),
  q "a row taken out makes it smaller" .hold tabs [Term.ne (get t k) missing]
    (Term.same (tsize (del t k)) (Term.minus (tsize t) (n 1))),
  q "two rows, so one of another key" .hold tabs [Term.same (tsize t) (n 2)]
    (Term.op1 (.tableAny .id .int rfl) (Term.args1 t) (Term.ne Term.v0 k.wk2)),
  q "three of two kinds, so two are alike" .hold one
    [Term.same (len x) (n 3), every x (Term.and (Term.le (n 0) Term.v0) (Term.le Term.v0 (n 1)))]
    (Term.or (Term.le (n 2) (sum x (.ite (Term.same Term.v0 (n 0)) (n 1) (n 0))))
      (Term.le (n 2) (sum x (.ite (Term.same Term.v0 (n 1)) (n 1) (n 0))))),
  q "ones do not reach thirty" .break one [every x (Term.le Term.v0 (n 1))] (Term.lt (sum x Term.v0) (n 30)),
  q "no row is above the other's, so nor is the sum" .hold two
    [tall Term.v0 (Term.le (n 0) Term.v1), tall Term.v1 (Term.le (n 0) Term.v1),
      tall Term.v0 (.case (get Term.v3 Term.v0) (.cons (Term.le Term.v2 Term.v0) (.cons (.bool false) .nil)))]
    (Term.le (tsum Term.v0 Term.v0) (tsum Term.v1 Term.v0)),
  q "each row adds up what is told of it, so all rows add up all" .hold both
    [tall Term.v0 (Term.same Term.v1 (toldSum Term.v3 (.ite (Term.same (Term.field 0 Term.v0) Term.v1)
        (Term.field 1 Term.v0) (n 0)))),
      Term.op1 (.bagAll Told) (Term.args1 Term.v1) (Term.ne (get Term.v1 (Term.field 0 Term.v0)) missing)]
    (Term.same (tsum Term.v0 Term.v0) (toldSum Term.v1 (Term.field 1 Term.v0))),
  -- premises
  q "a table of less than no rows" .vacuous tabs [Term.lt (tsize t) (n 0)] (.bool false),
  q "a list of none that sums to one" .vacuous one [Term.same (len x) (n 0), Term.same (sum x Term.v0) (n 1)]
    (.bool false),
  q "a list of a hundred and more" .giveUp one [Term.lt (n 100) (len x)] (.bool false)]

end Tazuna.Prove.Small
