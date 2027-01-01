import Tazuna.Smt.Text

/-! Small scripts, and picks that do not fit.

z3 answers each text here as its comment says. -/

namespace Tazuna.Smt.Examples

open Gleam (Str)

/-! ## Picks that need no thought

A search will choose. These only show what picks add. -/

/-- The closed binders, each with its place and its sort. -/
def binders (W : Work) : List (Nat × Node × Srt) :=
  (List.range W.graph.size).filterMap fun i =>
    if W.closed i then match W.graph.nodes[i]? with
    | some n@(.quant _ _ s _ _) | some n@(.fold _ _ s _ _ _) => some (i, n, s)
    | _ => none
    else none

/-- Every `all` is reached, and every sum: it is not below zero, or something it is over is. -/
def reachAll (W : Work) : List Pick := (binders W).filterMap fun
  | (i, .quant .all .., _) => some (.reached i)
  | (i, .fold .sum .., _) => some (.differ [(1, i)] [])
  | _ => none

/-- Every `all` at every value that was reached. -/
def atReached (W : Work) : List Pick := (binders W).flatMap fun
  | (i, .quant .all .., s) => (binders W).filterMap fun
    | (t, .quant .that .., u) => if s = u then some (.at i t) else none
    | _ => none
  | _ => []

/-- The formulas with these steps, each step chosen from what those before it made. -/
def after (fs : List Exp) (steps : List (Work → List Pick)) : Said (All fs) :=
  steps.foldl (fun s step => (step s.work).foldl Said.pick s) (.start fs)

/-- The parts that are such nodes. -/
def find (fs : List Exp) (ps : List Pick) (p : Node → Bool) : List Nat :=
  let G := (ps.foldl Said.pick (Said.start fs)).work.graph
  (List.range G.size).filter fun i => (G.nodes[i]?).any p

/-- The one part that is; where there is not one, a place past every graph here, and no pick fits it. -/
def only (fs : List Exp) (p : Node → Bool) : Nat := match find fs [] p with
  | [i] => i
  | _ => 1000000

def isSum : Node → Bool
  | .fold .sum .. => true
  | _ => false
def isLeast : Node → Bool
  | .fold .least .. => true
  | _ => false
def isA : Node → Bool
  | .at (.fn "a" ..) _ => true
  | _ => false
def isAll : Node → Bool
  | .quant .all .. => true
  | _ => false

/-- How many sums and leasts a formula has, and how many are seen to be over finitely many. -/
def finite (e : Exp) : Nat × Nat :=
  let W := (Said.start [e]).work
  let seen := (List.range W.graph.size).filterMap fun i => match (W.graph.nodes[i]? : Option Node) with
    | some (.fold _ l _ _ c _) => some (W.few l c)
    | _ => none
  (seen.length, seen.countP id)

/-- What picks add to the script: its assertions. -/
def asserts (cs : List Command) : Nat := cs.countP fun | .assert _ => true | _ => false

/-! ## Scripts -/

private def f (e : Exp) : Exp := .at (.fn "f" [.int] .int) [e]
private def has (k : Exp) : Exp := .at (.keys "t" [] .int) [k]
private def x : Exp := .bnd 0 .int
private def a : Exp := .at (.fn "a" [] .int) []

/-! ### An `all`, at a value -/

private def positive : List Exp :=
  [.all 0 .int "Int" (Exp.lt (.int 0) (f x)), Exp.lt (f (.int 3)) (.int 1)]
private def three : Nat := only positive (· == .int 3)
private def whole : Nat := only positive isAll

-- Without a pick nothing is known of the `all`, and z3 answers `sat`; with it, `unsat`.
#guard text (script positive []) == some "\
(set-logic ALL)
(declare-fun f0 (Int) Int)
(declare-const s4 Bool)
(define-fun s6 () Int (f0 3))
(define-fun s8 () Bool (< s6 1))
(assert s4)
(assert s8)
(check-sat)
"
#guard text (script positive [.at whole three]) == some "\
(set-logic ALL)
(declare-fun f0 (Int) Int)
(declare-const s4 Bool)
(define-fun s6 () Int (f0 3))
(define-fun s8 () Bool (< s6 1))
(define-fun s10 () Bool (< 0 s6))
(define-fun s11 () Bool (=> s4 s10))
(assert s4)
(assert s8)
(assert s11)
(check-sat)
"

/-! ### Shared parts

`x + x`, forty times over: written out it is 2 ^ 40 parts. The pick below adds the function, what it
is at 3, forty sums, `<`, `=>` and the assertion. -/

private def doubled : Nat → Exp
  | 0 => f x
  | n + 1 => let e := doubled n; Exp.add e e
private def shared : List Exp := [.all 0 .int "Int" (Exp.lt (.int 0) (doubled 40)), Exp.lt (.int 3) a]

#guard (script shared []).length == 6
#guard (script shared [.at (only shared isAll) (only shared (· == .int 3))]).length == 6 + 2 + 40 + 3

/-! ### A sum, where one entry changes -/

private def amount : Exp := f x
private def changed : Exp := .ite (Exp.eq x a) (Exp.add (f x) (.int 1)) (f x)
/-- The amounts of a table, where the one at `a` grows by one: the sum is not one more. -/
private def grown : List Exp :=
  [has a, .app .not [Exp.eq (.agg 0 .int "Int" (has x) changed)
    (Exp.add (.agg 0 .int "Int" (has x) amount) (.int 1))]]
private def sums : List Nat := find grown [] isSum
private def atA : List Nat := find grown [] isA
private def grownPicks : List Pick := match sums, atA with
  | [s, t], [a] => [.differ [(1, s), (-1, t)] [a], .differ [(-1, s), (1, t)] [a]]
  | _, _ => []

#guard grownPicks.length == 2
#guard asserts (script grown []) == 2
-- `unsat`; with either pick alone, `sat`.
#guard asserts (script grown grownPicks) == 4

/-! ### The other binders

z3 answers `sat` to each without its picks, and `unsat` with them. -/

/-- Something is below `a` and above it. -/
private def between : List Exp := [.ex 0 .int "Int" (.app .and [Exp.lt x a, Exp.lt a x])]
private def betweenPicks : List Pick := [.reached (only between fun | .quant .ex .. => true | _ => false)]

/-- The value that is `a` is not `a`. -/
private def other : List Exp := [.app .not [Exp.eq (.that 0 .int "Int" (Exp.eq x a)) a]]
private def otherPicks : List Pick :=
  [.at (only other fun | .quant .that .. => true | _ => false) (only other isA)]

/-- A key is below the least, and the least is below nothing where no key is. -/
private def below : List Exp := [has a, Exp.lt (f a) (.least 0 .int "Int" (has x) (f x))]
private def belowPicks : List Pick := [.at (only below isLeast) (only below isA)]
private def nothing : List Exp := [has a, Exp.lt (.least 0 .int "Int" (has x) (f x)) (.int 0),
  .all 0 .int "Int" (Exp.le (.int 0) (f x))]
private def nothingPicks : List (Work → List Pick) :=
  [fun _ => [.reached (only nothing isLeast)], atReached]

/-- One sum is not the same one with its variable further in. -/
private def inner : List Exp := [.app .not [Exp.eq (.agg 0 .int "Int" (has x) (f x))
  (.agg 1 .int "Int" (has (.bnd 1 .int)) (f (.bnd 1 .int)))]]
private def innerPicks : List Pick := (find inner [] isSum).map .outermost

#guard [between, other, below, nothing, inner].map (fun fs => asserts (script fs [])) == [1, 1, 2, 3, 1]
#guard asserts (script between betweenPicks) == 2
#guard asserts (script other otherPicks) == 2
#guard asserts (script below belowPicks) == 3
#guard asserts (after nothing nothingPicks).script == 5
#guard asserts (script inner innerPicks) == 3

/-! ## Mistakes -/

private def adds (fs : List Exp) (p : Pick) : Bool := script fs [p] != script fs []

-- A value of another sort, a value with a variable, a part that is no binder, a part that is not there.
private def truth : List Exp := positive ++ [.bool true]
#guard adds truth (.at (only truth isAll) (only truth (· == .int 3)))
#guard !adds truth (.at (only truth isAll) (only truth (· == .bool true)))
#guard (find positive [] fun | .bnd .. => true | _ => false).all fun i => !adds positive (.at whole i)
#guard !adds positive (.at three three)
#guard !adds positive (.at whole 1000) && !adds positive (.reached 1000)
#guard !adds positive (.outermost 1000) && !adds positive (.differ [(1, 1000)] [])

/-- A sum over what this holds for. -/
private def over (c : Exp) : List Exp := [Exp.lt (.agg 0 .int "Int" c (f x)) (.int 0)]
private def differs (c : Exp) : Bool :=
  (find (over c) [] isSum).any fun i => adds (over c) (.differ [(1, i)] [])

-- A sum is taken apart only where its condition is seen to hold for finitely many.
#guard differs (has x)
#guard differs (Exp.eq x a)
#guard differs (.app .and [Exp.le a x, Exp.lt x (.int 9)])
#guard differs (.app .or [has x, Exp.eq x a])
#guard differs (.app .and [Exp.lt x a, has x])
#guard !differs (Exp.lt x a)
#guard !differs (.app .not [has x])
#guard !differs (.app .or [has x, Exp.lt x a])
#guard !differs (.at (.fn "p" [.int] .bool) [x])
#guard !differs (.bool true)
-- The other arguments of `has` may change with the variable, and then nothing bounds it.
#guard !differs (.at (.keys "u" [.int] .int) [x, a])
#guard !differs (.app .and [Exp.le a x, Exp.lt x (f x)])

-- Sums over two sorts, and a value of neither.
private def twoSorts : List Exp :=
  [Exp.eq (.agg 0 .int "Int" (has x) (f x))
    (.agg 0 .bool "Bool" (Exp.eq (.bnd 0 .bool) (.bool true)) (.int 1))]
#guard (find twoSorts [] isSum).length == 2
#guard (find twoSorts [] isSum).all fun i => adds twoSorts (.differ [(1, i)] [])
#guard !adds twoSorts (.differ ((find twoSorts [] isSum).map ((1, ·))) [])

/-! ## What a text says -/

private def one : List Command :=
  [.const 0 .int, .define 1 .bool (.app .lt [.name 0, .int (-5)]), .assert (.name 1)]

#guard text one == some "\
(set-logic ALL)
(declare-const s0 Int)
(define-fun s1 () Bool (< s0 (- 5)))
(assert s1)
(check-sat)
"
-- Another operator, another number, a missing line, an open parenthesis: each reads as something else.
#guard [("(< s0", "(<= s0"), ("s0 (-", "s1 (-"), ("(- 5)", "5"), ("(assert s1)\n", ""),
    ("(- 5)))", "(- 5))"), ("(assert s1)", "(assert s1)\n(assert false)")].all fun (a, b) =>
  let t := (Text.write one).replace a b
  t != Text.write one && Text.read t != some one

private def pair : Alts := .more (.cons .int (.cons .str .nil)) (.one .nil)
private def boxed : Alts := .one (.cons (.dt pair) .nil)

-- Datatypes in the order they are needed; without the first, there is no text.
#guard ((Srt.dt boxed).datatypes []).reverse == [pair, boxed]
#guard text [.datatype pair, .datatype boxed, .const 0 (.dt boxed)] == some "\
(set-logic ALL)
(declare-datatype D0 ((c0_0 (g0_0_0 Int) (g0_0_1 String)) (c0_1)))
(declare-datatype D1 ((c1_0 (g1_0_0 D0))))
(declare-const s0 D1)
(check-sat)
"
#guard (text [.datatype boxed, .const 0 (.dt boxed)]).isNone
#guard (text [.datatype pair, .define 0 (.dt pair) (.app (.mk pair 0) [.int 1, .txt str!"a\"\\é"]),
    .define 1 .bool (.app (.tst pair 1) [.name 0]), .define 2 .str (.app (.fld pair 0 1) [.name 0])]).isSome

end Tazuna.Smt.Examples
