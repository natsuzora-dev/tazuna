import Next.Ask
import Next.Ask.Sound
import Next.Ask.Unknown

/-! A term asked of an unknown value, then read where the unknown is one given value, says what
running the term on that value says. Here it is tried on small values, with every quantifier read
over a few values of its sort; a value the symbols do not name reads as junk, as it may in any
reading. -/

namespace Tazuna.Ask
namespace Agree

open Tazuna.Core Tazuna.Smt

def ids : List Val :=
  [.id (.outside 0), .id (.outside 1), .id (.outside 2), .id (.made 7 str!"order"), .id (.made 7 str!"task")]

/-- The values a quantifier is read over: every index, whole number and id tried here. -/
def few : Srt → List SVal
  | .int => (List.range 12).map fun i => .num (Int.ofNat i - 5)
  | .bool => [.tf false, .tf true]
  | .str => [.txt str!"", .txt str!"a", .txt str!"b"]
  | .dt _ => ids.map (toSVal .id)

/-- One part of a formula, with `few` in place of all values. -/
def readNode (at_ : String → List SVal → SVal) (d : Nat → Asn → SVal) (ρ : Asn) : Node → SVal
  | .bnd l _ => ρ l
  | .int n => .num n
  | .bool b => .tf b
  | .txt s => .txt s
  | .at f as => at_ f.name (as.map (d · ρ))
  | .app o as => sop o (as.map (d · ρ))
  | .quant q l s _ b =>
      let hits := (few s).filter fun v => (d b (ρ.set l v)).toBool
      match q with
      | .all => .tf (hits.length == (few s).length)
      | .ex => .tf !hits.isEmpty
      | .that => hits.head?.elim s.junk id
  | .fold g l s _ c a =>
      let amounts := ((few s).filter fun v => (d c (ρ.set l v)).toBool).map
        fun v => (d a (ρ.set l v)).toInt
      match g with
      | .sum => .num amounts.sum
      | .least => .num (amounts.min?.elim 0 id)

/-- A formula, with `few` in place of all values. -/
def read (at_ : String → List SVal → SVal) (ρ : Asn) (e : Exp) : SVal :=
  let parts := e.graph.nodes.foldl (init := #[]) fun (acc : Array (Asn → SVal)) n =>
    acc.push fun ρ => readNode at_ (fun j ρ => acc[j]?.elim default (· ρ)) ρ n
  parts[e.root]?.elim default (· ρ)

mutual

/-- What the symbols of `unknown` hold where the unknown is this value. -/
def held : Ty → Val → List String → List SVal → SVal
  | .atom a, v, _, _ => toSVal (.atom a) v
  | .data dn cs, .con k xs, path, as =>
      match path with
      | [] => toSVal (.data dn cs) (.con k xs)
      | ["ctor"] => .num k
      | j :: rest => if j == toString k then heldCtor cs k xs rest as else default
  | .list a, .lst xs, path, as => heldItem a "len" xs path as
  | .bag a, .bag xs, path, as => heldItem a "size" xs path as
  | .table k _, .tbl es, ["has"], [x] => .tf (es.any fun e => (toSVal k e.1).eqv x)
  | .table k v, .tbl es, "at" :: rest, x :: as =>
      match es.find? fun e => (toSVal k e.1).eqv x with
      | some e => held v e.2 rest as
      | none => default
  | _, _, _, _ => default

def heldItem (a : Ty) (size : String) (xs : List Val) : List String → List SVal → SVal
  | "item" :: rest, i :: as =>
      if i.toInt < 0 then default else
        match xs[i.toInt.toNat]? with
        | some x => held a x rest as
        | none => default
  | [p], [] => if p == size then .num xs.length else default
  | _, _ => default

def heldCtor : Ctors → Nat → List Val → List String → List SVal → SVal
  | .cons _ fs _, 0, xs, j :: rest, as => heldField fs xs j.toNat! rest as
  | .cons _ _ r, k + 1, xs, path, as => heldCtor r k xs path as
  | _, _, _, _, _ => default

def heldField : Fields → List Val → Nat → List String → List SVal → SVal
  | .cons _ t _, x :: _, 0, rest, as => held t x rest as
  | .cons _ _ r, _ :: xs, j + 1, rest, as => heldField r xs j rest as
  | _, _, _, _, _ => default

end

/-- Asking about any value, read at this one, and running on this one give the same. -/
def agrees {a t : Ty} (f : Fn a t) (v : Val) : Bool :=
  let e := (ask f 0 (unknown ⟨"x", [], []⟩ a, PUnit.unit)).toExp
  let at_ := fun name as => held a v ((name.splitOn ".").drop 1) as
  (read at_ (fun _ => default) e).eqv (toSVal t (run f (v, PUnit.unit)))

@[reducible] def Two (a b : Ty) : Ty := .pair a b
def two (x y : Val) : Val := .con 0 [x, y]

/-- The answer of a handler is this value. -/
def isValue {a t : Ty} (f : Fn a t) : Fn (Two a t) .bool :=
  Term.same (Term.at1 f (Term.field 0 Term.v0)) (Term.field 1 Term.v0)

/-- `f` at each of these, held against its own answer there and at every other. -/
def answersAgree {a t : Ty} (f : Fn a t) (xs : List Val) : Bool :=
  xs.all fun x => xs.all fun y => agrees (isValue f) (two x (run f (y, PUnit.unit)))

/-! ## Every built-in that reads or makes a list, on lists of unknown length -/

@[reducible] def Ints : Ty := .list .int

private def ints (xs : List Int) : Val := .lst (xs.map .n)

/-- Every list of up to `n` of these. -/
private def lists {α : Type} (of : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: of.flatMap fun x => (lists of n).map (x :: ·)

private def upTo3 : List Val := (lists [0, 1, 2] 3).map ints
private def upTo2 : List Val := (lists [0, 1, 2] 2).map ints
private def pairs (xs ys : List Val) : List Val := xs.flatMap fun x => ys.map (two x)

private def fst {ctx a b} (x : Term ctx (Two a b)) : Term ctx a := Term.field 0 x
private def snd {ctx a b} (x : Term ctx (Two a b)) : Term ctx b := Term.field 1 x

private def len {ctx a} (x : Term ctx (.list a)) : Term ctx .int :=
  Term.op (.listLength a) (Term.args1 x)
private def bagOf {ctx a} (x : Term ctx (.list a)) : Term ctx (.bag a) :=
  Term.op (.bagFromList a) (Term.args1 x)
private def cons {ctx a} (x : Term ctx a) (xs : Term ctx (.list a)) : Term ctx (.list a) :=
  Term.op (.listCons a) (Term.args2 x xs)

#guard upTo3.all (agrees (len Term.v0 : Fn Ints .int))
#guard upTo3.all (agrees (Term.op (.listContains .int) (Term.args2 Term.v0 (.int 1)) : Fn Ints _))
#guard upTo3.all (agrees (Term.op1 (.listAny .int) (Term.args1 Term.v0)
  (Term.same Term.v0 (len Term.v1)) : Fn Ints _))
#guard upTo3.all (agrees (Term.op1 (.listAll .int) (Term.args1 Term.v0)
  (Term.lt Term.v0 (len Term.v1)) : Fn Ints _))
#guard upTo3.all (agrees (Term.op1 (.listSum .int) (Term.args1 Term.v0)
  (Term.add Term.v0 (.int 1)) : Fn Ints _))
#guard (pairs upTo2 upTo2).all (agrees (Term.same (fst Term.v0) (snd Term.v0) : Fn (Two Ints Ints) _))
-- A list of unknown length against one that is written out, both ways round.
#guard upTo3.all (agrees (Term.same Term.v0 (Term.listOf [.int 1, .int 2]) : Fn Ints _))
#guard upTo3.all (agrees (Term.same (Term.listOf [.int 1, .int 2]) Term.v0 : Fn Ints _))
#guard (pairs upTo2 upTo2).all (agrees (Term.same (cons (.int 1) (fst Term.v0)) (snd Term.v0) :
  Fn (Two Ints Ints) _))
#guard (pairs upTo2 upTo2).all (agrees (Term.same
  (Term.op1 (.listMap .int .int) (Term.args1 (fst Term.v0)) (Term.add Term.v0 (len (snd Term.v1))))
  (snd Term.v0) : Fn (Two Ints Ints) _))
-- As bags: the same items as often, in any order.
#guard (pairs upTo2 upTo2).all (agrees (Term.same (bagOf (fst Term.v0)) (bagOf (snd Term.v0)) :
  Fn (Two Ints Ints) _))
#guard upTo3.all (agrees (Term.same
  (Term.op1 (.bagMinBy .int) (Term.args1 (bagOf Term.v0)) Term.v0) (Term.ok_ (.int 1)) : Fn Ints _))
-- One of two lists, where neither is written out and where one is.
#guard (pairs upTo2 upTo2).all (agrees (Term.op1 (.listSum .int) (Term.args1
  (.ite (Term.lt (len (fst Term.v0)) (len (snd Term.v0))) (fst Term.v0) (cons (.int 2) (snd Term.v0))))
  Term.v0 : Fn (Two Ints Ints) _))
#guard upTo3.all (agrees (len (.ite (Term.lt (len Term.v0) (.int 2)) Term.v0 (Term.listOf [.int 5])) :
  Fn Ints _))

/-! `table.from_list` keeps the last pair of a key. -/

@[reducible] def Rows : Ty := .list (.pair .int .int)

private def rowLists (n : Nat) : List Val :=
  (lists [(0, 0), (0, 1), (1, 0), (1, 2)] n).map fun rs => .lst (rs.map fun r => two (.n r.1) (.n r.2))

private def tableOf {ctx} (x : Term ctx Rows) : Term ctx (.table .int .int) :=
  Term.op (.tableFromList .int .int rfl) (Term.args1 x)

#guard (rowLists 3).all (agrees (Term.same
  (Term.op (.tableGet .int .int rfl) (Term.args2 (tableOf Term.v0) (.int 0))) (Term.ok_ (.int 1)) :
  Fn Rows _))
#guard (rowLists 3).all (agrees (Term.op (.tableSize .int .int rfl) (Term.args1 (tableOf Term.v0)) :
  Fn Rows _))
#guard (pairs (rowLists 2) (rowLists 2)).all (agrees (Term.same (tableOf (fst Term.v0))
  (tableOf (snd Term.v0)) : Fn (Two Rows Rows) _))
#guard (rowLists 3).all (agrees (Term.same (tableOf (cons (Term.pair_ (.int 1) (.int 2)) Term.v0))
  (Term.op (.tableInsert .int .int rfl) (Term.args3 (tableOf Term.v0) (.int 1) (.int 2))) : Fn Rows _))

end Agree
end Tazuna.Ask
