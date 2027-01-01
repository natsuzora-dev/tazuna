import Tazuna.Core

/-! What is plainer to read than a value: with fewer items, smaller numbers, rounder times. -/

namespace Tazuna.Plain

open Tazuna.Core

/-- How plain a time is to read: whole days before whole hours, and so on. -/
private def plainness (n : Int) : Nat := ((units.takeWhile fun u => n % u != 0).length) * 2 ^ 60 + n.natAbs
where units : List Int := [Run.day, Run.hour, Run.minute, 1000]

/-- Times that are plainer than this one, the plainest first. -/
def plainer (n : Int) : List Int :=
  (([0, Run.minute, Run.hour, Run.day] ++ plainness.units.flatMap fun u => [n / u * u, (n / u + 1) * u]).filter
    fun m => plainness m < plainness n).mergeSort fun a b => plainness a ≤ plainness b

/-- Whole numbers nearer to 0. -/
def nearer (n : Int) : List Int := ([0, 1, -1, 2, -2, 3, -3, n.tdiv 10 * 10, n - n.sign] : List Int).filter (·.natAbs < n.natAbs)

/-- What may stand for this part, the plainest first. -/
def plainAtom : Atom → Val → List Val
  | .int, .n n => (nearer n).map .n
  | .instant, .n n | .duration, .n n => (plainer n).map .n
  | .str, .s t => if t.1 == "" || t.1 == "a" then [] else [.s (str! "a")]
  | _, _ => []

private def fewerItems (f : Val → List Val) (xs : List Val) : List (List Val) :=
  (List.range xs.length).map xs.eraseIdx ++ xs.zipIdx.flatMap fun (x, i) => (f x).map (xs.set i)

mutual

/-- Values that are a little smaller, each in one place: an item less, or another part, of those that `f` gives. -/
def smaller (f : Atom → Val → List Val) : Ty → Val → List Val
  | .atom a, v => f a v
  | .data _ cs, .con k xs => (smallerCtor f cs k xs).map (.con k)
  | .list a, .lst xs => (fewerItems (smaller f a) xs).map .lst
  | .bag a, .bag xs => (fewerItems (smaller f a) xs).map .bag
  | .table _ v, .tbl rows =>
    (List.range rows.length).map (fun i => .tbl (rows.eraseIdx i)) ++
      (rows.zipIdx.flatMap fun (r, i) => (smaller f v r.2).map fun w => .tbl (rows.set i (r.1, w)))
  | _, _ => []
  termination_by t _ => sizeOf t

private def smallerCtor (f : Atom → Val → List Val) : Ctors → Nat → List Val → List (List Val)
  | .nil, _, _ => []
  | .cons _ fs _, 0, xs => smallerFields f fs xs
  | .cons _ _ r, k + 1, xs => smallerCtor f r k xs
  termination_by cs _ _ => sizeOf cs

private def smallerFields (f : Atom → Val → List Val) : Fields → List Val → List (List Val)
  | .cons _ t r, x :: xs => (smaller f t x).map (· :: xs) ++ (smallerFields f r xs).map (x :: ·)
  | _, _ => []
  termination_by fs _ => sizeOf fs

end

end Tazuna.Plain
