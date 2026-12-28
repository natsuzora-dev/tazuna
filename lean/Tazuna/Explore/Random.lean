import Tazuna.Linter

namespace Tazuna.Explore

/-- A value made from numbers drawn one after another from a seed. -/
abbrev Random := StateM UInt64

/-- Draws a number below 2^32. The numbers are Knuth's linear congruential ones modulo 2^64, written out here so that a
seed gives the same ones on every platform and in every later tazuna. Only the upper half is taken, since the lower bits
repeat after few draws. -/
def draw : Random Nat := modifyGet fun (s : UInt64) =>
  let s := s * 6364136223846793005 + 1442695040888963407
  ((s >>> 32).toNat, s)

#guard (((List.replicate 5 ()).mapM (fun _ => draw)).run' 1).run == [1817669548, 2187888307, 2784682393, 1644385741, 3416422068]

/-- The entries from the one used least; those used equally often in a drawn order. -/
def leastUsedFirst {α : Type} (used : α → Nat) (xs : List α) : Random (List α) := do
  let drawn ← xs.mapM fun x => return (used x, ← draw, x)
  return (drawn.mergeSort fun (u, d, _) (u', d', _) => u < u' || (u == u' && d ≤ d')).map (·.2.2)

#guard ((leastUsedFirst (fun _ => 0) ["a", "b", "c", "d"]).run' 1).run == ["d", "a", "b", "c"]
#guard ((leastUsedFirst (fun x => if x == "d" then 2 else if x == "b" then 0 else 1) ["a", "b", "c", "d"]).run' 1).run == ["b", "a", "c", "d"]

/-- At most `most` of the entries, each once and evenly spread over all of them, from a drawn one on. -/
def spreadOut {α : Type} (most : Nat) (xs : Array α) : Random (List α) := do
  if h : 0 < xs.size then
    let start ← draw
    let n := min most xs.size
    return (List.range n).map fun j => xs[(start + j * xs.size / n) % xs.size]'(Nat.mod_lt _ h)
  else return []

-- As many as may be tried, from anywhere in the list, none twice, and no part of the list left out.
#guard [0, 3, 60, 61, 1000].all fun n => [1, 2, 3].all fun seed =>
  let xs := ((spreadOut 60 (Array.range n)).run' seed).run
  let sorted := xs.mergeSort (· ≤ ·)
  -- The first again past the end, so that the gap over both ends counts too.
  let next := sorted.drop 1 ++ (sorted.take 1).map (· + n)
  xs.length == min 60 n && (sorted.zip next).all fun (a, b) => a < b && b ≤ a + n / 60 + 1

end Tazuna.Explore
