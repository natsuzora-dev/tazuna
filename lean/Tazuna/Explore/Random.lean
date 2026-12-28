import Tazuna.Explore.Inputs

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

/-- Draws a number from a range that holds each below `size`: as many draws as `size` has digits of 32 bits. -/
def drawOver (size : Nat) : Random Nat := do
  if size < 2 ^ 32 then draw
  else return (← drawOver (size / 2 ^ 32)) * 2 ^ 32 + (← draw)
termination_by size
decreasing_by omega

/-- The entries from the one used least; those used equally often in a drawn order. -/
def leastUsedFirst {α : Type} (used : α → Nat) (xs : List α) : Random (List α) := do
  let drawn ← xs.mapM fun x => return (used x, ← draw, x)
  return (drawn.mergeSort fun (u, d, _) (u', d', _) => u < u' || (u == u' && d ≤ d')).map (·.2.2)

#guard ((leastUsedFirst (fun _ => 0) ["a", "b", "c", "d"]).run' 1).run == ["d", "a", "b", "c"]
#guard ((leastUsedFirst (fun x => if x == "d" then 2 else if x == "b" then 0 else 1) ["a", "b", "c", "d"]).run' 1).run == ["b", "a", "c", "d"]

/-- The first of `leastUsedFirst`. -/
def leastUsed {α : Type} (used : α → Nat) (xs : List α) : Random (Option α) := do
  let least ← xs.foldlM (init := none) fun (least : Option (Nat × Nat × α)) x => do
    let (u, d) := (used x, ← draw)
    return match least with
      | some (u', d', _) => if u < u' || (u == u' && d < d') then some (u, d, x) else least
      | none => some (u, d, x)
  return least.map (·.2.2)

#guard [1, 2, 3, 4].all fun seed => [0, 1, 5, 9].all fun n => [1, 2, 3].all fun k =>
  ((leastUsed (· % k) (List.range n)).run seed).run == ((List.head? <$> leastUsedFirst (· % k) (List.range n)).run seed).run

/-- At most `most` of the choices, each once and evenly spread over all of them, from a drawn one on. -/
def spreadOut {α : Type} (most : Nat) (xs : Choices α) : Random (List α) := do
  if h : 0 < xs.size then
    let start ← drawOver xs.size
    let n := min most xs.size
    return (List.range n).map fun j => xs.get ⟨(start + j * xs.size / n) % xs.size, Nat.mod_lt _ h⟩
  else return []

-- As many as may be tried, from anywhere in the list, none twice, and no part of the list left out.
#guard [0, 3, 60, 61, 1000].all fun n => [1, 2, 3].all fun seed =>
  let xs := ((spreadOut 60 (.ofList (List.range n))).run' seed).run
  let sorted := xs.mergeSort (· ≤ ·)
  -- The first again past the end, so that the gap over both ends counts too.
  let next := sorted.drop 1 ++ (sorted.take 1).map (· + n)
  xs.length == min 60 n && (sorted.zip next).all fun (a, b) => a < b && b ≤ a + n / 60 + 1

-- No part of a long list is left out.
#guard [2 ^ 40, 2 ^ 70].all fun n =>
  let firsts := (((List.replicate 200 ()).mapM fun _ => spreadOut 1 (⟨n, (·.val)⟩ : Choices Nat)).run' 1).run.flatten
  (List.range 10).all fun k => firsts.any fun x => k * (n / 10) ≤ x && x < (k + 1) * (n / 10)

end Tazuna.Explore
