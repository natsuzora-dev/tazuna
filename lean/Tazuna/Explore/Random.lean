import Std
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

/-- Draws a value; none where there is no value to draw. -/
abbrev Gen (α : Type) := Option (Random α)

section
variable {α β γ : Type}

/-- One of the values, each as likely. -/
def Gen.oneOf (xs : Array α) : Gen α :=
  if h : 0 < xs.size then some do return xs[(← draw) % xs.size]'(Nat.mod_lt _ h) else none

def Gen.map (f : α → β) (g : Gen α) : Gen β := Option.map (f <$> ·) g

/-- A value of one of the `gens` that has any, each as likely, however many values it has. -/
def Gen.among (gens : List (Gen α)) : Gen α := Option.map (·.bind id) (Gen.oneOf (gens.filterMap id).toArray)

def Gen.pair (f : α → β → γ) (a : Gen α) (b : Gen β) : Gen γ :=
  match a, b with
  | some a, some b => some do return f (← a) (← b)
  | _, _ => none

/-- A list of at most `most` values, each length as likely; the empty one where there is no value. -/
def Gen.list (most : Nat) : Gen α → Gen (List α)
  | some g => some do (List.replicate ((← draw) % (most + 1)) ()).mapM fun _ => g
  | none => some (return [])

end

end Tazuna.Explore
