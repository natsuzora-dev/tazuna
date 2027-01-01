import Tazuna.Core

/-! Numbers that look like chance and are the same on every machine: a run found once is found again. -/

namespace Tazuna.Explore

/-- What is drawn depends on this number alone. -/
abbrev Draw := StateM UInt64

namespace Draw

def next : Draw UInt64 := modifyGet fun (s : UInt64) =>
  let s : UInt64 := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- One of the numbers below `n`; 0 where there is none. -/
def below (n : Nat) : Draw Nat := do
  let x ← next
  return if n = 0 then 0 else x.toNat % n

/-- True this often in a hundred. -/
def often (percent : Nat) : Draw Bool := do return (← below 100) < percent

def oneOf {α : Type} (xs : Array α) : Draw (Option α) := do return xs[← below xs.size]?

/-- One of these; `other` where there is none. -/
def among {α : Type} (xs : Array α) (other : α) : Draw α := do return xs[← below xs.size]?.elim other id

def oneIn {α : Type} (xs : List α) : Draw (Option α) := do return xs[← below xs.length]?

end Draw

/-- The numbers of one of many draws that know nothing of each other. -/
def seedOf (seed : UInt64) (n : Nat) : UInt64 := mixHash seed (hash n)

end Tazuna.Explore
