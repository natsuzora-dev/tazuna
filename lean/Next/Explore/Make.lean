import Next.Explore.Held
import Next.Explore.Random

/-! New values of a type. A rule breaks where two things meet: an order and the message about it, a number
and the limit that the code writes. So most values are made of what stands in the state and in the text, and
those of one value mostly of what stands together in one row or one message. -/

namespace Tazuna.Explore

open Tazuna.Core

/-- What new values are made from. -/
structure Around where
  /-- in the text of the spec, and what the model adds -/
  written : Held
  /-- in each row, message and event of the state, and in the rest of the data -/
  held : Array Held
  now : Int
  /-- the first id from outside that nothing in the state has -/
  newId : Int
  /-- how many such ids to choose from -/
  newIds : Nat

namespace Around

/-- A value that something in the state has, mostly the one in focus. -/
private def fromState {α : Type} (a : Around) (focus : Held) (of : Held → Array α) : Draw (Option α) := do
  if (of focus).size > 0 && (← Draw.often 70) then Draw.oneOf (of focus)
  else match ← Draw.oneIn (a.held.toList.filter fun h => (of h).size > 0) with
    | some h => Draw.oneOf (of h)
    | none => return none

private def near : Draw Int := Draw.among #[0, 0, 0, 1, -1] 0

private def int (a : Around) (focus : Held) : Draw Int := do
  let small : Draw Int := do return (← Draw.below 4 : Nat)
  let written : Draw Int := do return (← (← Draw.oneOf a.written.ints).elim small pure) + (← near)
  match ← Draw.below 10 with
  | 0 | 1 | 2 => do return (← (← a.fromState focus (·.ints)).elim small pure) + (← near)
  | 3 | 4 | 5 | 6 => written
  | 7 => do -- what is missing to a number of the text, or on top of it
    let some x ← a.fromState focus (·.ints) | small
    let y ← written
    return if ← Draw.often 70 then y - x else y + x
  | _ => small

private def instant (a : Around) (focus : Held) : Draw Int := do
  let held : Draw Int := do return (← a.fromState focus (·.instants)).elim a.now id
  let from_ ← if ← Draw.often 50 then pure a.now else held
  let span ← match ← Draw.below 4 with
    | 0 => pure 0
    | 1 => pure (Run.minute * (1 + (← Draw.below 3)))
    | _ => do
      let d := ← Draw.among a.written.durations Run.day
      return if ← Draw.often 70 then d else -d
  return from_ + span + (← near)

private def atom (a : Around) (focus : Held) : Atom → Draw Val
  | .bool => do return .b (← Draw.often 50)
  | .int => do return .n (← a.int focus)
  | .str => do
    let own : Array Gleam.Str := #[str! "a", str! "b", str! ""]
    let written := own ++ a.written.texts
    let some x ← (if ← Draw.often 50 then a.fromState focus (·.texts) else pure none) |
      return .s (← Draw.among written default)
    return .s x
  | .id => do
    let other : Draw Ident := do return .outside (a.newId + (← Draw.below a.newIds : Nat))
    if ← Draw.often 75 then return .id (← (← a.fromState focus (·.ids)).elim other pure) else return .id (← other)
  | .instant => do return .n (← a.instant focus)
  | .duration => do
    let some d ← (if ← Draw.often 30 then a.fromState focus (·.durations) else Draw.oneOf a.written.durations) |
      return .n (Run.minute * (← Draw.below 3 : Nat))
    return .n (d + (← near))
  | .date => do
    let some d ← (if ← Draw.often 50 then a.fromState focus (·.dates) else Draw.oneOf a.written.dates) |
      return .n (20000 + (← Draw.below 3 : Nat))
    return .n (d + (← near))
  | .fresh => return .n 0

/-- How many items a new collection gets. -/
private def count : Draw Nat := Draw.among #[0, 1, 1, 1, 2, 2] 1

mutual

/-- A value of this type. A whole one of the state's is as likely as one that is put together. -/
def draw (a : Around) (focus : Held) : Ty → Draw Val
  | .atom x => a.atom focus x
  | .data name cs => do
    if ← Draw.often 40 then
      if let some v ← a.fromState focus fun h => (h.wholes.filter fun w => w.1 == name).map (·.2) then
        if Val.belongs (.data name cs) v then return v
    let k ← Draw.below cs.count
    return .con k (← a.drawCtor focus cs k)
  | .list t => do return .lst (← (List.replicate (← count) ()).mapM fun _ => a.draw focus t)
  | .bag t => do return .bag (← (List.replicate (← count) ()).mapM fun _ => a.draw focus t)
  | .table k v => do
    let rows ← (List.replicate (← count) ()).mapM fun _ => do return (← a.draw focus k, ← a.draw focus v)
    return .tbl (rows.foldl (fun t r => Table.insert (Val.eqvAt k) r.1 r.2 t) [])
  termination_by t => sizeOf t

def drawCtor (a : Around) (focus : Held) : Ctors → Nat → Draw (List Val)
  | .nil, _ => return []
  | .cons _ fs _, 0 => a.drawFields focus fs
  | .cons _ _ r, k + 1 => a.drawCtor focus r k
  termination_by cs _ => sizeOf cs

def drawFields (a : Around) (focus : Held) : Fields → Draw (List Val)
  | .nil => return []
  | .cons _ t r => do return (← a.draw focus t) :: (← a.drawFields focus r)
  termination_by fs => sizeOf fs

end

/-- A value made in the main of one thing that the state holds. -/
def one (a : Around) (t : Ty) : Draw Val := do a.draw (← Draw.among a.held {}) t

/-- A value with this constructor. -/
def oneOfCtor (a : Around) (focus : Held) (t : Ty) (k : Nat) : Draw Val := match t with
  | .data _ cs => do
    let v ← a.draw focus t
    match v with
    | .con j _ => if j == k then return v else return .con k (← a.drawCtor focus cs k)
    | v => return v
  | t => a.draw focus t

end Around

end Tazuna.Explore
