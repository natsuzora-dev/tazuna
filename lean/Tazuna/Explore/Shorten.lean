import Tazuna.Explore.Choose

/-! Drops from a run the inputs its last step does not need. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

/-! A fresh id holds the number of the step that made it, and a response the number of its request. Dropping a part of a
run moves the numbers of what comes after it, so the inputs after it are written with the moved numbers. -/

/-- `n` where the numbers from `lo` up to `hi` are taken out, unless it is one of them. -/
def closeGap (lo hi n : Nat) : Option Nat :=
  if n < lo then some n else if n < hi then none else some (n - (hi - lo))

#guard [0, 1, 2, 3, 4, 5].map (closeGap 2 4) == [some 0, some 1, none, none, some 2, some 3]

def mapTuple : (ts : List Ty) → ((t : Ty) → t ∈ ts → t.den0 T → Option (t.den0 T)) → (Ty.tuple ts).den0 T →
    Option ((Ty.tuple ts).den0 T)
  | [], _, _ => some ()
  | t :: ts, f, (x, xs) => return (← f t List.mem_cons_self x, ← mapTuple ts (fun t h => f t (List.mem_cons_of_mem _ h)) xs)

/-- The value with each id read by `f`; none where `f` gives none for one. -/
def mapIds (f : IdV → Option IdV) : (t : Ty) → t.den0 T → Option (t.den0 T)
  | .id, x => f x
  | .list t, xs | .bag t, xs => List.mapM (mapIds f t) xs
  | .tuple ts, x => mapTuple ts (fun t _ y => mapIds f t y) x
  | .adt _ _, x => do
    let ⟨k, y⟩ := Alts.view (Adt.toAlts x)
    return Adt.ofAlts (Alts.inj k (← mapTuple _ (fun t _ z => mapIds f t z) y))
  | .table k v, x => do
    let xs ← x.1.mapM fun e => return (← mapIds f k e.1, ← mapIds f v e.2)
    if h : KeysUnique (Ty.semWith Dsl.base T k).2 xs then some ⟨xs, h⟩ else none
  | .int, x | .str, x | .bool, x | .fn .., x | .param _, x | .point _, x | .span, x | .dsl .., x => some x
termination_by t => t.size T

section
variable {v : ServiceV T} [Runnable v] (w : Written)

/-- The input as a run takes it that goes from `lo` on without the steps up to `hi`; none where it needs one of them. -/
def Input.without (lo hi : State v) (x : Input v) : Option (Input v) :=
  let id : IdV → Option IdV
    | .fresh n label => (closeGap lo.fresh hi.fresh n).map (.fresh · label)
    | .named n => some (.named n)
  match x with
  | .command k caller payload => return .command k (← mapIds id _ caller) (← mapIds id _ payload)
  | .query k caller payload => return .query k (← mapIds id _ caller) (← mapIds id _ payload)
  | .response to ⟨t, value⟩ => return .response (← closeGap lo.nextId hi.nextId to) ⟨t, ← mapIds id t value⟩
  | .event k value => return .event k (← mapIds id _ value)
  | .clock n => some (.clock n)
  | .timer ⟨k, key⟩ => return .timer ⟨k, ← mapIds id _ key⟩

/-- The step of the input at the node, where a run may take it there: a response answers a request that waits, and a
fresh id was shown. -/
def attemptAt (n : Node v) (x : Input v) : Option (Attempt v) :=
  if (inputKind v n.state x).isSome && (Input.ids x).all fun id => IdV.isNamed id || n.shown.contains id then some ⟨x, move w n x⟩
  else none

abbrev TakenAt (v : ServiceV T) := Node v × Input v

/-- The last step of the inputs from the node, where every step before it takes place within the model's bounds. -/
def lastAttempt (n : Node v) : List (Input v) → Option (Attempt v)
  | [] => none
  | [x] => attemptAt w n x
  | x :: xs => do
    let next ← (← attemptAt w n x).choice
    lastAttempt next.next xs

/-- The inputs from the node with their nodes, last first. -/
def nodesAlong (n : Node v) (before : List (TakenAt v)) : List (Input v) → List (TakenAt v)
  | [] => before
  | x :: xs => match (move w n x).next with
    | some next => nodesAlong next ((n, x) :: before) xs
    | none => (n, x) :: before

variable (keeps : Attempt v → Bool)

/-- Drops parts of `size` inputs from `before`, last first, where `kept`, the inputs from the node `at_` on, still ends
as `keeps` says. The nodes of `before` stand whatever is dropped after them, so only `kept` runs again. -/
def dropParts (size : { n : Nat // 0 < n }) (before : List (TakenAt v)) (at_ : Node v) (kept : List (Input v)) : List (Input v) :=
  match before with
  | [] => kept
  | last :: earlier =>
    let part := last :: earlier.take (size - 1)
    let start := (part.getLast (List.cons_ne_nil _ _)).1
    let dropped := do
      let xs ← kept.mapM (Input.without start.state at_.state)
      guard ((← lastAttempt w start xs) |> keeps)
      return xs
    dropParts size (earlier.drop (size - 1)) start (match dropped with
      | some xs => xs
      | none => part.reverse.map (·.2) ++ kept)
termination_by before.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The inputs taken from the node on, last first, without every part that the last step does not need: parts of `size`
inputs, then of half as many, down to single ones, as delta debugging does. -/
def shorten (start : Node v) (size : Nat) (path : List (TakenAt v)) : List (TakenAt v) :=
  if h : 0 < size then
    shorten start (size / 2) <| match path with
      | [] => []
      | (n, x) :: before => nodesAlong w start [] (dropParts w keeps ⟨size, h⟩ before n [x])
  else path
termination_by size

end

end Tazuna.Explore
