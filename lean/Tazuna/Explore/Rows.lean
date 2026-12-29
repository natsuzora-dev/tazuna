import Tazuna.Explore.Node

/-! What a state holds, as the walk tells states apart: rows, each a place in the state and what stands there. States are
told apart by their rows and not as a whole, since things that have nothing to do with each other would multiply: every
draft beside every coupon would be another state. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

/-- Both are hashes. Two rows of one hash count as one, which can only lose a run. -/
structure Row where
  place : UInt64
  value : UInt64
deriving BEq, Ord

def mix (tag : UInt64) (parts : List UInt64) : UInt64 := parts.foldl mixHash tag

/-- Numbers of one bucket are alike within a shape: below 0, each of 0 to 3, 4 to 7, 8 to 15, and 16 and more. -/
def bucket : Int → UInt64
  | .negSucc _ => 7
  | .ofNat n => if n < 4 then n.toUInt64 else if n < 8 then 4 else if n < 16 then 5 else 6

#guard [-9, -1, 0, 1, 3, 4, 7, 8, 15, 16, 99].map bucket == [7, 7, 0, 1, 3, 4, 4, 5, 5, 6, 6]

/-- A row for each shape among the items of the collection at the place: the shape and how many have it, so one more item
is a new row. -/
def counted (place : UInt64) (shapes : List UInt64) : List Row :=
  (sortOnce (· ≤ ·) shapes).map fun s => ⟨place, mix s [(shapes.count s).toUInt64]⟩

/-- What tells apart two distances of a time from now: whether it is before or after it, and how far, in doublings. By the
millisecond, the clock alone would make each state new. -/
def distance (d : Int) : UInt64 := mix (if d < 0 then 1 else 2) [if d == 0 then 64 else d.natAbs.log2.toUInt64]

#guard [2, 3, 1000, 1023, -2, 0].map (distance · == distance 2) == [true, true, false, false, false, false]

/-- The shape and the rows of a value that stands at the place in a state of the time `now`. Its shape is its
constructors, booleans and buckets of numbers, all together. Every other leaf is a row by itself, a number too, so that
one more is a new row; an instant is its `distance` from `now`. The items of a collection share one place. -/
def rowsIn (T : TypeTable) (now : Int) : (t : Ty) → t.den0 T → (place : UInt64) → UInt64 × List Row
  | .bool, b, _ => (if (show Bool from b) then 1 else 2, [])
  | .int, n, place => (mix 3 [bucket (show Int from n)], [⟨place, hash (show Int from n)⟩])
  | .str, s, place => (0, [⟨place, hash (show Str from s).1⟩])
  | .span, d, place | .point .day, d, place => (0, [⟨place, hash (show Int from d)⟩])
  | .point .ms, at_, place => (0, [⟨place, distance ((show Int from at_) - now)⟩])
  | .id, i, place => (0, [⟨place, hash (show IdV from i)⟩])
  | .bag t, xs, place | .list t, xs, place => items place ((show List (t.den0 T) from xs).map (rowsIn T now t))
  | .table k w, z, place => items place (z.1.map fun e => (parts 0 · [rowsIn T now k e.1, rowsIn T now w e.2]))
  | .tuple ts, x, place => parts 0 place (Dens.mapMem ts x fun t _ y => rowsIn T now t y)
  | .adt _ _, x, place =>
    let y := Alts.view (Adt.toAlts x)
    parts y.1.val.toUInt64 place (Dens.mapMem _ y.2 fun t _ z => rowsIn T now t z)
  | .fn .., _, _ | .param _, _, _ | .dsl .., _, _ => (0, [])
termination_by t => t.size T
where
  items (place : UInt64) (read : List (UInt64 → UInt64 × List Row)) : UInt64 × List Row :=
    let read := read.map (· (mix place [0]))
    (0, counted place (read.map (·.1)) ++ read.flatMap (·.2))
  parts (tag place : UInt64) (fields : List (UInt64 → UInt64 × List Row)) : UInt64 × List Row :=
    let read := fields.zipIdx.map fun (f, k) => f (mix place [tag, k.toUInt64])
    (mix tag (read.map (·.1)), read.flatMap (·.2))

/-- The rows of a state, each once: its data's shape and rows, each machine's instances as a table by their keys, the
waiting requests by name with the payload and the values that `on_response` holds, and how many deadlines of each name
wait. -/
def Node.rows {v : ServiceV T} (n : Node v) : List Row :=
  let s := n.state
  let (shape, data) := rowsIn T s.now v.data s.data 1
  let machines := s.machines.toSigma.flatMap fun ⟨m, insts⟩ =>
    (rowsIn.items (mix 2 [hash m.name]) (insts.1.map fun i =>
      (rowsIn.parts 0 · [rowsIn T s.now m.key i.key, rowsIn T s.now m.state i.state]))).2
  let pending := (rowsIn.items 3 (s.pending.map fun p =>
    (rowsIn.parts (mix (hash p.external) [hash p.request.name]) ·
      [rowsIn T s.now p.request.payload p.request.value,
        rowsIn T s.now (.tuple p.request.onResponse.Γ) p.request.onResponse.env]))).2
  let waiting := counted 4 ((v.deadlines.zip n.watch).filterMap fun (deadline, triggers) =>
    if triggers.isEmpty then none else some (hash deadline.name))
  sortOnce (fun a b => (compare a b).isLE) (⟨5, shape⟩ :: data ++ machines ++ pending ++ waiting)

end Tazuna.Explore
