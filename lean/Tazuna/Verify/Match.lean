import Tazuna.Verify.Names
import Tazuna.Verify.Means

/-! The search for which new name is which new id. Nothing here is trusted: what it finds is held against
the trace by `answers`.

Trying each order of names costs `n!` where `n` equal things leave in one step. So an id is known by
**what is said of it**: all that came out, written with the id marked, the known ids by their own names and
the other new ones as one sign. A name can be only an id of which the same is said. Each id that is settled is
from then on known by its own name, which tells more of the others apart.

Where several ids are still alike, the first is tried in full. Another is as good as the first where one
solution through it leaves the same data, written with the names of the trace: then the two can be exchanged
everywhere, and so can all solutions through them. Mostly that solution is the known one with the two ids
exchanged. So `n` equal things take about `n²` looks and not `n!`. -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Trace Tazuna.Meaning

/-! ## Values with ids that are not known yet -/

/-- An unknown name number `k` of the trace, as an id that no step makes. -/
def unknownId (k : Nat) : MadeId := (-(k : Int) - 1, default)

/-- The names of made ids in a line, known or not. -/
def namesIn : Json → List String
  | .obj [("made", .str s)] => [s]
  | .obj fields => ofFields fields
  | .arr items => ofItems items
  | _ => []
where
  ofFields : List (String × Json) → List String
    | [] => []
    | (_, j) :: fs => namesIn j ++ ofFields fs
  ofItems : List Json → List String
    | [] => []
    | j :: js => namesIn j ++ ofItems js

/-- What is read from here on, with the names that `n` does not know numbered. -/
structure Reader where
  unknown : Array String
  made : String → Option Ident

def Reader.of (n : Names) (js : List Json) : Reader :=
  let unknown := ((js.flatMap namesIn).foldl (fun (new, seen) name =>
    if n.ids.contains name || seen.contains name then (new, seen) else (new.push name, seen.insert name))
    ((#[], {}) : Array String × Std.HashSet String)).1
  let numbers := (unknown.toList.zipIdx).foldl (fun m (name, k) => m.insert name k) ({} : Std.HashMap String Nat)
  { unknown, made := fun name => match n.made name with
      | some i => some i
      | none => numbers[name]?.map fun k => let (a, b) := unknownId k; .made a b }

/-- Values with their types: what came out, or what has to. -/
abbrev TypedVals := List (Ty × Val)

/-- The text of each, in one order. `sign` says how an id that was made is written. -/
def said (sign : MadeId → Json) (xs : TypedVals) : List String :=
  let ident : Ident → Json
    | .made a b => .obj [("made", sign (a, b))]
    | .outside n => .str (toString n)
  (xs.map fun (t, v) => (writeVal ident t v).text).mergeSort fun a b => !(b < a)

mutual

/-- A value without the rows and the items of bags in which none of these ids is: they are the same whatever
the ids are called. -/
def only (new : MadeId → Bool) : Val → Val
  | .con k xs => .con k (onlyAll new xs)
  | .bag xs => .bag (xs.filter fun x => (madeIn x).any new)
  | .tbl es => .tbl (es.filter fun e => (madeIn e.1).any new || (madeIn e.2).any new)
  | v => v

def onlyAll (new : MadeId → Bool) : List Val → List Val
  | [] => []
  | x :: xs => only new x :: onlyAll new xs

end

/-! ## The search -/

/-- How many times ids are looked at in one step before the search gives up. -/
def tries : Nat := 20000

/-- `tag` is the sign of each id that is settled: the known ones have their own, and a new id has the one of
its name. -/
structure Side where
  shown : TypedVals
  open_ : List MadeId
  tag : Std.HashMap MadeId Int := {}

def Side.sign (s : Side) (mark : Option MadeId) (i : MadeId) : Json :=
  if mark == some i then .str "this" else match s.tag[i]? with
    | some k => .num k
    | none => if i.1 < 0 || s.open_.contains i then .str "other" else .arr [.num i.1, .str i.2.1]

def Side.settle (s : Side) (i : MadeId) (k : Int) : Side :=
  { s with open_ := s.open_.filter (· != i), tag := s.tag.insert i k }

/-- What is said of an id. -/
def Side.of (s : Side) (i : MadeId) : List String := said (s.sign (some i)) s.shown

/-- Pairs of a name of the trace and an id of the spec. -/
abbrev Pairs := List (MadeId × MadeId)

/-- The solution with these two ids exchanged. -/
def exchange (i j : MadeId) (p : Pairs) : Pairs :=
  p.map fun (a, k) => (a, if k == i then j else if k == j then i else k)

/-- All solutions that differ in what they leave. `same` compares two, and `whole` says whether one is a
solution. `left` is how many looks are left, and
`none` in its place says that they were not enough. -/
def solve (same : Pairs → Pairs → Bool) (whole : Pairs → Bool) : (fuel : Nat) → (all : Bool) → (trace spec : Side) → Pairs → (left : Nat) →
    List Pairs × Option Nat
  | 0, _, _, _, _, left => ([], some left)
  | fuel + 1, all, trace, spec, got, left =>
    match trace.open_ with
    | [] => (if spec.open_.isEmpty then [got] else [], some left)
    | open_ =>
      let cost := open_.length + spec.open_.length
      if left < cost then ([], none) else
      let left := left - cost
      let ofSpec := spec.open_.map fun i => (i, spec.of i)
      let choices := open_.map fun a => let w := trace.of a; (a, (ofSpec.filter (·.2 == w)).map (·.1))
      -- The name with the fewest ids that it can be.
      match choices.foldl (fun best c => match best with
          | none => some c
          | some b => if c.2.length < b.2.length then some c else some b) none with
      | none => ([], some left)
      | some (a, ids) =>
        let k : Int := got.length
        let go := fun (all : Bool) (i : MadeId) (left : Nat) =>
          solve same whole fuel all (trace.settle a k) (spec.settle i k) ((a, i) :: got) left
        ids.foldl (fun (found, left) i => match left with
          | none => (found, none)
          | some left =>
            if found.isEmpty then go all i left
            else if !all then (found, some left)
            else if left = 0 then (found, none)
            else if found.any (fun p => (p.find? (·.1 == a)).any fun (_, j) =>
              let q := exchange i j p
              whole q && same p q) then (found, some (left - 1))
            else match go false i left with
              | ([], left) => (found, left)
              | (one :: _, left) =>
                if found.any (same one) then (found, left)
                else match left with
                  | none => (found, none)
                  | some left => let (more, left) := go true i left; (found ++ more, left)) ([], some left)

/-- Every way to give the new names, but for ways that leave the same. -/
structure Ways (n : Names) where
  ways : List n.More
  /-- The search gave up, so there may be more. -/
  gaveUp : Bool := false

/-- `trace` is what came out, read by `r`, and `spec` what has to. `data` is what the step leaves. -/
def ways (n : Names) (r : Reader) (trace spec : TypedVals) (data : Unit → Ty × Val) : Ways n :=
  let new (xs : TypedVals) (is : MadeId → Bool) := ((xs.flatMap fun x => madeIn x.2).filter is).eraseDups
  let a : Side := { shown := trace, open_ := new trace (·.1 < 0) }
  let b : Side := { shown := spec, open_ := new spec fun i => 0 ≤ i.1 && !n.names.contains i }
  if a.open_.isEmpty && b.open_.isEmpty then { ways := [Names.More.refl n] }
  else if a.open_.length != b.open_.length || said (a.sign none) a.shown != said (b.sign none) b.shown then { ways := [] }
  else
    let (t, d) := data ()
    let d := only b.open_.contains d
    let left (p : Pairs) : List String :=
      let names := p.foldl (fun m (a, i) => m.insert i a) ({} : Std.HashMap MadeId MadeId)
      said (fun i => match names[i]? with
        | some a => .num a.1
        | none => .arr [.num i.1, .str i.2.1]) [(t, d)]
    let own (i : MadeId) : Json := .arr [.num i.1, .str i.2.1]
    let came := said own a.shown
    let whole (p : Pairs) : Bool :=
      let names := p.foldl (fun m (a, i) => m.insert i a) ({} : Std.HashMap MadeId MadeId)
      said (fun i => own (names[i]?.elim i id)) b.shown == came
    let (found, l) := solve (fun p q => left p == left q) whole (a.open_.length + 1) true a b [] tries
    let give (p : Pairs) : Option n.More := p.foldl (fun m (a, i) => m.bind fun m =>
      r.unknown[(-a.1 - 1).toNat]?.bind fun name => m.give name i) (some (Names.More.refl n))
    { ways := found.filterMap give, gaveUp := l.isNone }

end Tazuna.Verify
