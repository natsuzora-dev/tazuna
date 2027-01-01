import Tazuna.Explore.Shorten

/-! The search: walks from kept states, some at once and each from what was known before them. Their number
does not hang on the machine and what they bring is joined in their order, so neither the number of workers
nor their speed changes what is found. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics}

/-- What was seen at a place, and the states that show it. -/
structure Seen where
  holders : Array Nat := #[]
  uses : Nat := 0

structure Place where
  seen : Array Seen := #[]
  uses : Nat := 0

structure Search (s : Service ts) (others : List (Party ts)) where
  known : Tally
  /-- the states that showed something new, and how often a walk began there -/
  states : Array (Node s others × Nat) := #[]
  places : Array Place := #[]
  placeOf : Std.HashMap UInt64 Nat := {}
  seenOf : Std.HashMap Sight Nat := {}
  /-- one run for what is shown, and some for a rule that breaks -/
  reached : Array (Aim s × List (Turn s others)) := #[]
  /-- shown so far only by a turn that broke a rule -/
  reachedBroken : Array (Aim s × List (Turn s others)) := #[]
  /-- how many walks there were when the last of `reached` was found -/
  reachedAt : Nat := 0
  walks : Nat := 0
  steps : Nat := 0

section

variable {s : Service ts} {others : List (Party ts)}

/-- Keeps a state in which something is new, under all that is seen of it. -/
private def keep (S : Search s others) (n : Node s others) (xs : Array Sight) : Search s others :=
  if xs.all S.known.sights.contains then S
  else
    let state := S.states.size
    let S := { S with states := S.states.push (n, 0) }
    xs.foldl (init := S) fun S x =>
      -- taken apart first, so that nothing is copied to be changed
      let ⟨⟨after, outcomes, sights⟩, states, places, placeOf, seenOf, reached, reachedBroken, reachedAt, walks, steps⟩ := S
      let at_ := (placeOf[x.place]?).elim places.size id
      let places := if at_ < places.size then places else places.push {}
      let i := (seenOf[x]?).elim (places[at_]?.elim 0 (·.seen.size)) id
      let places := places.modify at_ fun ⟨seen, uses⟩ =>
        ⟨(if i < seen.size then seen else seen.push {}).modify i fun ⟨holders, uses⟩ => ⟨holders.push state, uses⟩, uses⟩
      { known := { after, outcomes, sights := sights.insert x }
        states, places
        placeOf := placeOf.insertIfNew x.place at_
        seenOf := seenOf.insertIfNew x i
        reached, reachedBroken, reachedAt, walks, steps }

/-- The one that was used least, by chance where several were. -/
private def leastUsed {α : Type} (uses : α → Nat) (xs : Array α) : Draw Nat := takenLeast xs (fun _ => true) fun i => (xs[i]?).elim 0 uses

/-- At the place that the fewest walks began at, of what was seen there what the fewest began with, and of the states
that show it the one that the fewest began in. -/
private def choose (S : Search s others) (start : Node s others) : Draw (Node s others × Search s others) := do
  if ← Draw.often 50 then
    -- the latest of those that the fewest began in
    let least := S.states.foldl (fun (least : Option (Nat × Nat) × Nat) (_, uses) =>
      ((if least.1.all (uses ≤ ·.2) then some (least.2, uses) else least.1), least.2 + 1)) (none, 0)
    if let some (i, _) := least.1 then
      if let some (n, _) := S.states[i]? then
        return (n, { S with states := S.states.modify i fun (n, uses) => (n, uses + 1) })
  let place ← leastUsed (·.uses) S.places
  let some p := S.places[place]? | return (start, S)
  let i ← leastUsed (·.uses) p.seen
  let some x := p.seen[i]? | return (start, S)
  let some state := x.holders[← leastUsed (fun k => (S.states[k]?).elim 0 (·.2)) x.holders]? | return (start, S)
  let some (n, _) := S.states[state]? | return (start, S)
  return (n, { S with
    states := S.states.modify state fun (n, uses) => (n, uses + 1)
    places := S.places.modify place fun p => { uses := p.uses + 1, seen := p.seen.modify i ({ · with uses := x.uses + 1 }) } })

private def join (S : Search s others) (t : Trip s others) : Search s others :=
  let known := { S.known with
    after := t.after.foldl (fun xs i => xs.modify i (· + 1)) S.known.after
    outcomes := t.outcomes.foldl (fun m o => m.insert o ((m[o]?).elim 0 id + 1)) S.known.outcomes }
  let S := { S with known, walks := S.walks + 1, steps := S.steps + t.steps }
  let S := t.reachedBroken.foldl (fun S x => if S.reachedBroken.any (·.1 == x.1) then S
    else { S with reachedBroken := S.reachedBroken.push x }) S
  let S := t.nodes.foldl (fun S (n, xs) => keep S n xs) S
  t.reached.foldl (fun S (x, path) => match S.reached.findIdx? (·.1 == x) with
    | none => { S with reached := S.reached.push (x, path), reachedAt := S.walks }
    | some _ => if x matches .breaks _ then { S with reached := S.reached.push (x, path) } else S) S

/-- How long to look, counted in walks so that no clock decides what is found. -/
structure Effort where
  /-- walks at once -/
  round : Nat := 16
  /-- turns in a walk -/
  turns : Nat := 20
  /-- the search ends after so many walks that found nothing more -/
  quiet : Nat := 1200

/-- How it was reached, best by runs that break nothing before. -/
def Search.paths (S : Search s others) (a : Aim s) : List (List (Turn s others)) :=
  let of (xs : Array (Aim s × List (Turn s others))) := (xs.filter (·.1 == a)).toList.map (·.2)
  if S.reached.any (·.1 == a) then of S.reached else of S.reachedBroken

def search (S : Setting s others) (effort : Effort) (now : Int) (wanted : List (Aim s)) (seed : UInt64) : Search s others := Id.run do
  let first := S.start now
  let count := S.kinds.size
  let mut found : Search s others := { known := { after := .replicate ((count + 1) * count) 0 } }
  -- Nothing is broken at the start: `Check` refuses such a spec.
  found := keep found first (sights S.written.ints s first.view)
  while found.walks < found.reachedAt + effort.quiet &&
      wanted.any (fun a => !found.reached.any (·.1 == a)) do
    let mut starts : Array (Node s others) := #[]
    for i in [0:effort.round] do
      let (n, next) := ((choose found first).run (seedOf (seed + 1) (found.walks + i))).1
      starts := starts.push n
      found := next
    let known := found.known
    let reached := found.reached
    -- A rule may break in a short way and in a long one, and only once a run is short is it seen which it took.
    let isWanted (a : Aim s) : Bool := wanted.contains a && reached.countP (·.1 == a) < if a matches .breaks _ then 8 else 1
    let walks := found.walks
    let trips := starts.mapIdx fun i n => Task.spawn fun _ =>
      ((walk S known isWanted n effort.turns).run (seedOf seed (walks + i))).1
    for t in trips do found := join found t.get
  return found

end

end Tazuna.Explore
