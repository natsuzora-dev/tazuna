import Next.Explore.Shorten

/-! The search: walks from kept states, some at once and each from what was known before them. Their number
does not hang on the machine and what they bring is joined in their order, so neither the number of workers
nor their speed changes what is found. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics}

/-- A state kept for something that was new in it. -/
structure Keeper (s : Service ts) (others : List (Party ts)) where
  sight : Sight
  node : Node s others
  /-- how often a walk began here -/
  uses : Nat := 0

structure Place (s : Service ts) (others : List (Party ts)) where
  keepers : Array (Keeper s others) := #[]
  uses : Nat := 0

structure Search (s : Service ts) (others : List (Party ts)) where
  known : Tally
  places : Array (Place s others) := #[]
  placeOf : Std.HashMap UInt64 Nat := {}
  keeperOf : Std.HashMap Sight Nat := {}
  reached : Array (Aim s × List (Turn s others)) := #[]
  /-- shown so far only by a turn that broke a rule -/
  reachedBroken : Array (Aim s × List (Turn s others)) := #[]
  /-- how many walks there were when the last of `reached` was found -/
  reachedAt : Nat := 0
  walks : Nat := 0
  steps : Nat := 0

section

variable {s : Service ts} {others : List (Party ts)}

private def keep (S : Search s others) (n : Node s others) (x : Sight) : Search s others :=
  if (S.known.sights[x]?).any (· ≤ n.length) then S
  else
    let isNew := (S.keeperOf[x]?).isNone
    let at_ := (S.placeOf[x.place]?).elim S.places.size id
    let i := (S.keeperOf[x]?).elim (S.places[at_]?.elim 0 (·.keepers.size)) id
    -- taken apart first, so that nothing is copied to be changed
    let ⟨⟨after, outcomes, sights⟩, places, placeOf, keeperOf, reached, reachedBroken, reachedAt, walks, steps⟩ := S
    let places := if at_ < places.size then places else places.push {}
    let places := places.modify at_ fun ⟨keepers, uses⟩ =>
      ⟨if isNew then keepers.push { sight := x, node := n } else keepers.modify i ({ · with node := n }), uses⟩
    { known := { after, outcomes, sights := sights.insert x n.length }
      places
      placeOf := placeOf.insertIfNew x.place at_
      keeperOf := keeperOf.insertIfNew x i
      reached, reachedBroken, reachedAt, walks, steps }

/-- The place that the fewest walks began at, and there the state that the fewest did. -/
private def choose (S : Search s others) (start : Node s others) : Node s others × Search s others := Id.run do
  let mut place := 0
  let mut uses := 0
  for h : i in [0:S.places.size] do
    let p := S.places[i]
    if i = 0 || p.uses < uses then
      place := i; uses := p.uses
  let some p := S.places[place]? | return (start, S)
  let mut keeper := 0
  uses := 0
  for h : i in [0:p.keepers.size] do
    let k := p.keepers[i]
    if i = 0 || k.uses < uses then
      keeper := i; uses := k.uses
  let some k := p.keepers[keeper]? | return (start, S)
  let places := S.places.modify place fun p => { p with
    uses := p.uses + 1, keepers := p.keepers.modify keeper ({ · with uses := k.uses + 1 }) }
  return (k.node, { S with places })

private def join (S : Search s others) (t : Trip s others) : Search s others :=
  let known := { S.known with
    after := t.after.foldl (fun xs i => xs.modify i (· + 1)) S.known.after
    outcomes := t.outcomes.foldl (fun m o => m.insert o ((m[o]?).elim 0 id + 1)) S.known.outcomes }
  let S := { S with known, walks := S.walks + 1, steps := S.steps + t.steps }
  let S := t.reachedBroken.foldl (fun S x => if S.reachedBroken.any (·.1 == x.1) then S
    else { S with reachedBroken := S.reachedBroken.push x }) S
  let S := t.nodes.foldl (fun S (n, xs) => xs.foldl (fun S x => keep S n x) S) S
  t.reached.foldl (fun S (x, path) => match S.reached.findIdx? (·.1 == x) with
    | none => { S with reached := S.reached.push (x, path), reachedAt := S.walks }
    | some _ => S) S

/-- How long to look, counted in walks so that no clock decides what is found. -/
structure Effort where
  /-- walks at once -/
  round : Nat := 16
  /-- turns in a walk -/
  turns : Nat := 20
  /-- The least number of walks, and the least for each kind of turn that the service knows. -/
  walks : Nat := 800
  walksForKind : Nat := 20
  /-- Where something is found late, more may be: the search goes on for this many times as long. -/
  goOn : Nat := 3

/-- How it was reached, best by a run that breaks nothing. -/
def Search.path (S : Search s others) (a : Aim s) : Option (List (Turn s others)) :=
  ((S.reached.find? (·.1 == a)).or (S.reachedBroken.find? (·.1 == a))).map (·.2)

def search (S : Setting s others) (effort : Effort) (now : Int) (wanted : List (Aim s)) (seed : UInt64) : Search s others := Id.run do
  let first := S.start now
  let count := S.kinds.size
  let mut found : Search s others := { known := { after := .replicate ((count + 1) * count) 0 } }
  -- Nothing is broken at the start: `Check` refuses such a spec.
  for x in sights s S.written first.view [] do found := keep found first x
  while found.walks < max effort.walks (max (count * effort.walksForKind) (found.reachedAt * effort.goOn)) &&
      wanted.any (fun a => !found.reached.any (·.1 == a)) do
    let mut starts : Array (Node s others) := #[]
    for _ in [0:effort.round] do
      let (n, next) := choose found first
      starts := starts.push n
      found := next
    let known := found.known
    let reached := found.reached
    let isWanted (a : Aim s) : Bool := wanted.contains a && !reached.any (·.1 == a)
    let walks := found.walks
    let trips := starts.mapIdx fun i n => Task.spawn fun _ =>
      ((walk S known isWanted n effort.turns).run (seedOf seed (walks + i))).1
    for t in trips do found := join found t.get
  return found

end

end Tazuna.Explore
