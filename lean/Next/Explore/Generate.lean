import Next.Explore.Write

/-! `generate`: long runs as inputs for a test of the service. Each step is of the kind that came least often
after the one before, so that many kinds come right after many others: a second copy after a refusal, a
timer after a late message. Asks that a service has to turn away and queries are among them. A message that
no later line lets arrive is one that was lost, as far as the run goes. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Verify

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- The kinds of steps in a long run. -/
inductive LongKind (s : Service ts) (others : List (Party ts)) where
  | turn (k : Fin s.commands.length ⊕ Kind s others)
  | query (q : Fin s.queries.length)

private def LongKind.name : LongKind s others → Json
  | .turn (.inl c) => .obj [("turnedAway", .str s.commands[c].name)]
  | .query q => .obj [("query", .str s.queries[q].name)]
  | .turn (.inr k) =>
    let message (t : ts.One) (k : Nat) : Json := (kindName (ts.message t) k).elim (.str (ts.get t).name) fun n => .str s!"{(ts.get t).name}.{n}"
    match k with
    | .command c => .obj [("command", .str s.commands[c].name)]
    | .hear h k again => .obj [(if again then "copy" else "arrival", message s.hears[h].topic k)]
    | .fire t => .obj [("timer", .str s.timers[t].name)]
    | .say p t k => .obj [("sent", message t k), ("by", .str others[p].name)]
    | .wait => .obj [("clock", .null)]

private def LongKind.isOpen (v : View ts) : LongKind s others → Bool
  | .turn (.inr k) => k.isOpen v
  | _ => true

/-- A step of the kind, where one is found at once. -/
private def LongKind.draw (S : Setting s others) (n : Node s others) (late : Bool) (outcomes : Known) (i : Nat) :
    LongKind s others → Draw (Option (Step s others × UInt64))
  | .turn (.inr k) => do return (← best S outcomes {} n late i k).map fun d => (.turn d.turn, d.class_)
  | .turn (.inl c) => do
    for _ in [0:8] do
      let ask ← n.around.one (.ask s.commands[c].caller s.commands[c].payload)
      if !letsIn s.commands[c].allows s.commands[c].requires ask then return some (.turnedAway c ask, hash i)
    return none
  | .query q => do return some (.query q (← n.around.one (.ask s.queries[q].caller s.queries[q].payload)), hash i)

/-- Whether the text itself says that every ask is let in. -/
private def letsAllIn {caller payload : Ty} (allows : Term [.ask caller payload] .bool)
    (rules : List (Rule [payload])) : Bool :=
  rules.isEmpty && match allows with
    | .bool b => b
    | _ => false

structure Long (s : Service ts) (others : List (Party ts)) where
  runs : List (Written s others) := []
  /-- how often each kind was tried after each, and those pairs that stand in a run -/
  after : Array Nat
  pairs : Std.HashSet Nat := {}
  known : Known := { after := #[] }

private def longRun (S : Setting s others) (kinds : Array (LongKind s others)) (steps : Nat) (l : Long s others) :
    Draw (Long s others) := do
  let count := kinds.size
  let mut l := l
  let mut n := S.start 0
  let mut last := count
  let mut run : List (Step s others) := []
  let mut taken := 0
  let late ← Draw.often 25
  for _ in [0:4 * steps] do
    if taken = steps then break
    let mut kind := count
    let mut fewest := 0
    let mut ties := 0
    for h : i in [0:count] do
      if kinds[i].isOpen n.view then
        let times := (l.after[last * count + i]?).elim 0 id
        if kind = count || times < fewest then
          kind := i; fewest := times; ties := 1
        else if times = fewest then
          ties := ties + 1
          if (← Draw.below ties) = 0 then kind := i
    let some k := kinds[kind]? | break
    l := { l with after := l.after.modify (last * count + kind) (· + 1) }
    let some (step, o) ← k.draw S n late l.known kind | continue
    if let .turn t := step then
      let some a := t.play n.view | continue
      if !a.theirs.isEmpty || !a.mine.isEmpty || !S.model.fits s.data a.view.data then continue
      let next := S.goOn n t a.view
      if !next.around.held.all (isSmall · S) then continue
      n := next
    l := { l with
      pairs := l.pairs.insert (last * count + kind)
      known := { l.known with outcomes := l.known.outcomes.insert o ((l.known.outcomes[o]?).elim 0 id + 1) } }
    run := step :: run
    last := kind
    taken := taken + 1
  return { l with runs := (written run.reverse).toList ++ l.runs }

/-- What was made for one service, and which kinds of steps are in no run. -/
structure Generated (s : Service ts) (others : List (Party ts)) where
  runs : List (Written s others)
  pairs : Nat
  kinds : Nat
  missing : List Json

def generate (model : Model) (s : Service ts) (others : List (Party ts)) (seed : Nat := 1) (runs : Nat := 50)
    (steps : Nat := 40) : Generated s others := Id.run do
  let S : Setting s others := .of model s others
  let kinds : Array (LongKind s others) :=
    S.kinds.map (.turn <| .inr ·) ++ (((List.finRange s.commands.length).filter fun c =>
      !letsAllIn s.commands[c].allows s.commands[c].requires).map (.turn <| .inl ·)).toArray ++
      ((List.finRange s.queries.length).map .query).toArray
  let count := kinds.size
  let mut l : Long s others := { after := .replicate ((count + 1) * count) 0 }
  for i in [0:runs] do l := ((longRun S kinds steps l).run (seedOf seed.toUInt64 i)).1
  let there (k : Nat) : Bool := (List.range (count + 1)).any fun j => l.pairs.contains (j * count + k)
  return { runs := l.runs.reverse, pairs := l.pairs.size, kinds := count
           missing := (List.range count).filterMap fun k => if there k then none else kinds[k]?.map LongKind.name }

def Generated.json (g : Generated s others) : Json := .obj [
  ("kind", .str "Generate.runs"), ("service", .str s.name), ("runs", .num g.runs.length),
  ("inputs", .num (g.runs.foldl (fun n r => n + r.lines.countP fun | .in_ _ => true | _ => false) 0)),
  ("kinds", .num g.kinds), ("pairs", .num g.pairs), ("kindsNotTaken", .arr g.missing)]

end Tazuna.Explore
