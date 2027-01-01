import Tazuna.Explore.Write

/-! `generate`: long runs as inputs for a test of the service. Each step is of the kind that came least often
after the one before, so that many kinds come right after many others: a second copy after a refusal, a
timer after a late message. Asks that a service has to turn away and queries are among them. A message that
no later line lets arrive is one that was lost, as far as the run goes. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Verify

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- The kinds of steps in a long run. -/
inductive StepKind (s : Service ts) (others : List (Party ts)) where
  | turn (k : TurnKind s others)
  /-- a command that is not let in -/
  | turnedAway (c : Fin s.commands.length)
  | query (q : Fin s.queries.length)

/-! ## What happens in it -/

/-- What an implementation may do well or badly, of which a long run may have nothing. -/
inductive Happening (s : Service ts) where
  | shows (what : Aim s)
  /-- a command that `allows` or `requires` turns away -/
  | turnedAway (command : Fin s.commands.length)
  /-- a message that reaches an input again -/
  | copy (hear : Fin s.hears.length)
  | query (query : Fin s.queries.length)
  deriving DecidableEq

def Happening.parts : Happening s → Parts
  | .shows a => a.parts
  | .turnedAway c => [s.name, "on_command", s.commands[c].name, "invalid"]
  | .copy h => [s.name, "on_message", s.hears[h].name, "copy"]
  | .query q => [s.name, "on_query", s.queries[q].name]

/-- Whether the text itself says that every ask is let in. -/
private def letsAllIn {caller payload : Ty} (allows : Term [.ask caller payload] .bool)
    (rules : List (Rule [payload])) : Bool :=
  rules.isEmpty && match allows with
    | .bool b => b
    | _ => false

/-- All that can happen in a run, as far as the text says. -/
def happenings (s : Service ts) : List (Happening s) :=
  (shows s).map .shows ++
  ((List.finRange s.commands.length).filter fun c => !letsAllIn s.commands[c].allows s.commands[c].requires).map .turnedAway ++
  (List.finRange s.hears.length).map .copy ++ (List.finRange s.queries.length).map .query

private def Step.happenings (v : View ts) : Step s others → List (Happening s)
  | .turn t => ((Taken.of v t).shows v).map .shows ++ match t with
    | .own (.arrival h key) => if v.heard.contains key then [.copy h] else []
    | _ => []
  | .turnedAway c _ => [.turnedAway c]
  | .query q _ => [.query q]

/-! ## Making it -/

private def StepKind.isOpen (v : View ts) : StepKind s others → Bool
  | .turn k => k.isOpen v
  | _ => true

/-- A step of the kind, where one is found at once, and before it the one that says what arrives in it. -/
private def StepKind.draw (S : Setting s others) (n : Node s others) (late : Bool) (outcomes : Tally) (i : Nat) :
    StepKind s others → Draw (Option (List (Step s others) × UInt64))
  | .turn k => do return (rarest (← drawn S outcomes {} n late i k (← Draw.often 80))).map fun d =>
      ((d.onto []).reverse.map .turn, d.class_)
  | .turnedAway c => do
    for _ in [0:8] do
      let ask ← n.around.one (.ask s.commands[c].caller s.commands[c].payload)
      if !letsIn s.commands[c].allows s.commands[c].requires ask then return some ([.turnedAway c ask], hash i)
    return none
  | .query q => do return some ([.query q (← n.around.one (.ask s.queries[q].caller s.queries[q].payload))], hash i)

structure Long (s : Service ts) (others : List (Party ts)) where
  runs : List (WrittenRun s others) := []
  happened : List (Happening s) := []
  known : Tally

private def longRun (S : Setting s others) (kinds : Array (StepKind s others)) (steps : Nat) (l : Long s others) :
    Draw (Long s others) := do
  let mut l := l
  let mut n := S.start
  let mut last := kinds.size
  let mut run : List (Step s others) := []
  let mut taken := 0
  let mut happened := l.happened
  let late ← Draw.often 25
  for _ in [0:4 * steps] do
    if steps ≤ taken then break
    let after := l.known.after
    let kind ← takenLeast kinds (·.isOpen n.view) (after.of last)
    let some k := kinds[kind]? | break
    l := { l with known.after := l.known.after.add last kind }
    let some (steps, o) ← k.draw S n late l.known kind | continue
    for step in steps do
      let new := (step.happenings n.view).filter (!happened.contains ·)
      if let .turn t := step then
        let some a := t.play n.view | break
        if !a.theirs.isEmpty || !a.mine.isEmpty || !S.model.fits s.name a.view.data then break
        let next := S.goOn n t a.view
        if !areSmall next.around.rows S then break
        n := next
      happened := new ++ happened
      run := step :: run
      last := kind
      taken := taken + 1
    l := { l with known := l.known.came o }
  return match written run.reverse with
    | some w => { l with runs := w :: l.runs, happened }
    | none => l

/-- What was made for one service, and what happens in none of its runs. -/
structure Generated (s : Service ts) (others : List (Party ts)) where
  runs : List (WrittenRun s others)
  notTaken : List (Happening s)

def generate (model : Model) (s : Service ts) (others : List (Party ts)) (seed : Nat := 1) (runs : Nat := 50)
    (steps : Nat := 40) : Generated s others := Id.run do
  let S : Setting s others := .of model s others
  let kinds : Array (StepKind s others) :=
    S.kinds.map .turn ++ (((List.finRange s.commands.length).filter fun c =>
      !letsAllIn s.commands[c].allows s.commands[c].requires).map .turnedAway).toArray ++
      ((List.finRange s.queries.length).map .query).toArray
  let mut l : Long s others := { known := { after := .none_ kinds.size } }
  for i in [0:runs] do l := ((longRun S kinds steps l).run (seedOf seed.toUInt64 i)).1
  return { runs := l.runs.reverse, notTaken := (happenings s).filter (!l.happened.contains ·) }

end Tazuna.Explore
