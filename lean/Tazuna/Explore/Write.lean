import Tazuna.Explore.Shorten
import Tazuna.Verify
import Tazuna.Verify.Record

/-! A run as a trace, which is how all of tazuna writes one: a person reads it line by line, a test of the service plays
its `in` lines, and `verify` judges it. An id is called by what it stands for, as `task1` or `user1`, a made one by the
label that the spec gives it.

What is said of a run is said of the lines: the steps that `written` gives back are read from them. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Verify Tazuna.Plain Tazuna.Say

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

private def Step.called : Step s others → List (Int × String)
  | .turn t => Turn.called t
  | .turnedAway c ask => calledInAsk s.commands[c].caller s.commands[c].payload ask
  | .query q ask => calledInAsk s.queries[q].caller s.queries[q].payload ask

private def Step.map (id : Ident → Ident) : Step s others → Step s others
  | .turn t => .turn (Turn.map id (fun n => n) t)
  | .query q ask => .query q (mapIds id ask)
  | .turnedAway c ask => .turnedAway c (mapIds id ask)

private def madeLabels : List (Step s others) → List String := fun steps => (steps.flatMap fun
  | .turn (.own (.command _ ask)) | .query _ ask | .turnedAway _ ask => madeIn ask
  | .turn (.own (.timer _ key)) => madeIn key
  | .turn (.other _ ms) => ms.flatMap fun (_, m) => madeIn m
  | _ => []).map (·.2.1)

/-- Each id from outside gets a text, so that none reads as one that the service made. -/
private def nameIds (steps : List (Step s others)) : List (Step s others) :=
  let made := madeLabels steps
  steps.map (Step.map (namesOf made (steps.flatMap Step.called)))

structure WrittenRun (s : Service ts) (others : List (Party ts)) where
  lines : List Line
  names : Names
  steps : List (Step s others)

def WrittenRun.turns (w : WrittenRun s others) : List (Turn s others) := w.steps.filterMap Step.turn?

private structure Writer (ts : Topics) where
  base : Recorder ts
  asks : Nat := 0

private def Writer.line (w : Writer ts) (st : Step s others) : Option (InLine × Writer ts) :=
  let show_ (t : Ty) (v : Val) : Json := writeVal (w.base.names.show (Reader.of w.base.names [])) t v
  let ask (kind : AskKind) (name : String) (caller payload : Ty) : Val → Option (InLine × Writer ts)
    | .con _ [who, what] => some (.ask kind name s!"ask{w.asks + 1}" (show_ caller who) (show_ payload what), { w with asks := w.asks + 1 })
    | _ => none
  match st with
  | .turn (.own (.command c a)) | .turnedAway c a => ask .command s.commands[c].name s.commands[c].caller s.commands[c].payload a
  | .query q a => ask .query s.queries[q].name s.queries[q].caller s.queries[q].payload a
  | .turn (.own (.arrival _ key)) => (w.base.seen.toList.find? (·.2 == key)).map fun x => (.arrival x.1, w)
  | .turn (.own (.timer t key)) => some (.timer s.timers[t].name (show_ s.timers[t].key key), w)
  | .turn (.other p ms) => some (.sent others[p].name (some 0) (ms.zipIdx.map fun ((t, m), i) =>
      ⟨messageName (w.base.view.sent.length + i), (ts.get t).name, show_ (ts.message t) m⟩), w)
  | .turn (.wait n) => some (.clock n, w)

private def played (r : Recorder ts) (i : InLine) : Option (Step s others × List OutLine × Recorder ts) := do
  let (turn, outs, r') ← (r.play s others i).toOption
  let ask (caller payload : Ty) (who what : Json) : Option Val := do
    let read (t : Ty) (j : Json) : Option Val := (readVal r.names.made t j).toOption
    return .con 0 [← read caller who, ← read payload what]
  let step ← match turn, i with
    | some t, _ => some (.turn t)
    | none, .ask .command name _ who what => do
      let c ← place? Command.name s.commands name
      pure (.turnedAway c (← ask s.commands[c].caller s.commands[c].payload who what))
    | none, .ask .query name _ who what => do
      let q ← place? Query.name s.queries name
      pure (.query q (← ask s.queries[q].caller s.queries[q].payload who what))
    | none, _ => none
  return (step, outs, r')

/-- `none` where a line cannot say what a step is. -/
def written (steps : List (Step s others)) : Option (WrittenRun s others) := do
  let mut w : Writer ts := { base := { view := start s 0 } }
  let mut lines : List Line := []
  let mut read := []
  for st in nameIds steps do
    let (i, w') ← w.line st
    let (step, outs, r) ← played w.base i
    w := { w' with base := r }
    lines := (outs.map Line.out).reverse ++ .in_ i :: lines
    read := step :: read
  return { lines := lines.reverse, names := w.base.names, steps := read.reverse }

def WrittenRun.json (w : WrittenRun s others) : List Json := header s.name :: w.lines.map Line.write

def WrittenRun.text (w : WrittenRun s others) : String := String.join (w.json.map fun j => j.text ++ "\n")

def reread (s : Service ts) (others : List (Party ts)) (text : String) : Option (List (Step s others)) := do
  let (service, lines) ← (readTrace text).toOption
  if service != s.name then none
  let mut r : Recorder ts := { view := start s 0 }
  let mut steps := []
  for (_, l) in lines do
    if let .in_ i := l then
      let (step, _, next) ← played r i
      r := next
      steps := step :: steps
  return steps.reverse

end Tazuna.Explore
