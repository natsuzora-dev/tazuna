import Tazuna.Explore.Near
import Tazuna.Explore.Search
import Tazuna.Explore.Write

/-! `explore`: runs that break a rule, and runs that show what a service can do. A found run is made short,
written as a trace, read from its lines again and played by `Meaning` from the start, and only then is it told.
What was looked for and not found is told as that: it says nothing about whether there is such a run.

In the order to read:

- `Aim`: what is looked for, and `Taken`, a turn with what it does, asked for what it breaks and shows.
- `Random`, `Held`, `Make`: values by chance, mostly of parts that the state or the spec holds.
- `Draws`: the kinds of turns, and how one of a kind is drawn. `Near`: the other parties that matter to a service.
- `Walk`: twenty turns from a state. The next kind is the one that was taken least often after the last one. Of several
  turns of it that are drawn, the one is taken whose outcome was seen least.
- `Sight`, `Search`: many walks. Each starts at a state that showed something new and that few walks started at. They go
  on until all is reached, or for so many walks without anything more.
- `Shorten`, `Write`, `Found`: the run that is told, short, read again from its lines and played by `Meaning`.
- `Generate`: one long run for `generate`, of the same kinds of turns. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Verify Tazuna.Say

variable {ts : Topics}

inductive Finding (s : Service ts) (others : List (Party ts)) where
  /-- The last turn of the run breaks the rule. -/
  | broken (run : Broken s others) (lines : WrittenRun s others)
  /-- The last turn of the run shows this. It may break a rule too, but none is broken before it. -/
  | shown (what : Aim s) (run : Shown s others) (shows : reaches what run.turns = true) (lines : WrittenRun s others)
  | notFound (what : Aim s)
  /-- A run was found, and what its lines say is not that run: a mistake of tazuna. -/
  | notWritten (what : Aim s)

variable {s : Service ts} {others : List (Party ts)}

def Finding.aim : Finding s others → Aim s
  | .broken b _ => .breaks b.what
  | .shown a .. | .notFound a | .notWritten a => a

def Finding.lines : Finding s others → Option (WrittenRun s others)
  | .broken _ w | .shown _ _ _ w => some w
  | _ => none

private def told (what : Aim s) (run : List (Turn s others)) : Finding s others :=
  match written (run.map .turn) with
  | none => .notWritten what
  | some w => match what with
    | .breaks t => match Broken.of w.turns t with
      | some b => .broken b w
      | none => .notWritten what
    | what => match Shown.of w.turns with
      | some r => if h : reaches what r.turns = true then .shown what r h w else .notWritten what
      | none => .notWritten what

/-- What a run that was written before still shows. The model has to let it be, as if it were found now. -/
private def again (model : Model) (s : Service ts) (others : List (Party ts)) (what : Aim s) (text : String) :
    Option (Finding s others) := do
  let f := told what (← reread s others text)
  let w ← f.lines
  let fits := (w.turns.foldlM (init := start s 0) fun v t => do
    let v ← next v t
    if model.fits s.name v.data then some v else none).isSome
  if fits then some f else none

structure Explored (s : Service ts) (others : List (Party ts)) where
  /-- one for each thing that was looked for, in their order -/
  findings : List (Finding s others)
  /-- how many runs were tried for those that no earlier run still showed, and their turns -/
  runs : Nat
  steps : Nat

/-- Looks for these, each with the run that an earlier `explore` kept for it. A rule that `mayBreak` leaves out is not
held against a run on the way: where all that may break are in it, one of those breaks first. -/
def explore (model : Model) (s : Service ts) (others : List (Party ts)) (wanted : List (Aim s × Option String))
    (mayBreak : Target → Bool := fun _ => true) (seed : Nat := 1) (effort : Effort := {}) : Explored s others :=
  let known := (wanted.map fun (a, before) => (a, Task.spawn fun _ => before.bind (again model s others a))).map
    fun (a, t) => (a, t.get)
  let missing := known.filterMap fun (a, f) => if f.isNone then some a else none
  let S : Setting s (near s others) := .of model s (near s others) mayBreak
  let found := search S effort missing seed.toUInt64
  let tasks := known.map fun (a, f) => match f with
    | some f => Task.pure f
    | none => Task.spawn fun _ =>
      match (found.paths a).map fun path => shorten S.rules a path.reverse with
      | run :: runs =>
        let least := runs.foldl (fun least run => if run.length < least.length then run else least) run
        -- its lines are read again as a run beside all the others
        ((written (least.map .turn)).bind (reread s others ·.text)).elim (.notWritten a) (told a)
      | [] => .notFound a
  { findings := tasks.map Task.get, runs := found.walks, steps := found.steps }

/-- The last step of a run that breaks a rule, as `prove` shows the step from a state. `none` is a mistake of tazuna. -/
def lastStep (b : Broken s others) (w : WrittenRun s others) : Option Say.Step := do
  let a ← runFrom s others 0 b.turns
  let move ← Turn.move b.last
  let input ← w.lines.reverse.findSome? fun | .in_ i => some i | _ => none
  return stepOf (w.names.show (Reader.of w.names [])) s others a.view move input b.what

end Tazuna.Explore
