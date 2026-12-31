import Next.Explore.Search
import Next.Explore.Write

/-! `explore`: runs that break a rule, and runs that show what a service can do. A found run is made short,
written as a trace, read from its lines again and played by `Meaning` from the start, and only then is it told.
What was looked for and not found is told as that: it says nothing about whether there is such a run. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Verify Tazuna.Say

variable {ts : Topics}

inductive Finding (s : Service ts) (others : List (Party ts)) where
  /-- The last turn of the run breaks the rule. -/
  | broken (run : Broken s others) (lines : Written s others)
  /-- The last turn of the run shows this. It may break a rule too, but none is broken before it. -/
  | shown (what : Aim) (run : Shown s others) (shows : reaches run.now what run.turns = true) (lines : Written s others)
  | notFound (what : Aim)
  /-- A run was found, and what its lines say is not that run: a mistake of tazuna. -/
  | notWritten (what : Aim)

variable {s : Service ts} {others : List (Party ts)}

def Finding.aim : Finding s others → Aim
  | .broken b _ => .breaks b.what
  | .shown a .. | .notFound a | .notWritten a => a

def Finding.lines : Finding s others → Option (Written s others)
  | .broken _ w | .shown _ _ _ w => some w
  | _ => none

private def told (what : Aim) (run : List (Turn s others)) : Finding s others :=
  match written (run.map .turn) with
  | none => .notWritten what
  | some w => match what with
    | .breaks t => match Broken.of 0 w.turns t with
      | some b => .broken b w
      | none => .notWritten what
    | what => match Shown.of 0 w.turns with
      | some r => if h : reaches r.now what r.turns = true then .shown what r h w else .notWritten what
      | none => .notWritten what

/-- What a run that was written before still shows. The model has to let it be, as if it were found now. -/
private def again (model : Model) (s : Service ts) (others : List (Party ts)) (what : Aim) (text : String) :
    Option (Finding s others) := do
  let f := told what (← reread s others text)
  let w ← f.lines
  let fits := (w.turns.foldlM (init := start s 0) fun v t => do
    let v ← next v t
    if model.fits s.data v.data then some v else none).isSome
  if fits then some f else none

structure Explored (s : Service ts) (others : List (Party ts)) where
  /-- one for each thing that was looked for, in their order -/
  findings : List (Finding s others)
  /-- how many runs were tried for those that no earlier run still showed, and their turns -/
  runs : Nat
  steps : Nat

/-- Looks for these. `before` is what the runs of an earlier `explore` say, by what they were kept for. -/
def explore (model : Model) (s : Service ts) (others : List (Party ts)) (wanted : List Aim) (seed : Nat := 1)
    (effort : Effort := {}) (before : Aim → Option String := fun _ => none) : Explored s others :=
  let known := (wanted.map fun a => (a, Task.spawn fun _ => (before a).bind (again model s others a))).map fun (a, t) => (a, t.get)
  let missing := known.filterMap fun (a, f) => if f.isNone then some a else none
  let found := search (.of model s others) effort 0 missing seed.toUInt64
  let tasks := known.map fun (a, f) => match f with
    | some f => Task.pure f
    | none => Task.spawn fun _ => match found.path a with
      | some path => told a (shorten 0 a path.reverse)
      | none => .notFound a
  { findings := tasks.map Task.get, runs := found.walks, steps := found.steps }

/-- The last step of a run that breaks a rule, as `prove` shows the step from a state. `none` is a mistake of tazuna. -/
def lastStep (b : Broken s others) (w : Written s others) : Option Say.Step := do
  let a ← runFrom s others b.now b.turns
  let move ← Turn.move b.last
  let input ← w.lines.reverse.findSome? fun | .in_ i => some i | _ => none
  return stepOf (w.names.show (Reader.of w.names [])) s others a.view move input b.what

end Tazuna.Explore
