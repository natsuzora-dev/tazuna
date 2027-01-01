import Tazuna.Explore.Aim

/-! What a found run is worth. A line that says that a rule breaks stands on `Broken`, which holds that the
run was played from the start by `Meaning` and broke the rule in its last turn. How the run was found is
no part of it. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- A run that breaks a rule of the service in its last turn. -/
structure Broken (s : Service ts) (others : List (Party ts)) where
  now : Int
  turns : List (Turn s others)
  last : Turn s others
  what : Target
  proof : what ∈ brokenBy s others now turns last

/-- So `prove` does not say of the rule that it holds: see `Prove.holds_alone`. -/
theorem Broken.not_right (b : Broken s others) : ¬ RightAlone s others := not_right_of b.proof

/-- A run in which the others keep their word. Where it leads is a state that `RightAlone` speaks of. -/
structure Shown (s : Service ts) (others : List (Party ts)) where
  now : Int
  turns : List (Turn s others)
  after : After ts
  played : runFrom s others now turns = some after
  kept : after.theirs = []

theorem Shown.reached (r : Shown s others) : Reached s others r.after.view := runFrom_reached r.played r.kept

/-- Played from the start, or `none` where it does not break that. -/
def Broken.of (now : Int) (run : List (Turn s others)) (what : Target) : Option (Broken s others) :=
  match run.getLast? with
  | none => none
  | some last => if h : what ∈ brokenBy s others now run.dropLast last then some ⟨now, _, last, what, h⟩ else none

def Shown.of (now : Int) (turns : List (Turn s others)) : Option (Shown s others) :=
  match h : runFrom s others now turns with
  | none => none
  | some after => if k : after.theirs = [] then some ⟨now, turns, after, h, k⟩ else none

end Tazuna.Explore
