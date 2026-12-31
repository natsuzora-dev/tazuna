import Next.Explore.Aim

/-! What a found run is worth. A line that says that a rule breaks stands on `Broken`, which holds that the
run was played from the start by `Meaning` and broke the rule in its last turn. How the run was found is
no part of it. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- A turn as one step, where it is one. -/
def Turn.move : Turn s others → Option (Move s)
  | .own a => some (.own a)
  | .other p messages => some (.other others[p] messages)
  | .wait 1 => some .clock
  | .wait _ => none

/-- Whoever acts in the turn keeps its promises, where that is another party. -/
def Turn.promised (v : View ts) : Turn s others → Bool
  | .other p messages => (brokenBySaying others[p] v.toShared messages).isEmpty
  | _ => true

/-- What the service breaks in the last turn of a run in which the others keep promises and deadlines until
then, and their promises in that turn too. -/
def brokenBy (s : Service ts) (others : List (Party ts)) (now : Int) (turns : List (Turn s others))
    (last : Turn s others) : List Target :=
  match runFrom s others now turns, Turn.move last with
  | some a, some m =>
      if a.theirs.isEmpty && can a.view m && Turn.promised a.view last then broken s a.view m else []
  | _, _ => []

/-- **A found run is a proof**: a service that breaks something so is not right alone. -/
theorem not_right_of {now : Int} {turns : List (Turn s others)} {last : Turn s others} {t : Target}
    (h : t ∈ brokenBy s others now turns last) : ¬ RightAlone s others := by
  intro right
  unfold brokenBy at h
  split at h
  · rename_i a m ha hm
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      obtain ⟨⟨kept, hcan⟩, hp⟩ := hc
      have next : Next s others a.view m := by
        cases last with
        | own => cases hm; exact ⟨hcan, trivial, trivial⟩
        | other p ms =>
          cases hm
          exact ⟨hcan, List.getElem_mem _, List.isEmpty_iff.1 hp⟩
        | wait n =>
          match n, hm with
          | 1, hm => cases hm; exact ⟨hcan, trivial, trivial⟩
          | 0, hm | _ + 2, hm => cases hm
      rw [right.step _ _ (runFrom_reached ha kept) next] at h
      cases h
    · cases h
  · cases h

/-- A run that breaks a rule of the service in its last turn. -/
structure Broken (s : Service ts) (others : List (Party ts)) where
  now : Int
  turns : List (Turn s others)
  last : Turn s others
  what : Target
  proof : what ∈ brokenBy s others now turns last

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
