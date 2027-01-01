import Tazuna.Meaning.Clock

/-! A run of one service written out turn by turn, with others who say what the run tells them to. Each
turn gives what the service breaks and what the others break, and a run in which the others break
nothing leads to a state that `RightAlone` speaks of. -/

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

inductive Turn (s : Service ts) (others : List (Party ts)) where
  | own (a : Act s)
  | other (p : Fin others.length) (messages : List (ts.One × Val))
  /-- So many milliseconds go by. -/
  | wait (n : Nat)

/-- Whether it can happen now. -/
def Turn.can (v : View ts) : Turn s others → Bool
  | .own a => Meaning.can v (.own a)
  | .other p messages => Meaning.can (s := s) v (.other others[p] messages)
  | .wait n => mayWait s v n

/-- What there is after it. -/
def Turn.after (v : View ts) : Turn s others → View ts
  | .own a => Meaning.after v (.own a)
  | .other p messages => Meaning.after (s := s) v (.other others[p] messages)
  | .wait n => v.wait n

/-- What there is after a turn; `none` where it cannot happen now. -/
def Turn.next (v : View ts) (t : Turn s others) : Option (View ts) := if t.can v then some (t.after v) else none

/-- What the service breaks in it. -/
def Turn.mine (v : View ts) : Turn s others → List Target
  | .own a => broken s v (.own a)
  | .other p messages => broken s v (.other others[p] messages)
  | .wait n => brokenByWaiting s v n

/-- What the others break in it. -/
def Turn.theirs (v : View ts) : Turn s others → List Target
  | .own _ => []
  | .other p messages => brokenBySaying others[p] v.toShared messages
  | .wait n => others.flatMap (missed · v.toShared n)

/-- What a turn leaves, and what was broken in it, by the service and by the others. -/
structure After (ts : Topics) where
  view : View ts
  mine : List Target := []
  theirs : List Target := []

/-- One turn; `none` where it cannot happen now. -/
def Turn.play (v : View ts) (t : Turn s others) : Option (After ts) :=
  (t.next v).map fun view => { view, mine := t.mine v, theirs := t.theirs v }

/-- The turns one after the other, with all that was broken on the way. -/
def play : After ts → List (Turn s others) → Option (After ts)
  | a, [] => some a
  | a, t :: turns => do
      let b ← t.play a.view
      play { b with mine := a.mine ++ b.mine, theirs := a.theirs ++ b.theirs } turns

/-- A run from the start, at this time. -/
def runFrom (s : Service ts) (others : List (Party ts)) (now : Int) (turns : List (Turn s others)) :
    Option (After ts) := play { view := start s now, mine := brokenNow s (start s now) } turns

private theorem turn_reached {v : View ts} (h : Reached s others v) {t : Turn s others} {b : After ts} (hb : t.play v = some b)
    (kept : b.theirs = []) : Reached s others b.view := by
  obtain ⟨_, hn, rfl⟩ := Option.map_eq_some_iff.1 hb
  cases t with
  | own a =>
    obtain ⟨hc, hn⟩ := Option.ite_none_right_eq_some.1 hn
    cases hn; exact .step h ⟨show can v (.own a) = true from hc, trivial, trivial⟩ trivial
  | other p ms =>
    obtain ⟨hc, hn⟩ := Option.ite_none_right_eq_some.1 hn
    cases hn; exact .step h ⟨show can v (.other others[p] ms) = true from hc, List.getElem_mem _, kept⟩ trivial
  | wait n =>
    obtain ⟨hc, hn⟩ := Option.ite_none_right_eq_some.1 hn
    cases hn; exact h.wait hc fun p hp => List.flatMap_eq_nil_iff.1 kept p hp

private theorem theirs_nil :
    ∀ {turns : List (Turn s others)} {a b : After ts}, play a turns = some b → b.theirs = [] → a.theirs = []
  | [], _, _, hb, kept => by cases hb; exact kept
  | _ :: _, _, _, hb, kept => by
      simp only [play, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨_, _, hb⟩ := hb
      exact (List.append_eq_nil_iff.1 (theirs_nil hb kept)).1

private theorem play_reached :
    ∀ {turns : List (Turn s others)} {a b : After ts}, Reached s others a.view →
    play a turns = some b → b.theirs = [] → Reached s others b.view
  | [], _, _, h, hb, _ => by cases hb; exact h
  | _ :: _, a, _, h, hb, kept => by
      simp only [play, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨c, hc, hb⟩ := hb
      have hk := (List.append_eq_nil_iff.1 (theirs_nil hb kept)).2
      have reached := turn_reached h hc hk
      exact play_reached (a := ⟨c.view, a.mine ++ c.mine, a.theirs ++ c.theirs⟩) reached hb kept

/-- **What a played run shows of a service is about its meaning**: with the others keeping their word it
leads to a state that `RightAlone` speaks of. -/
theorem runFrom_reached {now : Int} {turns : List (Turn s others)} {b : After ts} (h : runFrom s others now turns = some b)
    (kept : b.theirs = []) : Reached s others b.view := play_reached (.start now) h kept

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

end Tazuna.Meaning
