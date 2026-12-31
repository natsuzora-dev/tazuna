import Next.Meaning.Clock

/-! A run of one service written out turn by turn, with others who say what the run tells them to. Each
turn gives what the service breaks and what the others break, and a run in which the others break
nothing leads to a state that `RightAlone` speaks of. -/

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics}

inductive Turn (s : Service ts) (others : List (Party ts)) where
  | own (a : Act s)
  | other (p : Fin others.length) (messages : List (ts.One × Val))
  /-- So many milliseconds go by. -/
  | wait (n : Nat)

/-- What a turn leaves, and what was broken in it, by the service and by the others. -/
structure After (ts : Topics) where
  view : View ts
  mine : List Target := []
  theirs : List Target := []

/-- One turn; `none` where it cannot happen now. -/
def Turn.play {s : Service ts} {others : List (Party ts)} (v : View ts) : Turn s others → Option (After ts)
  | .own a =>
      if can v (.own a) then some { view := after v (.own a), mine := broken s v (.own a) } else none
  | .other p messages =>
      let m : Move s := .other others[p] messages
      if can v m then some { view := after v m, mine := broken s v m,
                             theirs := brokenBySaying others[p] v.toShared messages } else none
  | .wait n =>
      if mayWait s v n then some { view := v.wait n, mine := brokenByWaiting s v n,
                                   theirs := others.flatMap (missed · v.toShared n) } else none

/-- The turns one after the other, with all that was broken on the way. -/
def play {s : Service ts} {others : List (Party ts)} : After ts → List (Turn s others) → Option (After ts)
  | a, [] => some a
  | a, t :: turns => do
      let b ← t.play a.view
      play { b with mine := a.mine ++ b.mine, theirs := a.theirs ++ b.theirs } turns

/-- A run from the start, at this time. -/
def runFrom (s : Service ts) (others : List (Party ts)) (now : Int) (turns : List (Turn s others)) :
    Option (After ts) := play { view := start s now, mine := brokenNow s (start s now) } turns

private theorem turn_reached {s : Service ts} {others : List (Party ts)} {v : View ts}
    (h : Reached s others v) {t : Turn s others} {b : After ts} (hb : t.play v = some b)
    (kept : b.theirs = []) : Reached s others b.view := by
  cases t with
  | own a =>
    simp only [Turn.play, Option.ite_none_right_eq_some, Option.some.injEq] at hb
    obtain ⟨hc, rfl⟩ := hb
    exact .step h ⟨hc, trivial, trivial⟩ trivial
  | other p ms =>
    simp only [Turn.play, Option.ite_none_right_eq_some, Option.some.injEq] at hb
    obtain ⟨hc, rfl⟩ := hb
    exact .step h ⟨hc, List.getElem_mem _, kept⟩ trivial
  | wait n =>
    simp only [Turn.play, Option.ite_none_right_eq_some, Option.some.injEq] at hb
    obtain ⟨hc, rfl⟩ := hb
    exact h.wait hc fun p hp => List.flatMap_eq_nil_iff.1 kept p hp

private theorem theirs_nil {s : Service ts} {others : List (Party ts)} :
    ∀ {turns : List (Turn s others)} {a b : After ts}, play a turns = some b → b.theirs = [] → a.theirs = []
  | [], _, _, hb, kept => by cases hb; exact kept
  | _ :: _, _, _, hb, kept => by
      simp only [play, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨_, _, hb⟩ := hb
      exact (List.append_eq_nil_iff.1 (theirs_nil hb kept)).1

private theorem play_reached {s : Service ts} {others : List (Party ts)} :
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
theorem runFrom_reached {s : Service ts} {others : List (Party ts)} {now : Int}
    {turns : List (Turn s others)} {b : After ts} (h : runFrom s others now turns = some b)
    (kept : b.theirs = []) : Reached s others b.view := play_reached (.start now) h kept

/-- What the service breaks as it acts, or as one millisecond goes by, after a run in which the others
kept their word. They need not meet what falls due in this last step. -/
def brokenAfter (s : Service ts) (others : List (Party ts)) (now : Int) (turns : List (Turn s others))
    (last : Option (Act s)) : List Target :=
  let m : Move s := last.elim .clock .own
  match runFrom s others now turns with
  | some a => if a.theirs.isEmpty && can a.view m then broken s a.view m else []
  | none => []

/-- One such run is enough to say that the service is not right alone. -/
theorem not_right {s : Service ts} {others : List (Party ts)} {now : Int} {turns : List (Turn s others)}
    {last : Option (Act s)} (h : brokenAfter s others now turns last ≠ []) : ¬ RightAlone s others := by
  intro right
  apply h
  unfold brokenAfter
  split
  · rename_i a ha
    dsimp only
    split
    · rename_i hc
      rw [Bool.and_eq_true, List.isEmpty_iff] at hc
      refine right.step _ _ (runFrom_reached ha hc.1) ⟨hc.2, ?_, ?_⟩ <;> cases last <;> trivial
    · rfl
  · rfl

end Tazuna.Meaning
