import Next.Meaning.Judge

/-! When one party is right alone. The others are not looked at: they are anyone who keeps their
promises and meets their deadlines.

**On what a party may rest.** In a step it may rest on the promises of the others in that same step,
since only one party acts in it, and on their deadlines that the clock left before: those that fell due
strictly earlier. So of two that rest on each other the first to break has no excuse, and no circle
passes. -/

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics}

/-! ## A service -/

/-- Whoever acts keeps its promises in this step, where that is another party. -/
def othersPromise {s : Service ts} (v : View ts) : Move s → Prop
  | .other p messages => brokenBySaying p v.toShared messages = []
  | _ => True

/-- The others meet what falls due as the clock leaves this instant. -/
def othersMeet {s : Service ts} (others : List (Party ts)) (v : View ts) : Move s → Prop
  | .clock => ∀ p, p ∈ others → missed p v.toShared 1 = []
  | _ => True

/-- Only the others of this spec act beside the service. -/
def byOthers {s : Service ts} (others : List (Party ts)) : Move s → Prop
  | .other p _ => p ∈ others
  | _ => True

/-- What can happen next as long as the others keep their promises. -/
structure Next (s : Service ts) (others : List (Party ts)) (v : View ts) (m : Move s) : Prop where
  can : can v m = true
  byOthers : byOthers others m
  promised : othersPromise v m

/-- The states that a run of the service leads to while the others keep promises and deadlines. -/
inductive Reached (s : Service ts) (others : List (Party ts)) : View ts → Prop where
  | start (now : Int) : Reached s others (start s now)
  | step {v : View ts} {m : Move s} : Reached s others v → Next s others v m →
      othersMeet others v m → Reached s others (after v m)

/-- **A service is right alone**: it breaks nothing at the start, and nothing in any step from a state
that a run leads to while the others keep promises and deadlines. In the step itself the others keep
their promises; that they meet the deadlines of this very instant is not given. -/
structure RightAlone (s : Service ts) (others : List (Party ts)) : Prop where
  start : ∀ now, brokenNow s (start s now) = []
  step : ∀ v m, Reached s others v → Next s others v m → broken s v m = []

/-! ## A company outside

It has no code, so it is assumed to keep its word. What must be shown is that it can: a promise that
forbids what a deadline owes would stop the clock, and then every later deadline holds for nothing. -/

/-- What all can see, in a run where every party keeps promises and deadlines. -/
inductive SharedReached (parties : List (Party ts)) : Shared ts → Prop where
  | start (now : Int) : SharedReached parties { now, step := 0, sent := [] }
  | say {sh : Shared ts} {p : Party ts} {messages : List (ts.One × Val)} : SharedReached parties sh →
      p ∈ parties → canSay p sh messages = true → brokenBySaying p sh messages = [] →
      SharedReached parties (sh.say messages)
  | clock {sh : Shared ts} : SharedReached parties sh → (∀ p, p ∈ parties → missed p sh 1 = []) →
      SharedReached parties (sh.wait 1)

/-- **Each deadline can still be met** in the instant when it is due: there is something the party can
say, with its promises kept, that settles it and leaves nothing newly unmet, of its own or of another
company in `outside`. So one after the other all can be: `time_never_stops`. -/
def CanMeet (p : Party ts) (outside : List (Party ts)) (sh : Shared ts) : Prop :=
  ∀ d, d ∈ p.deadlines → ∀ e, e ∈ unmetOf d sh 1 → ∃ messages,
    canSay p sh messages = true ∧ brokenBySaying p sh messages = [] ∧
    e ∉ unmetOf d (sh.say messages) 1 ∧
    ∀ q, q ∈ outside → ∀ d', d' ∈ q.deadlines →
      ∀ e', e' ∈ unmetOf d' (sh.say messages) 1 → e' ∈ unmetOf d' sh 1

/-- A company outside can keep its word. `outside` are all of them and `parties` all of the spec, itself
in both. -/
def CanKeepWord (p : Party ts) (outside parties : List (Party ts)) : Prop :=
  ∀ sh, SharedReached parties sh → CanMeet p outside sh

end Tazuna.Meaning
