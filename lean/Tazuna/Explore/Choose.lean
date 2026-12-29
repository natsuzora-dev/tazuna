import Tazuna.Explore.Node
import Tazuna.Explore.Random

/-! How a run takes its next step: the kind of input taken least so far, and of the inputs of that kind one whose outcome
was seen least, so rare orders and rare outcomes come up as often as common ones. Both are counted apart for each kind of
input before the step. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

/-- Each set of output kinds that an input of one kind gave, with how many steps of the runs took it, 0 where none did. -/
abbrev Outcomes := List (List BehaviorTarget × Nat)

/-- Counts `shows` `n` times more; with 0 it is only listed. -/
def Outcomes.count (shows : List BehaviorTarget) (n : Nat) : Outcomes → Outcomes
  | [] => [(shows, n)]
  | (s, m) :: rest => if s == shows then (s, m + n) :: rest else (s, m) :: Outcomes.count shows n rest

def Outcomes.taken (o : Outcomes) : Nat := (o.map (·.2)).sum

def Outcomes.of (o : Outcomes) (shows : List BehaviorTarget) : Nat :=
  match o.lookup shows with
  | some n => n
  | none => 0

/-- The outcomes of each kind of input right after each kind, or after none at the start of a run. -/
abbrev OutcomesAfter := Std.HashMap (Option InputKind × InputKind) Outcomes

def OutcomesAfter.at (outcomes : OutcomesAfter) (before : Option InputKind) (kind : InputKind) : Outcomes :=
  match outcomes[(before, kind)]? with
  | some tried => tried
  | none => []

def OutcomesAfter.count (outcomes : OutcomesAfter) (before : Option InputKind) (kind : InputKind) (shows : List BehaviorTarget) (n : Nat) : OutcomesAfter :=
  outcomes.insert (before, kind) ((outcomes.at before kind).count shows n)

/-- What a run's steps read of its service. -/
structure Ground (v : ServiceV T) where
  limits : Limits
  values : InputValues
  kinds : List InputKind

def Ground.of (v : ServiceV T) (written : Written) (sc : ScopeV T Nat) : Ground v :=
  let values := InputValues.of v sc
  ⟨Limits.of written values, values, inputKinds v⟩

/-- An input tried at a state, with what its step does. -/
structure Attempt (v : ServiceV T) where
  input : Input v
  move : Move v

/-- A step that takes place and leaves a state within the limits. -/
structure Choice (v : ServiceV T) where
  input : Input v
  shows : List BehaviorTarget
  next : Node v

/-- The step a run takes, of `kind`, among the `options` that inputs of that kind give. -/
structure Chosen (v : ServiceV T) where
  kind : InputKind
  options : List (Choice v)
  taken : Choice v

section
variable {v : ServiceV T}

def Attempt.shows (a : Attempt v) : List BehaviorTarget := dedupBy (· == ·) (classes v a.input a.move.result)

def Attempt.choice (a : Attempt v) : Option (Choice v) :=
  if a.move.result.outcome.taken then a.move.next.map fun next => ⟨a.input, a.shows, next⟩ else none

variable [Runnable v] (g : Ground v) (most : Nat) (outcomes : InputKind → Outcomes) (n : Node v) (d : ValuesAt T)

/-- The step of the first of the kinds that has one, of `most` inputs drawn a kind, and all that was tried. -/
def firstStep : List InputKind → Random (List (Attempt v) × Option (Chosen v))
  | [] => return ([], none)
  | kind :: kinds => do
    let drawn ← match inputOfKind n d kind with
      | some input => (List.replicate most ()).mapM fun _ => input
      | none => pure []
    let tried := (dedupBy (·.1 == ·.1) (drawn.map fun x => (Input.hash x, x))).map fun (_, x) => ⟨x, move g.limits n x⟩
    let options := tried.filterMap Attempt.choice
    match ← leastUsed (fun o => (outcomes kind).of o.shows) options with
    | none =>
      let (more, chosen) ← firstStep kinds
      return (tried ++ more, chosen)
    | some taken => return (tried, some ⟨kind, options, taken⟩)

def chooseStep : Random (List (Attempt v) × Option (Chosen v)) := do
  firstStep g most outcomes n (n.values g.values) (← leastUsedFirst (fun kind => (outcomes kind).taken) g.kinds)

end

end Tazuna.Explore
