import Tazuna.Explore.Node
import Tazuna.Explore.Random

/-! The runs `generate` writes. Each step takes the kind of input taken least after the kind before it, and of the inputs
of that kind one whose outcome was seen least there, so rare orders and rare outcomes come up as often as common ones. A
mistake here gives poorer runs and never a false one: every run is run again from its start before it is written. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

/-- What the steps after an input kind, none at the start of a run, and of an input kind show: each set of output kinds
that an input tried there gave, with how many steps of the runs took it, 0 where none did. -/
abbrev Shown := Std.HashMap (Option InputKind × InputKind) (List (List BehaviorTarget × Nat))

/-- What was tried there, nothing where the kinds never came up. -/
def Shown.after (shown : Shown) (before : Option InputKind) (kind : InputKind) : List (List BehaviorTarget × Nat) :=
  match shown[(before, kind)]? with
  | some tried => tried
  | none => []

/-- Counts `shows` `n` times more; with 0 it is only listed. -/
def count (shows : List BehaviorTarget) (n : Nat) : List (List BehaviorTarget × Nat) → List (List BehaviorTarget × Nat)
  | [] => [(shows, n)]
  | (s, m) :: rest => if s == shows then (s, m + n) :: rest else (s, m) :: count shows n rest

abbrev Choosing := StateT Shown Random

/-- A step that takes place and leaves a state within the model's bounds. -/
structure Choice (v : ServiceV T) where
  input : Input v
  kind : InputKind
  shows : List BehaviorTarget
  next : Node v

section
variable {v : ServiceV T} [Runnable v] (w : Written) (sc : Tries T)

def stepOn (n : Node v) (kind : InputKind) (x : Input v) : Option (Choice v) :=
  let m := move w n x
  if m.result.outcome.taken then m.next.map fun next => ⟨x, kind, dedupBy (· == ·) (classes v x m.result), next⟩ else none

/-- The most inputs of one kind tried for a step: fewer miss outcomes, and more take longer and find no more mistakes
of an implementation. -/
def mostTried : Nat := 60

/-- The step of the first of the kinds that has one. -/
def firstStep (n : Node v) (before : Option InputKind) (d : Drawn) : List InputKind → Choosing (Option (Choice v))
  | [] => return none
  | kind :: kinds => do
    let steps := (← spreadOut mostTried (inputsOfKind sc n d kind).toArray).filterMap (stepOn w n kind)
    let shown := steps.foldl (fun shown s => count s.shows 0 shown) ((← get).after before kind)
    match ← leastUsedFirst (fun s => ((shown.filter (·.1 == s.shows)).map (·.2)).sum) steps with
    | [] => firstStep n before d kinds
    | s :: _ =>
      modify (·.insert (before, kind) (count s.shows 1 shown))
      return some s

/-- `kinds` are the service's (`inputKinds`), listed once for all steps. -/
def chooseStep (kinds : List InputKind) (n : Node v) (before : Option InputKind) : Choosing (Option (Choice v)) := do
  let used ← get
  firstStep w sc n before (n.drawn sc)
    (← leastUsedFirst (fun kind => ((used.after before kind).map (·.2)).sum) kinds)

/-- The inputs of a run of `length` steps from the node, or of fewer where no input takes place. -/
def chooseRun (kinds : List InputKind) (n : Node v) (before : Option InputKind) : (length : Nat) → Choosing (List (Input v))
  | 0 => return []
  | length + 1 => do
    match ← chooseStep w sc kinds n before with
    | some s => return s.input :: (← chooseRun kinds s.next (some s.kind) length)
    | none => return []

end

/-! How many runs and how long is a compromise with the time they take and the size of their files. No measure says that
these two are right: more or longer runs find more mistakes of an implementation, and a big service needs more of them
than a small one. -/

def runCount : Nat := 50

def runLength : Nat := 40

/-- The runs of a seed, and what their steps and the inputs tried for them show. A service's runs read nothing of
another's, so a service added to the spec changes none. -/
def runsOf (v : ServiceV T) [Runnable v] (w : Written) (sc : Tries T) (seed : UInt64) : List (List (Input v)) × Shown :=
  let kinds := inputKinds v
  (((List.replicate runCount ()).mapM fun _ => chooseRun w sc kinds (Node.init v) none runLength).run {}).run' seed |>.run

/-- The entries of `shown` whose count `keep` keeps, by input kind and by what the step shows, each with the kinds before
it, all kinds in the order of `kinds`. -/
def groups (kinds : List InputKind) (shown : Shown) (keep : Nat → Bool) :
    List (InputKind × List BehaviorTarget × List (Option InputKind × Nat)) :=
  kinds.flatMap fun kind =>
    let entries := (none :: kinds.map some).flatMap fun before =>
      ((shown.after before kind).filter (keep ·.2)).map fun (shows, n) => (shows, before, n)
    (dedupBy (· == ·) (entries.map (·.1))).map fun shows => (kind, shows, (entries.filter (·.1 == shows)).map (·.2))

end Tazuna.Explore
