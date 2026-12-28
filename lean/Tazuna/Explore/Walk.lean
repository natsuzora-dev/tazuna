import Tazuna.Explore.Rows
import Tazuna.Explore.Shorten
import Tazuna.Semantics.Target

/-! explore's search for runs. It keeps each state that holds a row no state before it held, and goes on from the kept
ones for a few steps at a time. Turns are shared out by place, so a value that never stops changing takes the turns of
its own place only. A mistake here loses a run and never shows a false one: every run found is run again from its start
before a line names it. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

/-- The steps a run goes on from a kept state: enough to set up a new row, few enough to come back to other states. -/
def runSteps : Nat := 20

/-- The most inputs of one kind tried for a step. -/
def inputsTried : Nat := 16

/-- A service's walk ends after so many turns that met no target first: half of them loses targets that need long runs. -/
def quietTurns : Nat := 8000

/-- The runs that start from the same knowledge and so can go on at the same time, whatever `--jobs` says. -/
def roundRuns : Nat := 8

def Attempt.targets {v : ServiceV T} (a : Attempt v) : List Target :=
  let faults := match a.move.result.outcome with
    | .halted (.fault f) => f.atoms
    | _ => []
  (classes v a.input a.move.result).map .behavior ++ faults.map .fault ++ a.move.late.map .deadline

structure Kept (v : ServiceV T) where
  node : Node v
  /-- What a run took to the node from the initial state, last first. -/
  path : List (TakenAt v)

/-- How often runs started from a row, and the kept states that hold it, by their index in `Walk.states`. -/
structure RowUse where
  picked : Nat := 0
  holders : List Nat := []

/-- How often runs started from a row of a place, and the rows seen there, by their value. -/
structure PlaceUse where
  picked : Nat := 0
  rows : Std.TreeMap UInt64 RowUse := {}

structure Walk (v : ServiceV T) where
  /-- Each kept state with how many runs started from it. -/
  states : Array (Kept v × Nat) := #[]
  places : Std.TreeMap UInt64 PlaceUse := {}
  outcomes : OutcomesAfter := {}
  /-- The run that showed each target first, last input first. The targets the walk is not for count too, so that which
  ones it is for never ends it early for one of them. -/
  met : Std.HashMap Target (List (TakenAt v)) := {}
  turns : Nat := 0
  lastFound : Nat := 0
  stepsRun : Nat := 0

/-- Where a run starts, and the seed of its draws. -/
structure Start (v : ServiceV T) where
  state : Kept v
  seed : UInt64

structure Ran (v : ServiceV T) where
  met : List (Target × List (TakenAt v)) := []
  kept : List (Kept v × List Row) := []
  taken : List (Option InputKind × InputKind × List BehaviorTarget) := []
  turns : Nat := 0
  stepsRun : Nat := 0

instance {v : ServiceV T} : Nonempty (Ran v) := ⟨{}⟩

section
variable {v : ServiceV T}

def Walk.holds (p : Walk v) (row : Row) : Bool := p.places[row.place]?.any (·.rows.contains row.value)

def Walk.keep (p : Walk v) (s : Kept v) (rows : List Row) : Walk v :=
  if rows.all p.holds then p else
  let hold (use : Option RowUse) : RowUse :=
    let use := match use with
      | some use => use
      | none => {}
    { use with holders := p.states.size :: use.holders }
  { p with
    states := p.states.push (s, 0)
    places := rows.foldl (init := p.places) fun places row => places.alter row.place fun use =>
      let use := match use with
        | some use => use
        | none => {}
      some { use with rows := use.rows.alter row.value (some ∘ hold) } }

def Walk.start (v : ServiceV T) : Walk v :=
  let n := Node.init v
  Walk.keep {} ⟨n, []⟩ n.rows

def Walk.pick : StateT (Walk v) Random (Option (Start v)) := do
  let p ← get
  let some (place, use) ← leastUsed (·.2.picked) p.places.toList | return none
  let some (value, row) ← leastUsed (·.2.picked) use.rows.toList | return none
  let some ((state, n), k) ← leastUsed (·.1.2) (row.holders.filterMap fun k => p.states[k]?.map (·, k)) | return none
  set { p with
    states := p.states.setIfInBounds k (state, n + 1)
    places := p.places.insert place ⟨use.picked + 1, use.rows.insert value { row with picked := row.picked + 1 }⟩ }
  return some ⟨state, (← draw).toUInt64⟩

def Walk.join (p : Walk v) (r : Ran v) : Walk v :=
  let new := r.met.filter (!p.met.contains ·.1)
  let turns := p.turns + r.turns
  r.kept.reverse.foldl (fun p (s, rows) => p.keep s rows) { p with
    met := p.met.insertMany new
    lastFound := if new.isEmpty then p.lastFound else turns
    turns
    stepsRun := p.stepsRun + r.stepsRun
    outcomes := r.taken.foldl (fun outcomes (before, kind, shows) => outcomes.count before kind shows 1) p.outcomes }

variable [Runnable v] (g : Ground v) (p : Walk v) (start : Kept v)

/-- The state that the inputs from the start on lead to, by a run that drops those of them its new rows do not need. -/
def trimmed (since : List (TakenAt v)) (new : List Row) : Option (Kept v) := do
  let keeps (a : Attempt v) : Bool := a.choice.any fun c =>
    let rows := c.next.rows
    new.all rows.contains
  let path := shorten g.written keeps start.node 1 since
  let (n, x) ← path.head?
  return ⟨(← (← attemptAt g.written n x).choice).next, path ++ start.path⟩

def Ran.meet (r : Ran v) (n : Node v) (since : List (TakenAt v)) (a : Attempt v) : Ran v :=
  { r with met := a.targets.foldl (init := r.met) fun met t =>
      if !p.met.contains t && !met.any (·.1 == t) then (t, (n, a.input) :: since ++ start.path) :: met else met }

/-- Keeps the state an input led to from the node, if it holds a new row: no step but an accepted one changes a row. -/
def Ran.keep (r : Ran v) (n : Node v) (since : List (TakenAt v)) (a : Attempt v) : Ran v :=
  match a.move.result.outcome, a.move.next with
  | .accepted, some next =>
    let new := next.rows.filter (!p.holds ·)
    if new.all fun row => r.kept.any (·.2.contains row) then r else
    match trimmed g start ((n, a.input) :: since) new with
    | some s => { r with kept := (s, s.node.rows) :: r.kept }
    | none => r
  | _, _ => r

/-- Goes on from the node for at most so many steps, on what the walk knew when its round began. `since` is what the run
took from its start to the node, last first, and `outcomes` counts its steps beside the walk's. -/
def runFrom : (steps : Nat) → Node v → (since : List (TakenAt v)) → (before : Option InputKind) → (outcomes : OutcomesAfter) → Ran v →
    Random (Ran v)
  | 0, _, _, _, _, r => return r
  | steps + 1, n, since, before, outcomes, r => do
    let (tried, chosen) ← chooseStep g inputsTried (outcomes.at before) n
    let r := tried.foldl (Ran.meet p start · n since) { r with turns := r.turns + 1, stepsRun := r.stepsRun + tried.length }
    match chosen with
    | none => return r
    | some c =>
      let r := { r with taken := (before, c.kind, c.taken.shows) :: r.taken }
      let r := tried.foldl (Ran.keep g p start · n since) r
      runFrom steps c.taken.next ((n, c.taken.input) :: since) (some c.kind) (outcomes.count before c.kind c.taken.shows 1) r

def Start.run (s : Start v) : Ran v :=
  let before := s.state.path.head?.bind fun (n, x) => inputKind v n.state x
  ((runFrom g p s.state runSteps s.state.node [] before p.outcomes {}).run' s.seed).run

/-- The run, first input first, without what its last step does not need to show the target. -/
def shortRun (t : Target) (path : List (TakenAt v)) : List (Input v) :=
  (shorten g.written (·.targets.contains t) (Node.init v) (path.length / 2) path).reverse.map (·.2)

end

/-- Walks the service until each of the `wanted` is met or `quietTurns` turns met no target first. `go` runs a round's
runs, at the same time or not: what they bring back is joined in the order they were picked. -/
def walk (v : ServiceV T) (wanted : List Target) (go : Walk v → List (Start v) → BaseIO (List (Ran v))) : BaseIO (Walk v) := do
  let mut p := Walk.start v
  let mut seed : UInt64 := 1
  while wanted.any (!p.met.contains ·) && p.turns < p.lastFound + quietTurns do
    let ((starts, picked), next) := ((((List.replicate roundRuns ()).mapM fun _ => Walk.pick).run p).run seed).run
    seed := next
    p := (← go picked (starts.filterMap id)).foldl Walk.join picked
  return p

end Tazuna.Explore
