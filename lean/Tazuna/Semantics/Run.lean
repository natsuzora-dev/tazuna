import Tazuna.Semantics.Valid

namespace Tazuna.Ir

variable {T : TypeTable}

namespace Step

variable {v : ServiceV T}

def EachStep [Runnable v] (p : State v → Input v → Prop) : State v → List (Input v) → Prop
  | _, [] => True
  | s, x :: xs => p s x ∧ EachStep p (step v s x).state xs

instance EachStep.decidable [Runnable v] {p : State v → Input v → Prop} [hp : ∀ s x, Decidable (p s x)] :
    (s : State v) → (xs : List (Input v)) → Decidable (EachStep p s xs)
  | _, [] => .isTrue trivial
  | s, x :: xs => @instDecidableAnd _ _ (hp s x) (EachStep.decidable _ xs)

abbrev ValidRun [Runnable v] : State v → List (Input v) → Prop := EachStep fun s x => x.Valid s

def _root_.Tazuna.Ir.Outcome.taken : Outcome T → Bool
  | .halted (.notEnabled _) | .halted (.fault _) => false
  | .accepted | .halted (.resolved _) | .halted (.rejected _) | .halted (.invalid _) => true

theorem _root_.Tazuna.Ir.Outcome.taken_fault {o : Outcome T} (h : o.taken = true) (f : Fault) :
    o ≠ .halted (.fault f) := by
  rintro rfl; cases h

abbrev TakenRun [Runnable v] : State v → List (Input v) → Prop := EachStep fun s x => (step v s x).outcome.taken = true

def _root_.Tazuna.Ir.Input.ids : Input v → List IdV
  | .command i caller payload => Ir.idsOf v.caller caller ++ Ir.idsOf (v.commands.get i).payload payload
  | .query i caller payload => Ir.idsOf v.caller caller ++ Ir.idsOf (v.queries.get i).payload payload
  | .response _ ⟨t, value⟩ => Ir.idsOf t value
  | .event i value => Ir.idsOf (v.subscriptions.get i).event value
  | .clock _ => []
  | .timer t => Ir.idsOf _ t.key

/-- The ids the out lines of the step with the input `x` show: the response's, the written events' and the sent
requests'. -/
def _root_.Tazuna.Ir.Stepped.shownIds (x : Input v) (r : Stepped v) : List IdV :=
  (match r.outcome with
    | .halted (.resolved ⟨t, y⟩) | .halted (.rejected ⟨t, y⟩) => Ir.idsOf t y
    | _ => []) ++ (x.shownEvents r.events).flatMap (Ir.idsOf v.event) ++
    r.out.flatMap fun o => Ir.idsOf o.payload.1 o.payload.2

def _root_.Tazuna.Ir.IdV.Known (seen : List IdV) : IdV → Prop
  | .named _ => True
  | i => i ∈ seen

def _root_.Tazuna.Ir.Input.Shown (seen : List IdV) (s : State v) (x : Input v) : Prop :=
  x.Valid s ∧ ∀ i ∈ x.ids, i.Known seen

def ShownRun [Runnable v] : List IdV → State v → List (Input v) → Prop
  | _, _, [] => True
  | seen, s, x :: xs => x.Shown seen s ∧ ShownRun (seen ++ (step v s x).shownIds x) (step v s x).state xs

theorem ShownRun.valid [Runnable v] : {seen : List IdV} → {s : State v} → {xs : List (Input v)} → ShownRun seen s xs →
    ValidRun s xs
  | _, _, [], _ => trivial
  | _, _, _ :: _, ⟨hx, hxs⟩ => ⟨hx.1, ShownRun.valid hxs⟩

theorem run_snoc [Runnable v] (x : Input v) : (s : State v) → (xs : List (Input v)) →
    (run v s (xs ++ [x])).1 = (step v (run v s xs).1 x).state
  | s, [] => by simp [run]
  | s, y :: ys => by
    have e : ∀ zs, (run v s (y :: zs)).1 = (run v (step v s y).state zs).1 := fun zs => by simp [run]
    rw [List.cons_append, e, e]
    exact run_snoc x _ ys

inductive Assumption where
  | idsShownBeforeUse
  | stepsTaken
  | stepsBeforeLastTaken
  | lastStepTaken
deriving DecidableEq

def Assumption.Holds [Runnable v] : Assumption → State v → List (Input v) → Prop
  | .idsShownBeforeUse => ShownRun []
  | .stepsTaken => TakenRun
  | .stepsBeforeLastTaken => fun s xs => TakenRun s xs.dropLast
  | .lastStepTaken => fun s xs => ∀ ys y, xs = ys ++ [y] → (step v (run v s ys).1 y).outcome.taken = true

def Assumption.ofRuns : List Assumption := [.idsShownBeforeUse, .stepsTaken]

def Assumption.ofSteps : List Assumption := [.idsShownBeforeUse]

def Assumption.ofBreaks : List Assumption := [.idsShownBeforeUse, .stepsBeforeLastTaken]

theorem run_supp [Runnable v] (hv : v.Equivariant) {P : List (AnySite T)} {W : NodeRef → Prop}
    (hP : SitesUnique P) (hr : v.Reach P W) : (s : State v) → PendingInv P s → StateBelowCounter s →
    (xs : List (Input v)) →
    ValidRun s xs → StateBelowCounter (run v s xs).1
  | _, _, hs, [], _ => hs
  | s, hi, hs, x :: xs, ⟨hx, hxs⟩ =>
    run_supp hv hP hr _ (step_inv hP hr s hi x) (step_supp hv hs x hx) xs hxs

end Step

end Tazuna.Ir
