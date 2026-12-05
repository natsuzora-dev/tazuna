import Tazuna.Semantics.Valid

namespace Tazuna.Ir

namespace Step

variable (T : List TypeDecl) {v : ServiceV}

def EachStep (p : State v → Input v → Prop) : State v → List (Input v) → Prop
  | _, [] => True
  | s, x :: xs => p s x ∧ EachStep p (step T v s x).state xs

instance EachStep.decidable {p : State v → Input v → Prop} [hp : ∀ s x, Decidable (p s x)] :
    (s : State v) → (xs : List (Input v)) → Decidable (EachStep T p s xs)
  | _, [] => .isTrue trivial
  | s, x :: xs => @instDecidableAnd _ _ (hp s x) (EachStep.decidable _ xs)

abbrev ValidRun : State v → List (Input v) → Prop := EachStep T fun s x => x.Valid s

def _root_.Tazuna.Ir.Outcome.taken : Outcome → Bool
  | .halted (.refused _) | .halted (.fault _) => false
  | _ => true

theorem _root_.Tazuna.Ir.Outcome.taken_fault {o : Outcome} (h : o.taken = true) (f : Fault) :
    o ≠ .halted (.fault f) := by
  rintro rfl; cases h

abbrev TakenRun : State v → List (Input v) → Prop := EachStep T fun s x => (step T v s x).outcome.taken = true

def _root_.Tazuna.Ir.Input.ids : Input v → List IdV
  | .command i caller input => Ir.idsOf T v.caller caller ++ Ir.idsOf T (v.commands.get i).input input
  | .query i caller input => Ir.idsOf T v.caller caller ++ Ir.idsOf T (v.queries.get i).input input
  | .answer _ ⟨t, value⟩ => Ir.idsOf T t value
  | .event i value => Ir.idsOf T (v.subscriptions.get i).event value
  | .clock _ none => []
  | .clock _ (some t) => Ir.idsOf T _ t.key

def _root_.Tazuna.Ir.Result.shownIds (r : Result v) : List IdV :=
  (match r.outcome with
    | .halted (.answered ⟨t, x⟩) | .halted (.rejected ⟨t, x⟩) => Ir.idsOf T t x
    | _ => []) ++ r.events.flatMap (Ir.idsOf T v.event) ++ r.out.flatMap fun o => Ir.idsOf T o.input.1 o.input.2

def _root_.Tazuna.Ir.IdV.Known (seen : List IdV) : IdV → Prop
  | .named _ => True
  | i => i ∈ seen

def _root_.Tazuna.Ir.Input.Shown (seen : List IdV) (s : State v) (x : Input v) : Prop :=
  x.Valid s ∧ ∀ i ∈ x.ids T, i.Known seen

def ShownRun : List IdV → State v → List (Input v) → Prop
  | _, _, [] => True
  | seen, s, x :: xs => x.Shown T seen s ∧ ShownRun (seen ++ (step T v s x).shownIds T) (step T v s x).state xs

theorem ShownRun.valid : {seen : List IdV} → {s : State v} → {xs : List (Input v)} → ShownRun T seen s xs →
    ValidRun T s xs
  | _, _, [], _ => trivial
  | _, _, _ :: _, ⟨hx, hxs⟩ => ⟨hx.1, ShownRun.valid hxs⟩

inductive Assumption where
  | idsShownBeforeUse
  | stepsTaken
  | stepsBeforeLastTaken

def Assumption.Holds : Assumption → State v → List (Input v) → Prop
  | .idsShownBeforeUse => ShownRun T []
  | .stepsTaken => TakenRun T
  | .stepsBeforeLastTaken => fun s xs => TakenRun T s xs.dropLast

def Assumption.ofRuns : List Assumption := [.idsShownBeforeUse, .stepsTaken]

def Assumption.ofSteps : List Assumption := [.idsShownBeforeUse]

def Assumption.ofBreaks : List Assumption := [.idsShownBeforeUse, .stepsBeforeLastTaken]

theorem run_supp (hv : v.Equivariant) {P : List AnySite}
    (hP : SitesUnique P) (hr : v.Reach P) : (s : State v) → PendingInv P s → StateBelowCounter s → (xs : List (Input v)) →
    ValidRun T s xs → StateBelowCounter (run T v s xs).1
  | _, _, hs, [], _ => hs
  | s, hi, hs, x :: xs, ⟨hx, hxs⟩ =>
    run_supp hv hP hr _ (step_inv T hP hr s hi x) (step_supp T hv hs x hx) xs hxs

end Step

end Tazuna.Ir
