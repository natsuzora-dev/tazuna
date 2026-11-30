import Tazuna.Semantics.Valid
import Tazuna.Trace.Wire

/-! What a verdict assumes of a run. What a line's `assumes` states (`Assumption.text`) is that ids the service made are
used only after they appeared on an out line, and outside ids are unrestricted: guarding against guessed ids is the
implementation's job. `ShownRun` is that sentence: it follows the ids each step's out lines show (`Result.shownIds`), and
an input may carry an id the service made only once one of them showed it (`Input.Shown`). It implies `ValidRun` (an id
counts once its counter is below the state's, shown or not), which the inductive proofs read, so every verdict over all
runs on valid inputs holds of the runs the sentence allows. -/

namespace Tazuna.Ir

namespace Step

variable (T : List TypeDecl) {v : ServiceV}

/-- `p` at every step of the run from `s`: at the state the run has reached when each input comes. -/
def EachStep (p : State v → Input v → Prop) : State v → List (Input v) → Prop
  | _, [] => True
  | s, x :: xs => p s x ∧ EachStep p (step T v s x).state xs

instance EachStep.decidable {p : State v → Input v → Prop} [hp : ∀ s x, Decidable (p s x)] :
    (s : State v) → (xs : List (Input v)) → Decidable (EachStep T p s xs)
  | _, [] => .isTrue trivial
  | s, x :: xs => @instDecidableAnd _ _ (hp s x) (EachStep.decidable _ xs)

/-- Inputs each valid at the state the run has reached when it comes. -/
abbrev ValidRun : State v → List (Input v) → Prop := EachStep T fun s x => x.Valid s

/-- The step took place: it neither faults nor is refused. -/
def _root_.Tazuna.Ir.Outcome.taken : Outcome → Bool
  | .refused _ | .fault _ => false
  | _ => true

theorem _root_.Tazuna.Ir.Outcome.taken_fault {o : Outcome} (h : o.taken = true) (f : Fault) : o ≠ .fault f := by
  rintro rfl; cases h

/-- The run with every refused step left out: a refused input leaves the state as it was and shows no out line, so
the run left keeps every state and every line of the run. -/
def dropRefused : State v → List (Input v) → List (Input v)
  | _, [] => []
  | s, x :: xs => match (step T v s x).outcome with
    | .refused _ => dropRefused s xs
    | _ => x :: dropRefused (step T v s x).state xs

/-- Every step of the run takes place: none faults, none is refused. A fault is a spec bug that prove reports on its
own, and a search over runs leaves runs through one out; a refused input leaves the state as it was and shows no out
line, so leaving it out loses no state and no line. -/
abbrev TakenRun : State v → List (Input v) → Prop := EachStep T fun s x => (step T v s x).outcome.taken = true

/-- The ids an input carries, in the order its in line writes them: a request's caller and input, an answer's value,
an event's value, the key of the timer a clock line names. -/
def _root_.Tazuna.Ir.Input.ids : Input v → List IdV
  | .command i caller input => Trace.idsOf T v.caller caller ++ Trace.idsOf T (v.commands.get i).input input
  | .query i caller input => Trace.idsOf T v.caller caller ++ Trace.idsOf T (v.queries.get i).input input
  | .answer _ ⟨t, value⟩ => Trace.idsOf T t value
  | .event i value => Trace.idsOf T (v.subscribes.get i).event value
  | .clock _ none => []
  | .clock _ (some t) => Trace.idsOf T _ t.key

/-- The ids a step's out lines show: its answer's output or rejection, its events, the inputs of the requests it
sends. -/
def _root_.Tazuna.Ir.Result.shownIds (r : Result v) : List IdV :=
  (match r.outcome with
    | .answered ⟨t, x⟩ | .rejected ⟨t, x⟩ => Trace.idsOf T t x
    | _ => []) ++ r.events.flatMap (Trace.idsOf T v.event) ++ r.out.flatMap fun o => Trace.idsOf T o.input.1 o.input.2

/-- Whether an id is from outside the service, or one of `seen`. -/
def _root_.Tazuna.Ir.IdV.Known (seen : List IdV) : IdV → Prop
  | .named _ => True
  | i => i ∈ seen

/-- The input carries only ids from outside and ids among `seen`, and its names are below the counter (`Input.Valid`,
which a wire value's ids already give when every id in `seen` is). -/
def _root_.Tazuna.Ir.Input.Shown (seen : List IdV) (s : State v) (x : Input v) : Prop :=
  x.Valid s ∧ ∀ i ∈ x.ids T, i.Known seen

/-- Inputs each carrying only ids from outside and ids an earlier step's out lines showed, after `seen`. -/
def ShownRun : List IdV → State v → List (Input v) → Prop
  | _, _, [] => True
  | seen, s, x :: xs => x.Shown T seen s ∧ ShownRun (seen ++ (step T v s x).shownIds T) (step T v s x).state xs

theorem ShownRun.valid : {seen : List IdV} → {s : State v} → {xs : List (Input v)} → ShownRun T seen s xs →
    ValidRun T s xs
  | _, _, [], _ => trivial
  | _, _, _ :: _, ⟨hx, hxs⟩ => ⟨hx.1, ShownRun.valid hxs⟩

/-- An assumption a proof rests on beyond the spec's invariants: what it says of a run, and the words a line's
`assumes` names it by, kept together so the two cannot part. -/
inductive Assumption where
  /-- Ids the service made are used only after they appeared on an out line; outside ids are unrestricted
  (`ShownRun` from the initial state, which implies `ValidRun`, the weaker condition the inductive proofs read). -/
  | validInputs
  /-- Every step of a run takes place: none faults, none is refused (`TakenRun`). -/
  | taken
  /-- Every step before the last takes place, so a run a fault target breaks ends in its fault (`TakenRun` of all but
  the last input). -/
  | noFaultBeforeLast

def Assumption.text : Assumption → String
  | .validInputs => "ids the service made are used only after they appeared on an out line"
  | .taken => "no step of the run faults or is refused"
  | .noFaultBeforeLast => "no step before the last faults or is refused"

/-- What the assumption says of the run from `s` on `xs`. -/
def Assumption.Holds : Assumption → State v → List (Input v) → Prop
  | .validInputs => ShownRun T []
  | .taken => TakenRun T
  | .noFaultBeforeLast => fun s xs => TakenRun T s xs.dropLast

/-- The firing each machine with timers states, as a line's `assumes` names it: one text per such machine. The step
refuses a clock line that breaks a bound (`NotEnabled.timerLate`), so every verdict on runs rests on the bounds; a timer
with no bound is named too, so a line shows every timing its verdict rests on. A machine without timers fires none. -/
def _root_.Tazuna.Ir.ServiceV.firingTexts (v : ServiceV) : List String :=
  v.machines.filterMap fun m => m.timer.map fun t => match t.firing with
    | .lateByAtMost b => s!"machine {m.name} fires each timer at most {b} ms after its deadline"
    | .noBound => s!"machine {m.name} fires each timer with no bound on how late after its deadline"

/-- What a search over the runs from the initial state assumes of them: search's and explore's unreached targets rest on it. -/
def Assumption.ofRuns : List Assumption := [.validInputs, .taken]

/-- What a search for a run that ends in a fault assumes of it: search's unsettled and explore's not-violated fault
targets rest on it. -/
def Assumption.ofBreaks : List Assumption := [.validInputs, .noFaultBeforeLast]

/-- Every state a run on valid inputs reaches from a state whose names are below its counter keeps them so. -/
theorem run_supp (hv : v.Equivariant) {P : List AnySite}
    {E : List AnyEffectSite} (hr : v.Reach P E) : (s : State v) → Inv P s → StateSupp s → (xs : List (Input v)) →
    ValidRun T s xs → StateSupp (run T v s xs).1
  | _, _, hs, [], _ => hs
  | s, hi, hs, x :: xs, ⟨hx, hxs⟩ =>
    run_supp hv hr _ (step_inv T hr s hi x) (step_supp T hv hs hi.below x hx) xs hxs

end Step

end Tazuna.Ir
