import Tazuna.Semantics.Run
import Tazuna.Trace.Line

/-! Running a scenario: each step becomes one input line, the step runs, and its outputs become out lines. The trace
names fresh ids `id1`, `id2`, ... and the requests the service sends `r1`, `r2`, ... in the order they first appear,
so a snapshot shows what a reader can compare, not the engine's numbering. A scenario never names an id by text: a command step hands the steps after it the source its
new ids came from. -/

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

/-- The names a trace gives the ids the service made and its requests, one to one, each from its first appearance: the
`K`-th fresh id `idK`, the `K`-th request `rK`. An id from outside the service needs no name here: the wire writes it
as itself, apart from fresh ids (`freshWire`). -/
structure Names where
  ids : List (IdV × String) := []
  wires : List (Nat × String) := []

/-- The name a trace writes a fresh id by. -/
def Names.name (ns : Names) (x : IdV) : Option String := ns.ids.lookup x

/-- The name of the service's request with wire id `n`: `rK` for the `K`-th request the trace names. -/
def Names.wire (ns : Names) (n : Nat) : Names × String :=
  match ns.wires.lookup n with
  | some w => (ns, w)
  | none => let w := s!"r{ns.wires.length + 1}"; ({ ns with wires := ns.wires ++ [(n, w)] }, w)

/-- The names with the fresh id `x` named, unless it has a name; an id from outside is written as itself. -/
def Names.bindOne (ns : Names) (x : IdV) : Names :=
  match x with
  | .named _ => ns
  | .fresh .. => if ns.ids.any (·.1 == x) then ns else { ns with ids := ns.ids ++ [(x, s!"id{ns.ids.length + 1}")] }

def Names.bind (ns : Names) (xs : List IdV) : Names := xs.foldl Names.bindOne ns

/-- The names `id1`, `id2`, ... the writer gives the first `n` fresh ids it names. -/
def idNames (n : Nat) : List String := (List.range n).map fun j => s!"id{j + 1}"

/-- What the names keep: only fresh ids are named, and the `K`-th is `idK`, so no two share a name. -/
structure Names.Ok (ns : Names) : Prop where
  fresh : ∀ p ∈ ns.ids, ∀ s, p.1 ≠ .named s
  names : ns.ids.map (·.2) = idNames ns.ids.length

theorem Names.ok_empty : ({} : Names).Ok := ⟨nofun, rfl⟩

theorem lookup_of_any {x : IdV} : {l : List (IdV × String)} → l.any (·.1 == x) = true → (l.lookup x).isSome
  | [], h => by simp at h
  | (a, b) :: ps, h => by
    by_cases hx : x = a
    · subst hx; simp [List.lookup]
    · have hax : (x == a) = false := by simp [hx]
      simp only [List.any_cons] at h
      simp only [List.lookup, hax]
      exact lookup_of_any (by simpa [Ne.symm hx] using h)

theorem Names.bindOne_ok {ns : Names} (h : ns.Ok) (x : IdV) : (ns.bindOne x).Ok ∧
    ∀ y n, ns.name y = some n → (ns.bindOne x).name y = some n := by
  have keep : ∀ (q : IdV × String), ∀ y n, ns.name y = some n → (ns.ids ++ [q]).lookup y = some n :=
    fun q y n hy => by rw [List.lookup_append]; simp [Names.name] at hy; simp [hy]
  unfold Names.bindOne
  match x with
  | .named s => exact ⟨h, fun _ _ hy => hy⟩
  | .fresh a b =>
    dsimp only
    split
    · exact ⟨h, fun _ _ hy => hy⟩
    · refine ⟨⟨fun p hp s' => ?_, ?_⟩, keep _⟩
      · rcases List.mem_append.1 hp with hp | hp
        · exact h.fresh p hp s'
        · simp at hp; subst hp; simp
      · simp [idNames, List.range_succ, h.names]

theorem Names.bindOne_names {ns : Names} (a : Nat) (b : Str) : ((ns.bindOne (.fresh a b)).name (.fresh a b)).isSome := by
  unfold Names.bindOne
  dsimp only
  split
  · exact lookup_of_any (by assumption)
  · simp [Names.name, List.lookup_append, List.lookup]

/-- The names of a trace never fail a fresh id: binding ids keeps `Names.Ok` and names each fresh one, no two alike;
ids named before keep their names. -/
theorem Names.bind_ok {ns : Names} (h : ns.Ok) : (xs : List IdV) →
    (ns.bind xs).Ok ∧ (∀ y n, ns.name y = some n → (ns.bind xs).name y = some n) ∧
      ∀ a b, .fresh a b ∈ xs → ((ns.bind xs).name (.fresh a b)).isSome
  | [] => ⟨h, fun _ _ hy => hy, nofun⟩
  | x :: xs => by
    obtain ⟨h1, hk1⟩ := Names.bindOne_ok h x
    obtain ⟨h2, hk2, hn2⟩ := Names.bind_ok h1 xs
    refine ⟨h2, fun y n hy => hk2 y n (hk1 y n hy), fun a b hy => ?_⟩
    rcases List.mem_cons.1 hy with he | hy
    · subst he
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (Names.bindOne_names (ns := ns) a b)
      show (((ns.bindOne _).bind xs).name _).isSome
      rw [hk2 _ n hn]; rfl
    · exact hn2 a b hy

/-- The wire form of a value, naming the ids it holds first. -/
def Names.enc (ns : Names) (T : List TypeDecl) (t : Ty) (x : t.den0) : Names × Option Wire :=
  let ns := ns.bind (idsOf T t x)
  (ns, Trace.enc T ns.name t x)

/-- The wire form of an answer to a request: a command's output under `ok` and its rejection under `error`, a
query's output under `ok`. -/
def Names.answerWire (ns : Names) (T : List TypeDecl) (o : Ty) :
    (rj : Option Ty) → (answerTy o rj).den0 → Names × Option (Except Wire Wire)
  | some _, .inl (x, ()) => let (ns, w) := ns.enc T o x; (ns, w.map .ok)
  | some j, .inr (.inl (x, ())) => let (ns, w) := ns.enc T j x; (ns, w.map .error)
  | none, x => let (ns, w) := ns.enc T o x; (ns, w.map .ok)

/-- Why a scenario step cannot run: what the scenario wrote, never an engine state. -/
inductive BadStep where
  /-- The step names a command, query, machine or subscribed source (`what`) the service does not list. -/
  | unlisted (what name : String)
  /-- The step names a command, query, machine or subscribed source (`what`) the service lists with another type. -/
  | otherType (what name : String)
  /-- An answer step matches `count` pending requests to `name`, not exactly one. -/
  | pendingMatches (name : String) (count : Nat)
  /-- A wait step waits a negative time. -/
  | negativeWait (ms : Int)
  /-- The service refuses the step's input: the state does not enable it. -/
  | refused (why : NotEnabled)
  /-- The step's input carries an id the service made that no out line has shown yet, so a trace could not name it
  as the id a reader saw. -/
  | unshownId

/-- Why a scenario stopped before its end. -/
inductive Stop where
  /-- The spec faulted at step `step`. -/
  | fault (step : Nat) (f : Fault)
  /-- Step `step` cannot run (`BadStep`). -/
  | badStep (step : Nat) (why : BadStep)
  /-- Step `step` reached a state the engine's facts rule out (a value with no wire form in a checked spec, an answer
  to a request no longer pending): an engine bug. -/
  | internal (step : Nat) (message : String)

def _root_.Tazuna.Ir.Requester.matches : Requester → Requester → Bool
  | .machine n ⟨t, k⟩, .machine n' ⟨t', k'⟩ =>
    n == n' && match Ty.same t t' with
      | some ⟨h⟩ => (Ty.semWith Dsl.base t').2 (h ▸ k) k'
      | none => false
  | .reaction n, .reaction n' => n == n'
  | _, _ => false

def finIdx {α : Type} (xs : List α) (p : α → Bool) : Option (Fin xs.length) :=
  (List.finRange xs.length).find? fun i => p (xs.get i)

section
variable (T : List TypeDecl) (v : ServiceV)

/-- Each item written in order by `f` with the names so far: their lines, or none from the first that has no wire
form. -/
def writeAll {α : Type} (f : Names → α → Names × Option Line) : Names → List α → Names × Option (List Line)
  | ns, [] => (ns, some [])
  | ns, a :: as => match f ns a with
    | (ns, some l) => let r := writeAll f ns as; (r.1, r.2.map (l :: ·))
    | (ns, none) => (ns, none)

/-- An Invalid answer as its out line writes it. -/
def _root_.Tazuna.Ir.Inadmissible.answer : Inadmissible → Answer
  | .callers => .invalidCaller
  | .rules rs => .invalid rs

/-- The line answering the request named `to` with the outcome, at time `t`; none for a fault, which no line writes,
and for a refusal, which no request line gets. -/
def answerLine (ns : Names) (t : Int) (to : String) : Outcome → Names × Option Line
  | .accepted => (ns, some (.answered t to .accepted))
  | .halted (.answered ⟨ty, x⟩) => let (ns, w) := ns.enc T ty x; (ns, w.map fun w => .answered t to (.answered w))
  | .halted (.rejected ⟨ty, x⟩) => let (ns, w) := ns.enc T ty x; (ns, w.map fun w => .answered t to (.rejected w))
  | .halted (.invalid w) => (ns, some (.answered t to w.answer))
  | .halted (.refused _) | .halted (.fault _) => (ns, none)

/-- Whether the input is an event line, whose step applies its subscription's `wrap` of the line's value first. -/
def _root_.Tazuna.Ir.Input.wraps {v : ServiceV} : Input v → Bool
  | .event .. => true
  | .command .. | .query .. | .answer .. | .clock .. => false

/-- The events of a step on the input that its out lines show: all but an event input's first, its subscription's
`wrap` of the line's value, which follows from the spec and the in line, so a trace writes no line of it. -/
def _root_.Tazuna.Ir.Input.shownEvents {v : ServiceV} (x : Input v) (evs : List v.event.den0) : List v.event.den0 :=
  if x.wraps then evs.drop 1 else evs

/-- The ids the out lines written for a step on `x` with the result `r` show: its answer's output or rejection, the
events its out lines show, the inputs of the requests it sends. They are the ids the step shows (`Result.shownIds`)
but those only its subscription's `wrap` holds, which a wrap's event holds already in every spec, as a wrap has no
`ctx` to make an id with. -/
def _root_.Tazuna.Ir.Result.writtenIds {v : ServiceV} (x : Input v) (r : Result v) : List IdV :=
  (match r.outcome with
    | .halted (.answered ⟨t, y⟩) | .halted (.rejected ⟨t, y⟩) => Ir.idsOf T t y
    | _ => []) ++ (x.shownEvents r.events).flatMap (Ir.idsOf T v.event) ++
    r.out.flatMap fun o => Ir.idsOf T o.input.1 o.input.2

/-- An applied event's line at time `t`. -/
def eventLine (t : Int) (ns : Names) (ev : v.event.den0) : Names × Option Line :=
  let (ns, w) := ns.enc T v.event ev
  (ns, w.map (.applied t))

/-- A sent request's line at time `t`, its wire id named. -/
def sentLine (t : Int) (ns : Names) (o : OutLine) : Names × Option Line :=
  let (ns, id) := ns.wire o.id
  let (ns, w) := ns.enc T o.input.1 o.input.2
  (ns, w.map (.sent t id o.external o.name))

/-- The out lines of one step on the input `x` with the result `r`: the answer to a request (named by `answerTo`), each
event its out lines show (`Input.shownEvents`), each request sent. -/
def outLines (ns : Names) (x : Input v) (answerTo : Option String) (r : Result v) : Names × Option (List Line) :=
  let t := r.state.now
  let a : Names × Option (List Line) := match answerTo with
    | some to => let (ns, l) := answerLine T ns t to r.outcome; (ns, l.map ([·]))
    | none => (ns, some [])
  match a with
  | (ns, none) => (ns, none)
  | (ns, some a) => match writeAll (eventLine T v t) ns (x.shownEvents r.events) with
    | (ns, none) => (ns, none)
    | (ns, some evs) => let o := writeAll (sentLine T t) ns r.out; (o.1, o.2.map (a ++ evs ++ ·))

/-- What runs a scenario step needs between steps. -/
structure Run where
  state : State v
  names : Names := {}
  requests : Nat := 0
  lines : List Line := []

/-- Runs the input and appends its in line and out lines. -/
def Run.finish' (run : Run v) (input : Input v) (inLine : Line) (answerTo : Option String) (k : Nat) :
    Except Stop (Run v) := do
  let r := step T v run.state input
  match r.outcome with
  | .halted (.fault f) => throw (.fault k f)
  | .halted (.refused w) => throw (.badStep k (.refused w))
  | _ => pure ()
  let (ns, outs) := outLines T v run.names input answerTo r
  let some outs := outs | throw (.internal k "an output has no wire form")
  pure { run with state := r.state, names := ns, lines := run.lines ++ [inLine] ++ outs }

/-- An input's in line, with the run's names and request count after it and the name of the request whose answer
the step's out lines write: what scenarios and the traces explore and search write share, so the two cannot write an
input differently. A request's id is the count of requests so far; an answer names the request by the name the trace
gave its wire id. -/
def Run.inLine (run : Run v) (k : Nat) : Input v → Except Stop (Run v × Line × Option String)
  | .command i caller input => request (v.commands.get i).name caller ⟨_, input⟩
  | .query i caller input => request (v.queries.get i).name caller ⟨_, input⟩
  | .answer to ⟨ty, value⟩ => do
    let some p := run.state.pending.find? (·.id == to) | throw (.internal k s!"no pending request has wire id {to}")
    let some ⟨h⟩ := Ty.same ty (answerTy p.request.output p.request.rejection)
      | throw (.internal k s!"the answer's type is not the type of answers to {p.external}.{p.request.name}")
    let (ns, w) := run.names.wire p.id
    let (ns, a) := ns.answerWire T p.request.output p.request.rejection (h ▸ value)
    let some a := a | throw (.internal k "the answer has no wire form")
    pure ({ run with names := ns }, .answer run.state.now w a, none)
  | .event i value => do
    let sub := v.subscribes.get i
    let (ns, w) := run.names.enc T sub.event value
    let some w := w | throw (.internal k "the event has no wire form")
    pure ({ run with names := ns }, .event run.state.now (v.eventName sub) w, none)
  | .clock t none => pure (run, .clock t none, none)
  | .clock t (some tm) => do
    let m := v.machines.get tm.machine
    let (ns, w) := run.names.enc T m.key tm.key
    let some w := w | throw (.internal k "the timer's key has no wire form")
    pure ({ run with names := ns }, .clock t (some (m.name, w)), none)
where
  request (name : String) (caller : v.caller.den0) (value : WireVal) : Except Stop (Run v × Line × Option String) := do
    let id := toString (run.requests + 1)
    let (ns, c) := run.names.enc T v.caller caller
    let (ns, i) := ns.enc T value.1 value.2
    let (some c, some i) := (c, i) | throw (.internal k "the request has no wire form")
    pure ({ run with names := ns, requests := run.requests + 1 }, .request run.state.now id name c i, some id)

/-- One input, written as its in line, run, and its out lines. -/
def Run.input (run : Run v) (k : Nat) (x : Input v) : Except Stop (Run v) := do
  let (run1, l, answerTo) ← run.inLine T v k x
  run1.finish' T v x l answerTo k

/-- The input a scenario step names at the state `s`, or why it names none. -/
def stepInput (s : State v) : StepV v.records v.event v.caller → Except BadStep (Input v)
  | .command x caller input _ => do
    let some i := finIdx v.commands fun c => c.name == x.name | throw (.unlisted "command" x.name)
    let some ⟨h⟩ := Ty.same x.input (v.commands.get i).input | throw (.otherType "command" x.name)
    pure (.command i caller (h ▸ input))
  | .query x caller input => do
    let some i := finIdx v.queries fun q => q.name == x.name | throw (.unlisted "query" x.name)
    let some ⟨h⟩ := Ty.same x.input (v.queries.get i).input | throw (.otherType "query" x.name)
    pure (.query i caller (h ▸ input))
  | .wait ms => if ms < 0 then throw (.negativeWait ms) else pure (.clock (s.now + ms) none)
  | .timer m x => do
    let some j := finIdx v.machines fun m' => m'.name == m.name | throw (.unlisted "machine" m.name)
    let some ⟨h⟩ := Ty.same m.key (v.machines.get j).key | throw (.otherType "machine" m.name)
    pure (.clock s.now (some ⟨j, h ▸ x⟩))
  | .answer name input output rejection snd w => do
    let same (a b : Ty) := (Ty.same a b).isSome
    let ps := s.pending.filter fun p =>
      p.request.name == name && same p.request.input input && same p.request.output output &&
        (match p.request.rejection, rejection with
          | some a, some b => same a b
          | none, none => true
          | _, _ => false) && p.requester.matches snd
    let [p] := ps | throw (.pendingMatches name ps.length)
    pure (.answer p.id w)
  | .event name ⟨ty, x⟩ => do
    let some i := finIdx v.subscribes fun sub => sub.name == name && (Ty.same ty sub.event).isSome
      | throw (.unlisted "source" name)
    let some ⟨h⟩ := Ty.same ty (v.subscribes.get i).event | throw (.unlisted "source" name)
    pure (.event i (h ▸ x))

/-- Why a scenario gives no run: step `step` faults, or names no input the state takes. -/
inductive ScenarioStop where
  | fault (step : Nat) (f : Fault)
  | badStep (step : Nat) (why : BadStep)

instance : Inhabited ScenarioStop := ⟨.badStep 0 (.negativeWait 0)⟩

/-- A scenario's steps from the state `s` on, numbered from `k + 1`, as the inputs they name, each taken, and the
number of the last; the steps a command hands on come right after it. A continuation is a function the spec wrote,
so nothing bounds how deep it nests and the evaluation is `partial`. -/
partial def scenarioFrom (s : State v) (k : Nat) :
    List (StepV v.records v.event v.caller) → Except ScenarioStop { r : List (Input v) × Nat // TakenRun T s r.1 }
  | [] => pure ⟨([], k), trivial⟩
  | st :: rest => do
    let x ← (stepInput v s st).mapError (.badStep (k + 1))
    let r := step T v s x
    match hr : r.outcome with
    | .halted (.fault f) => throw (.fault (k + 1) f)
    | .halted (.refused w) => throw (.badStep (k + 1) (.refused w))
    | .accepted | .halted (.answered _) | .halted (.rejected _) | .halted (.invalid _) =>
      have hx : r.outcome.taken = true := by rw [hr]; rfl
      let ⟨(ys, k1), hys⟩ ← match st with
        | .command _ _ _ next => scenarioFrom r.state (k + 1) (next s.fresh)
        | _ => pure ⟨([], k + 1), trivial⟩
      let ⟨(zs, k2), hzs⟩ ← scenarioFrom (run T v r.state ys).1 k1 rest
      have append : ∀ (s : State v) (xs ys : List (Input v)), TakenRun T s xs → TakenRun T (run T v s xs).1 ys →
          TakenRun T s (xs ++ ys) := by
        intro s xs
        induction xs generalizing s with
        | nil => intro ys _ h; exact h
        | cons x xs ih => intro ys ⟨hx, hxs⟩ h; exact ⟨hx, ih _ ys hxs (by simpa [run] using h)⟩
      pure ⟨(x :: (ys ++ zs), k2), ⟨hx, append _ ys zs hys hzs⟩⟩

/-- The inputs a scenario names from the initial state, each taken, or why it stops. -/
def scenarioInputs (steps : List (StepV v.records v.event v.caller)) :
    Except ScenarioStop { xs : List (Input v) // TakenRun T (State.init v) xs } :=
  (scenarioFrom T v (State.init v) 0 steps).map fun ⟨(xs, _), h⟩ => ⟨xs, h⟩

end

def header (service : String) : Wire := .obj [("trace", .num 1), ("service", .str service)]

/-- The service a header line names: a header has exactly the keys `trace` and `service`. -/
def headerService? : Wire → Option String
  | .obj kvs => match kvs.lookup "trace", kvs.lookup "service" with
    | some (.num 1), some (.str s) => if kvs.length = 2 then some s else none
    | _, _ => none
  | _ => none

/-- A trace: the service its header names, and its lines after the header. -/
structure TraceFile where
  service : String
  lines : List Line

/-- The trace as its file holds it, one wire value per line: the header, then each line. -/
def TraceFile.wires (tr : TraceFile) : List Wire := header tr.service :: tr.lines.map Line.toWire

/-- Lines numbered from line `m + 2` on, as verify numbers a trace's lines after its header. -/
def numberFrom (m : Nat) (L : List Line) : List (Nat × Line) := (L.zipIdx m).map fun (l, j) => (j + 2, l)

/-- The lines, each with its line number in the trace's file, where the header is line 1: as verify numbers them. -/
def TraceFile.numbered (tr : TraceFile) : List (Nat × Line) := numberFrom 0 tr.lines

/-- Reading a trace's wire values back gives what was written: the header names its service, and every line after it
reads as itself (`Line.ofWire_toWire`). Between the wire values and the file's text stand only Lean's JSON printer
and `Wire.parse`. -/
theorem TraceFile.read_wires (tr : TraceFile) :
    tr.wires = header tr.service :: tr.lines.map Line.toWire ∧ headerService? (header tr.service) = some tr.service ∧
      (tr.lines.map Line.toWire).mapM Line.ofWire = .ok tr.lines := by
  refine ⟨rfl, by simp [headerService?, header, List.lookup], ?_⟩
  induction tr.lines with
  | nil => rfl
  | cons l ls ih => simp [List.mapM_cons, Line.ofWire_toWire, ih]; rfl

/-- The writer's run of the inputs from the initial state, or why a step stopped. -/
def runOf (T : List TypeDecl) (v : ServiceV) (xs : List (Input v)) : Except Stop (Run v) := do
  let (run, _) ← xs.foldlM (fun (run, k) x => do pure (← run.input T v (k + 1) x, k + 1))
    (({ state := State.init v } : Run v), 0)
  pure run

/-- The trace of a run of the inputs from the initial state: what explore and search write, in the format of snapshots, or why
a step stopped. -/
def traceOf (T : List TypeDecl) (v : ServiceV) (xs : List (Input v)) : Except Stop TraceFile := do
  pure ⟨v.name, (← runOf T v xs).lines⟩

end Tazuna.Trace
