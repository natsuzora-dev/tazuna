import Tazuna.Semantics.Run
import Tazuna.Trace.Line
import Tazuna.Trace.WireThm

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

theorem Names.bindOne_ok {ns : Names} (x : IdV) : (ns.Ok → (ns.bindOne x).Ok) ∧
    ∀ y n, ns.name y = some n → (ns.bindOne x).name y = some n := by
  have keep : ∀ (q : IdV × String), ∀ y n, ns.name y = some n → (ns.ids ++ [q]).lookup y = some n :=
    fun q y n hy => by rw [List.lookup_append]; simp [Names.name] at hy; simp [hy]
  unfold Names.bindOne
  match x with
  | .named s => exact ⟨id, fun _ _ hy => hy⟩
  | .fresh a b =>
    dsimp only
    split
    · exact ⟨id, fun _ _ hy => hy⟩
    · refine ⟨fun h => ⟨fun p hp s' => ?_, ?_⟩, keep _⟩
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

theorem Names.bind_keeps {ns : Names} : (xs : List IdV) → ∀ {y n}, ns.name y = some n → (ns.bind xs).name y = some n
  | [], _, _, hy => hy
  | x :: xs, _, _, hy => Names.bind_keeps (ns := ns.bindOne x) xs ((Names.bindOne_ok x).2 _ _ hy)

/-- Binding ids names each fresh one. -/
theorem Names.bind_named {ns : Names} : (xs : List IdV) → ∀ a b, IdV.fresh a b ∈ xs → ((ns.bind xs).name (.fresh a b)).isSome
  | [], _, _, h => nomatch h
  | x :: xs, a, b, h => by
    rcases List.mem_cons.1 h with he | h
    · subst he
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (Names.bindOne_names (ns := ns) a b)
      show (((ns.bindOne _).bind xs).name _).isSome
      rw [Names.bind_keeps xs hn]; rfl
    · exact Names.bind_named (ns := ns.bindOne x) xs a b h

/-- The wire form of a value of a type that encodes, naming the ids it holds first: every id is then named, so the
value has one (`enc_isSome`). -/
def Names.enc (ns : Names) (T : List TypeDecl) {t : Ty} (he : t.encodes T = true) (x : t.den0) : Names × Wire :=
  let ns := ns.bind (idsOf T t x)
  (ns, (Trace.enc T ns.name t x).get (enc_isSome T ns.name t he x (Names.bind_named _)))

theorem Names.enc_wire (ns : Names) (T : List TypeDecl) {t : Ty} (he : t.encodes T = true) (x : t.den0) :
    (ns.enc T he x).1 = ns.bind (idsOf T t x) ∧ Trace.enc T (ns.enc T he x).1.name t x = some (ns.enc T he x).2 :=
  ⟨rfl, (Option.some_get _).symm⟩

/-- The wire form of an answer to a request: a command's output under `ok` and its rejection under `error`, a
query's output under `ok`. -/
def Names.answerWire (ns : Names) (T : List TypeDecl) (o : Ty) (ho : o.encodes T = true) :
    (rj : Option Ty) → (∀ j, rj = some j → j.encodes T = true) → (answerTy o rj).den0 → Names × Except Wire Wire
  | some _, _, .inl (x, ()) => let (ns, w) := ns.enc T ho x; (ns, .ok w)
  | some j, hj, .inr (.inl (x, ())) => let (ns, w) := ns.enc T (hj j rfl) x; (ns, .error w)
  | none, _, x => let (ns, w) := ns.enc T ho x; (ns, .ok w)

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

/-- Each item written in order by `f` with the names so far. -/
def writeAll {α : Type} {p : α → Prop} (f : Names → (a : α) → p a → Names × Line) :
    Names → (as : List α) → (∀ a ∈ as, p a) → Names × List Line
  | ns, [], _ => (ns, [])
  | ns, a :: as, h =>
    let (ns, l) := f ns a (h a List.mem_cons_self)
    let (ns, ls) := writeAll f ns as fun b hb => h b (List.mem_cons_of_mem _ hb)
    (ns, l :: ls)

/-- An Invalid answer as its out line writes it. -/
def _root_.Tazuna.Ir.Inadmissible.answer : Inadmissible → Answer
  | .callers => .invalidCaller
  | .rules rs => .invalid rs

/-- What writing the answer to a request needs of the step's outcome: the step takes place, so a line answers it, and
an output or rejection it answers with is of a type that encodes. -/
structure _root_.Tazuna.Ir.Outcome.Writes (T : List TypeDecl) (o : Outcome) : Prop where
  taken : o.taken = true
  answered : ∀ w, o = .halted (.answered w) → w.1.encodes T = true
  rejected : ∀ w, o = .halted (.rejected w) → w.1.encodes T = true

/-- The line answering the request named `to` with the outcome, at time `t`. -/
def answerLine (ns : Names) (t : Int) (to : String) : (o : Outcome) → o.Writes T → Names × Line
  | .accepted, _ => (ns, .answered t to .accepted)
  | .halted (.answered ⟨_, x⟩), h =>
    let (ns, w) := ns.enc T (h.answered _ rfl) x; (ns, .answered t to (.answered w))
  | .halted (.rejected ⟨_, x⟩), h =>
    let (ns, w) := ns.enc T (h.rejected _ rfl) x; (ns, .answered t to (.rejected w))
  | .halted (.invalid w), _ => (ns, .answered t to w.answer)
  | .halted (.refused _), h | .halted (.fault _), h => nomatch h.taken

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
def eventLine (t : Int) (he : v.event.encodes T = true) (ns : Names) (ev : v.event.den0) (_ : True) : Names × Line :=
  let (ns, w) := ns.enc T he ev
  (ns, .applied t w)

/-- A sent request's line at time `t`, its wire id named. -/
def sentLine (t : Int) (ns : Names) (o : OutLine) (he : o.input.1.encodes T = true) : Names × Line :=
  let (ns, id) := ns.wire o.id
  let (ns, w) := ns.enc T he o.input.2
  (ns, .sent t id o.external o.name w)

variable {v} in
/-- What writing a step's out lines needs: an answer to a request, where the step's out lines write one, writes
(`Outcome.Writes`), and the events and the requests sent are of types that encode. -/
structure _root_.Tazuna.Ir.Result.Writes (r : Result v) (answerTo : Option String) : Prop where
  answer : answerTo.isSome → r.outcome.Writes T
  event : v.event.encodes T = true
  out : ∀ o ∈ r.out, o.input.1.encodes T = true

/-- The out lines of one step on the input `x` with the result `r`: the answer to a request (named by `answerTo`), each
event its out lines show (`Input.shownEvents`), each request sent. -/
def outLines (ns : Names) (x : Input v) (answerTo : Option String) (r : Result v) (hr : r.Writes T answerTo) :
    Names × List Line :=
  let t := r.state.now
  let a : Names × List Line := match answerTo, hr.answer with
    | some to, h => let l := answerLine T ns t to r.outcome (h rfl); (l.1, [l.2])
    | none, _ => (ns, [])
  let e := writeAll (eventLine T v t hr.event) a.1 (x.shownEvents r.events) fun _ _ => trivial
  let o := writeAll (sentLine T t) e.1 r.out hr.out
  (o.1, a.2 ++ e.2 ++ o.2)

/-- What runs a scenario step needs between steps. -/
structure Run where
  state : State v
  names : Names := {}
  requests : Nat := 0
  lines : List Line := []

/-- Runs the input and appends its in line and out lines. -/
def Run.finish' (run : Run v) (input : Input v) (inLine : Line) (answerTo : Option String)
    (hr : (step T v run.state input).Writes T answerTo) : Run v :=
  let r := step T v run.state input
  let o := outLines T v run.names input answerTo r hr
  { run with state := r.state, names := o.1, lines := run.lines ++ [inLine] ++ o.2 }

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

end Tazuna.Trace
