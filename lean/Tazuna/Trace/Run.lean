import Tazuna.Semantics.Run
import Tazuna.Trace.Line
import Tazuna.Trace.WireThm
import Tazuna.Trace.Bind

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

def Bind.idName (ns : Bind) (x : IdV) : Option String := ns.ids.lookup x

def Bind.wire (ns : Bind) (n : Nat) : Bind × String :=
  match ns.wires.lookup n with
  | some w => (ns, w)
  | none => let w := s!"r{ns.wires.length + 1}"; ({ ns with wires := ns.wires ++ [(n, w)] }, w)

def Bind.bindOne (ns : Bind) (x : IdV) : Bind :=
  match x with
  | .named _ => ns
  | .fresh .. => if ns.ids.any (·.1 == x) then ns else { ns with ids := ns.ids ++ [(x, s!"id{ns.ids.length + 1}")] }

def Bind.bind (ns : Bind) (xs : List IdV) : Bind := xs.foldl Bind.bindOne ns

theorem lookup_of_any {x : IdV} : {l : List (IdV × String)} → l.any (·.1 == x) = true → (l.lookup x).isSome
  | [], h => by simp at h
  | (a, b) :: ps, h => by
    by_cases hx : x = a
    · subst hx; simp [List.lookup]
    · have hax : (x == a) = false := by simp [hx]
      simp only [List.any_cons] at h
      simp only [List.lookup, hax]
      exact lookup_of_any (by simpa [Ne.symm hx] using h)

theorem Bind.bindOne_ok {ns : Bind} (x : IdV) : (ns.Ok → (ns.bindOne x).Ok) ∧
    ∀ y n, ns.idName y = some n → (ns.bindOne x).idName y = some n := by
  have keep : ∀ (q : IdV × String), ∀ y n, ns.idName y = some n → (ns.ids ++ [q]).lookup y = some n :=
    fun q y n hy => by rw [List.lookup_append]; simp [Bind.idName] at hy; simp [hy]
  unfold Bind.bindOne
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

theorem Bind.bindOne_names {ns : Bind} (a : Nat) (b : Str) : ((ns.bindOne (.fresh a b)).idName (.fresh a b)).isSome := by
  unfold Bind.bindOne
  dsimp only
  split
  · exact lookup_of_any (by assumption)
  · simp [Bind.idName, List.lookup_append, List.lookup]

theorem Bind.bind_keeps {ns : Bind} : (xs : List IdV) → ∀ {y n}, ns.idName y = some n → (ns.bind xs).idName y = some n
  | [], _, _, hy => hy
  | x :: xs, _, _, hy => Bind.bind_keeps (ns := ns.bindOne x) xs ((Bind.bindOne_ok x).2 _ _ hy)

theorem Bind.bind_named {ns : Bind} : (xs : List IdV) → ∀ a b, IdV.fresh a b ∈ xs → ((ns.bind xs).idName (.fresh a b)).isSome
  | [], _, _, h => nomatch h
  | x :: xs, a, b, h => by
    rcases List.mem_cons.1 h with he | h
    · subst he
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (Bind.bindOne_names (ns := ns) a b)
      show (((ns.bindOne _).bind xs).idName _).isSome
      rw [Bind.bind_keeps xs hn]; rfl
    · exact Bind.bind_named (ns := ns.bindOne x) xs a b h

def Bind.enc (ns : Bind) (T : List TypeDecl) {t : Ty} (he : t.encodes T = true) (x : t.den0) : Bind × Wire :=
  let ns := ns.bind (idsOf T t x)
  (ns, (Trace.enc T ns.idName t x).get (enc_isSome T ns.idName t he x (Bind.bind_named _)))

theorem Bind.enc_wire (ns : Bind) (T : List TypeDecl) {t : Ty} (he : t.encodes T = true) (x : t.den0) :
    (ns.enc T he x).1 = ns.bind (idsOf T t x) ∧ Trace.enc T (ns.enc T he x).1.idName t x = some (ns.enc T he x).2 :=
  ⟨rfl, (Option.some_get _).symm⟩

def Bind.answerWire (ns : Bind) (T : List TypeDecl) (o : Ty) (ho : o.encodes T = true) :
    (rj : Option Ty) → (∀ j, rj = some j → j.encodes T = true) → (answerTy o rj).den0 → Bind × Except Wire Wire
  | some _, _, .inl (x, ()) => let (ns, w) := ns.enc T ho x; (ns, .ok w)
  | some j, hj, .inr (.inl (x, ())) => let (ns, w) := ns.enc T (hj j rfl) x; (ns, .error w)
  | none, _, x => let (ns, w) := ns.enc T ho x; (ns, .ok w)

/-- The kind of handle a scenario step or a trace line names. -/
inductive HandleKind where
  | command
  | query
  | machine
  | source
  /-- A command or query of the service, as a trace's request line names it. -/
  | request

ctor_names HandleKind

/-- The part of a trace line that holds a value of a type. -/
inductive LinePart where
  /-- A clock line's machine key. -/
  | key
  /-- A request line's caller. -/
  | caller
  /-- A request line's input. -/
  | input
  /-- An answer line's value. -/
  | answer
  /-- An event line's value. -/
  | event

ctor_names LinePart

inductive BadStep where
  | unlisted (what : HandleKind) (name : String)
  | otherType (what : HandleKind) (name : String)
  | pendingMatches (name : String) (count : Nat)
  | negativeWait (ms : Int)
  | refused (why : NotEnabled)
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

def writeAll {α : Type} {p : α → Prop} (f : Bind → (a : α) → p a → Bind × Line) :
    Bind → (as : List α) → (∀ a ∈ as, p a) → Bind × List Line
  | ns, [], _ => (ns, [])
  | ns, a :: as, h =>
    let (ns, l) := f ns a (h a List.mem_cons_self)
    let (ns, ls) := writeAll f ns as fun b hb => h b (List.mem_cons_of_mem _ hb)
    (ns, l :: ls)

def _root_.Tazuna.Ir.Inadmissible.answer : Inadmissible → Answer
  | .callers => .invalidCaller
  | .rules rs => .invalid rs

structure _root_.Tazuna.Ir.Outcome.Writes (T : List TypeDecl) (o : Outcome) : Prop where
  taken : o.taken = true
  answered : ∀ w, o = .halted (.answered w) → w.1.encodes T = true
  rejected : ∀ w, o = .halted (.rejected w) → w.1.encodes T = true

def answerLine (ns : Bind) (t : Int) (to : String) : (o : Outcome) → o.Writes T → Bind × Line
  | .accepted, _ => (ns, .answered t to .accepted)
  | .halted (.answered ⟨_, x⟩), h =>
    let (ns, w) := ns.enc T (h.answered _ rfl) x; (ns, .answered t to (.answered w))
  | .halted (.rejected ⟨_, x⟩), h =>
    let (ns, w) := ns.enc T (h.rejected _ rfl) x; (ns, .answered t to (.rejected w))
  | .halted (.invalid w), _ => (ns, .answered t to w.answer)
  | .halted (.refused _), h | .halted (.fault _), h => nomatch h.taken

def _root_.Tazuna.Ir.Input.wraps {v : ServiceV} : Input v → Bool
  | .event .. => true
  | .command .. | .query .. | .answer .. | .clock .. => false

def _root_.Tazuna.Ir.Input.shownEvents {v : ServiceV} (x : Input v) (evs : List v.event.den0) : List v.event.den0 :=
  if x.wraps then evs.drop 1 else evs

def _root_.Tazuna.Ir.Result.writtenIds {v : ServiceV} (x : Input v) (r : Result v) : List IdV :=
  (match r.outcome with
    | .halted (.answered ⟨t, y⟩) | .halted (.rejected ⟨t, y⟩) => Ir.idsOf T t y
    | _ => []) ++ (x.shownEvents r.events).flatMap (Ir.idsOf T v.event) ++
    r.out.flatMap fun o => Ir.idsOf T o.input.1 o.input.2

def eventLine (t : Int) (he : v.event.encodes T = true) (ns : Bind) (ev : v.event.den0) (_ : True) : Bind × Line :=
  let (ns, w) := ns.enc T he ev
  (ns, .applied t w)

def sentLine (t : Int) (ns : Bind) (o : OutLine) (he : o.input.1.encodes T = true) : Bind × Line :=
  let (ns, id) := ns.wire o.id
  let (ns, w) := ns.enc T he o.input.2
  (ns, .sent t id o.external o.name w)

variable {v} in
structure _root_.Tazuna.Ir.Result.Writes (r : Result v) (answerTo : Option String) : Prop where
  answer : answerTo.isSome → r.outcome.Writes T
  event : v.event.encodes T = true
  out : ∀ o ∈ r.out, o.input.1.encodes T = true

def outLines (ns : Bind) (x : Input v) (answerTo : Option String) (r : Result v) (hr : r.Writes T answerTo) :
    Bind × List Line :=
  let t := r.state.now
  let a : Bind × List Line := match answerTo, hr.answer with
    | some to, h => let l := answerLine T ns t to r.outcome (h rfl); (l.1, [l.2])
    | none, _ => (ns, [])
  let e := writeAll (eventLine T v t hr.event) a.1 (x.shownEvents r.events) fun _ _ => trivial
  let o := writeAll (sentLine T t) e.1 r.out hr.out
  (o.1, a.2 ++ e.2 ++ o.2)

structure Run where
  state : State v
  names : Bind := {}
  requests : Nat := 0
  lines : List Line := []

def Run.finish' (run : Run v) (input : Input v) (inLine : Line) (answerTo : Option String)
    (hr : (step T v run.state input).Writes T answerTo) : Run v :=
  let r := step T v run.state input
  let o := outLines T v run.names input answerTo r hr
  { run with state := r.state, names := o.1, lines := run.lines ++ [inLine] ++ o.2 }

def stepInput (s : State v) : StepV v.records v.event v.caller → Except BadStep (Input v)
  | .command x caller input _ => do
    let some i := finIdx v.commands fun c => c.name == x.name | throw (.unlisted .command x.name)
    let some ⟨h⟩ := Ty.same x.input (v.commands.get i).input | throw (.otherType .command x.name)
    pure (.command i caller (h ▸ input))
  | .query x caller input => do
    let some i := finIdx v.queries fun q => q.name == x.name | throw (.unlisted .query x.name)
    let some ⟨h⟩ := Ty.same x.input (v.queries.get i).input | throw (.otherType .query x.name)
    pure (.query i caller (h ▸ input))
  | .wait ms => if ms < 0 then throw (.negativeWait ms) else pure (.clock (s.now + ms) none)
  | .timer m x => do
    let some j := finIdx v.machines fun m' => m'.name == m.name | throw (.unlisted .machine m.name)
    let some ⟨h⟩ := Ty.same m.key (v.machines.get j).key | throw (.otherType .machine m.name)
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
    let some i := finIdx v.subscriptions fun sub => sub.name == name && (Ty.same ty sub.event).isSome
      | throw (.unlisted .source name)
    let some ⟨h⟩ := Ty.same ty (v.subscriptions.get i).event | throw (.unlisted .source name)
    pure (.event i (h ▸ x))

inductive ScenarioStop where
  | fault (step : Nat) (f : Fault)
  | badStep (step : Nat) (why : BadStep)

instance : Inhabited ScenarioStop := ⟨.badStep 0 (.negativeWait 0)⟩

/-- A continuation is a function the spec wrote,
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

def scenarioInputs (steps : List (StepV v.records v.event v.caller)) :
    Except ScenarioStop { xs : List (Input v) // TakenRun T (State.init v) xs } :=
  (scenarioFrom T v (State.init v) 0 steps).map fun ⟨(xs, _), h⟩ => ⟨xs, h⟩

end

def header (service : String) : Wire := .obj [("trace", .num 1), ("service", .str service)]

def headerService? : Wire → Option String
  | .obj kvs => match kvs.lookup "trace", kvs.lookup "service" with
    | some (.num 1), some (.str s) => if kvs.length = 2 then some s else none
    | _, _ => none
  | _ => none

structure TraceFile where
  service : String
  lines : List Line

def TraceFile.wires (tr : TraceFile) : List Wire := header tr.service :: tr.lines.map Line.toWire

def numberFrom (m : Nat) (L : List Line) : List (Nat × Line) := (L.zipIdx m).map fun (l, j) => (j + 2, l)

def TraceFile.numbered (tr : TraceFile) : List (Nat × Line) := numberFrom 0 tr.lines

theorem TraceFile.read_wires (tr : TraceFile) :
    tr.wires = header tr.service :: tr.lines.map Line.toWire ∧ headerService? (header tr.service) = some tr.service ∧
      (tr.lines.map Line.toWire).mapM Line.ofWire = .ok tr.lines := by
  refine ⟨rfl, by simp [headerService?, header, List.lookup], ?_⟩
  induction tr.lines with
  | nil => rfl
  | cons l ls ih => simp [List.mapM_cons, Line.ofWire_toWire, ih]; rfl

end Tazuna.Trace
