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

def Bind.enc (ns : Bind) {t : Ty} (he : t.encodes = true) (x : t.den0) : Bind × Wire :=
  let ns := ns.bind (idsOf t x)
  (ns, (Trace.enc ns.idName t x).get (enc_isSome ns.idName t he x (Bind.bind_named _)))

theorem Bind.enc_wire (ns : Bind) {t : Ty} (he : t.encodes = true) (x : t.den0) :
    (ns.enc he x).1 = ns.bind (idsOf t x) ∧ Trace.enc (ns.enc he x).1.idName t x = some (ns.enc he x).2 :=
  ⟨rfl, (Option.some_get _).symm⟩

def Bind.answerWire (ns : Bind) (o : Ty) (ho : o.encodes = true) :
    (rj : Option Ty) → (∀ j, rj = some j → j.encodes = true) → (answerTy o rj).den0 → Bind × Except Wire Wire
  | some _, _, .inl (x, ()) => let (ns, w) := ns.enc ho x; (ns, .ok w)
  | some j, hj, .inr (.inl (x, ())) => let (ns, w) := ns.enc (hj j rfl) x; (ns, .error w)
  | none, _, x => let (ns, w) := ns.enc ho x; (ns, .ok w)

/-- The kind of handle a trace line names. -/
inductive LineHandle where
  | machine
  | source
  /-- A command or query of the service, as a trace's request line names it. -/
  | request

ctor_names LineHandle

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

/-- Why a step a scenario names is not enabled: the semantics' reasons but `unmatched`, since a scenario names the
request each answer answers, so an answer no pending request matches is `pendingMatches`. -/
inductive Refusal where
  | answerBreaks
  | clockBackwards
  | timerNotDue
  | timerLate

/-- The scenario's reason for the semantics' one; none for `unmatched`. -/
def _root_.Tazuna.Ir.NotEnabled.refusal : NotEnabled → Option Refusal
  | .unmatched => none
  | .answerBreaks => some .answerBreaks
  | .clockBackwards => some .clockBackwards
  | .timerNotDue => some .timerNotDue
  | .timerLate => some .timerLate

inductive BadStep where
  | unlisted (what : StepHandle) (name : String)
  | otherType (what : StepHandle) (name : String)
  | pendingMatches (name : String) (count : Nat)
  | notEnabled (why : Refusal)
  | unshownId

def _root_.Tazuna.Ir.Requester.matches : Requester → Requester → Bool
  | .machine n ⟨t, k⟩, .machine n' ⟨t', k'⟩ =>
    n == n' && match Ty.same t t' with
      | some ⟨h⟩ => (Ty.semWith Dsl.base t').2 (h ▸ k) k'
      | none => false
  | .reaction n, .reaction n' => n == n'
  | _, _ => false

section
variable (v : ServiceV)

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

structure _root_.Tazuna.Ir.Outcome.Writes (o : Outcome) : Prop where
  taken : o.taken = true
  answered : ∀ w, o = .halted (.answered w) → w.1.encodes = true
  rejected : ∀ w, o = .halted (.rejected w) → w.1.encodes = true

def answerLine (ns : Bind) (t : Int) (to : String) : (o : Outcome) → o.Writes → Bind × Line
  | .accepted, _ => (ns, .answered t to .accepted)
  | .halted (.answered ⟨_, x⟩), h =>
    let (ns, w) := ns.enc (h.answered _ rfl) x; (ns, .answered t to (.answered w))
  | .halted (.rejected ⟨_, x⟩), h =>
    let (ns, w) := ns.enc (h.rejected _ rfl) x; (ns, .answered t to (.rejected w))
  | .halted (.invalid w), _ => (ns, .answered t to w.answer)
  | .halted (.notEnabled _), h | .halted (.fault _), h => nomatch h.taken

def _root_.Tazuna.Ir.Input.wraps {v : ServiceV} : Input v → Bool
  | .event .. => true
  | .command .. | .query .. | .answer .. | .clock .. => false

def _root_.Tazuna.Ir.Input.shownEvents {v : ServiceV} (x : Input v) (evs : List v.event.den0) : List v.event.den0 :=
  if x.wraps then evs.drop 1 else evs

def _root_.Tazuna.Ir.Result.writtenIds {v : ServiceV} (x : Input v) (r : Result v) : List IdV :=
  (match r.outcome with
    | .halted (.answered ⟨t, y⟩) | .halted (.rejected ⟨t, y⟩) => Ir.idsOf t y
    | _ => []) ++ (x.shownEvents r.events).flatMap (Ir.idsOf v.event) ++
    r.out.flatMap fun o => Ir.idsOf o.input.1 o.input.2

def eventLine (t : Int) (he : v.event.encodes = true) (ns : Bind) (ev : v.event.den0) (_ : True) : Bind × Line :=
  let (ns, w) := ns.enc he ev
  (ns, .applied t w)

def sentLine (t : Int) (ns : Bind) (o : OutLine) (he : o.input.1.encodes = true) : Bind × Line :=
  let (ns, id) := ns.wire o.id
  let (ns, w) := ns.enc he o.input.2
  (ns, .sent t id o.external o.name w)

variable {v} in
structure _root_.Tazuna.Ir.Result.Writes (r : Result v) (answerTo : Option String) : Prop where
  answer : answerTo.isSome → r.outcome.Writes
  event : v.event.encodes = true
  out : ∀ o ∈ r.out, o.input.1.encodes = true

def outLines (ns : Bind) (x : Input v) (answerTo : Option String) (r : Result v) (hr : r.Writes answerTo) :
    Bind × List Line :=
  let t := r.state.now
  let a : Bind × List Line := match answerTo, hr.answer with
    | some to, h => let l := answerLine ns t to r.outcome (h rfl); (l.1, [l.2])
    | none, _ => (ns, [])
  let e := writeAll (eventLine v t hr.event) a.1 (x.shownEvents r.events) fun _ _ => trivial
  let o := writeAll (sentLine t) e.1 r.out hr.out
  (o.1, a.2 ++ e.2 ++ o.2)

theorem _root_.Tazuna.Trace.Bind.enc_canonical (ns : Bind) {t : Ty} (he : t.encodes = true) (x : t.den0) :
    (ns.enc he x).2.Canonical :=
  Tazuna.Trace.enc_canonical _ t x _ (ns.enc_wire he x).2

theorem writeAll_canonical {α : Type} {p : α → Prop} {f : Bind → (a : α) → p a → Bind × Line}
    (hf : ∀ ns a h, ∀ w ∈ (f ns a h).2.payloads, w.Canonical) :
    ∀ ns (as : List α) (h : ∀ a ∈ as, p a), ∀ l ∈ (writeAll f ns as h).2, ∀ w ∈ l.payloads, w.Canonical
  | _, [], _ => by simp [writeAll]
  | ns, a :: as, h => by
    intro l hl
    simp only [writeAll, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hf _ _ _
    · exact writeAll_canonical hf _ as _ l hl

theorem answerLine_canonical (ns : Bind) (t : Int) (to : String) (o : Outcome) (h : o.Writes) :
    ∀ w ∈ (answerLine ns t to o h).2.payloads, w.Canonical := by
  unfold answerLine
  split
  · simp [Line.payloads]
  · simp [Line.payloads, Bind.enc_canonical]
  · simp [Line.payloads, Bind.enc_canonical]
  · rename_i w _; cases w <;> simp [Line.payloads, Ir.Inadmissible.answer]
  · rename_i hw; exact nomatch hw.taken
  · rename_i hw; exact nomatch hw.taken

/-- The out lines a step writes hold canonical values, as `enc` writes them. -/
theorem outLines_canonical (ns : Bind) (x : Input v) (answerTo : Option String) (r : Result v) (hr : r.Writes answerTo) :
    ∀ l ∈ (outLines v ns x answerTo r hr).2, ∀ w ∈ l.payloads, w.Canonical := by
  intro l hl
  simp only [outLines, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · split at hl
    · simp only [List.mem_singleton] at hl
      subst hl
      exact answerLine_canonical _ _ _ _ _
    · simp at hl
  · exact writeAll_canonical (fun _ _ _ => by simp [eventLine, Line.payloads, Bind.enc_canonical]) _ _ _ l hl
  · exact writeAll_canonical (fun _ _ _ => by simp [sentLine, Line.payloads, Bind.enc_canonical]) _ _ _ l hl

structure Run where
  state : State v
  names : Bind := {}
  requests : Nat := 0
  lines : List Line := []

def Run.finish' [Runnable v] (run : Run v) (input : Input v) (inLine : Line) (answerTo : Option String)
    (hr : (step v run.state input).Writes answerTo) : Run v :=
  let r := step v run.state input
  let o := outLines v run.names input answerTo r hr
  { run with state := r.state, names := o.1, lines := run.lines ++ [inLine] ++ o.2 }

/-- The input a scenario step is in the state `s`, by the step's resolution against the service, which check reads
too (`ServiceV.resolveStep`): the state decides the time a wait ends at and the pending request an answer answers. -/
def stepInput (s : State v) (st : StepV v.records v.event v.caller) : Except BadStep (Input v) :=
  match v.resolveStep st with
  | .error (.unlisted what name) => throw (.unlisted what name)
  | .error (.otherType what name) => throw (.otherType what name)
  | .ok (.command i caller input) => pure (.command i caller input)
  | .ok (.query i caller input) => pure (.query i caller input)
  | .ok (.wait ms) => pure (.clock (s.now + ms) none)
  | .ok (.timer j key) => pure (.clock s.now (some ⟨j, key⟩))
  | .ok (.answer name input output rejection snd w) => do
    let same (a b : Ty) := (Ty.same a b).isSome
    let ps := s.pending.filter fun p =>
      p.request.name == name && same p.request.input input && same p.request.output output &&
        (match p.request.rejection, rejection with
          | some a, some b => same a b
          | none, none => true
          | _, _ => false) && p.requester.matches snd
    let [p] := ps | throw (.pendingMatches name ps.length)
    pure (.answer p.id w)
  | .ok (.event i x) => pure (.event i x)

inductive ScenarioStop where
  | fault (step : Nat) (f : Fault)
  | badStep (step : Nat) (why : BadStep)
  /-- The semantics found no pending request for an answer the step matched to exactly one: a bug in tazuna. -/
  | unmatched (step : Nat)

/-- Where a scenario stopped, with the inputs of the steps before it and of the stopping step itself where it has one,
so an unshown id among them, which no step can process, is reported first. -/
structure Stopped where
  stop : ScenarioStop
  inputs : List (Input v)

def Stopped.after (xs : List (Input v)) (e : Stopped v) : Stopped v := { e with inputs := xs ++ e.inputs }

theorem TakenRun.append [Runnable v] : ∀ (s : State v) (xs ys : List (Input v)), TakenRun s xs → TakenRun (run v s xs).1 ys →
    TakenRun s (xs ++ ys)
  | _, [], _, _, h => h
  | _, _ :: xs, ys, ⟨hx, hxs⟩, h => ⟨hx, TakenRun.append _ xs ys hxs (by simpa [run] using h)⟩

mutual
def scenarioFrom [Runnable v] (s : State v) (k : Nat) :
    List (StepV v.records v.event v.caller) → Except (Stopped v) { r : List (Input v) × Nat // TakenRun s r.1 }
  | [] => pure ⟨([], k), trivial⟩
  | st :: rest => do
    let x ← (stepInput v s st).mapError fun w => ⟨.badStep (k + 1) w, []⟩
    let r := step v s x
    match hr : r.outcome with
    | .halted (.fault f) => throw ⟨.fault (k + 1) f, [x]⟩
    | .halted (.notEnabled w) => throw ⟨match w.refusal with
      | some r => .badStep (k + 1) (.notEnabled r)
      | none => .unmatched (k + 1), [x]⟩
    | .accepted | .halted (.answered _) | .halted (.rejected _) | .halted (.invalid _) =>
      have hx : r.outcome.taken = true := by rw [hr]; rfl
      let ⟨(ys, k1), hys⟩ ← (scenarioNext r.state (k + 1) s.fresh st).mapError (Stopped.after v [x])
      let ⟨(zs, k2), hzs⟩ ← (scenarioFrom (run v r.state ys).1 k1 rest).mapError (Stopped.after v (x :: ys))
      pure ⟨(x :: (ys ++ zs), k2), ⟨hx, TakenRun.append v _ ys zs hys hzs⟩⟩
/-- The inputs a command step's continuation adds, given the fresh-id counter the command read; other steps add none. -/
def scenarioNext [Runnable v] (s : State v) (k fresh : Nat) :
    StepV v.records v.event v.caller → Except (Stopped v) { r : List (Input v) × Nat // TakenRun s r.1 }
  | .command _ _ _ next _ => scenarioFrom s k (next fresh)
  | _ => pure ⟨([], k), trivial⟩
end

def scenarioInputs [Runnable v] (steps : List (StepV v.records v.event v.caller)) :
    Except (Stopped v) { xs : List (Input v) // TakenRun (State.init v) xs } :=
  (scenarioFrom v (State.init v) 0 steps).map fun ⟨(xs, _), h⟩ => ⟨xs, h⟩

end

/-- The trace format's number. Recorders and committed traces outlive a release, so it moves only when a trace of
this format would no longer read as before. -/
def formatVersion : Nat := 1

def header (service : String) : Wire := .obj [("service", .str service), ("trace", .num formatVersion)]

def headerService? : Wire → Option String
  | .obj kvs => match kvs.lookup "trace", kvs.lookup "service" with
    | some (.num n), some (.str s) => if n = formatVersion ∧ kvs.length = 2 then some s else none
    | _, _ => none
  | _ => none

/-- The number a first line names when it is the header of another trace format. -/
def otherFormat? : Wire → Option Int
  | .obj kvs => match kvs.lookup "trace" with
    | some (.num n) => if n = formatVersion then none else some n
    | _ => none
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
