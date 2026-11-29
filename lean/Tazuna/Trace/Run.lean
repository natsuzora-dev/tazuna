import Tazuna.Semantics.Valid
import Tazuna.Trace.Line

/-! Running a scenario: each step becomes one input line, the step runs, and its outputs become out lines. The trace
names fresh ids `id1`, `id2`, ... and the requests the service sends `r1`, `r2`, ... in the order they first appear,
so a snapshot shows what a reader can compare, not the engine's numbering. A scenario never names an id by text: a command step hands the steps after it the source its
new ids came from. -/

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

/-- The names a trace gives ids, one to one, each from its first appearance: an id from outside the service is called
by its own name, and a fresh id by the next `idK` that no other id is called and that is not `avoid`ed. The writer of
a run avoids every outside id's name its inputs hold before it starts (`traceOf`), so a fresh id's name never meets
an outside id the run names later (`Names.bind_ok`). -/
structure Names where
  ids : List (IdV × String) := []
  next : Nat := 1
  wires : List (Nat × String) := []
  avoid : List String := []

def Names.name (ns : Names) (x : IdV) : Option String := ns.ids.lookup x

def Names.taken (ns : Names) (s : String) : Bool := ns.ids.any (·.2 == s)

/-- Whether a fresh id may take the name: no id has it and it is not avoided. -/
def Names.free (ns : Names) (s : String) : Bool := !ns.taken s && !ns.avoid.contains s

/-- The name of the service's request with wire id `n`: `rK` for the `K`-th request the trace names. -/
def Names.wire (ns : Names) (n : Nat) : Names × String :=
  match ns.wires.lookup n with
  | some w => (ns, w)
  | none => let w := s!"r{ns.wires.length + 1}"; ({ ns with wires := ns.wires ++ [(n, w)] }, w)

/-- A name longer than every name taken or avoided, so free. -/
def Names.long (ns : Names) : String :=
  String.ofList (List.replicate ((ns.ids.map (·.2.length) ++ ns.avoid.map (·.length)).sum + 1) '0')

theorem le_sum_of_mem : {l : List Nat} → {a : Nat} → a ∈ l → a ≤ l.sum
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ h => by have := le_sum_of_mem h; simp; omega

theorem Names.free_long (ns : Names) : ns.free ns.long = true := by
  have hlen : ∀ s ∈ ns.ids.map (·.2) ++ ns.avoid, s ≠ ns.long := fun s hs he => by
    have h1 : s.length ∈ ns.ids.map (·.2.length) ++ ns.avoid.map (·.length) := by
      simp only [List.mem_append, List.mem_map] at hs ⊢
      rcases hs with ⟨p, hp, rfl⟩ | hs
      · exact .inl ⟨p, hp, rfl⟩
      · exact .inr ⟨s, hs, rfl⟩
    have h2 := le_sum_of_mem h1
    rw [he] at h2
    simp [Names.long] at h2
    omega
  simp only [Names.free, Names.taken, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  refine ⟨fun p hp he => hlen p.2 (List.mem_append_left _ (List.mem_map_of_mem hp)) he, ?_⟩
  cases h : ns.avoid.contains ns.long
  · rfl
  · exact absurd rfl (hlen _ (List.mem_append_right _ (List.elem_iff.1 h)))

-- Of the `ids.length + avoid.length + 1` candidates at most `ids.length + avoid.length` are taken or avoided, so
-- `long` stands in only where that count fails; it is free either way.
set_option linter.tazuna.silentDefault false in
/-- The name of the next fresh id, free by construction, and the counter after it: the first free `idK` from `next`
on. -/
def Names.freshName (ns : Names) : { s : String // ns.free s = true } × Nat :=
  match h : (List.range (ns.ids.length + ns.avoid.length + 1)).find? fun j => ns.free s!"id{ns.next + j}" with
  | some k => (⟨s!"id{ns.next + k}", by simpa using List.find?_some h⟩, ns.next + k + 1)
  | none => (⟨ns.long, ns.free_long⟩, ns.next)

/-- The names with the id `x` named, unless it has a name. An outside id whose name another id has stays unnamed, so a
value holding it has no wire form; a run's writer avoids every outside name of its inputs, so this never happens to
them (`Names.bind_ok`). -/
def Names.bindOne (ns : Names) (x : IdV) : Names :=
  if ns.ids.any (·.1 == x) then ns else match x with
    | .named s => if ns.taken s.1 then ns else { ns with ids := ns.ids ++ [(x, s.1)] }
    | .fresh .. => { ns with ids := ns.ids ++ [(x, ns.freshName.1.1)], next := ns.freshName.2 }

def Names.bind (ns : Names) (xs : List IdV) : Names := xs.foldl Names.bindOne ns

/-- What the names keep: an id named by an avoided name is the outside id of that name, an outside id is named by its
own name, and no two ids share a name. -/
structure Names.Ok (ns : Names) : Prop where
  avoided : ∀ p ∈ ns.ids, ns.avoid.contains p.2 = true → ∃ s : Str, p.1 = .named s ∧ s.1 = p.2
  named : ∀ s n, (IdV.named s, n) ∈ ns.ids → n = s.1
  nodup : (ns.ids.map (·.2)).Nodup

theorem Names.ok_avoid (avoid : List String) : ({ avoid } : Names).Ok :=
  ⟨nofun, nofun, .nil⟩

theorem lookup_of_any {x : IdV} : {l : List (IdV × String)} → l.any (·.1 == x) = true → (l.lookup x).isSome
  | [], h => by simp at h
  | (a, b) :: ps, h => by
    by_cases hx : x = a
    · subst hx; simp [List.lookup]
    · have hax : (x == a) = false := by simp [hx]
      simp only [List.any_cons] at h
      simp only [List.lookup, hax]
      exact lookup_of_any (by simpa [Ne.symm hx] using h)

theorem Names.not_taken {ns : Names} {s : String} (h : ns.taken s = false) : ∀ p ∈ ns.ids, p.2 ≠ s := by
  intro p hp he
  have : ns.taken s = true := List.any_eq_true.2 ⟨p, hp, by simp [he]⟩
  rw [h] at this; cases this

theorem Names.bindOne_ok {ns : Names} (h : ns.Ok) (x : IdV) : (ns.bindOne x).Ok ∧ (ns.bindOne x).avoid = ns.avoid ∧
    ∀ y n, ns.name y = some n → (ns.bindOne x).name y = some n := by
  have keep : ∀ (q : IdV × String), ∀ y n, ns.name y = some n → (ns.ids ++ [q]).lookup y = some n :=
    fun q y n hy => by rw [List.lookup_append]; simp [Names.name] at hy; simp [hy]
  unfold Names.bindOne
  split
  · exact ⟨h, rfl, fun _ _ hy => hy⟩
  · rename_i hx
    match x with
    | .named s =>
      dsimp only
      split
      · exact ⟨h, rfl, fun _ _ hy => hy⟩
      · rename_i ht
        refine ⟨⟨fun p hp ha => ?_, fun s' n hp => ?_, ?_⟩, rfl, keep _⟩
        · rcases List.mem_append.1 hp with hp | hp
          · exact h.avoided p hp ha
          · simp at hp; subst hp; exact ⟨s, rfl, rfl⟩
        · rcases List.mem_append.1 hp with hp | hp
          · exact h.named s' n hp
          · simp at hp; obtain ⟨rfl, rfl⟩ := hp; rfl
        · simp only [List.map_append, List.map_cons, List.map_nil]
          refine List.nodup_append.2 ⟨h.nodup, List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩, fun a ha b hb => ?_⟩
          simp at hb; subst hb
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
          exact Names.not_taken (by simpa using ht) p hp
    | .fresh a b =>
      dsimp only
      have hf := ns.freshName.1.2
      simp only [Names.free, Bool.and_eq_true, Bool.not_eq_true'] at hf
      refine ⟨⟨fun p hp ha => ?_, fun s' n hp => ?_, ?_⟩, rfl, keep _⟩
      · rcases List.mem_append.1 hp with hp | hp
        · exact h.avoided p hp ha
        · simp at hp; subst hp; simp_all
      · rcases List.mem_append.1 hp with hp | hp
        · exact h.named s' n hp
        · simp at hp
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨h.nodup, List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩, fun a ha b hb => ?_⟩
        simp at hb; subst hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        exact Names.not_taken hf.1 p hp

theorem Names.bindOne_names {ns : Names} (h : ns.Ok) {x : IdV} (hx : ∀ s, x = .named s → ns.avoid.contains s.1 = true) :
    ((ns.bindOne x).name x).isSome := by
  unfold Names.bindOne
  split
  · exact lookup_of_any (by assumption)
  · rename_i hn
    match x with
    | .named s =>
      dsimp only
      have ht : ns.taken s.1 = false := by
        simp only [Names.taken, List.any_eq_false, beq_iff_eq]
        intro p hp he
        obtain ⟨s', hp', hs'⟩ := h.avoided p hp (by rw [he]; exact hx s rfl)
        have : s' = s := Subtype.ext (hs'.trans he)
        subst this
        apply hn
        exact List.any_eq_true.2 ⟨p, hp, by simp [hp']⟩
      simp only [ht]
      simp [Names.name, List.lookup_append, List.lookup]
    | .fresh a b =>
      dsimp only
      simp [Names.name, List.lookup_append, List.lookup]

/-- The names of a trace never fail an id and never mix fresh ids with outside ones: binding ids whose outside names
are all avoided keeps `Names.Ok` and names each of them, every fresh id by a name no avoided name is (so by none the
run's outside ids carry) and every outside id by its own name, no two alike; ids named before keep their names. -/
theorem Names.bind_ok {ns : Names} (h : ns.Ok) :
    (xs : List IdV) → (∀ s, .named s ∈ xs → ns.avoid.contains s.1 = true) →
    (ns.bind xs).Ok ∧ (ns.bind xs).avoid = ns.avoid ∧ (∀ y n, ns.name y = some n → (ns.bind xs).name y = some n) ∧
      ∀ x ∈ xs, ((ns.bind xs).name x).isSome
  | [], _ => ⟨h, rfl, fun _ _ hy => hy, nofun⟩
  | x :: xs, hx => by
    obtain ⟨h1, ha1, hk1⟩ := Names.bindOne_ok h x
    have hn1 := Names.bindOne_names h (x := x) fun s hs => hx s (by rw [hs]; exact List.mem_cons_self)
    obtain ⟨h2, ha2, hk2, hn2⟩ := Names.bind_ok h1 xs fun s hs => ha1 ▸ hx s (List.mem_cons_of_mem _ hs)
    refine ⟨h2, ha2.trans ha1, fun y n hy => hk2 y n (hk1 y n hy), fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hn1
      show (((ns.bindOne _).bind xs).name _).isSome
      rw [hk2 _ n hn]; rfl
    · exact hn2 y hy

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
  /-- The spec faulted at step `step`; `lines` are the trace's lines up to that step's in lines, which no out line
  follows. -/
  | fault (step : Nat) (f : Fault) (lines : List Line)
  /-- Step `step` cannot run (`BadStep`). -/
  | badStep (step : Nat) (why : BadStep)
  /-- Step `step` reached a state the engine's facts rule out (a value with no wire form in a checked spec, an answer
  to a request no longer pending): an engine bug. -/
  | internal (step : Nat) (message : String)

def _root_.Tazuna.Ir.Sender.matches : Sender → Sender → Bool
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
  | .answered ⟨ty, x⟩ => let (ns, w) := ns.enc T ty x; (ns, w.map fun w => .answered t to (.answered w))
  | .rejected ⟨ty, x⟩ => let (ns, w) := ns.enc T ty x; (ns, w.map fun w => .answered t to (.rejected w))
  | .invalid w => (ns, some (.answered t to w.answer))
  | .refused _ | .fault _ => (ns, none)

/-- An applied event's line at time `t`. -/
def eventLine (t : Int) (ns : Names) (ev : v.event.den0) : Names × Option Line :=
  let (ns, w) := ns.enc T v.event ev
  (ns, w.map (.applied t))

/-- A sent request's line at time `t`, its wire id named. -/
def sentLine (t : Int) (ns : Names) (o : OutLine) : Names × Option Line :=
  let (ns, id) := ns.wire o.id
  let (ns, w) := ns.enc T o.input.1 o.input.2
  (ns, w.map (.sent t id o.external o.name))

/-- The out lines of one step's result: the answer to a request (named by `answerTo`), each event applied, each
request sent. -/
def outLines (ns : Names) (answerTo : Option String) (r : Result v) : Names × Option (List Line) :=
  let t := r.state.now
  let a : Names × Option (List Line) := match answerTo with
    | some to => let (ns, l) := answerLine T ns t to r.outcome; (ns, l.map ([·]))
    | none => (ns, some [])
  match a with
  | (ns, none) => (ns, none)
  | (ns, some a) => match writeAll (eventLine T v t) ns r.events with
    | (ns, none) => (ns, none)
    | (ns, some evs) => let o := writeAll (sentLine T t) ns r.out; (o.1, o.2.map (a ++ evs ++ ·))

/-- What runs a scenario step needs between steps. -/
structure Run where
  state : State v
  names : Names := {}
  requests : Nat := 0
  lines : List Line := []

/-- Runs the input and appends its in lines and out lines. -/
def Run.finish' (run : Run v) (input : Input v) (inLines : List Line) (answerTo : Option String) (k : Nat) :
    Except Stop (Run v) := do
  let r := step T v run.state input
  match r.outcome with
  | .fault f => throw (.fault k f (run.lines ++ inLines))
  | .refused w => throw (.badStep k (.refused w))
  | _ => pure ()
  let (ns, outs) := outLines T v run.names answerTo r
  let some outs := outs | throw (.internal k "an output has no wire form")
  pure { run with state := r.state, names := ns, lines := run.lines ++ inLines ++ outs }

/-- One input, written as its in line, run, and its out lines: what scenarios and the traces explore and search write share, so the two
cannot write an input differently. A request's id is the count of requests so far; an answer names the request by the
name the trace gave its wire id. -/
def Run.input (run : Run v) (k : Nat) : Input v → Except Stop (Run v)
  | .command i caller input => request (v.commands.get i).name (.command i caller input) caller ⟨_, input⟩
  | .query i caller input => request (v.queries.get i).name (.query i caller input) caller ⟨_, input⟩
  | .answer to ⟨ty, value⟩ => do
    let some p := run.state.pending.find? (·.id == to) | throw (.internal k s!"no pending request has wire id {to}")
    let some ⟨h⟩ := Ty.same ty (answerTy p.request.output p.request.rejection)
      | throw (.internal k s!"the answer's type is not the type of answers to {p.external}.{p.request.name}")
    let (ns, w) := run.names.wire p.id
    let (ns, a) := ns.answerWire T p.request.output p.request.rejection (h ▸ value)
    let some a := a | throw (.internal k "the answer has no wire form")
    { run with names := ns }.finish' T v (.answer to ⟨ty, value⟩) [.answer run.state.now w a] none k
  | .event i value => do
    let sub := v.subscribes.get i
    let (ns, w) := run.names.enc T sub.event value
    let some w := w | throw (.internal k "the event has no wire form")
    { run with names := ns }.finish' T v (.event i value) [.event run.state.now sub.source sub.name w] none k
  | .clock t none => run.finish' T v (.clock t none) [.clock t none] none k
  | .clock t (some tm) => do
    let m := v.machines.get tm.machine
    let (ns, w) := run.names.enc T m.key tm.key
    let some w := w | throw (.internal k "the timer's key has no wire form")
    { run with names := ns }.finish' T v (.clock t (some tm)) [.clock t (some (m.name, w))] none k
where
  request (name : String) (input : Input v) (caller : v.caller.den0) (value : WireVal) : Except Stop (Run v) := do
    let id := toString (run.requests + 1)
    let (ns, c) := run.names.enc T v.caller caller
    let (ns, i) := ns.enc T value.1 value.2
    let (some c, some i) := (c, i) | throw (.internal k "the request has no wire form")
    { run with names := ns, requests := run.requests + 1 }.finish' T v input
      [.request run.state.now id name c i] (some id) k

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
  | .timer name ⟨ty, x⟩ => do
    let some j := finIdx v.machines fun m => m.name == name | throw (.unlisted "machine" name)
    let some ⟨h⟩ := Ty.same ty (v.machines.get j).key | throw (.otherType "machine" name)
    pure (.clock s.now (some ⟨j, h ▸ x⟩))
  | .answer name input output rejection snd w => do
    let same (a b : Ty) := (Ty.same a b).isSome
    let ps := s.pending.filter fun p =>
      p.request.name == name && same p.request.input input && same p.request.output output &&
        (match p.request.rejection, rejection with
          | some a, some b => same a b
          | none, none => true
          | _, _ => false) && p.sender.matches snd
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
    | .fault f => throw (.fault (k + 1) f)
    | .refused w => throw (.badStep (k + 1) (.refused w))
    | .accepted | .answered _ | .rejected _ | .invalid _ =>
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

/-- The header line of a trace of `service`. -/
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

/-- The lines, each with its line number in the trace's file, where the header is line 1: as verify numbers them. -/
def TraceFile.numbered (tr : TraceFile) : List (Nat × Line) := tr.lines.zipIdx.map fun (l, k) => (k + 2, l)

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

/-- The names of the outside ids the run from `s` on the inputs writes: those its inputs carry and those its steps
show. -/
def outsideNames (T : List TypeDecl) {v : ServiceV} (s : State v) (xs : List (Input v)) : List String :=
  (xs.flatMap (·.ids T) ++ (run T v s xs).2.flatMap (·.shownIds T)).filterMap fun
    | .named s => some s.1
    | .fresh .. => none

/-- The trace of a run of the inputs from the initial state: what explore and search write, in the format of snapshots, or why
a step stopped. Its names avoid every outside id's name the run writes, so a fresh id is never called like an outside
id the run names later (`Names.bind_ok`). -/
def traceOf (T : List TypeDecl) (v : ServiceV) (xs : List (Input v)) : Except Stop TraceFile := do
  let (run, _) ← xs.foldlM (fun (run, k) x => do pure (← run.input T v (k + 1) x, k + 1))
    (({ state := State.init v, names := { avoid := outsideNames T (State.init v) xs } } : Run v), 0)
  pure ⟨v.name, run.lines⟩

end Tazuna.Trace
