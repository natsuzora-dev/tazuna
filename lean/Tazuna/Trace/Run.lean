import Tazuna.Semantics.Run
import Tazuna.Trace.Line
import Tazuna.Trace.WireThm
import Tazuna.Trace.PartialBinding

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

def PartialBinding.idName (ns : PartialBinding) (x : IdV) : Option String := ns.ids.lookup x

def PartialBinding.wire (ns : PartialBinding) (n : Nat) : PartialBinding × String :=
  match ns.wires.lookup n with
  | some w => (ns, w)
  | none => let w := s!"r{ns.wires.length + 1}"; ({ ns with wires := ns.wires ++ [(n, w)] }, w)

def PartialBinding.bindOne (ns : PartialBinding) (x : IdV) : PartialBinding :=
  match x with
  | .named _ => ns
  | .fresh .. => if ns.ids.any (·.1 == x) then ns else { ns with ids := ns.ids ++ [(x, s!"id{ns.ids.length + 1}")] }

def PartialBinding.bind (ns : PartialBinding) (xs : List IdV) : PartialBinding := xs.foldl PartialBinding.bindOne ns

theorem lookup_of_any {x : IdV} : {l : List (IdV × String)} → l.any (·.1 == x) = true → (l.lookup x).isSome
  | [], h => by simp at h
  | (a, b) :: ps, h => by
    by_cases hx : x = a
    · subst hx; simp [List.lookup]
    · have hax : (x == a) = false := by simp [hx]
      simp only [List.any_cons] at h
      simp only [List.lookup, hax]
      exact lookup_of_any (by simpa [Ne.symm hx] using h)

theorem PartialBinding.bindOne_ok {ns : PartialBinding} (x : IdV) : (ns.Ok → (ns.bindOne x).Ok) ∧
    ∀ y n, ns.idName y = some n → (ns.bindOne x).idName y = some n := by
  have keep : ∀ (q : IdV × String), ∀ y n, ns.idName y = some n → (ns.ids ++ [q]).lookup y = some n :=
    fun q y n hy => by rw [List.lookup_append]; simp [PartialBinding.idName] at hy; simp [hy]
  unfold PartialBinding.bindOne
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

theorem PartialBinding.bindOne_names {ns : PartialBinding} (a : Nat) (b : Str) : ((ns.bindOne (.fresh a b)).idName (.fresh a b)).isSome := by
  unfold PartialBinding.bindOne
  dsimp only
  split
  · exact lookup_of_any (by assumption)
  · simp [PartialBinding.idName, List.lookup_append, List.lookup]

theorem PartialBinding.bind_keeps {ns : PartialBinding} : (xs : List IdV) → ∀ {y n}, ns.idName y = some n → (ns.bind xs).idName y = some n
  | [], _, _, hy => hy
  | x :: xs, _, _, hy => PartialBinding.bind_keeps (ns := ns.bindOne x) xs ((PartialBinding.bindOne_ok x).2 _ _ hy)

theorem PartialBinding.bind_named {ns : PartialBinding} : (xs : List IdV) → ∀ a b, IdV.fresh a b ∈ xs → ((ns.bind xs).idName (.fresh a b)).isSome
  | [], _, _, h => nomatch h
  | x :: xs, a, b, h => by
    rcases List.mem_cons.1 h with he | h
    · subst he
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (PartialBinding.bindOne_names (ns := ns) a b)
      show (((ns.bindOne _).bind xs).idName _).isSome
      rw [PartialBinding.bind_keeps xs hn]; rfl
    · exact PartialBinding.bind_named (ns := ns.bindOne x) xs a b h

def PartialBinding.enc (ns : PartialBinding) {t : Ty} (he : t.encodes = true) (x : t.den0) : PartialBinding × Wire :=
  let ns := ns.bind (idsOf t x)
  (ns, (Trace.enc ns.idName t x).get (enc_isSome ns.idName t he x (PartialBinding.bind_named _)))

theorem PartialBinding.enc_wire (ns : PartialBinding) {t : Ty} (he : t.encodes = true) (x : t.den0) :
    (ns.enc he x).1 = ns.bind (idsOf t x) ∧ Trace.enc (ns.enc he x).1.idName t x = some (ns.enc he x).2 :=
  ⟨rfl, (Option.some_get _).symm⟩

def PartialBinding.responseWire (ns : PartialBinding) (o : Ty) (ho : o.encodes = true) :
    (rj : Option Ty) → (∀ j, rj = some j → j.encodes = true) → (responseTy o rj).den0 → PartialBinding × Except Wire Wire
  | some _, _, .inl (x, ()) => let (ns, w) := ns.enc ho x; (ns, .ok w)
  | some j, hj, .inr (.inl (x, ())) => let (ns, w) := ns.enc (hj j rfl) x; (ns, .error w)
  | none, _, x => let (ns, w) := ns.enc ho x; (ns, .ok w)

/-- The kind of handle a trace line names. -/
inductive LineHandle where
  | machine
  | topic
  /-- A command or query of the service, as a trace's request line names it. -/
  | request

ctor_names LineHandle

/-- The part of a trace line that holds a value of a type. -/
inductive LinePart where
  /-- A timer line's machine key. -/
  | key
  /-- A request line's caller. -/
  | caller
  /-- A request line's payload. -/
  | payload
  /-- A response line's value. -/
  | response
  /-- An event line's value. -/
  | event

ctor_names LinePart

section
variable (v : ServiceV)

def writeAll {α : Type} {p : α → Prop} (f : PartialBinding → (a : α) → p a → PartialBinding × Line) :
    PartialBinding → (as : List α) → (∀ a ∈ as, p a) → PartialBinding × List Line
  | ns, [], _ => (ns, [])
  | ns, a :: as, h =>
    let (ns, l) := f ns a (h a List.mem_cons_self)
    let (ns, ls) := writeAll f ns as fun b hb => h b (List.mem_cons_of_mem _ hb)
    (ns, l :: ls)

def _root_.Tazuna.Ir.Inadmissible.response : Inadmissible → Response
  | .callers => .invalidCaller
  | .rules rs => .invalid rs

structure _root_.Tazuna.Ir.Outcome.Writes (o : Outcome) : Prop where
  taken : o.taken = true
  resolved : ∀ w, o = .halted (.resolved w) → w.1.encodes = true
  rejected : ∀ w, o = .halted (.rejected w) → w.1.encodes = true

def responseLine (ns : PartialBinding) (to : String) : (o : Outcome) → o.Writes → PartialBinding × Line
  | .accepted, _ => (ns, .responded to .accepted)
  | .halted (.resolved ⟨_, x⟩), h =>
    let (ns, w) := ns.enc (h.resolved _ rfl) x; (ns, .responded to (.resolved w))
  | .halted (.rejected ⟨_, x⟩), h =>
    let (ns, w) := ns.enc (h.rejected _ rfl) x; (ns, .responded to (.rejected w))
  | .halted (.invalid w), _ => (ns, .responded to w.response)
  | .halted (.notEnabled _), h | .halted (.fault _), h => nomatch h.taken

def _root_.Tazuna.Ir.Input.wraps {v : ServiceV} : Input v → Bool
  | .event .. => true
  | .command .. | .query .. | .response .. | .clock .. | .timer .. => false

def _root_.Tazuna.Ir.Input.shownEvents {v : ServiceV} (x : Input v) (evs : List v.event.den0) : List v.event.den0 :=
  if x.wraps then evs.drop 1 else evs

def _root_.Tazuna.Ir.Result.writtenIds {v : ServiceV} (x : Input v) (r : Result v) : List IdV :=
  (match r.outcome with
    | .halted (.resolved ⟨t, y⟩) | .halted (.rejected ⟨t, y⟩) => Ir.idsOf t y
    | _ => []) ++ (x.shownEvents r.events).flatMap (Ir.idsOf v.event) ++
    r.out.flatMap fun o => Ir.idsOf o.payload.1 o.payload.2

def eventLine (he : v.event.encodes = true) (ns : PartialBinding) (ev : v.event.den0) (_ : True) : PartialBinding × Line :=
  let (ns, w) := ns.enc he ev
  (ns, .applied w)

def sentLine (ns : PartialBinding) (o : OutLine) (he : o.payload.1.encodes = true) : PartialBinding × Line :=
  let (ns, id) := ns.wire o.id
  let (ns, w) := ns.enc he o.payload.2
  (ns, .sent id o.external o.name w)

variable {v} in
structure _root_.Tazuna.Ir.Result.Writes (r : Result v) (responseTo : Option String) : Prop where
  response : responseTo.isSome → r.outcome.Writes
  event : v.event.encodes = true
  out : ∀ o ∈ r.out, o.payload.1.encodes = true

def outLines (ns : PartialBinding) (x : Input v) (responseTo : Option String) (r : Result v) (hr : r.Writes responseTo) :
    PartialBinding × List Line :=
  let a : PartialBinding × List Line := match responseTo, hr.response with
    | some to, h => let l := responseLine ns to r.outcome (h rfl); (l.1, [l.2])
    | none, _ => (ns, [])
  let e := writeAll (eventLine v hr.event) a.1 (x.shownEvents r.events) fun _ _ => trivial
  let o := writeAll sentLine e.1 r.out hr.out
  (o.1, a.2 ++ e.2 ++ o.2)

theorem _root_.Tazuna.Trace.PartialBinding.enc_canonical (ns : PartialBinding) {t : Ty} (he : t.encodes = true) (x : t.den0) :
    (ns.enc he x).2.Canonical :=
  Tazuna.Trace.enc_canonical _ t x _ (ns.enc_wire he x).2

theorem writeAll_canonical {α : Type} {p : α → Prop} {f : PartialBinding → (a : α) → p a → PartialBinding × Line}
    (hf : ∀ ns a h, ∀ w ∈ (f ns a h).2.payloads, w.Canonical) :
    ∀ ns (as : List α) (h : ∀ a ∈ as, p a), ∀ l ∈ (writeAll f ns as h).2, ∀ w ∈ l.payloads, w.Canonical
  | _, [], _ => by simp [writeAll]
  | ns, a :: as, h => by
    intro l hl
    simp only [writeAll, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hf _ _ _
    · exact writeAll_canonical hf _ as _ l hl

theorem responseLine_canonical (ns : PartialBinding) (to : String) (o : Outcome) (h : o.Writes) :
    ∀ w ∈ (responseLine ns to o h).2.payloads, w.Canonical := by
  unfold responseLine
  split
  · simp [Line.payloads]
  · simp [Line.payloads, PartialBinding.enc_canonical]
  · simp [Line.payloads, PartialBinding.enc_canonical]
  · rename_i w _; cases w <;> simp [Line.payloads, Ir.Inadmissible.response]
  · rename_i hw; exact nomatch hw.taken
  · rename_i hw; exact nomatch hw.taken

/-- The out lines a step writes hold canonical values, as `enc` writes them. -/
theorem outLines_canonical (ns : PartialBinding) (x : Input v) (responseTo : Option String) (r : Result v) (hr : r.Writes responseTo) :
    ∀ l ∈ (outLines v ns x responseTo r hr).2, ∀ w ∈ l.payloads, w.Canonical := by
  intro l hl
  simp only [outLines, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · split at hl
    · simp only [List.mem_singleton] at hl
      subst hl
      exact responseLine_canonical _ _ _ _
    · simp at hl
  · exact writeAll_canonical (fun _ _ _ => by simp [eventLine, Line.payloads, PartialBinding.enc_canonical]) _ _ _ l hl
  · exact writeAll_canonical (fun _ _ _ => by simp [sentLine, Line.payloads, PartialBinding.enc_canonical]) _ _ _ l hl

structure Recording where
  state : State v
  names : PartialBinding := {}
  requests : Nat := 0
  lines : List Line := []

def Recording.finish' [Runnable v] (run : Recording v) (input : Input v) (inLine : Line) (responseTo : Option String)
    (hr : (step v run.state input).Writes responseTo) : Recording v :=
  let r := step v run.state input
  let o := outLines v run.names input responseTo r hr
  { run with state := r.state, names := o.1, lines := run.lines ++ [inLine] ++ o.2 }

theorem TakenRun.append [Runnable v] : ∀ (s : State v) (xs ys : List (Input v)), TakenRun s xs → TakenRun (run v s xs).1 ys →
    TakenRun s (xs ++ ys)
  | _, [], _, _, h => h
  | _, _ :: xs, ys, ⟨hx, hxs⟩, h => ⟨hx, TakenRun.append _ xs ys hxs (by simpa [run] using h)⟩

end

/-- The trace format's number. Recorders and committed traces outlive a release, so it moves only when a trace of
this format would no longer read as before. -/
def formatVersion : Nat := 1

def header (service : String) : Wire := .obj [("format", .num formatVersion), ("service", .str service)]

def headerService? : Wire → Option String
  | .obj kvs => match kvs.lookup "format", kvs.lookup "service" with
    | some (.num n), some (.str s) => if n = formatVersion ∧ kvs.length = 2 then some s else none
    | _, _ => none
  | _ => none

/-- The number a first line names when it is the header of another trace format. -/
def otherFormat? : Wire → Option Int
  | .obj kvs => match kvs.lookup "format" with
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
