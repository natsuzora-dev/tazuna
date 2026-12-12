import Tazuna.Semantics.Run
import Tazuna.Trace.Line
import Tazuna.Trace.WireThm
import Tazuna.Trace.PartialBinding

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

def PartialBinding.idName (b : PartialBinding) (x : IdV) : Option String := b.ids.lookup x

def PartialBinding.wire (b : PartialBinding) (n : Nat) : PartialBinding × String :=
  match b.wires.lookup n with
  | some w => (b, w)
  | none => let w := s!"r{b.wires.length + 1}"; ({ b with wires := b.wires ++ [(n, w)] }, w)

def PartialBinding.bindOne (b : PartialBinding) (x : IdV) : PartialBinding :=
  match x with
  | .named _ => b
  | .fresh .. => if b.ids.any (·.1 == x) then b else { b with ids := b.ids ++ [(x, s!"id{b.ids.length + 1}")] }

def PartialBinding.bind (b : PartialBinding) (xs : List IdV) : PartialBinding := xs.foldl PartialBinding.bindOne b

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

theorem PartialBinding.bind_keeps {b : PartialBinding} : (xs : List IdV) → ∀ {y n}, b.idName y = some n → (b.bind xs).idName y = some n
  | [], _, _, hy => hy
  | x :: xs, _, _, hy => PartialBinding.bind_keeps (b := b.bindOne x) xs ((PartialBinding.bindOne_ok x).2 _ _ hy)

theorem PartialBinding.bind_named {ns : PartialBinding} : (xs : List IdV) → ∀ a b, IdV.fresh a b ∈ xs → ((ns.bind xs).idName (.fresh a b)).isSome
  | [], _, _, h => nomatch h
  | x :: xs, a, b, h => by
    rcases List.mem_cons.1 h with he | h
    · subst he
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (PartialBinding.bindOne_names (ns := ns) a b)
      show (((ns.bindOne _).bind xs).idName _).isSome
      rw [PartialBinding.bind_keeps xs hn]; rfl
    · exact PartialBinding.bind_named (ns := ns.bindOne x) xs a b h

def PartialBinding.enc (b : PartialBinding) {t : Ty} (he : t.encodes = true) (x : t.den0) : PartialBinding × Wire :=
  let b := b.bind (idsOf t x)
  (b, (Trace.enc b.idName t x).get (enc_isSome b.idName t he x (PartialBinding.bind_named _)))

theorem PartialBinding.enc_wire (b : PartialBinding) {t : Ty} (he : t.encodes = true) (x : t.den0) :
    (b.enc he x).1 = b.bind (idsOf t x) ∧ Trace.enc (b.enc he x).1.idName t x = some (b.enc he x).2 :=
  ⟨rfl, (Option.some_get _).symm⟩

def PartialBinding.responseWire (b : PartialBinding) (o : Ty) (ho : o.encodes = true) :
    (rj : Option Ty) → (∀ j, rj = some j → j.encodes = true) → (responseTy o rj).den0 → PartialBinding × Except Wire Wire
  | some _, _, .inl (x, ()) => let (b, w) := b.enc ho x; (b, .ok w)
  | some j, hj, .inr (.inl (x, ())) => let (b, w) := b.enc (hj j rfl) x; (b, .error w)
  | none, _, x => let (b, w) := b.enc ho x; (b, .ok w)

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

def responseLine (b : PartialBinding) (to : String) : (o : Outcome) → o.Writes → PartialBinding × Line
  | .accepted, _ => (b, .responded to .accepted)
  | .halted (.resolved ⟨_, x⟩), h =>
    let (b, w) := b.enc (h.resolved _ rfl) x; (b, .responded to (.resolved w))
  | .halted (.rejected ⟨_, x⟩), h =>
    let (b, w) := b.enc (h.rejected _ rfl) x; (b, .responded to (.rejected w))
  | .halted (.invalid w), _ => (b, .responded to w.response)
  | .halted (.notEnabled _), h | .halted (.fault _), h => nomatch h.taken

def _root_.Tazuna.Ir.Input.wraps {v : ServiceV} : Input v → Bool
  | .event .. => true
  | .command .. | .query .. | .response .. | .clock .. | .timer .. => false

def _root_.Tazuna.Ir.Input.shownEvents {v : ServiceV} (x : Input v) (evs : List v.event.den0) : List v.event.den0 :=
  if x.wraps then evs.drop 1 else evs

def _root_.Tazuna.Ir.Stepped.writtenIds {v : ServiceV} (x : Input v) (r : Stepped v) : List IdV :=
  (match r.outcome with
    | .halted (.resolved ⟨t, y⟩) | .halted (.rejected ⟨t, y⟩) => Ir.idsOf t y
    | _ => []) ++ (x.shownEvents r.events).flatMap (Ir.idsOf v.event) ++
    r.out.flatMap fun o => Ir.idsOf o.payload.1 o.payload.2

def eventLine (he : v.event.encodes = true) (b : PartialBinding) (ev : v.event.den0) (_ : True) : PartialBinding × Line :=
  let (b, w) := b.enc he ev
  (b, .applied w)

def sentLine (b : PartialBinding) (o : OutLine) (he : o.payload.1.encodes = true) : PartialBinding × Line :=
  let (b, id) := b.wire o.id
  let (b, w) := b.enc he o.payload.2
  (b, .sent id o.external o.name w)

variable {v} in
structure _root_.Tazuna.Ir.Stepped.Writes (r : Stepped v) (responseTo : Option String) : Prop where
  response : responseTo.isSome → r.outcome.Writes
  event : v.event.encodes = true
  out : ∀ o ∈ r.out, o.payload.1.encodes = true

def outLines (b : PartialBinding) (x : Input v) (responseTo : Option String) (r : Stepped v) (hr : r.Writes responseTo) :
    PartialBinding × List Line :=
  let a : PartialBinding × List Line := match responseTo, hr.response with
    | some to, h => let l := responseLine b to r.outcome (h rfl); (l.1, [l.2])
    | none, _ => (b, [])
  let e := writeAll (eventLine v hr.event) a.1 (x.shownEvents r.events) fun _ _ => trivial
  let o := writeAll sentLine e.1 r.out hr.out
  (o.1, a.2 ++ e.2 ++ o.2)

theorem _root_.Tazuna.Trace.PartialBinding.enc_canonical (b : PartialBinding) {t : Ty} (he : t.encodes = true) (x : t.den0) :
    (b.enc he x).2.Canonical :=
  Tazuna.Trace.enc_canonical _ t x _ (b.enc_wire he x).2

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

theorem responseLine_canonical (b : PartialBinding) (to : String) (o : Outcome) (h : o.Writes) :
    ∀ w ∈ (responseLine b to o h).2.payloads, w.Canonical := by
  unfold responseLine
  split
  · simp [Line.payloads]
  · simp [Line.payloads, PartialBinding.enc_canonical]
  · simp [Line.payloads, PartialBinding.enc_canonical]
  · rename_i w _; cases w <;> simp [Line.payloads, Ir.Inadmissible.response]
  · rename_i hw; exact nomatch hw.taken
  · rename_i hw; exact nomatch hw.taken

/-- The out lines a step writes hold canonical values, as `enc` writes them. -/
theorem outLines_canonical (b : PartialBinding) (x : Input v) (responseTo : Option String) (r : Stepped v) (hr : r.Writes responseTo) :
    ∀ l ∈ (outLines v b x responseTo r hr).2, ∀ w ∈ l.payloads, w.Canonical := by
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
