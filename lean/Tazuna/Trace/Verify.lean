import Tazuna.Trace.LineDec
import Tazuna.Trace.Bind

/-! Replaying a trace against the spec. Each in line runs as the spec's input; the out lines up to the next in line
form its window, which must be the spec's out lines in some order. An implementation names its own fresh ids and wire
ids: one binding, one to one, names the spec's fresh ids and wire ids by the trace's names, each from its first
appearance in an out line (`Reads`); an id from outside the service is written as itself (`freshWire`), so it needs no
binding. Verify does not choose a binding for alike ids a window shows: it keeps them in blocks, each a set of keys
that are a set of names in some one-to-one way (`Candidates`), narrows the blocks as later lines tell the ids apart, and
decides a key by trying each name of its block only where a line needs it: an in line that names one, or a window whose
items tie undecided keys. `replayAt_iff`: unless it runs out of tries, verify passes a trace exactly when some
binding reads it from the initial state at the trace's first time (`replayAt`). -/

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

/-- The binding's names as a binding of every id and wire id. -/
def Bind.binding (b : Bind) : Binding := ⟨b.ids.name, b.wires.name⟩

abbrev Bind.name (b : Bind) : Key → Name := b.binding.name

structure Bind.OneToOne (b : Bind) : Prop where
  ids : b.ids.OneToOne
  wires : b.wires.OneToOne

def Bind.Binds (b : Bind) : Key → Prop
  | .id x => b.ids.Binds x
  | .wire n => b.wires.Binds n

/-- `b'` is `b` grown one to one by names for keys among `ks`, space by space. -/
structure Grows (b : Bind) (ks : List Key) (b' : Bind) : Prop where
  ids : b.ids.Grows (Key.ids ks) b'.ids
  wires : b.wires.Grows (Key.wires ks) b'.wires

theorem Grows.one {b b' : Bind} {ks : List Key} (h : Grows b ks b') : b'.OneToOne := ⟨h.ids.one, h.wires.one⟩

theorem Grows.covers {b b' : Bind} {ks : List Key} (h : Grows b ks b') : ∀ k ∈ ks, b'.Binds k
  | .id _, hk => h.ids.covers _ (Key.mem_ids.2 hk)
  | .wire _, hk => h.wires.covers _ (Key.mem_wires.2 hk)

/-- Why an in line does not read as an input the spec takes at the state verify reached. -/
inductive Unread where
  /-- The line names a machine, request or subscribed source (`what`) the service does not list. -/
  | unlisted (what name : String)
  /-- A value of the line (`what`: a timer's key, a request's caller or input, an answer, an event) does not read as
  the type of the handle `name`. -/
  | notType (what name : String)
  /-- A string of the line holds a code point above U+2FFFF, outside tazuna's strings. -/
  | wideString (s : String)
  /-- The line names a fresh id, `{"fresh": name}`, that no out line before it showed: an id the service made reaches
  an in line only after the service showed it. -/
  | unshownId (name : String)
  /-- The line's time is not the time the trace's clock lines brought. -/
  | time (time now : Int)
  /-- An out line stands where an in line belongs. -/
  | outLine

/-- Why an in line gives the step no input: it does not read, or it is an answer to no pending request, which the
state does not enable. -/
inductive NoInput where
  | unread (why : Unread)
  | refused (why : NotEnabled)

/-- What replaying a trace found. -/
inductive Verdict where
  | passed
  /-- The window after the in line at `line` differs: all of the spec's out lines and all of the window's. -/
  | differs (line : Nat) (expected actual : List Wire)
  /-- The in line at `line` reads, but the state does not enable it, as TLA+ trace validation finds a trace not
  consistent with the spec. -/
  | refused (line : Nat) (why : NotEnabled)
  | invalid (line : Nat) (why : Unread)
  | fault (line : Nat) (f : Fault)
  /-- Verify made `tryLimit` tries, reaching the in line at `line`, and no binding read every window. -/
  | tryLimit (line : Nat)

/-- Whether the verdict ends the search: passed, or out of tries. -/
def Verdict.settled : Verdict → Bool
  | .passed | .tryLimit _ => true
  | .differs .. | .refused .. | .invalid .. | .fault .. => false

def Verdict.line : Verdict → Nat
  | .passed => 0
  | .differs n .. | .refused n _ | .invalid n _ | .fault n _ | .tryLimit n => n

/-- Of two failed bindings, the one that got further, the first on a tie. -/
def Verdict.further (v v' : Verdict) : Verdict := if v.line < v'.line then v' else v

/-- How many tries verify makes for a trace before it answers Undecided.tryLimit (`readFrom`). A try decides a key of an
undecided block one way, where a line needs it decided. docs/guarantees.md (Limits) quotes the number, and
scripts/check-doc-names checks the quote. -/
def tryLimit : Nat := 100000

variable (T : List TypeDecl) (v : ServiceV)

mutual
/-- The strings a wire form holds as values: every name it can read an id by. -/
def Wire.strs : Wire → List String
  | .str s => [s]
  | .arr ws => Wire.strss ws
  | .obj kvs => Wire.strsKvs kvs
  | .null | .bool _ | .num _ => []
def Wire.strss : List Wire → List String
  | [] => []
  | w :: ws => w.strs ++ Wire.strss ws
def Wire.strsKvs : List (String × Wire) → List String
  | [] => []
  | (_, w) :: kvs => w.strs ++ Wire.strsKvs kvs
end

mutual
/-- The names of the fresh ids a wire form holds. -/
def Wire.freshNames : Wire → List String
  | .arr ws => Wire.freshNamess ws
  | .obj kvs => (freshName? kvs).toList ++ Wire.freshNamesKvs kvs
  | .null | .bool _ | .num _ | .str _ => []
def Wire.freshNamess : List Wire → List String
  | [] => []
  | w :: ws => w.freshNames ++ Wire.freshNamess ws
def Wire.freshNamesKvs : List (String × Wire) → List String
  | [] => []
  | (_, w) :: kvs => w.freshNames ++ Wire.freshNamesKvs kvs
end

/-- Why a value of type `t` of an in line does not read under the binding: a string outside tazuna's strings (`Str`),
a fresh id no out line showed where the value would read with every fresh name bound, or else not the type. -/
def unreadable (b : Bind) (t : Ty) (w : Wire) (what name : String) : NoInput :=
  match w.strs.find? (!inDomain ·) with
  | some s => .unread (.wideString s)
  | none =>
    match (dec T (fun _ => some (.fresh 0 default)) t w).isSome, w.freshNames.find? fun s => (b.ids.keyOf s).isNone with
    | true, some s => .unread (.unshownId s)
    | _, _ => .unread (.notType what name)

/-- An answer to a request, read from its wire form: a command's output or rejection, a query's output. -/
def decAnswer (b : Bind) (o : Ty) : (rj : Option Ty) → Except Wire Wire → Option (answerTy o rj).den0
  | some _, .ok w => (dec T b.ids.keyOf o w).map fun x => .inl (x, ())
  | some j, .error w => (dec T b.ids.keyOf j w).map fun x => .inr (.inl (x, ()))
  | none, .ok w => dec T b.ids.keyOf o w
  | none, .error _ => none

/-- The input an in line writes, read with the binding so far, and the id its answer names. -/
def readIn (s : State v) (b : Bind) : Line → Except NoInput (Input v × Option String)
  | .clock t none => .ok (.clock t none, none)
  | .clock t (some (name, w)) => do
    let some k := finIdx v.machines (·.name == name) | throw (.unread <| .unlisted "machine" name)
    match dec T b.ids.keyOf (v.machines.get k).key w with
    | some x => .ok (.clock t (some ⟨k, x⟩), none)
    | none => .error (unreadable T b (v.machines.get k).key w "key" name)
  | .request t id name c i => do
    if t != s.now then throw (.unread (.time t s.now))
    let caller ← (dec T b.ids.keyOf v.caller c).elim (.error (unreadable T b v.caller c "caller" name)) .ok
    match finIdx v.commands (·.name == name), finIdx v.queries (·.name == name) with
    | some k, _ => match dec T b.ids.keyOf (v.commands.get k).input i with
      | some x => .ok (.command k caller x, some id)
      | none => .error (unreadable T b (v.commands.get k).input i "input" name)
    | none, some k => match dec T b.ids.keyOf (v.queries.get k).input i with
      | some x => .ok (.query k caller x, some id)
      | none => .error (unreadable T b (v.queries.get k).input i "input" name)
    | none, none => .error (.unread <| .unlisted "request" name)
  | .answer t to res => do
    if t != s.now then throw (.unread (.time t s.now))
    let some id := b.wires.keyOf to | throw (.refused .unmatched)
    match s.pending.find? (·.id == id) with
    | none => .error (.refused .unmatched)
    | some p =>
      match decAnswer T b p.request.output p.request.rejection res with
      | some x => .ok (.answer id ⟨_, x⟩, none)
      | none =>
        let t := match p.request.rejection, res with
          | some j, .error _ => j
          | _, _ => p.request.output
        .error (unreadable T b t (match res with | .ok w | .error w => w) "answer" (p.external ++ "." ++ p.request.name))
  | .event t name w => do
    if t != s.now then throw (.unread (.time t s.now))
    let some k := finIdx v.subscribes fun sub => v.eventName sub == name | throw (.unread <| .unlisted "source" name)
    match dec T b.ids.keyOf (v.subscribes.get k).event w with
    | some x => .ok (.event k x, none)
    | none => .error (unreadable T b (v.subscribes.get k).event w "event" name)
  | _ => .error (.unread .outLine)

/-- The window an in line opens: the out lines up to the next in line. -/
def window (more : List (Nat × Line)) : List Line := (more.takeWhile (!·.2.isIn)).map (·.2)

def afterWindow (more : List (Nat × Line)) : List (Nat × Line) := more.dropWhile (!·.2.isIn)

/-- What the spec steps to from `s` on the in line `l`, read under `b`: the result and the out lines the spec expects;
or how the line failed. -/
def stepIn (s : State v) (b : Bind) (n : Nat) (l : Line) : Except Verdict (Result v × List (Expect v)) :=
  match readIn T v s b l with
  | .error (.refused w) => .error (.refused n w)
  | .error (.unread m) => .error (.invalid n m)
  | .ok (input, answerTo) =>
    let r := step T v s input
    match r.outcome with
    | .halted (.fault f) => .error (.fault n f)
    | .halted (.refused w) => .error (.refused n w)
    | _ => .ok (r, expects v input answerTo r)

-- An expected line with no tree has no keys; no trace line writes it.
set_option linter.tazuna.silentDefault false in
/-- The keys an expected line shows. -/
def Expect.keys (now : Int) (e : Expect v) : List Key := ((e.tree T v now).map Tree.leaves).getD []

/-- The wire form `w` writes the value `x` of type `t` under the binding: decoded with the binding's names for ids, it
is `x` up to the order of its bags and tables. -/
def Bind.Writes (b : Bind) (t : Ty) (x : t.den0) (w : Wire) : Prop := ∃ y, dec T b.ids.keyOf t w = some y ∧ Ty.Same t x y

-- A trace line of another kind than the expected line writes nothing of it.
set_option linter.tazuna.silentDefault false in
/-- The trace line `l` writes the expected line `e` under the binding `b`: a line of `e`'s kind at `e`'s time naming
what `e` names, whose value `b` reads as `e`'s, whose rules are `e`'s in some order, and whose request id `b` names
as `e`'s. -/
def LineW (b : Bind) (now : Int) : Expect v → Line → Prop
  | .answered to o, .answered t to' a => t = now ∧ to' = to ∧ match o, a with
    | .accepted, .accepted => True
    | .halted (.answered ⟨ty, x⟩), .answered w | .halted (.rejected ⟨ty, x⟩), .rejected w => b.Writes T ty x w
    | .halted (.invalid w), .invalidCaller => w = .callers
    | .halted (.invalid w), .invalid rs' => ∃ rs, w = .rules rs ∧ rs.Perm rs'
    | _, _ => False
  | .applied ev, .applied t w => t = now ∧ b.Writes T v.event ev w
  | .sent id x n ⟨ty, i⟩, .sent t wn x' n' w => t = now ∧ x' = x ∧ n' = n ∧ b.wires.keyOf wn = some id ∧ b.Writes T ty i w
  | _, _ => False

/-- The trace reads as the spec from `s` under `b`: each in line reads as an input under the binding so far, and its
step takes place (neither faults nor is refused); the binding grows one to one by the keys the spec's out lines show; and the window's out lines,
in some order, write the spec's out lines under it. -/
inductive Reads : State v → Bind → List (Nat × Line) → Prop
  | nil (s : State v) (b : Bind) : Reads s b []
  | cons {s : State v} {b b' : Bind} {n : Nat} {l : Line} {more : List (Nat × Line)} {r : Result v}
    {es : List (Expect v)} :
    stepIn T v s b n l = .ok (r, es) → Grows b (es.flatMap (Expect.keys T v r.state.now)) b' →
    Multi (LineW T v b' r.state.now) es (window more) → Reads r.state b' (afterWindow more) →
    Reads s b ((n, l) :: more)

/-- The names an in line can read ids and a wire id by: every string of its values, and an answer's `to`. -/
def Line.inNames : Line → List Name
  | .request _ _ _ c i => (c.strs ++ i.strs).map .id
  | .answer _ to (.ok w) | .answer _ to (.error w) => .wire to :: w.strs.map .id
  | .event _ _ w => w.strs.map .id
  | .clock _ (some (_, k)) => k.strs.map .id
  | _ => []

/-- The bindings a space's blocks decide, as verify reads an in line with them. -/
def SpaceCandidates.bind {κ : Type} (C : SpaceCandidates κ String) : Bind1 κ :=
  C.blocks.filterMap fun
    | ([k], [s]) => some (k, s)
    | _ => none

def Candidates.bind (C : Candidates) : Bind := ⟨C.ids.bind, C.wires.bind⟩

def tryAll {α : Type} (n : Nat) (empty : Verdict) (fuel : Nat) (f : Nat → α → Verdict × Nat) : List α → Verdict × Nat
  | [] => (empty, fuel)
  | a :: as =>
    if fuel = 0 then (.tryLimit n, 0) else
    let r₁ := f (fuel - 1) a
    if r₁.1.settled then r₁ else
    match as with
    | [] => r₁
    | _ :: _ =>
      let r₂ := tryAll n empty r₁.2 f as
      if r₂.1.settled then r₂ else (r₁.1.further r₂.1, r₂.2)

def indexIn {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: l => if x = a then 0 else indexIn a l + 1

-- A key the binding leaves unbound gets a placeholder name.
set_option linter.tazuna.silentDefault false in
/-- The expected lines as a Verify.differs line shows them, with the binding's names. A key the binding leaves unbound
is written `?id<k>` or `?r<k>`: the k-th unbound id or wire id the lines hold, by first appearance, so the text never
shows a number the engine's counters chose. -/
def Expect.texts (now : Int) (b : Bind) (es : List (Expect v)) : List Wire :=
  let held := (es.flatMap (Expect.held T v)).eraseDups
  let freeIds := held.filterMap fun | .id x => if (b.ids.lookup x).isSome then none else some x | .wire _ => none
  let freeWires := held.filterMap fun | .wire n => if (b.wires.lookup n).isSome then none else some n | .id _ => none
  let idName (x : IdV) := (b.ids.lookup x).getD s!"?id{indexIn x freeIds + 1}"
  let wireName (n : Nat) := (b.wires.lookup n).getD s!"?r{indexIn n freeWires + 1}"
  (es.filterMap (·.toLine T v now idName wireName)).map Line.toWire

/-- The expected lines' trees, if every one has one. -/
def expTrees (now : Int) (es : List (Expect v)) : Option (List (Tree Key)) := es.mapM (·.tree T v now)

/-- The window's out lines' trees, each line read with the type of an expected line of its head. A step's expected
lines of one head have one type (`expects_heads`), so this is the one way to read them. -/
def reading (now : Int) (es : List (Expect v)) (ls : List Line) : Option (List (Tree Name)) :=
  ls.mapM fun l => do lineTree T (Expect.ty v (← es.find? fun e => some (e.head v now) == l.head)) l

theorem afterWindow_length (more : List (Nat × Line)) : (afterWindow more).length ≤ more.length :=
  (List.dropWhile_suffix _).length_le

mutual
/-- Reads the lines from `s` with the blocks `C`, depth first over the choices it must make, with `fuel` tries left:
the verdict and the fuel left. An in line that names a name of an undecided block decides it first, by each key of the
block in turn. -/
def readFrom (fuel : Nat) (s : State v) (C : Candidates) : List (Nat × Line) → Verdict × Nat
  | [] => (.passed, fuel)
  | (n, l) :: more =>
    match _h : C.undecidedIn l.inNames with
    | some (ks, nm) =>
      tryAll n (.tryLimit n) fuel (fun fuel (k : { k // k ∈ ks }) => readFrom fuel s (C.narrow k nm) ((n, l) :: more))
        ks.attach
    | none =>
      match stepIn T v s C.bind n l with
      | .error e => (e, fuel)
      | .ok (r, es) =>
        let now := r.state.now
        let fail := Verdict.differs n (Expect.texts T v now C.bind es) ((window more).map Line.toWire)
        match expTrees T v now es with
        | none => (fail, fuel)
        | some ets => match reading T v now es (window more) with
          | none => (fail, fuel)
          | some R => match C.addNew (Tree.leavess ets) (Tree.leavess R) with
            | some C₁ => windowFrom fuel n fail r.state C₁ ets R (afterWindow more)
            | none => (fail, fuel)
termination_by ls => (ls.length, 1, C.weight)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Candidates.narrow_lt (Candidates.undecidedIn_some _h k k.2)))
  · have := afterWindow_length more
    simp only [List.length_cons]
    rcases Nat.lt_or_eq_of_le this with h | h
    · exact Prod.Lex.left _ _ (by omega)
    · rw [h]; exact Prod.Lex.left _ _ (by omega)
/-- Reads the window's out lines `R` against the expected trees `ets` with the blocks `C`, then the lines after it.
Where the window's items tie undecided keys, it decides one first, by each name of its block in turn. -/
def windowFrom (fuel n : Nat) (fail : Verdict) (s : State v) (C : Candidates) (ets : List (Tree Key))
    (R : List (Tree Name)) (rest : List (Nat × Line)) : Verdict × Nat :=
  match _h : C.window ets R with
  | .done C' => readFrom fuel s C' rest
  | .differs => (fail, fuel)
  | .decide k ns =>
    tryAll n fail fuel (fun fuel (nm : { x // x ∈ ns }) => windowFrom fuel n fail s (C.narrow k nm) ets R rest)
      ns.attach
termination_by (rest.length, 2, C.weight)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Candidates.narrow_lt (Candidates.window_decide _h nm nm.2)))
end

/-- The time a trace starts at: its first line's. A trace with no line steps nowhere, so any time does. -/
def origin : List (Nat × Line) → Int
  | (_, l) :: _ => l.time
  | [] => 0

/-- Replays the lines after the header, each with its line number, from the initial state at the trace's origin, so a
trace may write its implementation's own clock values: the initial state holds no instant but its time, and a step
on states and inputs whose instants all move alike moves its result's alike (`step_shift`). A trace that reads from
the initial state at time 0, as every trace tazuna writes does, reads from its origin too (`reads_origin`). -/
def replayAt (lines : List (Nat × Line)) : Verdict :=
  (readFrom T v tryLimit { State.init v with now := origin lines } {} lines).1

end Tazuna.Trace
