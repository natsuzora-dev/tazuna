import Tazuna.Trace.LineDec
import Tazuna.Trace.PartialBinding

namespace Tazuna.Trace

variable {T : List Ir.TypeDecl}

open Tazuna.Ir Tazuna.Ir.Step

/-- The names `b` binds, and `β`'s for the keys `b` leaves unbound. -/
def PartialBinding.over (b : PartialBinding) (β : Binding) : Binding := ⟨b.ids.over β.ids, b.wires.over β.wires⟩

abbrev PartialBinding.name (b : PartialBinding) (β : Binding) : Key → Name := (b.over β).name

inductive Malformed where
  | unlisted (what : LineHandle) (name : String)
  | notType (part : LinePart) (name : String)
  | wideString (s : String)
  | unshownId (name : String)
  | outLine

inductive NoInput where
  | malformed (why : Malformed)
  | notEnabled (why : NotEnabled)

inductive Verdict where
  | passed
  | differs (line : Nat) (expected actual : List Wire)
  | notEnabled (line : Nat) (why : NotEnabled)
  | malformed (line : Nat) (why : Malformed)
  | fault (line : Nat) (f : Fault)
  | tryLimit (line : Nat)

def Verdict.line : Verdict → Nat
  | .passed => 0
  | .differs n .. | .notEnabled n _ | .malformed n _ | .fault n _ | .tryLimit n => n

/-- Whether `x` ends the search for a binding: a pass, the try limit, or a fault at `stop`, the last line, which no
binding reads past. -/
def Verdict.settled (stop : Option Nat) : Verdict → Bool
  | .passed | .tryLimit _ => true
  | .fault n _ => stop == some n
  | .differs .. | .notEnabled .. | .malformed .. => false

/-- The verdict at the further line, and at the same line a fault over another failure: the spec breaking there. -/
def Verdict.further (x x' : Verdict) : Verdict :=
  match x, x' with
  | .fault .., .fault .. | _, .differs .. | _, .notEnabled .. | _, .malformed .. | _, .passed | _, .tryLimit _ =>
    if x.line < x'.line then x' else x
  | _, .fault .. => if x.line ≤ x'.line then x' else x

variable (v : ServiceV T)

mutual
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

def unreadable (T : List TypeDecl) (b : PartialBinding) (t : Ty) (w : Wire) (part : LinePart) (name : String) : NoInput :=
  match w.strs.find? (!inDomain ·) with
  | some s => .malformed (.wideString s)
  | none =>
    match (dec (T := T) (fun _ => some (.fresh 0 default)) t w).isSome, w.freshNames.find? fun s => (b.ids.keyOf s).isNone with
    | true, some s => .malformed (.unshownId s)
    | _, _ => .malformed (.notType part name)

def decResponse (b : PartialBinding) (o : Ty) : (rj : Option Ty) → Except Wire Wire → Option ((responseTy o rj).den0 T)
  | some _, .ok w => (dec b.ids.keyOf o w).map fun x => .inl (x, ())
  | some j, .error w => (dec b.ids.keyOf j w).map fun x => .inr (.inl (x, ()))
  | none, .ok w => dec b.ids.keyOf o w
  | none, .error _ => none

def readIn (s : State v) (b : PartialBinding) : Line → Except NoInput (Input v × Option String)
  | .clock n => .ok (.clock n, none)
  | .timer name w => do
    let some k := finIdx v.machines (·.name == name) | throw (.malformed <| .unlisted .machine name)
    match dec b.ids.keyOf (v.machines.get k).key w with
    | some x => .ok (.timer ⟨k, x⟩, none)
    | none => .error (unreadable T b (v.machines.get k).key w .key name)
  | .request id name c i => do
    let caller := (dec b.ids.keyOf v.caller c).elim (.error (unreadable T b v.caller c .caller name)) .ok
    match finIdx v.commands (·.name == name), finIdx v.queries (·.name == name) with
    | some k, _ => do
      let caller ← caller
      match dec b.ids.keyOf (v.commands.get k).payload i with
      | some x => .ok (.command k caller x, some id)
      | none => .error (unreadable T b (v.commands.get k).payload i .payload name)
    | none, some k => do
      let caller ← caller
      match dec b.ids.keyOf (v.queries.get k).payload i with
      | some x => .ok (.query k caller x, some id)
      | none => .error (unreadable T b (v.queries.get k).payload i .payload name)
    | none, none => .error (.malformed <| .unlisted .request name)
  | .response to res => do
    -- A request id no out line before it showed is wrong whatever the state: the trace alone shows it.
    let some id := b.wires.keyOf to | throw (.malformed (.unshownId to))
    match s.pending.find? (·.id == id) with
    | none => .error (.notEnabled .unmatched)
    | some p =>
      match decResponse b p.request.result p.request.rejection res with
      | some x => .ok (.response id ⟨_, x⟩, none)
      | none =>
        let t := match p.request.rejection, res with
          | some j, .error _ => j
          | _, _ => p.request.result
        .error (unreadable T b t (match res with | .ok w | .error w => w) .response (p.external ++ "." ++ p.request.name))
  | .event f n w => do
    let name := f ++ "." ++ n
    let some k := finIdx v.subscriptions fun sub => v.eventName sub == name | throw (.malformed <| .unlisted .topic name)
    match dec b.ids.keyOf (v.subscriptions.get k).event w with
    | some x => .ok (.event k x, none)
    | none => .error (unreadable T b (v.subscriptions.get k).event w .event name)
  | _ => .error (.malformed .outLine)

def window (more : List (Nat × Line)) : List Line := (more.takeWhile (!·.2.isIn)).map (·.2)

def afterWindow (more : List (Nat × Line)) : List (Nat × Line) := more.dropWhile (!·.2.isIn)

def stepIn [Runnable v] (s : State v) (b : PartialBinding) (n : Nat) (l : Line) : Except Verdict (Stepped v × List (Expect v)) :=
  match readIn v s b l with
  | .error (.notEnabled w) => .error (.notEnabled n w)
  | .error (.malformed m) => .error (.malformed n m)
  | .ok (input, responseTo) =>
    let r := step v s input
    match r.outcome with
    | .halted (.fault f) => .error (.fault n f)
    | .halted (.notEnabled w) => .error (.notEnabled n w)
    | _ => .ok (r, expects v input responseTo r)

def Expect.keys (e : Expect v) : List Key := (e.tree v).toList.flatMap Tree.leaves

def PartialBinding.Writes (b : PartialBinding) (t : Ty) (x : t.den0 T) (w : Wire) : Prop := ∃ y, dec b.ids.keyOf t w = some y ∧ Ty.Same t x y

def LineW (b : PartialBinding) : Expect v → Line → Prop
  | .responded to o, .responded to' a => to' = to ∧ match o, a with
    | .accepted, .accepted => True
    | .halted (.resolved ⟨ty, x⟩), .resolved w | .halted (.rejected ⟨ty, x⟩), .rejected w => b.Writes ty x w
    | .halted (.invalid w), .invalidCaller => w = .callers
    | .halted (.invalid w), .invalid rs' => ∃ rs, w = .rules rs ∧ rs.Perm rs'
    | _, _ => False
  | .applied ev, .applied w => b.Writes v.event ev w
  | .sent id x n ⟨ty, i⟩, .sent wn x' n' w => x' = x ∧ n' = n ∧ b.wires.keyOf wn = some id ∧ b.Writes ty i w
  | _, _ => False

inductive Reads [Runnable v] : State v → PartialBinding → List (Nat × Line) → Prop
  | nil (s : State v) (b : PartialBinding) : Reads s b []
  | cons {s : State v} {b b' : PartialBinding} {n : Nat} {l : Line} {more : List (Nat × Line)} {r : Stepped v}
    {es : List (Expect v)} :
    stepIn v s b n l = .ok (r, es) → Grows b (es.flatMap (Expect.keys v)) b' →
    Multi (LineW v b') es (window more) → Reads r.state b' (afterWindow more) →
    Reads s b ((n, l) :: more)

/-- As `Reads`, up to the last line: an in line whose step faults by `f`. -/
inductive FaultReads [Runnable v] (f : Fault) : State v → PartialBinding → List (Nat × Line) → Prop
  | last {s : State v} {b : PartialBinding} {n : Nat} {l : Line} :
    stepIn v s b n l = .error (.fault n f) → FaultReads f s b [(n, l)]
  | cons {s : State v} {b b' : PartialBinding} {n : Nat} {l : Line} {more : List (Nat × Line)} {r : Stepped v}
    {es : List (Expect v)} :
    stepIn v s b n l = .ok (r, es) → Grows b (es.flatMap (Expect.keys v)) b' →
    Multi (LineW v b') es (window more) → FaultReads f r.state b' (afterWindow more) →
    FaultReads f s b ((n, l) :: more)

def Line.inNames : Line → List Name
  | .request _ _ c i => (c.strs ++ i.strs).map .id
  | .response to (.ok w) | .response to (.error w) => .wire to :: w.strs.map .id
  | .event _ _ w => w.strs.map .id
  | .timer _ k => k.strs.map .id
  | _ => []

def SpaceCandidates.bind {κ : Type} (C : SpaceCandidates κ String) : PartialBinding1 κ :=
  C.blocks.filterMap fun
    | ([k], [s]) => some (k, s)
    | _ => none

def Candidates.bind (C : Candidates) : PartialBinding := ⟨C.ids.bind, C.wires.bind⟩

def tryAll {α : Type} (stop : Option Nat) (n : Nat) (empty : Verdict) (fuel : Nat)
    (f : Nat → α → Verdict × Nat) : List α → Verdict × Nat
  | [] => (empty, fuel)
  | a :: as =>
    if fuel = 0 then (.tryLimit n, 0) else
    let r₁ := f (fuel - 1) a
    if r₁.1.settled stop then r₁ else
    match as with
    | [] => r₁
    | _ :: _ =>
      let r₂ := tryAll stop n empty r₁.2 f as
      if r₂.1.settled stop then r₂ else (r₁.1.further r₂.1, r₂.2)

def indexIn {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: l => if x = a then 0 else indexIn a l + 1

-- A key the binding leaves unbound gets a placeholder name.
set_option linter.tazuna.silentDefault false in
def Expect.texts (b : PartialBinding) (es : List (Expect v)) : List Wire :=
  let held := (es.flatMap (Expect.held v)).eraseDups
  let freeIds := held.filterMap fun | .id x => if (b.ids.lookup x).isSome then none else some x | .wire _ => none
  let freeWires := held.filterMap fun | .wire n => if (b.wires.lookup n).isSome then none else some n | .id _ => none
  let idName (x : IdV) := (b.ids.lookup x).getD s!"?id{indexIn x freeIds + 1}"
  let wireName (n : Nat) := (b.wires.lookup n).getD s!"?r{indexIn n freeWires + 1}"
  (es.filterMap (·.toLine v idName wireName)).map Line.toWire

def expTrees (es : List (Expect v)) : Option (List (Tree Key)) := es.mapM (·.tree v)

def reading (es : List (Expect v)) (ls : List Line) : Option (List (Tree Name)) :=
  ls.mapM fun l => do lineTree T (Expect.ty v (← es.find? fun e => some (e.head v) == l.head)) l

theorem afterWindow_length (more : List (Nat × Line)) : (afterWindow more).length ≤ more.length :=
  (List.dropWhile_suffix _).length_le

variable [Runnable v] in
mutual
def readFrom (stop : Option Nat) (fuel : Nat) (s : State v) (C : Candidates) : List (Nat × Line) → Verdict × Nat
  | [] => (.passed, fuel)
  | (n, l) :: more =>
    match _h : C.undecidedIn l.inNames with
    | some (ks, nm) =>
      tryAll stop n (.tryLimit n) fuel
        (fun fuel (k : { k // k ∈ ks }) => readFrom stop fuel s (C.narrow k nm) ((n, l) :: more)) ks.attach
    | none =>
      match stepIn v s C.bind n l with
      | .error e => (e, fuel)
      | .ok (r, es) =>
        let fail := Verdict.differs n (Expect.texts v C.bind es) ((window more).map Line.toWire)
        match expTrees v es with
        | none => (fail, fuel)
        | some ets => match reading v es (window more) with
          | none => (fail, fuel)
          | some R => match C.addNew (Tree.leavess ets) (Tree.leavess R) with
            | some C₁ => windowFrom stop fuel n fail r.state C₁ ets R (afterWindow more)
            | none => (fail, fuel)
termination_by ls => (ls.length, 1, C.weight)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Candidates.narrow_lt (Candidates.undecidedIn_some _h k k.2)))
  · have := afterWindow_length more
    simp only [List.length_cons]
    rcases Nat.lt_or_eq_of_le this with h | h
    · exact Prod.Lex.left _ _ (by omega)
    · rw [h]; exact Prod.Lex.left _ _ (by omega)
def windowFrom (stop : Option Nat) (fuel n : Nat) (fail : Verdict) (s : State v) (C : Candidates)
    (ets : List (Tree Key)) (R : List (Tree Name)) (rest : List (Nat × Line)) : Verdict × Nat :=
  match _h : C.window ets R with
  | .done C' => readFrom stop fuel s C' rest
  | .differs => (fail, fuel)
  | .decide k ns =>
    tryAll stop n fail fuel
      (fun fuel (nm : { x // x ∈ ns }) => windowFrom stop fuel n fail s (C.narrow k nm) ets R rest) ns.attach
termination_by (rest.length, 2, C.weight)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Candidates.narrow_lt (Candidates.window_decide _h nm nm.2)))
end

/-- The number of the trace's last line when it is a request: a step that takes place responds to it, and no line after
shows the response, so no binding reads the trace. -/
def unresponded (lines : List (Nat × Line)) : Option Nat :=
  match lines.getLast? with
  | some (n, .request ..) => some n
  | _ => none

/-- The trace's verdict, with at most `tryLimit` tries to bind its names (the model's `try_limit`). The first binding that
faults at an unresponded last request ends the search, as no binding passes. -/
def replayAt [Runnable v] (tryLimit : Nat) (lines : List (Nat × Line)) : Verdict :=
  (readFrom v (unresponded lines) tryLimit (State.init v) {} lines).1

end Tazuna.Trace
