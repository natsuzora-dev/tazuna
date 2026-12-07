import Tazuna.Cli.Check
import Tazuna.Cli.Assumes
import Tazuna.Smt.Break
import Std.Sync.Semaphore
import Lean.Util.ShareCommon
import Tazuna.Smt.Bounds
import Tazuna.Cli.TargetFile
import Tazuna.Smt.Reached
import Tazuna.Smt.Boundary
import Tazuna.Trace.ReplayOk
import Tazuna.Smt.SearchGoal
import Tazuna.Trace.Verify
import Tazuna.Smt.Encodes


namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def noLeanValue : String := "holds a string with a surrogate code point, which no Lean string holds"

def solverFailed (output : String) : String :=
  s!"the solver printed what does not read as an answer: {output.trimAscii}"

/-- A checked service at a model's bounds, whose encodings all have terms. -/
structure CheckedService (c : CheckedSpec) where
  v : ServiceV
  mem : v ∈ c.spec.services
  b : BoundsV v.records
  senv : ServiceEnv (Layout.ofService v b) v (shapes v)
  encodes : Encodes (Layout.ofService v b) c.P v senv (stateCoded_ofService c.program.defs (c.checked v mem)) b.stepsNat
  init : initFits (Layout.ofService v b) v = true

def serviceEnvOf {L : Layout} {v : ServiceV} {tys : TermTys v} (h : ∃ senv, ServiceEnv.of L v tys (shapes v) = .ok senv) :
    ServiceEnv L v (shapes v) :=
  match e : ServiceEnv.of L v tys (shapes v) with
  | .ok senv => senv
  | .error _ => False.elim (by obtain ⟨_, h⟩ := h; rw [e] at h; cases h)

abbrev CheckedService.L {c : CheckedSpec} (s : CheckedService c) : Layout := Layout.ofService s.v s.b

theorem CheckedService.coded {c : CheckedSpec} (s : CheckedService c) : StateCoded s.L s.v :=
  stateCoded_ofService c.program.defs (c.checked s.v s.mem)

theorem CheckedService.callerData {c : CheckedSpec} (s : CheckedService c) : s.v.caller.isData = true :=
  (c.checked s.v s.mem).callerData

def CheckedService.source {c : CheckedSpec} (s : CheckedService c) (i : Fin s.v.subscriptions.length) : String :=
  (s.v.subscriptions.get i).source.get ((c.checked s.v s.mem).sourced _ (List.get_mem _ _))

section
variable {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

def requesterText : {ks : List Ty} → RequesterShape ks → String
  | _, .machine m _ => m
  | _, .reaction r => r

/-- The step a symbolic input is, with `an` naming each answer shape and `src` each subscription's source. -/
def _root_.Tazuna.Smt.SymInput.step {L : Layout} (an : Fin shs.length → InputStep) (src : Fin v.subscriptions.length → String) :
    SymInput L v shs n → InputStep
  | .command i .. => .command (v.commands.get i).name
  | .query i .. => .query (v.queries.get i).name
  | .answer k .. => an k
  | .unmatched .. => .unmatched
  | .event i _ => .event (src i) (v.subscriptions.get i).name
  | .clock _ none => .clock none
  | .clock _ (some ⟨j, _⟩) => .clock (some (v.machines.get j).name)

def _root_.Tazuna.Smt.SymInput.place {L : Layout} (an : Fin shs.length → InputStep) (src : Fin v.subscriptions.length → String)
    (inp : SymInput L v shs n) : String :=
  match inp with
  | .answer k j .. => s!"{(inp.step an src).text} {(k : Nat)} {(j : Nat)}"
  | _ => (inp.step an src).text

end

/-- The shortest prefix of `d`, at least 4 characters, that starts no digest of `others`: one character past the
longest prefix it shares with any of them. -/
def abbrevDigest (d : String) (others : List String) : String :=
  let shared (o : String) : Nat := ((d.toList.zip o.toList).takeWhile fun (a, b) => a == b).length
  String.ofList (d.toList.take (others.foldl (fun n o => max n (shared o + 1)) 4))

def ownDigest (key : OwnKey) : String :=
  let word := match key with
    | .command .. => "command"
    | .query .. => "query"
  Sha256.hex s!"{word} {key.name.length}:{key.name} {key.answer.site.digest}".toUTF8

def ownName (owns : List OwnKey) (key : OwnKey) : OwnName :=
  let kind : RequestKind := match key with
    | .command .. => .command
    | .query .. => .query
  let label (k : OwnKey) : String := k.answer.site.label
  let mine := ownDigest key
  let others := ((owns.filter fun k => k.name == key.name && label k == label key).map ownDigest).filter (· != mine)
  { kind, name := key.name, label := label key, digest := if others.isEmpty then none else some (abbrevDigest mine others) }

def answerStep {e : Ty} (shs : List (PendingShape e)) (k : Fin shs.length) :
    InputStep :=
  let base (sh : PendingShape e) : String × String × String × String :=
    (sh.external, sh.name, requesterText sh.requester, sh.onAnswer.site.label)
  let dig (sh : PendingShape e) : String := sh.onAnswer.site.digest
  let others := ((shs.filter fun o => base o == base shs[k]).map dig).filter (· != dig shs[k])
  let (x, n, r, p) := base shs[k]
  .answer x n r p (if others.isEmpty then none else some (abbrevDigest (dig shs[k]) others))

/-- A declared type's name in a line: its short name, followed by the shortest prefix of its digest that tells it apart
where another type in `scope` shares the short name. None where `i` or an index in `scope` is past the type table. -/
def typeName (T : List TypeDecl) (scope : List Nat) (i : Nat) : Option String := do
  let d ← T[i]?
  let digest (d : TypeDecl) : String := Sha256.hex (Content.declText d).toUTF8
  let namesakes := (← scope.mapM (T[·]?)).filter (shortName ·.name == shortName d.name)
  let others := (namesakes.map digest).filter (· != digest d)
  return if others.isEmpty then shortName d.name else s!"{shortName d.name}~{abbrevDigest (digest d) others}"

def _root_.Tazuna.Smt.Layout.declared (L : Layout) : List Nat :=
  L.types.filterMap fun (t, _) => match t with
    | .adt i .. => some i
    | _ => none

section
private def eventOf (module ctor : String) : TypeDecl := ⟨s!"{module}.Event", [], [⟨ctor, [⟨none, .int⟩]⟩]⟩
private def events (b : String) : List TypeDecl := [eventOf "a" "Added", eventOf "b" b]
private def named (b : String) (scope : List Nat) (i : Nat) : Option String := typeName (events b) scope i

#guard named "Removed" [0] 0 == some "Event"
#guard ((named "Removed" [0, 1] 0).map (·.startsWith "Event~")) == some true
#guard named "Removed" [0, 1] 0 != named "Removed" [0, 1] 1
#guard named "Added" [0, 1] 0 == some "Event"
#guard named "Added" [0, 2] 0 == none
end

/-- The text of a type, or none where `name` finds no declared type. -/
def tyText (name : Nat → Option String) (t : Ty) : Option String :=
  match _h : t.head with
  | .decl i args => return applied (← name i) (← args.attach.mapM fun ⟨u, _⟩ => tyText name u)
  | .named n args => return applied (shortName n) (← args.attach.mapM fun ⟨u, _⟩ => tyText name u)
  | .tuple ts => return s!"#({", ".intercalate (← ts.attach.mapM fun ⟨u, _⟩ => tyText name u)})"
  | .fn ps r => return s!"fn({", ".intercalate (← ps.attach.mapM fun ⟨u, _⟩ => tyText name u)}) -> {← tyText name r}"
  | .param k => pure s!"t{k}"
termination_by sizeOf t
decreasing_by all_goals exact Ty.sizeOf_head t _ (by simp_all [TyHead.parts])

def _root_.Tazuna.Smt.Unencodable.text (name : Nat → Option String) : Unencodable → Option String
  | .function t => return s!"a function of type {← tyText name t} is picked by a value or read out of data, where the solver needs the code to fix it"
  | .equality t => return s!"`==` on {← tyText name t}, which holds functions or a type variable"
  | .dynamicName => pure "a handle, command or query is named by a value that is no literal"
  | .builtin n => pure s!"the built-in {n} builds a structure value, which the solver has no value for"
  | .effectClosure => pure "a function that returns effects is built as a value, which the solver has no value for"
  | .unsortable t => return s!"a value of {← tyText name t} holds a structure value or a type variable, which the solver has no value for"
  | .slots t => return s!"a value of {← tyText name t} the spec writes holds more items than the scope's bounds give"
  | .tableKey t => return s!"a value of {← tyText name t} holds a table whose key is no plain value"

def writtenFields {r : Ty} (b : BoundsV r) : List (LineField × Json) :=
  [(.bounds, LineField.object [(.atMost, Lean.toJson b.atMostNat), (.except, Json.arr (b.except.map fun c =>
    LineField.object [(match c.of with
      | .instances m _ _ => (.machine, Json.str m)
      | col => (.field, Json.arr (col.reads.toList.map Json.str).toArray)), (.atMost, Lean.toJson c.atMostNat)]).toArray)])]

def runScope (left fits : Bool) (scope : List (LineField × Json)) : Option (List (LineField × Json)) :=
  if left || !fits then some scope else none

structure Options where
  model : Option String := none
  only : Option String := none
  jobs : Nat := 4
  cache : System.FilePath := "prove-cache"

-- An IR path without a directory part is in the working directory.
set_option linter.tazuna.silentDefault false in
def optionsOf : List String → Option (Options × String) :=
  go {}
where
  go (o : Options) : List String → Option (Options × String)
    | ["--ir", path] => some ({ o with cache := (System.FilePath.mk path).parent.getD "." / "prove-cache" }, path)
    | "--model" :: m :: rest => go { o with model := some m } rest
    | "--only" :: p :: rest => go { o with only := some p } rest
    | "--jobs" :: n :: rest => n.toNat?.bind fun j => if j = 0 then none else go { o with jobs := j } rest
    | _ => none

structure RunModel where
  name : String
  model : ModelV

def RunModel.field (m : RunModel) (values : List (LineField × Json)) : LineField × Json :=
  (.scope, LineField.object ((.model, Json.str m.name) :: values))

def RunModel.undecided (m : RunModel) (k : Kind) (fields : List (LineField × Json)) : List (LineField × Json) :=
  match k with
  | .undecided .unknown => fields ++ [m.field [(.resourceLimit, Json.num m.model.resourceLimit)]]
  | _ => fields

def stop {α : Type} (message : String) : CliM (Option α) := do
  internal message
  pure none

/-- A job of the solver pool: its argument and its work. A job whose pure work is its point (building a depth) takes
what it builds from as its argument: a job closed over it would have that work floated out of the job by the compiler,
onto the thread that makes the jobs. -/
abbrev Job := Nat × (Nat → IO Unit)

def Job.of {α : Type} (f : IO α) : IO (Job × IO.Ref (Option α)) := do
  let r ← IO.mkRef none
  pure ((0, fun _ => do r.set (some (← f))), r)

/-- Runs the jobs on `jobs` workers. False where a question ran past the solver's safety net: then every job stopped,
and the internal line that says so is printed. -/
def runAll (solver : Solver) (jobs : Nat) (xs : Array Job) : CliM Bool := do
  let next ← IO.mkRef 0
  let worker : IO Unit := do
    repeat
      if ← solver.overran.get then break
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < xs.size then
        try xs[i].2 xs[i].1
        catch e => if ← solver.overran.get then break else throw e
      else break
  let tasks ← (List.range (max jobs 1)).mapM fun _ => IO.asTask worker (prio := .dedicated)
  while !(← tasks.allM fun t => IO.hasFinished t) && !(← solver.overran.get) do
    IO.sleep 20
  if ← solver.overran.get then
    solver.drain
    internal overranMessage
    return false
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => throw e
  return true

def waitAll {α : Type} (ts : List (Task (Except IO.Error α))) : IO (List α) := do
  let rs ← ts.mapM fun t => (IO.wait t : IO _)
  rs.mapM IO.ofExcept

def withPermit {α : Type} (pool : Std.Semaphore) (f : IO α) : IO α := do
  IO.wait (← pool.acquire).result!
  try f finally pool.release

def allUnsat (solver : Solver) (cache : System.FilePath) (inputs : List String) :
    List (List String × Thunk (Option TypedScript)) → IO (Except String Bool)
  | [] => pure (.ok true)
  | (name, q) :: rest => do
    let key := directKey inputs name
    let answer ← match ← Solver.cached cache key with
      | some (a, t) =>
        solver.count t
        pure (some a)
      | none => match q.get with
        | some q => some <$> solver.ask cache key q.script
        | none => pure none
    match answer with
    | none | some .unsat => allUnsat solver cache inputs rest
    | some (.failed out) => pure (.error (solverFailed out))
    | some _ => pure (.ok false)

def foundTrace {P : List AnySite} {v : ServiceV}
    (chk : Ir.Checked P v) (xs : List (Input v)) : Except String TraceFile :=
  if hnf : TakenRun (State.init v) xs then
    if knownRun [] (State.init v) xs then .ok (traceOf chk xs hnf)
    else .error "carries an id no earlier out line showed"
  else
    match (run v (State.init v) xs).2.zipIdx.find? (!·.1.outcome.taken) with
    | some (r, k) => .error s!"{r.outcome.summary} at step {k + 1}"
    | none => .error "does not take every step"

theorem foundTrace_reads {P : List AnySite} {v : ServiceV}
    {chk : Ir.Checked P v} (hv : v.Equivariant) {xs : List (Input v)} {tr : TraceFile}
    (h : foundTrace chk xs = .ok tr) : Reads v { State.init v with now := origin tr.numbered } {} tr.numbered := by
  unfold foundTrace at h
  split at h
  · rename_i hnf
    split at h
    · rename_i hkn
      cases h
      exact traceOf_reads chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ hnf hkn
    · cases h
  · split at h <;> cases h

def variantField : Option String → List (LineField × Json)
  | some k => [(.variant, .str k)]
  | none => []

def _root_.Tazuna.Ir.FaultTarget.json (g : FaultTarget) : Json :=
  LineField.object ((.tag, .str g.tag.name) :: match g with
    | .invariant m r => (m.map ((.machine, Json.str ·))).toList ++ [(.rule, .str r)]
    | .ensures c r => [(.command, .str c), (.rule, .str r)]
    | .cascade => []
    | .effect c => [(.request, .str c)])

def _root_.Tazuna.Ir.BehaviorTarget.json (g : BehaviorTarget) : Json :=
  LineField.object ((.tag, .str g.tag.name) :: match g with
    | .accepted c => [(.command, .str c)]
    | .rejected c k => (.command, .str c) :: variantField k
    | .invalidCaller q => [(.request, .str q)]
    | .invalid q r => [(.request, .str q), (.rule, .str r)]
    | .answered q => [(.query, .str q)]
    | .event k => variantField k
    | .request x n => [(.external, .str x), (.name, .str n)])

def _root_.Tazuna.Ir.InputKind.json (k : InputKind) : Json :=
  LineField.object ((.tag, .str k.tag.name) :: match k with
    | .command n v | .query n v => (.name, .str n) :: variantField v
    | .answer x n v => [(.external, .str x), (.name, .str n)] ++ variantField v
    | .event o n v => [(.source, .str o), (.name, .str n)] ++ variantField v
    | .clock m => (m.map ((.machine, Json.str ·))).toList)

def OwnName.json (o : OwnName) : Json :=
  LineField.object ([(.tag, .str o.kind.tag.name), (.name, .str o.name), (.payload, .str o.label)] ++
    (o.digest.map ((.digest, Json.str ·))).toList)

def InputStep.json : InputStep → Json
  | .command n => LineField.object [(.tag, .str InputStep.Tag.command.name), (.name, .str n)]
  | .query n => LineField.object [(.tag, .str InputStep.Tag.query.name), (.name, .str n)]
  | .answer x n r p d => LineField.object ([(.tag, .str InputStep.Tag.answer.name), (.external, .str x), (.name, .str n),
    (.requester, .str r), (.payload, .str p)] ++ (d.map ((.digest, Json.str ·))).toList)
  | .unmatched => LineField.object [(.tag, .str InputStep.Tag.unmatched.name)]
  | .event o n => LineField.object [(.tag, .str InputStep.Tag.event.name), (.source, .str o), (.name, .str n)]
  | .clock m => LineField.object ([(.tag, .str InputStep.Tag.clock.name)] ++ (m.map ((.machine, Json.str ·))).toList)

def Target.json : Target → Json
  | .fault g => g.json
  | .response n => LineField.object [(.tag, .str Target.Tag.response.name), (.response, .str n)]
  | .behavior g => g.json
  | .commute a b => LineField.object [(.tag, .str Target.Tag.commute.name), (.firstOwn, a.json), (.secondOwn, b.json)]
  | .pair a b => LineField.object [(.tag, .str Target.Tag.pair.name), (.firstInput, a.json), (.secondInput, b.json)]

def targetField (spec : SpecV) (s : String) (t : Target) : LineField × Json :=
  (.target, match t with
    | .response n =>
      let within := (spec.services.find? (·.name == s)).bind fun (v : ServiceV) =>
        (v.responses.map fun r => (r.name, r.within)).lookup n
      match within with
      | some w => LineField.object [(.tag, .str Target.Tag.response.name), (.response, .str n), (.within, Lean.toJson w)]
      | none => t.json
    | _ => t.json)

/-- A target-level line's target and its key, which `--only` keeps the line by. -/
def targetFields (spec : SpecV) (s : String) (t : Target) : List (LineField × Json) :=
  [targetField spec s t, (.only, Json.str (targetKey s t))]

/-- A path as a line prints it: its components joined by `/`, so a line names a file alike on every platform
(`System.FilePath` joins and walks with `\` on Windows). -/
def linePath (p : System.FilePath) : String :=
  "/".intercalate p.components

section
variable (v : ServiceV) (g : BehaviorTarget)

/-- Whether the last step of the run on `xs` from the initial state shows a class the target aims at, by running the
run in Lean. A written trace rests on this replay (`reach_trace`), not on the solver's model: `modelOf` reads
`(div a 0)`, `(mod a 0)`, a declared function and a selector on a value of another constructor as fixed defaults,
where z3 picks its own values. -/
def lastHits (xs : List (Input v)) : Bool :=
  match xs.getLast? with
  | some x => (classes v x (step v (run v (State.init v) xs.dropLast).1 x)).contains g
  | none => false

def reachTrace {P : List AnySite} (chk : Checked P v) (xs : List (Input v)) :
    Except String TraceFile := do
  let tr ← foundTrace chk xs
  if lastHits v g xs then .ok tr else .error "misses the target"

theorem reach_trace {P : List AnySite} {chk : Checked P v} (hv : v.Equivariant)
    {xs : List (Input v)} {tr : TraceFile} (h : reachTrace v g chk xs = .ok tr) :
    Reads v { State.init v with now := origin tr.numbered } {} tr.numbered ∧
      ∃ ys x, xs = ys ++ [x] ∧ Hits v g x (step v (run v (State.init v) ys).1 x) := by
  simp only [reachTrace, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i tr' htr
    split at h
    · rename_i hit
      cases h
      refine ⟨foundTrace_reads hv htr, ?_⟩
      unfold lastHits at hit
      split at hit
      · rename_i x hx
        obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hx
        refine ⟨ys, x, rfl, ?_⟩
        simp only [List.dropLast_concat, List.contains_iff_mem] at hit
        exact ⟨g, hit, rfl⟩
      · cases hit
    · cases h

end

section
variable (v : ServiceV) (g : FaultTarget) {P : List AnySite} (chk : Ir.Checked P v)

/-- The tries the replay of a fault trace explore wrote may make to bind its names. The trace is the engine's own, so
running out is a tazuna bug, reported as the trace not replaying (`Internal.engine`), never as a verdict; the model's
`tries` bounds only `verify`, which reads another program's traces. -/
def selfReplayTries : Nat := 100000

def breakTrace (xs : List (Input v)) : Except String (TraceFile × Fault) :=
  match xs.getLast? with
  | none => .error "is empty"
  | some x =>
    if hnf : TakenRun (State.init v) xs.dropLast then
      let w := runOf chk { state := State.init v } init_inv xs.dropLast hnf
      match ho : (step v w.state x).outcome with
      | .halted (.fault f) =>
        if g.covers f then
          let lines := w.lines ++ [(w.inLine chk (runOf_inv chk _ _ _ hnf) x (by rw [ho]; nofun)).line]
          let tr : TraceFile := ⟨v.name, lines⟩
          match replayAt v selfReplayTries tr.numbered with
          | .fault n f' =>
            if n == lines.length + 1 && g.covers f' then .ok (tr, f)
            else .error s!"replays to a fault at line {n}, not to the target's at its last"
          | _ => .error "does not replay to its fault"
        else .error s!"faults by {(Halt.fault f).summary}, which the target does not name"
      | _ => .error "does not fault at its last step"
    else .error "does not take a step before its last"

theorem break_trace {xs : List (Input v)} {tr : TraceFile} {f : Fault}
    (h : breakTrace v g chk xs = .ok (tr, f)) :
    ∃ ys x, xs = ys ++ [x] ∧ TakenRun (State.init v) ys ∧
      (step v (run v (State.init v) ys).1 x).outcome = .halted (.fault f) ∧ g.covers f = true ∧
      ∃ f', replayAt v selfReplayTries tr.numbered = .fault (tr.lines.length + 1) f' ∧ g.covers f' = true := by
  unfold breakTrace at h
  split at h
  · cases h
  rename_i x hx
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hx
  split at h
  · rename_i hnf
    dsimp only at h
    split at h
    · rename_i f0 ho
      split at h
      · rename_i hcov
        split at h
        · rename_i n f' hr
          split at h
          · rename_i hok
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            rw [runOf_state] at ho
            simp only [List.dropLast_concat] at hnf ho
            exact ⟨ys, x, rfl, hnf, ho, hcov, f', by rw [hr, hok.1], hok.2⟩
          · cases h
        all_goals cases h
      · cases h
    all_goals cases h
  · cases h

end

end Tazuna.Cli
