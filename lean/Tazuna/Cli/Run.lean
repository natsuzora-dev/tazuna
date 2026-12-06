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


namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def noLeanValue : String := "holds a string with a surrogate code point, which no Lean string holds"

def solverFailed (output : String) : String :=
  s!"the solver printed what does not read as an answer: {output.trimAscii}"

structure CheckedService (c : CheckedSpec) where
  v : ServiceV
  mem : v ∈ c.spec.services
  b : BoundsV v.records
  senv : ServiceEnv (Layout.ofService v b) v (shapes v)

def serviceEnvOf {L : Layout} {v : ServiceV} {tys : TermTys v} (h : ∃ senv, ServiceEnv.of L v tys (shapes v) = .ok senv) :
    ServiceEnv L v (shapes v) :=
  match e : ServiceEnv.of L v tys (shapes v) with
  | .ok senv => senv
  | .error _ => False.elim (by obtain ⟨_, h⟩ := h; rw [e] at h; cases h)

def CheckedModel.services (cm : CheckedModel) : List (CheckedService cm.checked) :=
  cm.checked.spec.services.attach.map fun ⟨v, hv⟩ =>
    ⟨v, hv, cm.bounds v hv, serviceEnvOf (serviceEnv_ofService (bnd := cm.bounds v hv) hv)⟩

abbrev CheckedService.L {c : CheckedSpec} (s : CheckedService c) : Layout := Layout.ofService s.v s.b

theorem CheckedService.coded {c : CheckedSpec} (s : CheckedService c) : StateCoded s.L s.v :=
  stateCoded_ofService c.program.defs (c.checked s.v s.mem)

theorem CheckedService.callerData {c : CheckedSpec} (s : CheckedService c) : s.v.caller.isData = true :=
  (c.checked s.v s.mem).callerData

section
variable {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

def requesterText : {ks : List Ty} → RequesterShape ks → String
  | _, .machine m _ => m
  | _, .reaction r => r

def _root_.Tazuna.Smt.SymInput.step {L : Layout} (an : Fin shs.length → InputStep) : SymInput L v shs n → InputStep
  | .command i .. => .command (v.commands.get i).name
  | .query i .. => .query (v.queries.get i).name
  | .answer k .. => an k
  | .unmatched .. => .unmatched
  | .event i _ => .event (v.subscriptions.get i).source (v.subscriptions.get i).name
  | .clock _ none => .clock none
  | .clock _ (some ⟨j, _⟩) => .clock (some (v.machines.get j).name)

def _root_.Tazuna.Smt.SymInput.place {L : Layout} (an : Fin shs.length → InputStep) (inp : SymInput L v shs n) : String :=
  match inp with
  | .answer k j .. => s!"{(inp.step an).text} {(k : Nat)} {(j : Nat)}"
  | _ => (inp.step an).text

end

-- Where every prefix starts another digest, the digests are equal, and the whole digest is the meaning.
set_option linter.tazuna.silentDefault false in
def abbrevDigest (d : String) (others : List String) : String :=
  let n := ((List.range (d.length + 1)).drop 4).find? (fun k => others.all fun o => o.toList.take k != d.toList.take k)
    |>.getD d.length
  String.ofList (d.toList.take n)

def _root_.Tazuna.Smt.Layout.declared (L : Layout) : List Nat :=
  L.types.filterMap fun (t, _) => match t with
    | .adt i .. => some i
    | _ => none

-- A type the table does not declare shows by its index.
set_option linter.tazuna.silentDefault false in
def typeName (T : List TypeDecl) (scope : List Nat) (i : Nat) : String :=
  let name (j : Nat) : String := shortName ((T[j]?.map (·.name)).getD s!"type{j}")
  let digest (j : Nat) : String := ((T[j]?.map fun d => Sha256.hex (Content.declText d).toUTF8)).getD ""
  let others := ((scope.filter fun j => j != i && name j == name i).map digest).filter (· != digest i)
  if others.isEmpty then name i else s!"{name i}~{abbrevDigest (digest i) others}"

section
private def eventOf (module ctor : String) : TypeDecl := ⟨s!"{module}.Event", [], [⟨ctor, [⟨none, .int⟩]⟩]⟩

#guard typeName [eventOf "a" "Added", eventOf "b" "Removed"] [0] 0 == "Event"
#guard (typeName [eventOf "a" "Added", eventOf "b" "Removed"] [0, 1] 0).startsWith "Event~"
#guard typeName [eventOf "a" "Added", eventOf "b" "Removed"] [0, 1] 0 !=
  typeName [eventOf "a" "Added", eventOf "b" "Removed"] [0, 1] 1
#guard typeName [eventOf "a" "Added", eventOf "b" "Added"] [0, 1] 0 == "Event"
end

-- A type that is no tuple, function or parameter has a name.
set_option linter.tazuna.silentDefault false in
partial def tyText (name : Nat → String) : Ty → String
  | .tuple ts => s!"#({", ".intercalate (ts.map (tyText name))})"
  | .fn ps r => s!"fn({", ".intercalate (ps.map (tyText name))}) -> {tyText name r}"
  | .param k => s!"t{k}"
  | .adt i args _ => applied (name i) (args.map (tyText name))
  | t => match t.head? [] with
    | some (n, args) => applied (shortName n) (args.map (tyText name))
    | none => reprStr t

def _root_.Tazuna.Smt.Unencodable.text (name : Nat → String) : Unencodable → String
  | .function t => s!"a value of {tyText name t} is a function where a term is needed"
  | .equality t => s!"== on {tyText name t} has no term"
  | .dynamicName => "a handle, command or query named by a value that is no literal"
  | .builtin n => s!"the built-in {n} has no terms"
  | .effectClosure => "a kept function returns effects"
  | .unsortable t => s!"a value of {tyText name t} holds a type variable or a structure value"
  | .slots t => s!"a value the spec writes of {tyText name t} holds more items than its bounds give"
  | .tableKey t => s!"a value of {tyText name t} holds a table whose key is no plain value"

def writtenFields {r : Ty} (b : BoundsV r) : List (LineField × Json) :=
  [(.bounds, LineField.object [(.atMost, Lean.toJson b.atMostNat), (.except, Json.arr (b.except.map fun c =>
    LineField.object [(match c.of with
      | .instances m _ _ => (.machine, Json.str m)
      | col => (.field, Json.arr (col.reads.toList.map Json.str).toArray)), (.atMost, Lean.toJson c.atMostNat)]).toArray)])]

def runScope (left fits : Bool) (scope : List (LineField × Json)) : Option (List (LineField × Json)) :=
  if left || !fits then some scope else none

def gapLine (T : List TypeDecl) (L : Layout) (l : Unencodable) : Kind × List (LineField × Json) :=
  (.undecided .unencodable, [(.gap, Json.str (l.text (typeName T L.declared)))])

structure Options where
  model : Option String := none
  only : Option String := none
  jobs : Nat := 4
  cache : System.FilePath := "prove-cache"
  timeout : Option Nat := none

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
    | "--timeout" :: n :: rest => n.toNat?.bind fun t => go { o with timeout := some t } rest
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

def runAll (solver : Solver) (jobs : Nat) (xs : Array Job) : IO Unit := do
  let next ← IO.mkRef 0
  let worker : IO Unit := do
    repeat
      if ← solver.stopped then break
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < xs.size then
        try xs[i].2 xs[i].1
        catch e => if ← solver.stopped then break else throw e
      else break
  let tasks ← (List.range (max jobs 1)).mapM fun _ => IO.asTask worker (prio := .dedicated)
  while !(← tasks.allM fun t => IO.hasFinished t) && !(← solver.stopped) do
    IO.sleep 20
  if ← solver.stopped then
    solver.drain
    return
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => throw e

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

def foundTrace {P : List AnySite} {T : List TypeDecl} {v : ServiceV}
    (chk : Ir.Checked P T v) (xs : List (Input v)) : Except String TraceFile :=
  if hnf : TakenRun T (State.init v) xs then
    if knownRun T [] (State.init v) xs then .ok (traceOf chk xs hnf)
    else .error "carries an id no earlier out line showed"
  else
    match (run T v (State.init v) xs).2.zipIdx.find? (!·.1.outcome.taken) with
    | some (r, k) => .error s!"{r.outcome.summary} at step {k + 1}"
    | none => .error "does not take every step"

theorem foundTrace_reads {P : List AnySite} {T : List TypeDecl} {v : ServiceV}
    {chk : Ir.Checked P T v} (hv : v.Equivariant) {xs : List (Input v)} {tr : TraceFile}
    (h : foundTrace chk xs = .ok tr) : Reads T v { State.init v with now := origin tr.numbered } {} tr.numbered := by
  unfold foundTrace at h
  split at h
  · rename_i hnf
    split at h
    · rename_i hkn
      cases h
      exact traceOf_reads chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ hnf hkn
    · cases h
  · split at h <;> cases h

def _root_.Tazuna.Ir.FaultTarget.text : FaultTarget → String
  | .invariant none r => "invariant " ++ r
  | .invariant (some m) r => m ++ " invariant " ++ r
  | .ensures c r => c ++ " ensures " ++ r
  | .cascade => "cascade bound"
  | .effect c => "effect " ++ c ++ " accepted"

def _root_.Tazuna.Ir.BehaviorTarget.text : BehaviorTarget → String
  | .accepted c => c ++ " accepted"
  | .rejected c (some k) => c ++ " rejected " ++ k
  | .rejected c none => c ++ " rejected"
  | .invalidCaller q => q ++ " invalid (not in callers)"
  | .invalid q r => q ++ " invalid " ++ r
  | .answered q => q ++ " answered"
  | .event (some k) => "event " ++ k
  | .event none => "event"
  | .request x n => "request " ++ x ++ "." ++ n

def OwnName.text (o : OwnName) : String :=
  let word := match o.kind with
    | .command => "command"
    | .query => "query"
  match o.digest with
  | none => s!"own {word} {o.name} {o.label}"
  | some d => s!"own {word} {o.name} {o.label} ~{d}"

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
    | .event o n v => (o.map ((.source, Json.str ·))).toList ++ [(.name, .str n)] ++ variantField v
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
  | .event o n => LineField.object ([(.tag, .str InputStep.Tag.event.name)] ++ (o.map ((.source, Json.str ·))).toList ++
    [(.name, .str n)])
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

/-- A path as a line prints it: its components joined by `/`, so a line names a file alike on every platform
(`System.FilePath` joins and walks with `\` on Windows). -/
def linePath (p : System.FilePath) : String :=
  "/".intercalate p.components

def Target.text : Target → String
  | .fault g => g.text
  | .response n => "response " ++ n
  | .behavior g => g.text
  | .commute a b => a.text ++ " and " ++ b.text ++ " commute"
  | .pair a b => a.text ++ " then " ++ b.text

section
variable (T : List TypeDecl) (v : ServiceV) (g : BehaviorTarget)

/-- Whether the last step of the run on `xs` from the initial state shows a class the target aims at, by running the
run in Lean. A written trace rests on this replay (`reach_trace`), not on the solver's model: `modelOf` reads
`(div a 0)`, `(mod a 0)`, a declared function and a selector on a value of another constructor as fixed defaults,
where z3 picks its own values. -/
def lastHits (xs : List (Input v)) : Bool :=
  match xs.getLast? with
  | some x => (classes T v x (step T v (run T v (State.init v) xs.dropLast).1 x)).contains g
  | none => false

def reachTrace {P : List AnySite} (chk : Checked P T v) (xs : List (Input v)) :
    Except String TraceFile := do
  let tr ← foundTrace chk xs
  if lastHits T v g xs then .ok tr else .error "misses the target"

theorem reach_trace {P : List AnySite} {chk : Checked P T v} (hv : v.Equivariant)
    {xs : List (Input v)} {tr : TraceFile} (h : reachTrace T v g chk xs = .ok tr) :
    Reads T v { State.init v with now := origin tr.numbered } {} tr.numbered ∧
      ∃ ys x, xs = ys ++ [x] ∧ Hits T v g x (step T v (run T v (State.init v) ys).1 x) := by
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
variable (T : List TypeDecl) (v : ServiceV) (g : FaultTarget) {P : List AnySite} (chk : Ir.Checked P T v)

def breakTrace (xs : List (Input v)) : Except String (TraceFile × Fault) :=
  match xs.getLast? with
  | none => .error "is empty"
  | some x =>
    if hnf : TakenRun T (State.init v) xs.dropLast then
      let w := runOf chk { state := State.init v } init_inv xs.dropLast hnf
      match ho : (step T v w.state x).outcome with
      | .halted (.fault f) =>
        if g.covers f then
          let lines := w.lines ++ [(w.inLine chk (runOf_inv chk _ _ _ hnf) x (by rw [ho]; nofun)).line]
          let tr : TraceFile := ⟨v.name, lines⟩
          match replayAt T v tr.numbered with
          | .fault n f' =>
            if n == lines.length + 1 && g.covers f' then .ok (tr, f)
            else .error s!"replays to a fault at line {n}, not to the target's at its last"
          | _ => .error "does not replay to its fault"
        else .error s!"faults by {(Halt.fault f).summary}, which the target does not name"
      | _ => .error "does not fault at its last step"
    else .error "does not take a step before its last"

theorem break_trace {xs : List (Input v)} {tr : TraceFile} {f : Fault}
    (h : breakTrace T v g chk xs = .ok (tr, f)) :
    ∃ ys x, xs = ys ++ [x] ∧ TakenRun T (State.init v) ys ∧
      (step T v (run T v (State.init v) ys).1 x).outcome = .halted (.fault f) ∧ g.covers f = true ∧
      ∃ f', replayAt T v tr.numbered = .fault (tr.lines.length + 1) f' ∧ g.covers f' = true := by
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
