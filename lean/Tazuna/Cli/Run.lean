import Tazuna.Cli.Check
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

/-! What prove, explore and search share: their options, the solver pool, the lines of an encoding gap and of a
service's scope, the targets' texts, and the traces explore and search write for a run they found. -/


namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

/-- Why a sat answer gives no line of its own (`Answer.satNoLeanValue`), after the words "a solver model". -/
def noLeanValue : String := "holds a string with a surrogate code point, which no Lean string holds"

/-- The engine bug's words for solver output that does not read as an answer (`Answer.failed`). -/
def solverFailed (output : String) : String :=
  s!"the solver printed what does not read as an answer: {output.trimAscii}"

/-- A service of a checked spec with what its checks give the commands: its membership, so `c.checked` applies, the
bounds its model's scope gives it, and its layout's service environment, which `serviceEnv_ofService` proves is
found. -/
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

/-- Each service of the model's spec, in order, within the bounds the model gives it. -/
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

/-- The input kind as a line's step names it, with `an` naming each answer shape (`answerName`). An answer's slot is
no part of it: no step reads where its request waits (`State.front`). -/
def _root_.Tazuna.Smt.SymInput.text {L : Layout} (an : Fin shs.length → String) : SymInput L v shs n → String
  | .command i .. => "command " ++ (v.commands.get i).name
  | .query i .. => "query " ++ (v.queries.get i).name
  | .answer k .. => an k
  | .unmatched .. => "unmatched answer"
  | .event i _ => (InputKind.event (v.subscribes.get i).source (v.subscribes.get i).name none).text
  | .clock _ none => "clock"
  | .clock _ (some ⟨j, _⟩) => "clock firing " ++ (v.machines.get j).name

/-- The input kind as a question's name holds it: its text, which names it by what the spec calls it, so adding or
removing another kind renames no question; an answer adds its shape's and slot's places, which tell apart answers
of shapes of one content and search's answers at each slot. -/
def _root_.Tazuna.Smt.SymInput.place {L : Layout} (an : Fin shs.length → String) (inp : SymInput L v shs n) : String :=
  match inp with
  | .answer k j .. => s!"{inp.text an} {(k : Nat)} {(j : Nat)}"
  | _ => inp.text an

end

-- Where every prefix starts another digest, the digests are equal, and the whole digest is the meaning.
set_option linter.tazuna.silentDefault false in
/-- The shortest prefix of `d`, of at least 4 characters, that starts none of `others`, as git abbreviates a hash. -/
def abbrevDigest (d : String) (others : List String) : String :=
  let n := ((List.range (d.length + 1)).drop 4).find? (fun k => others.all fun o => o.toList.take k != d.toList.take k)
    |>.getD d.length
  String.ofList (d.toList.take n)

/-- The declared types a layout holds, by their index: those a line about its service can name. -/
def _root_.Tazuna.Smt.Layout.declared (L : Layout) : List Nat :=
  L.types.filterMap fun (t, _) => match t with
    | .adt i .. => some i
    | _ => none

-- A type the table does not declare shows by its index.
set_option linter.tazuna.silentDefault false in
/-- The name a line gives the declared type `i`: its name without its module, as code that imports it unqualified
writes it, and where another type of `scope` of other content has that name too, `~` and the shortest prefix of its
content digest that tells it from theirs (`Content.declText`; owner rule T10, as Unison's `foo#a1b2`). So the module
that declares a type reaches no line, and a suffix depends only on the types of `scope`, a service's layout. -/
def typeName (T : List TypeDecl) (scope : List Nat) (i : Nat) : String :=
  let name (j : Nat) : String := shortName ((T[j]?.map (·.name)).getD s!"type{j}")
  let digest (j : Nat) : String := ((T[j]?.map fun d => Sha256.hex (Content.declText d).toUTF8)).getD ""
  let others := ((scope.filter fun j => j != i && name j == name i).map digest).filter (· != digest i)
  if others.isEmpty then name i else s!"{name i}~{abbrevDigest (digest i) others}"

section
private def eventOf (module ctor : String) : TypeDecl := ⟨s!"{module}.Event", [], [⟨ctor, [⟨none, .int⟩]⟩]⟩

-- Alone, a type shows its name; beside another of that name and other content, each gets its own suffix; beside one of
-- the same content, the two show alike.
#guard typeName [eventOf "a" "Added", eventOf "b" "Removed"] [0] 0 == "Event"
#guard (typeName [eventOf "a" "Added", eventOf "b" "Removed"] [0, 1] 0).startsWith "Event~"
#guard typeName [eventOf "a" "Added", eventOf "b" "Removed"] [0, 1] 0 !=
  typeName [eventOf "a" "Added", eventOf "b" "Removed"] [0, 1] 1
#guard typeName [eventOf "a" "Added", eventOf "b" "Added"] [0, 1] 0 == "Event"
end

-- A type that is no tuple, function or parameter has a name.
set_option linter.tazuna.silentDefault false in
/-- A type as Gleam writes it, each declared type by `name` and every other by its name without its module. -/
partial def tyText (name : Nat → String) : Ty → String
  | .tuple ts => s!"#({", ".intercalate (ts.map (tyText name))})"
  | .fn ps r => s!"fn({", ".intercalate (ps.map (tyText name))}) -> {tyText name r}"
  | .param k => s!"t{k}"
  | .adt i args _ => applied (name i) (args.map (tyText name))
  -- The type table names declared types alone, which the case above shows.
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

/-- The written bounds of the service's scope as lines print them: `collectionsAtMost`, then each bound in the order the
scope lists them, by the field (check rejects a field bound that reads none, `Illegal.bounds`) or the machine it
names. The slots are no part of them: they are how a script holds
values, not what a verdict speaks of. -/
def writtenFields {r : Ty} (b : BoundsV r) : List (String × Json) :=
  [("collectionsAtMost", Lean.toJson b.collectionsAtMostNat), ("bounds", Json.arr (b.bounds.map fun c =>
    Json.mkObj [(match c.of with
      | .instances m _ _ => ("machine", Json.str m)
      | col => ("field", Lean.toJson col.reads)), ("atMost", Lean.toJson c.atMostNat)]).toArray)]

/-- The bounds a line about runs is scoped to, from whether a step can go past the bounds (`left`: a bound question is
not unsat) and whether every input within the written bounds and the initial state fit them: none where neither can
leave them, as every state a run on such inputs reaches is then within them (`run_within`); else the written bounds. -/
def runScope (left fits : Bool) (scope : List (String × Json)) : Option (List (String × Json)) :=
  if left || !fits then some scope else none

/-- A builder's gap as a line. -/
def gapLine (T : List TypeDecl) (L : Layout) (l : Unencodable) : Kind × List (LineField × Json) :=
  (.undecided .unencodable, [(.gap, Json.str (l.text (typeName T L.declared)))])

/-- The options of `prove`, `explore` and `search`: the model `--model` names, if any, the prefix `--only` keeps lines
by, how many solvers run at once, the cache directory, and the wall-clock limit of the run in seconds, if any. -/
structure Options where
  model : Option String := none
  only : Option String := none
  jobs : Nat := 4
  cache : System.FilePath := "prove-cache"
  timeout : Option Nat := none

-- An IR path without a directory part is in the working directory.
set_option linter.tazuna.silentDefault false in
/-- The arguments of `prove`, `explore` and `search` after their own: `--model <name>`, `--only <prefix>`, `--jobs <n>`
and `--timeout <seconds>` in any order, then `--ir <path>`. The cache lives beside the IR, in the user's build
directory. -/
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

/-- The model a run checks in: its name and its values the lines name. -/
structure RunModel where
  name : String
  model : ModelV

/-- The `scope` field of a line whose verdict rests on the model: its name and the values of it the verdict reads. -/
def RunModel.field (m : RunModel) (values : List (String × Json)) : LineField × Json :=
  (.scope, Json.mkObj (("model", Json.str m.name) :: values))

/-- An undecided line with the resource limit it ran out of, where it is an unknown answer, which that limit decides. -/
def RunModel.undecided (m : RunModel) (k : Kind) (fields : List (LineField × Json)) : List (LineField × Json) :=
  match k with
  | .undecided .unknown => fields ++ [m.field [("resourceLimit", Json.num m.model.resourceLimit)]]
  | _ => fields

/-- Prints the engine's bug, as `internal` does, for a stage, which then gives nothing. -/
def stop {α : Type} (message : String) : CliM (Option α) := do
  internal message
  pure none

/-- A job of the solver pool: its argument and its work. A job whose pure work is its point (building a depth) takes
what it builds from as its argument: a job closed over it would have that work floated out of the job by the compiler,
onto the thread that makes the jobs. -/
abbrev Job := Nat × (Nat → IO Unit)

/-- `f` as a job, and where its result lands; none once the pool has run means the job never ran, an engine bug. -/
def Job.of {α : Type} (f : IO α) : IO (Job × IO.Ref (Option α)) := do
  let r ← IO.mkRef none
  pure ((0, fun _ => do r.set (some (← f))), r)

/-- Every job, at most `jobs` at a time, each taken in order by the next free worker. Past the solver's deadline
(`Solver.stopped`, which a solver past the safety net also sets) no worker takes another job, and the call returns at
once without waiting for the jobs that run: their solvers stop themselves, and a job waiting on one that never ran
would never end. A job cut off so never writes its result. -/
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

/-- Every task's result, in order, after all have ended: a batch is read only whole, so which results the reader
sees, and where it stops at an error, does not depend on which task ended first. -/
def waitAll {α : Type} (ts : List (Task (Except IO.Error α))) : IO (List α) := do
  let rs ← ts.mapM fun t => (IO.wait t : IO _)
  rs.mapM IO.ofExcept

/-- `f` holding one of the pool's permits, which bound the jobs of a kind running at once. -/
def withPermit {α : Type} (pool : Std.Semaphore) (f : IO α) : IO α := do
  IO.wait (← pool.acquire).result!
  try f finally pool.release

/-- Whether every question of a dead-target family reads unsat, asked in order: the first answer that is not unsat
settles that the target is not dead, so the rest are not asked. One job asks them all, so which run is a function of
the spec and the solver, not of the schedule. A question's script is built only where its direct key has no answer:
an entry is written only for a question asked from the same inputs, so the kind has that question. -/
def allUnsat (solver : Solver) (cache : System.FilePath) (inputs : List String) :
    List (List String × Thunk (Option TypedScript)) → IO (Except String Bool)
  | [] => pure (.ok true)
  | (name, q) :: rest => do
    let key := directKey inputs name
    let answer ← match ← Solver.cached cache key with
      | some (a, t) =>
        solver.count t
        pure (some (.ok a))
      | none => match q.get with
        | some q => some <$> solver.ask cache key q.script
        | none => pure none
    match answer with
    | none | some (.ok .unsat) => allUnsat solver cache inputs rest
    | some (.ok (.failed out)) => pure (.error (solverFailed out))
    | some (.ok _) => pure (.ok false)
    | some (.error m) => pure (.error m)

/-- The trace of a run a search found, or why it has none. A run whose steps take place (`TakenRun`) and whose inputs
carry only ids from outside or ones an earlier out line showed has a trace, which reads as the spec
(`foundTrace_reads`). -/
def foundTrace {P : List AnySite} {T : List TypeDecl} {v : ServiceV}
    (chk : Ir.Checked P T v) (xs : List (Input v)) : Except String TraceFile :=
  if hnf : TakenRun T (State.init v) xs then
    if knownRun T [] (State.init v) xs then .ok (traceOf chk xs hnf)
    else .error "carries an id no earlier out line showed"
  else
    match (run T v (State.init v) xs).2.zipIdx.find? (!·.1.outcome.taken) with
    | some (r, k) => .error s!"{r.outcome.summary} at step {k + 1}"
    | none => .error "does not take every step"

/-- A found run's trace reads as the spec from the initial state at its first line's time, so verify replays it as
passed unless it runs out of tries (`replayAt_iff`). -/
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

/-- An own kind as a line's text reads it: `own command <name> <label>`, then ` ~<digest>` where needed. -/
def OwnName.text (o : OwnName) : String :=
  let word := match o.kind with
    | .command => "command"
    | .query => "query"
  match o.digest with
  | none => s!"own {word} {o.name} {o.label}"
  | some d => s!"own {word} {o.name} {o.label} ~{d}"

/-- Who checks that an assumption a verdict rests on holds: `verify`, replaying the implementation's traces; the spec's
own semantics, which tazuna's other lines judge; or nothing tazuna runs. -/
inductive CheckedBy where
  | verify
  | semantics
  | none

ctor_names CheckedBy

ctor_names Step.Assumption

/-- One entry of a line's `assumes`: an assumption the verdict rests on, as its kind, what it is about, and who checks
that it holds. -/
inductive Assumed where
  /-- An assumption on runs that the theorems state (`Step.Assumption`), named as its constructor. -/
  | run (a : Step.Assumption)
  /-- The machine fires each timer at most `ms` milliseconds after its deadline (`FiringV.lateByAtMost`). -/
  | timerLate (machine : String) (ms : Int)
  /-- The machine fires each timer at or after its deadline, however late (`FiringV.noBound`). -/
  | timerUnbounded (machine : String)
  /-- An invariant the line took as holding before the step, which the run did not prove. -/
  | invariantTaken (machine : Option String) (rule : String)

/-- Every assumption on runs is a fact of a run the semantics gives; timers are checked by `verify` against the clock
lines (`timerLate`, `timerNotDue`); an invariant taken is a target, judged on its own line. Ids shown before use are
checked by `verify`, which refuses a fresh id no out line showed (`unshownId`), and a step that faults or is refused
leaves its state as it was, with the fault judged on its own target's line. -/
def Assumed.checkedBy : Assumed → CheckedBy
  | .run .idsShownBeforeUse | .timerLate .. | .timerUnbounded _ => .verify
  | .run .stepsTaken | .run .stepsBeforeLastTaken | .invariantTaken .. => .semantics

def Assumed.kind : Assumed → String
  | .run a => a.ctorName
  | .timerLate .. => "timerLate"
  | .timerUnbounded _ => "timerUnbounded"
  | .invariantTaken .. => "invariantTaken"

/-- Where an entry sorts in `assumes`: runs' assumptions in the order the theorems state them, then timers, then
invariants, each by what it is about. -/
def Assumed.key : Assumed → Nat × String × String
  | .run .idsShownBeforeUse => (0, "", "")
  | .run .stepsTaken => (1, "", "")
  | .run .stepsBeforeLastTaken => (2, "", "")
  | .timerLate m _ | .timerUnbounded m => (3, m, "")
  | .invariantTaken none r => (4, "", r)
  | .invariantTaken (some m) r => (4, m, r)

def Assumed.json (a : Assumed) : Json :=
  let about : List (String × Json) := match a with
    | .run _ => []
    | .timerLate m ms => [("machine", .str m), ("ms", Lean.toJson ms)]
    | .timerUnbounded m => [("machine", .str m)]
    | .invariantTaken m r => (m.map (("machine", Json.str ·))).toList ++ [("rule", .str r)]
  .mkObj ([("kind", .str a.kind)] ++ about ++ [("checkedBy", .str a.checkedBy.ctorName)])

/-- A line's `assumes` field: each assumption once, sorted (`Assumed.key`), so the field depends on no order of
the run. -/
def assumesField (as : List Assumed) : LineField × Json :=
  let le (a b : Assumed) : Bool := match a.key, b.key with
    | (i, m, r), (j, n, q) => i < j || (i == j && (m < n || (m == n && r ≤ q)))
  (.assumes, Json.arr (((as.mergeSort le).map Assumed.json).eraseDups).toArray)

/-- How late each machine with timers fires them, as `assumes` entries: the step refuses a clock line that breaks a
bound (`NotEnabled.timerLate`), so every verdict on runs rests on the bounds; a timer with no bound is named too, so a
line shows every timing its verdict rests on. A machine without timers fires none. -/
def _root_.Tazuna.Ir.ServiceV.timerAssumptions (v : ServiceV) : List Assumed :=
  v.machines.filterMap fun m => m.timers.map fun t => match t.firing with
    | .lateByAtMost b => .timerLate m.name b
    | .noBound => .timerUnbounded m.name

/-- A variant as a field, where the kind or class names one. -/
def variantField : Option String → List (String × Json)
  | some k => [("variant", .str k)]
  | none => []

def _root_.Tazuna.Ir.FaultTarget.json : FaultTarget → Json
  | .invariant m r => .mkObj ([("tag", .str "invariant")] ++ (m.map (("machine", Json.str ·))).toList ++ [("rule", .str r)])
  | .ensures c r => .mkObj [("tag", .str "ensures"), ("command", .str c), ("rule", .str r)]
  | .cascade => .mkObj [("tag", .str "cascade")]
  | .effect c => .mkObj [("tag", .str "effect"), ("request", .str c)]

def _root_.Tazuna.Ir.BehaviorTarget.json : BehaviorTarget → Json
  | .accepted c => .mkObj [("tag", .str "accepted"), ("command", .str c)]
  | .rejected c k => .mkObj ([("tag", .str "rejected"), ("command", .str c)] ++ variantField k)
  | .invalidCaller q => .mkObj [("tag", .str "invalid"), ("request", .str q), ("cause", .str "callers")]
  | .invalid q r => .mkObj [("tag", .str "invalid"), ("request", .str q), ("cause", .str "rules"), ("rule", .str r)]
  | .answered q => .mkObj [("tag", .str "answered"), ("query", .str q)]
  | .event k => .mkObj ([("tag", .str "event")] ++ variantField k)
  | .request x n => .mkObj [("tag", .str "request"), ("external", .str x), ("name", .str n)]

def _root_.Tazuna.Ir.InputKind.json : InputKind → Json
  | .command c k => .mkObj ([("tag", .str "command"), ("name", .str c)] ++ variantField k)
  | .query q k => .mkObj ([("tag", .str "query"), ("name", .str q)] ++ variantField k)
  | .answer x n k => .mkObj ([("tag", .str "answer"), ("external", .str x), ("name", .str n)] ++ variantField k)
  | .event o n k =>
    .mkObj ([("tag", .str "event")] ++ (o.map (("source", Json.str ·))).toList ++ [("name", .str n)] ++ variantField k)
  | .clock m => .mkObj ([("tag", .str "clock")] ++ (m.map (("machine", Json.str ·))).toList)

def OwnName.json (o : OwnName) : Json :=
  let kind := match o.kind with
    | .command => "command"
    | .query => "query"
  .mkObj ([("request", .str kind), ("name", .str o.name), ("payload", .str o.label)] ++
    (o.digest.map (("digest", Json.str ·))).toList)

/-- A target as a line's `target` field: a tag naming its kind, and each name as its own field, so names holding
spaces or parentheses never make two targets read alike. -/
def Target.json : Target → Json
  | .fault g => g.json
  | .response n => .mkObj [("tag", .str "response"), ("response", .str n)]
  | .behavior g => g.json
  | .commute a b => .mkObj [("tag", .str "commute"), ("first", a.json), ("second", b.json)]
  | .pair a b => .mkObj [("tag", .str "pair"), ("first", a.json), ("second", b.json)]

/-- A line's `target` field, from the spec. A response's names its time limit as well (`within`, in milliseconds as
the wire writes a duration), since its name says nothing of the time it was checked against. -/
def targetField (spec : SpecV) (s : String) (t : Target) : LineField × Json :=
  (.target, match t with
    | .response n =>
      let within := (spec.services.find? (·.name == s)).bind fun (v : ServiceV) =>
        (v.responses.map fun r => (r.name, r.within)).lookup n
      match within with
      | some w => .mkObj [("tag", .str "response"), ("response", .str n), ("within", Lean.toJson w)]
      | none => t.json
    | _ => t.json)

/-- A target as `--only` reads it. -/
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

/-- The trace explore and search write for a run that reaches the target: the run's trace (`foundTrace`, which reads as
the spec) where its last step shows the target. -/
def reachTrace {P : List AnySite} (chk : Checked P T v) (xs : List (Input v)) :
    Except String TraceFile := do
  let tr ← foundTrace chk xs
  if lastHits T v g xs then .ok tr else .error "misses the target"

/-- A written trace reaches its target. Its lines read as the spec from the initial state at its first line's time,
so verify replays them as passed unless it runs out of tries (`replayAt_iff`), and the last step of its run from the initial state shows a
class the target aims at. -/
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

/-- The trace explore and search write for a run that breaks the target, with the fault: the run on `xs` from the
initial state, run in Lean, takes every step before its last (none faults or is refused) and faults there by a fault
the target covers, and verify replays its trace (the run's lines up to the last step's in line) to a fault the target
covers at its last line; else why not. -/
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

/-- A run explore or search reports as breaking a target does: the run of its inputs from the initial state takes every
step before its last and faults there by a fault the target covers, and verify replays the written trace to such a
fault at its last line. -/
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
