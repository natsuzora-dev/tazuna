import Tazuna.Smt.Sent
import Tazuna.Smt.Confirm
import Tazuna.Smt.Sha256
import Std.Sync.Semaphore

/-! Running the solver. Each script runs in its own solver process, which reads the script from a file and prints its
answer on stdout; the process boundary contains a solver crash, and a run past its time is killed. This is the one
place that knows the solver is z3: its executable, its command line, and the header lines outside standard SMT-LIB,
its resource limit and its random seeds. -/

namespace Tazuna.Smt

structure Solver where
  path : String
  /-- z3's deterministic resource limit, so one z3 build gives the same script the same verdict on any machine. prove
  and search take it from the model (`resource_limit`); this default is smt-check's. -/
  rlimit : Nat := 50000000
  /-- z3's random seeds, fixed so the same script gets the same answer, model included, on every run (Boogie sets
  the same two options). -/
  seed : Nat := 0
  /-- The wall-clock safety net: the process is killed after this many ms, a hundred times what the resource limit
  takes on a laptop, so the resource limit stops z3 first on any machine that runs it. Where it fires anyway, the run
  stops as at its deadline (`stalled`): no answer depends on the machine's speed. -/
  timeoutMs : Nat := 600000
  /-- Where set, a solver process runs only while it holds one of the gate's permits, which bound the solvers running
  at once whatever number of threads build scripts. -/
  gate : Option Std.Semaphore := none
  /-- The run's wall-clock deadline (`IO.monoMsNow`), from `--timeout`: past it no solver process starts, a running
  one is killed, and the call throws, so the question it served gets no answer rather than a wrong one. -/
  deadline : Option Nat := none
  /-- How many solver processes run, so a run cut off waits for every one it killed (`Solver.drain`). -/
  running : Option (IO.Ref Nat) := none
  /-- Set once a solver process ran past the safety net (`timeoutMs`): from then on the run is past its deadline. -/
  stalled : Option (IO.Ref Bool) := none

/-- Whether the run's deadline has passed, or a solver ran past the safety net. -/
def Solver.past (s : Solver) : IO Bool := do
  if let some r := s.stalled then
    if ← r.get then return true
  match s.deadline with
  | some d => return (← IO.monoMsNow) ≥ d
  | none => return false

/-- Waits until no solver process runs: each one past the deadline kills itself within a few milliseconds. -/
def Solver.drain (s : Solver) : IO Unit := do
  if let some r := s.running then
    while (← r.get) > 0 do
      IO.sleep 5

/-- What a solver call throws past the run's deadline or the safety net. -/
def cutOff : IO.Error := .userError "the run's --timeout passed, or a solver ran past the wall-clock safety net"

/-- z3 beside the engine's executable, where the launcher puts the z3 it fetched with the engine; else z3 on PATH, as
for an engine built from lean/ that `TAZUNA_ENGINE` names. -/
def Solver.find : IO Solver := do
  let beside := (← IO.appDir) / (if System.Platform.isWindows then "z3.exe" else "z3")
  let path := if ← beside.pathExists then beside.toString else "z3"
  return { path, running := some (← IO.mkRef 0), stalled := some (← IO.mkRef false) }

/-- z3 prints a value with `let` aliases, which values in SMT-LIB's model syntax do not have, beyond depth 5 and for a
part of size 10 or more that occurs twice; both limits are raised so every value prints as a term. -/
def Solver.header (s : Solver) : List String :=
  [s!"(set-option :rlimit {s.rlimit})", s!"(set-option :smt.random_seed {s.seed})",
    s!"(set-option :sat.random_seed {s.seed})", "(set-option :pp.max_depth 4294967295)",
    "(set-option :pp.min_alias_size 4294967295)"]

/-- Runs one script's text: what the solver printed, or why it printed nothing to read. z3 reads a file about twice as
fast as the same text on stdin with `-in`, so the text goes to a temporary file. -/
def Solver.runText (s : Solver) (text : String) : IO (Except Answer String) :=
  IO.FS.withTempFile fun h path => do
    h.putStr text
    h.flush
    runFile path
where
  runFile (path : System.FilePath) : IO (Except Answer String) := do
    let some gate := s.gate | runProcess path
    IO.wait (← gate.acquire).result!
    try runProcess path finally gate.release
  runProcess (path : System.FilePath) : IO (Except Answer String) := do
    -- Counted before the deadline is read, so a process that starts is one `drain` waits for.
    if let some r := s.running then r.modify (· + 1)
    try
      if ← s.past then throw cutOff
      let child ← IO.Process.spawn
        { cmd := s.path, args := #["-smt2", path.toString], stdin := .null, stdout := .piped, stderr := .null }
      let out ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
      let deadline := (← IO.monoMsNow) + s.timeoutMs
      while !(← IO.hasFinished out) && (← IO.monoMsNow) < deadline && !(← s.past) do
        IO.sleep 5
      if !(← IO.hasFinished out) then
        child.kill
        let _ ← child.wait
        if let some r := s.stalled then r.set true
        throw cutOff
      let _ ← child.wait
      match out.get with
      | .ok text => return .ok text
      | .error e => return .error (.failed s!"the solver's output did not read: {e}")
    finally
      if let some r := s.running then r.modify (· - 1)

/-- The executable `s.path` names: itself where it has a directory part, else the first one on PATH, as starting the
process finds it. -/
def Solver.executable (s : Solver) : IO System.FilePath := do
  let path : System.FilePath := s.path
  if path.components.length > 1 then return path
  let some dirs ← IO.getEnv "PATH" | throw (.userError s!"{s.path} has no directory and PATH is not set")
  for d in dirs.splitOn System.SearchPath.separator.toString do
    let candidate := System.FilePath.mk d / path
    if ← candidate.pathExists then return candidate
  throw (.userError s!"{s.path} is not on PATH")

/-- Which z3 build answers, for the cache directory that keeps its answers apart from every other build's: the
SHA-256 of its executable and of the version it prints, which also tells apart builds that load their solver from a
shared library. -/
def Solver.digest (s : Solver) : IO String := do
  let binary := Sha256.hex (← IO.FS.readBinFile (← s.executable))
  let out ← IO.Process.output { cmd := s.path, args := #["-version"] }
  return Sha256.hex (frame [binary, out.stdout.trimAscii.toString]).toUTF8

-- A script's answer reports every variable it declares, so the default is never read.
set_option linter.tazuna.silentDefault false in
/-- The values the solver gave, as a model. -/
def modelOf (vs : List (Nat × Val)) : Model :=
  { vars := fun n => (vs.lookup n).getD default, divZero := fun _ => 0, modZero := fun _ => 0,
    selOther := fun _ _ _ _ => default, defs := fun _ => default, funs := fun _ _ => 0 }

/-- Why a script has no text (`ScriptPrefix.extend`): a shared term without a sort. The encoder builds none, but no
theorem states it, so where it happens it is an engine bug, never a spec's undecided line. -/
def noText : String :=
  "the script has a shared term without a sort; the encoder builds none (unproved)"

/-- Runs one script and reads the answer; smt-check's runner, which reads a script without text as unknown. -/
def Solver.run (s : Solver) (script : Script) : IO Answer := do
  let some p := script.written s.header | return .failed noText
  match ← s.runText p.parts.text with
  | .ok out => return (Answer.parse out).named p.names.back
  | .error a => return a

/-- Runs the keyed script, or reads its answer from the cache directory `dir` under its key, as ccache and Bazel key
results by a digest of their inputs, so the cache keeps no script. The text holds the solver's header (resource limit,
seeds) and `dir` is the z3 build's (`Solver.digest`), so a raised limit or another z3 asks again. Only a decided answer is kept
(`Answer.decided`): never output that does not read. -/
def Solver.runKeyed (s : Solver) (dir : System.FilePath) (q : Keyed) : IO Answer := do
  let answerFile := dir / (q.key ++ ".answer")
  if ← answerFile.pathExists then
    return (Answer.parse (← IO.FS.readFile answerFile)).named q.names.back
  match ← s.runText (q.text ()) with
  | .error a => return a
  | .ok out =>
    let a := (Answer.parse out).named q.names.back
    if a.decided then
      IO.FS.createDirAll dir
      -- A run stopped mid-write leaves no answer file to misread.
      let partFile := answerFile.withExtension "part"
      IO.FS.writeFile partFile out
      IO.FS.rename partFile answerFile
    return a

/-- The answer with each name the solver gave as a code (`Script.sent`) read as its name. -/
def Answer.uncode (ids : Option Nat) (a : Answer) : Answer :=
  match ids, a with
  | some d, .sat vs => .sat (vs.map fun (n, v) => (n, v.uncode d))
  | _, a => a

/-- What asking a question gave: an answer with the keyed script that gave it, whose kept answer it is; no
question, where the abstract variant decided nothing and the exact script was left unasked; or no text to send
(`noText`). -/
inductive Asked where
  | answered (a : Answer) (q : Keyed)
  | notAsked
  | noText

/-- Over-approximate, confirm, fall back: asks the abstract variant `abs` of the exact script whose datatypes and
variables are `dts` and `vars` and whose literals are `lits`; an unsat answer is the answer, as `Unsat` reads it. A sat
answer is confirmed by the exact script with the variant's model fixed (`confirmations`, keyed by `fixed`), whose sat
answer is the answer; where no fixing confirms it, or the variant has no verdict, `exact` answers. Every script asked
is cached by its own text, and an answer's names are read back (`Answer.uncode`). -/
def Solver.overApprox (s : Solver) (dir : System.FilePath) (ids : Option Nat) (dts : List Datatype) (vars : List Srt)
    (lits : List String) (abs : Keyed) (fixed : List Term → Option Keyed) (exact : IO Asked) : IO Asked := do
  match ← s.runKeyed dir abs with
  | .unsat => return .answered .unsat abs
  | .sat vs =>
    for fixes in confirmations dts vars lits vs do
      if let some q := fixed fixes then
        if let .sat ws ← s.runKeyed dir q then return .answered ((Answer.sat ws).uncode ids) q
    exact
  | _ => exact

/-- Asks what the solver reads for the prefix `p`'s script with `goals` added: its abstract variant first where it
has one (`Solver.overApprox`), else the exact script, each written by `p` (`exact_text`, `abs_text`). Without
`fallback`, an abstract variant that decides nothing answers unknown instead of asking the exact script: a cube that
can still split is cheaper split (`Asked.notAsked`). Each answer read from the cache directory `dir` where kept, names
read back where `ids` is the id datatype (`Answer.uncode`). -/
def Solver.askPrefixed (s : Solver) (dir : System.FilePath) (ids : Option Nat) (p : SentPrefix) (goals : List Term)
    (fallback : Bool := true) : IO Asked := do
  let exact : IO Asked := do
    let some q := p.exactAsk goals | return .noText
    return .answered ((← s.runKeyed dir q).uncode ids) q
  let some (a, k) := p.absAsk goals | exact
  let some (q, _, _) := p.sent goals | return .noText
  s.overApprox dir ids q.script.datatypes q.script.vars a.lits k (fun fixes => p.fixedAsk goals fixes)
    (if fallback then exact else pure .notAsked)

/-- Asks what the solver reads for a script (`Script.sent`, `ids` being the id datatype if the script has one), as
the empty prefix with all its assertions (`whole_exact_text`, `whole_abs_text`), its abstract variant naming the
script's own literals; an engine bug where a script has no text (`noText`). -/
def Solver.runCached (s : Solver) (dir : System.FilePath) (ids : Option Nat) (script : Script) :
    IO (Except String (Answer × Keyed)) := do
  let e := script.sent ids
  let p := ({ e with asserts := [] } : Script).sentPrefix none s.header e.lits
  return match ← s.askPrefixed dir ids p e.asserts with
    | .answered a q => .ok (a, q)
    | .notAsked => .error "an exact script was left unasked"
    | .noText => .error noText

/-- A question's direct key, as ccache's direct mode keys a result by a digest of the compiler, its options and the
source files instead of the preprocessed text, and Bazel keys an action by the digests of its command and inputs: the
SHA-256 of `inputs`, everything the engine reads to build the question's script, and of `name`, which of their
questions it is. -/
def directKey (inputs name : List String) : String := Sha256.hex (frame [frame inputs, frame name]).toUTF8

/-- A direct key's entry: the text key of the script whose answer decided, then the datatype each of its datatype
numbers stands for (`DtNames.back`), to read the answer back without building the script. -/
def entryText (q : Keyed) : String := q.key ++ "\n" ++ " ".intercalate (q.names.back.toList.map toString)

/-- The text key and the datatype numbers an entry holds; none for text that is no entry. -/
def entryOf (text : String) : Option (String × Array Nat) :=
  match text.splitOn "\n" with
  | [key, nums] => do pure (key, (← ((nums.splitOn " ").filter (· ≠ "")).mapM String.toNat?).toArray)
  | _ => none

/-- The answer the direct key `direct` names in the cache directory `dir`, where the entry and its answer are kept. -/
def Solver.cached (dir : System.FilePath) (direct : String) (ids : Option Nat) : IO (Option Answer) := do
  let entry := dir / "direct" / direct
  if ← entry.pathExists then
    let some (key, back) := entryOf (← IO.FS.readFile entry) | return none
    let answerFile := dir / (key ++ ".answer")
    if ← answerFile.pathExists then
      return some (((Answer.parse (← IO.FS.readFile answerFile)).named back).uncode ids)
  return none

/-- Asks a script as `Solver.runCached` does, first reading the answer its direct key `direct` (`directKey`) names in
the cache directory `dir`, without building the script: the key's entry holds the text key of the script whose answer
decided and its datatype numbers (`entryText`). That trusts the engine to build the same script from the same inputs, as it is deterministic. Where the entry
or its answer is missing (another spec, another engine), the script's text keys still find each answer kept, and the
entry is written for a decided answer (`Answer.decided`), as `Solver.runKeyed` keeps one. -/
def Solver.ask (s : Solver) (dir : System.FilePath) (direct : String) (ids : Option Nat) (script : Script) :
    IO (Except String Answer) := do
  if let some a ← Solver.cached dir direct ids then return .ok a
  let entry := dir / "direct" / direct
  match ← s.runCached dir ids script with
  | .error m => return .error m
  | .ok (a, q) =>
    if a.decided then
      IO.FS.createDirAll (dir / "direct")
      let partFile := entry.withExtension "part"
      IO.FS.writeFile partFile (entryText q)
      IO.FS.rename partFile entry
    return .ok a

/-- A question to the solver that owns its call: the script, the id datatype if it has one, and how its answer reads
as a result. Nothing pairs answers with questions by position. -/
structure Obligation (α : Type) where
  /-- Which question of its spec it is, unique among them: its direct key's part (`directKey`). -/
  name : List String
  script : Script
  ids : Option Nat
  read : Answer → α

end Tazuna.Smt
