import Tazuna.Smt.Sent
import Tazuna.Smt.Confirm
import Tazuna.Sha256
import Std.Sync.Semaphore

/-! Running the solver. Each script runs in its own solver process, which reads the script from a file and prints its
answer on stdout; the process boundary contains a solver crash, and a run past its time is killed. This is the one
place that knows the solver is z3: its executable, its command line, and the header lines outside standard SMT-LIB,
its resource limit and its random seeds. -/

namespace Tazuna.Smt

/-- What stopped a run before every target was done, as Go's `context.Cause` tells a deadline from a cancellation:
its `--timeout` deadline passed, or a solver ran past the wall-clock safety net. -/
inductive RunStop.Cause where
  | timeout
  | safetyNet

def RunStop.Cause.name : RunStop.Cause → String
  | timeout => "timeout"
  | safetyNet => "safetyNet"

/-- What stops a run before every target is done, which all its solvers share: its `--timeout` deadline
(`IO.monoMsNow`), and a cause a stop records, none until one does and then the first one's, as Go's `context.Cause`
keeps the first cancellation's. -/
structure RunStop where
  deadline : Option Nat
  cause : IO.Ref (Option RunStop.Cause)

def RunStop.new (deadline : Option Nat) : IO RunStop := return { deadline, cause := ← IO.mkRef none }

def RunStop.halt (s : RunStop) (c : RunStop.Cause) : IO Unit := s.cause.modify (·.or (some c))

def RunStop.deadlinePassed (s : RunStop) : IO Bool := do
  match s.deadline with
  | some d => return d ≤ (← IO.monoMsNow)
  | none => return false

/-- What stopped the run, if anything has; reads only. A recorded cause comes first: the safety net records itself
only while the deadline has not passed, so it stopped the run first. Else a passed deadline stopped it. -/
def RunStop.stoppedBy (s : RunStop) : IO (Option RunStop.Cause) := do
  if let some c ← s.cause.get then return some c
  if ← s.deadlinePassed then return some .timeout
  return none

def RunStop.stopped (s : RunStop) : IO Bool := return (← s.stoppedBy).isSome

structure Tally where
  scripts : Nat := 0
  bytes : Nat := 0
  largest : Nat := 0

def Tally.add (a b : Tally) : Tally := ⟨a.scripts + b.scripts, a.bytes + b.bytes, max a.largest b.largest⟩

structure Solver where
  path : String
  /-- z3's deterministic resource limit, so one z3 build gives the same script the same verdict on any machine. prove
  and search take it from the model (`resource_limit`); this default is smt-check's. -/
  resourceLimit : Nat := 50000000
  /-- z3's random seeds, fixed so the same script gets the same answer, model included, on every run (Boogie sets
  the same two options). -/
  seed : Nat := 0
  /-- The wall-clock safety net: the process is killed after this many ms, a hundred times what the resource limit
  takes on a laptop, so the resource limit stops z3 first on any machine that runs it. Where it fires anyway, the run
  stops for `safetyNet` (`stop`), as at its deadline: no answer depends on the machine's speed. -/
  timeoutMs : Nat := 600000
  /-- Where set, a solver process runs only while it holds one of the gate's permits, which bound the solvers running
  at once whatever number of threads build scripts. -/
  gate : Option Std.Semaphore := none
  /-- The run's stop: once it stopped, for its `--timeout` deadline or the safety net, no solver process starts, a
  running one is killed, and the call throws, so the question it served gets no answer rather than a wrong one. -/
  stop : Option RunStop := none
  /-- How many solver processes run, so a run cut off waits for every one it killed (`Solver.drain`). -/
  running : Option (IO.Ref Nat) := none
  tally : Option (IO.Ref Tally) := none

def Solver.within (s : Solver) (runStop : RunStop) : Solver := { s with stop := some runStop }

def Solver.stopped (s : Solver) : IO Bool := do
  match s.stop with
  | some r => r.stopped
  | none => return false

def Solver.count (s : Solver) (t : Tally) : IO Unit := do
  if let some r := s.tally then r.modify (·.add t)

/-- Waits until no solver process runs: each one past the deadline kills itself within a few milliseconds. -/
def Solver.drain (s : Solver) : IO Unit := do
  if let some r := s.running then
    while (← r.get) > 0 do
      IO.sleep 5

/-- What a solver call throws past the run's deadline or the safety net. -/
def cutOff : IO.Error := .userError "the run's --timeout passed, or a solver ran past the wall-clock safety net"

/-- z3 beside the engine's executable, where the launcher puts the z3 it fetched with the engine; else the first z3 on
PATH, as for an engine built from lean/ that `TAZUNA_ENGINE` names (`z3.exe` on Windows in both places). The path is
made absolute once, so the file `Solver.digest` reads is the one every process starts: on Windows, starting a bare name
searches the engine's directory and the current directory before PATH. -/
def Solver.find : IO Solver := do
  let file := if System.Platform.isWindows then "z3.exe" else "z3"
  let beside := (← IO.appDir) / file
  let found ← if ← beside.pathExists then pure beside else onPath file
  return { path := (← IO.FS.realPath found).toString, running := some (← IO.mkRef 0),
           stop := some (← RunStop.new none) }
where
  onPath (file : String) : IO System.FilePath := do
    let some dirs ← IO.getEnv "PATH" | throw (.userError s!"{file} is not beside the engine and PATH is not set")
    for d in dirs.splitOn System.SearchPath.separator.toString do
      let candidate := System.FilePath.mk d / file
      if ← candidate.pathExists then return candidate
    throw (.userError s!"{file} is not beside the engine or on PATH")

/-- z3 prints a value with `let` aliases, which values in SMT-LIB's model syntax do not have, beyond depth 5 and for a
part of size 10 or more that occurs twice; both limits are raised so every value prints as a term. -/
def Solver.header (s : Solver) : List String :=
  [s!"(set-option :rlimit {s.resourceLimit})", s!"(set-option :smt.random_seed {s.seed})",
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
      if ← s.stopped then throw cutOff
      let child ← IO.Process.spawn
        { cmd := s.path, args := #["-smt2", path.toString], stdin := .null, stdout := .piped, stderr := .null }
      let out ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
      let deadline := (← IO.monoMsNow) + s.timeoutMs
      while !(← IO.hasFinished out) && (← IO.monoMsNow) < deadline && !(← s.stopped) do
        IO.sleep 5
      if !(← IO.hasFinished out) then
        if let some r := s.stop then unless ← r.stopped do r.halt .safetyNet
        child.kill
        let _ ← child.wait
        throw cutOff
      let _ ← child.wait
      match out.get with
      | .ok text => return .ok text
      | .error e => return .error (.failed s!"the solver's output did not read: {e}")
    finally
      if let some r := s.running then r.modify (· - 1)

/-- Which z3 build answers, for the cache directory that keeps its answers apart from every other build's: the
SHA-256 of its executable and of the version it prints, which also tells apart builds that load their solver from a
shared library. -/
def Solver.digest (s : Solver) : IO String := do
  let binary := Sha256.hex (← IO.FS.readBinFile s.path)
  let out ← IO.Process.output { cmd := s.path, args := #["-version"] }
  return Sha256.hex (frame [binary, out.stdout.trimAscii.toString]).toUTF8

-- A sat answer names every variable its script asks for (`Answer.parse`), and a question's script asks for all of
-- them (`TypedScript.script`), so the default is never read.
set_option linter.tazuna.silentDefault false in
/-- The values the solver gave, as a model. -/
def modelOf (vs : List (Nat × Val)) : Model :=
  { vars := fun n => (vs.lookup n).getD default, divZero := fun _ => 0, modZero := fun _ => 0,
    selOther := fun _ _ _ _ => default, defs := fun _ => default, funs := fun _ _ => 0 }

/-- Why a script has no text (`ScriptPrefix.extend`): a shared term without a sort. The encoder builds none, but no
theorem states it, so where it happens it is an engine bug, never a spec's undecided line. -/
def noText : String :=
  "the script has a shared term without a sort; the encoder builds none (unproved)"

/-- Writes `text` to `file` so that no reader sees part of it: into a part file this writer creates for itself,
renamed over `file` once written, as mkstemp and rename do. Every file a later run reads is written so (cache files,
traces, snapshots; scripts/check holds the rule), since a killed run would otherwise leave part of one, and jobs that
ask one script, or runs that share a cache, write one file at once; a shared part name let one writer truncate or
rename away the other's. -/
def writeWhole (file : System.FilePath) (text : String) : IO Unit := do
  let pid ← IO.Process.getPID
  for k in List.range 1024 do
    let part : System.FilePath := s!"{file}.{pid}-{k}.part"
    -- writeNew fails where the name is taken, by a writer that is still writing or by a run that stopped mid-write.
    let claimed ← try IO.FS.withFile part .writeNew (·.putStr text); pure true
      catch | .alreadyExists .. => pure false | e => throw e
    if claimed then
      IO.FS.rename part file
      return
  throw (.userError s!"no free part file name beside {file}")

/-- Runs the keyed script, or reads its answer from the cache directory `dir` under its key, as ccache and Bazel key
results by a digest of their inputs, so the cache keeps no script. The text holds the solver's header (resource limit,
seeds) and `dir` is the z3 build's (`Solver.digest`), so a raised limit or another z3 asks again. Only a decided answer is kept
(`Answer.decided`): never output that does not read, nor an unknown whose reason may depend on the machine. -/
def Solver.runKeyed (s : Solver) (dir : System.FilePath) (q : Keyed) : IO Answer := do
  s.count ⟨1, q.utf8Bytes, q.utf8Bytes⟩
  let answerFile := dir / (q.key ++ ".answer")
  if ← answerFile.pathExists then
    return (Answer.parse (← IO.FS.readFile answerFile) q.shows).named q.names.back
  match ← s.runText (q.text ()) with
  | .error a => return a
  | .ok out =>
    let a := (Answer.parse out q.shows).named q.names.back
    if a.decided then
      IO.FS.createDirAll dir
      writeWhole answerFile out
    return a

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
answer is the answer; where no fixing confirms it, or the variant has no verdict, `exact` answers. Output that does not
read, the variant's or a confirmation's, is the answer, so a crash never decides which script answers. Every script
asked is cached by its own text. -/
def Solver.overApprox (s : Solver) (dir : System.FilePath) (dts : List Datatype) (vars : List SmtSort)
    (lits : List String) (abs : Keyed) (fixed : List Term → Option Keyed) (exact : IO Asked) : IO Asked := do
  match ← s.runKeyed dir abs with
  | .unsat => return .answered .unsat abs
  | .failed out => return .answered (.failed out) abs
  | .sat vs =>
    for fixes in confirmations dts vars lits vs do
      if let some q := fixed fixes then
        match ← s.runKeyed dir q with
        | .sat ws => return .answered (.sat ws) q
        | .failed out => return .answered (.failed out) q
        | .satNoLeanValue | .unsat | .solverUnknown _ => pure ()
    exact
  | .satNoLeanValue | .solverUnknown _ => exact

/-- Asks what the solver reads for the prefix `p`'s script with `goals` added: its abstract variant first where it
has one (`Solver.overApprox`), else the exact script, each written by `p` (`exact_text`, `abs_text`). Without
`fallback`, an abstract variant that decides nothing answers unknown instead of asking the exact script: a cube that
can still split is cheaper split (`Asked.notAsked`). Each answer read from the cache directory `dir` where kept. -/
def Solver.askPrefixed (s : Solver) (dir : System.FilePath) (p : SentPrefix) (goals : List Term)
    (fallback : Bool := true) : IO Asked := do
  let exact : IO Asked := do
    let some q := p.exactAsk goals | return .noText
    return .answered (← s.runKeyed dir q) q
  let some (a, k) := p.absAsk goals | exact
  let some q := p.exact.get | return .noText
  s.overApprox dir q.script.datatypes q.script.vars a.lits k (fun fixes => p.fixedAsk goals fixes)
    (if fallback then exact else pure .notAsked)

/-- Asks a script, shared (`Script.shared`), as the empty prefix with all its assertions (`whole_exact_text`,
`whole_abs_text`), its abstract variant naming the script's own literals; an engine bug where a script has no text
(`noText`). -/
def Solver.runCached (s : Solver) (dir : System.FilePath) (script : Script) :
    IO (Except String (Answer × Keyed)) := do
  let e := script.shared
  let p := ({ e with asserts := [] } : Script).sentPrefix s.header e.lits
  return match ← s.askPrefixed dir p e.asserts with
    | .answered a q => .ok (a, q)
    | .notAsked => .error "an exact script was left unasked"
    | .noText => .error noText

/-- A question's direct key, as ccache's direct mode keys a result by a digest of the compiler, its options and the
source files instead of the preprocessed text, and Bazel keys an action by the digests of its command and inputs: the
SHA-256 of `inputs`, everything the engine reads to build the question's script, and of `name`, which of their
questions it is. -/
def directKey (inputs name : List String) : String := Sha256.hex (frame [frame inputs, frame name]).toUTF8

/-- A direct key's entry: the text key of the script whose answer decided, then the datatype each of its datatype
numbers stands for (`DtNames.back`) and the variables it asks values of (`Keyed.shows`), to read the answer back
without building the script, then what asking it sent the solver (`Tally`), which a run that reads the entry tallies
as sent. -/
def entryText (q : Keyed) (t : Tally) : String :=
  let nums (ns : List Nat) : String := " ".intercalate (ns.map toString)
  q.key ++ "\n" ++ nums q.names.back.toList ++ "\n" ++ nums q.shows ++ s!"\n{t.scripts} {t.bytes} {t.largest}"

/-- The text key, the datatype numbers, the variables and the tally an entry holds; none for text that is no entry,
such as an entry an older engine wrote. -/
def entryOf (text : String) : Option (String × Array Nat × List Nat × Tally) :=
  let nums (line : String) : Option (List Nat) := ((line.splitOn " ").filter (· ≠ "")).mapM String.toNat?
  match text.splitOn "\n" with
  | [key, back, shows, tally] => do
    match tally.splitOn " " with
    | [n, b, l] => pure (key, (← nums back).toArray, ← nums shows, ⟨← n.toNat?, ← b.toNat?, ← l.toNat?⟩)
    | _ => none
  | _ => none

def Solver.cached (dir : System.FilePath) (direct : String) : IO (Option (Answer × Tally)) := do
  let entry := dir / "direct" / direct
  if ← entry.pathExists then
    let some (key, back, shows, t) := entryOf (← IO.FS.readFile entry) | return none
    let answerFile := dir / (key ++ ".answer")
    if ← answerFile.pathExists then
      return some ((Answer.parse (← IO.FS.readFile answerFile) shows).named back, t)
  return none

/-- Asks a script as `Solver.runCached` does, first reading the answer its direct key `direct` (`directKey`) names in
the cache directory `dir`, without building the script: the key's entry holds the text key of the script whose answer
decided and its datatype numbers (`entryText`). That trusts the engine to build the same script from the same inputs, as it is deterministic. Where the entry
or its answer is missing (another spec, another engine), the script's text keys still find each answer kept, and the
entry is written for a decided answer (`Answer.decided`), as `Solver.runKeyed` keeps one. -/
def Solver.ask (s : Solver) (dir : System.FilePath) (direct : String) (script : Script) :
    IO (Except String Answer) := do
  if let some (a, t) ← Solver.cached dir direct then
    s.count t
    return .ok a
  let entry := dir / "direct" / direct
  let mine ← IO.mkRef ({} : Tally)
  let result ← { s with tally := some mine }.runCached dir script
  let t ← mine.get
  s.count t
  match result with
  | .error m => return .error m
  | .ok (a, q) =>
    if a.decided then
      IO.FS.createDirAll (dir / "direct")
      writeWhole entry (entryText q t)
    return .ok a

/-- A question to the solver that owns its call: the script and how its answer reads as a result. Nothing pairs answers with questions by position. -/
structure Obligation (α : Type) where
  /-- Which question of its spec it is, unique among them: its direct key's part (`directKey`). -/
  name : List String
  script : Script
  read : Answer → α

end Tazuna.Smt
