import Tazuna.Smt.Sent
import Tazuna.Smt.Confirm
import Tazuna.Sha256
import Tazuna.Version
import Std.Sync.Semaphore

namespace Tazuna.Smt

inductive RunStop.Cause where
  | timeout
  | safetyNet

def RunStop.Cause.name : RunStop.Cause → String
  | timeout => "timeout"
  | safetyNet => "safetyNet"

/-- What stops a run: `cause` holds the first reason, and the deadline's timer writes `.timeout` there when it
passes. -/
structure RunStop where
  timer : Option (Task (Except IO.Error Unit))
  cause : IO.Ref (Option RunStop.Cause)

def RunStop.halt (s : RunStop) (c : RunStop.Cause) : IO Unit := s.cause.modify (·.or (some c))

def RunStop.new (deadline : Option Nat) : IO RunStop := do
  let cause ← IO.mkRef none
  let timer ← deadline.mapM fun d => IO.asTask (prio := .dedicated) do
    IO.sleep (d - (← IO.monoMsNow)).toUInt32
    cause.modify (·.or (some .timeout))
  return { timer, cause }

def RunStop.deadlinePassed (s : RunStop) : IO Bool := do
  match s.timer with
  | some t => IO.hasFinished t
  | none => return false

def RunStop.stoppedBy (s : RunStop) : IO (Option RunStop.Cause) := s.cause.get

def RunStop.stopped (s : RunStop) : IO Bool := return (← s.stoppedBy).isSome

structure Tally where
  scripts : Nat := 0
  bytes : Nat := 0
  largest : Nat := 0

def Tally.add (a b : Tally) : Tally := ⟨a.scripts + b.scripts, a.bytes + b.bytes, max a.largest b.largest⟩

structure Solver where
  path : String
  /-- z3's `rlimit` per question; 0 would mean none, so it is positive. -/
  resourceLimit : { n : Nat // 0 < n } := ⟨50000000, by decide⟩
  /-- z3's random seeds, fixed so the same script gets the same answer, model included, on every run (Boogie sets
  the same two options). -/
  seed : Nat := 0
  timeoutMs : Nat := 600000
  gate : Option Std.Semaphore := none
  stop : RunStop
  running : IO.Ref Nat
  tally : IO.Ref Tally

def Solver.new (path : String) (stop : RunStop) (tally : IO.Ref Tally) : IO Solver :=
  return { path, stop, tally, running := ← IO.mkRef 0 }

def Solver.stopped (s : Solver) : IO Bool := s.stop.stopped

def Solver.count (s : Solver) (t : Tally) : IO Unit := s.tally.modify (·.add t)

def Solver.drain (s : Solver) : IO Unit := do
  while (← s.running.get) > 0 do
    IO.sleep 5

def cutOff : IO.Error := .userError "the run's --timeout passed, or a solver ran past the wall-clock safety net"

/-- The path is made absolute once, so the file `Solver.digest` reads is the one every process starts: on Windows,
starting a bare name searches the engine's directory and the current directory before PATH. -/
def Solver.find (stop : RunStop) (tally : IO.Ref Tally) : IO Solver := do
  let file := if System.Platform.isWindows then "z3.exe" else "z3"
  let beside := (← IO.appDir) / file
  let found ← if ← beside.pathExists then pure beside else onPath file
  Solver.new (← IO.FS.realPath found).toString stop tally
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
  [s!"(set-option :rlimit {s.resourceLimit.1})", s!"(set-option :smt.random_seed {s.seed})",
    s!"(set-option :sat.random_seed {s.seed})", "(set-option :pp.max_depth 4294967295)",
    "(set-option :pp.min_alias_size 4294967295)"]

/-- z3 reads a file about twice as fast as the same text on stdin with `-in`, so the text goes to a temporary file. -/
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
    s.running.modify (· + 1)
    try
      if ← s.stopped then throw cutOff
      let child ← IO.Process.spawn
        { cmd := s.path, args := #["-smt2", path.toString], stdin := .null, stdout := .piped, stderr := .null }
      let out ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
      let deadline := (← IO.monoMsNow) + s.timeoutMs
      while !(← IO.hasFinished out) && (← IO.monoMsNow) < deadline && !(← s.stopped) do
        IO.sleep 5
      if !(← IO.hasFinished out) then
        unless ← s.stop.stopped do s.stop.halt .safetyNet
        child.kill
        let _ ← child.wait
        throw cutOff
      let _ ← child.wait
      match out.get with
      | .ok text => return .ok text
      | .error e => return .error (.failed s!"the solver's output did not read: {e}")
    finally
      s.running.modify (· - 1)

/-- Which z3 build answers, for the cache directory that keeps its answers apart from every other build's: the
SHA-256 of its executable and of the version it prints, which also tells apart builds that load their solver from a
shared library. A z3 of another version than `z3Version` is refused, since the answers are promised for that one. -/
def Solver.digest (s : Solver) : IO String := do
  let binary := Sha256.hex (← IO.FS.readBinFile s.path)
  let out ← IO.Process.output { cmd := s.path, args := #["-version"] }
  let printed := out.stdout.trimAscii.toString
  unless (printed.splitOn " ")[2]? == some z3Version do
    throw (.userError s!"{s.path} prints \"{printed}\", but tazuna runs Z3 {z3Version}: put the official Z3 \
      {z3Version} build beside the engine or first on PATH")
  return Sha256.hex (frame [binary, printed]).toUTF8

-- A model values every variable; one the answer does not name is outside its script (`Answer.parse` fails an answer
-- that leaves out one the script asks for), so any value models it.
set_option linter.tazuna.silentDefault false in
def modelOf (vs : List (Nat × Val)) : Model :=
  { vars := fun n => (vs.lookup n).getD default, divZero := fun _ => 0, modZero := fun _ => 0,
    selOther := fun _ _ _ _ => default, defs := fun _ => default, funs := fun _ _ => 0 }

-- The one in-place write, to a part file no other writer names.
set_option linter.tazuna.wholeWrite false in
def writeWhole (file : System.FilePath) (text : String) : IO Unit := do
  let pid ← IO.Process.getPID
  for k in List.range 1024 do
    let part : System.FilePath := s!"{file}.{pid}-{k}.part"
    let claimed ← try IO.FS.withFile part .writeNew (·.putStr text); pure true
      catch | .alreadyExists .. => pure false | e => throw e
    if claimed then
      IO.FS.rename part file
      return
  throw (.userError s!"no free part file name beside {file}")

def Solver.runKeyed (s : Solver) (dir : System.FilePath) (q : Keyed) : IO Answer := do
  s.count ⟨1, q.utf8Bytes, q.utf8Bytes⟩
  let answerFile := dir / (q.key ++ ".answer")
  if ← answerFile.pathExists then
    return (Answer.parse (← IO.FS.readFile answerFile) q.shows).named q.names.back
  match ← s.runText (q.text ()) with
  | .error a => return a
  | .ok out =>
    let a := (Answer.parse out q.shows).named q.names.back
    if a.cacheable then
      IO.FS.createDirAll dir
      writeWhole answerFile out
    return a

/-- Over-approximate, confirm: asks the abstract variant `abs` of the exact script whose datatypes and variables are
`dts` and `vars` and whose literals are `lits`; an unsat answer is the answer, as `Unsat` reads it. A sat answer is
confirmed by the exact script with the variant's model fixed (`confirmations`, keyed by `fixed`), whose sat answer is
the answer, with the keyed script that gave it, whose kept answer it is. Where no fixing confirms it, or the variant
has no verdict, it decides nothing (none), and the exact script is the caller's to ask. Output that does not read, the
variant's or a confirmation's, is the answer, so a crash never decides which script answers. Every script asked is
cached by its own text. -/
def Solver.overApprox (s : Solver) (dir : System.FilePath) (dts : List Datatype) (vars : List SmtSort)
    (lits : List String) (abs : Keyed) (fixed : List (Term .bool) → Keyed) : IO (Option (Answer × Keyed)) := do
  match ← s.runKeyed dir abs with
  | .unsat => return some (.unsat, abs)
  | .failed out => return some (.failed out, abs)
  | .sat vs =>
    for fixes in confirmations dts vars lits vs do
      let q := fixed fixes
      match ← s.runKeyed dir q with
      | .sat ws => return some (.sat ws, q)
      | .failed out => return some (.failed out, q)
      | .satNoLeanValue | .unsat | .solverUnknown _ => pure ()
    return none
  | .satNoLeanValue | .solverUnknown _ => return none

def Solver.askExact (s : Solver) (dir : System.FilePath) (p : SentPrefix) (goals : List (Term .bool)) :
    IO (Answer × Keyed) := do
  let q := p.exactAsk goals
  return (← s.runKeyed dir q, q)

/-- Asks the prefix `p`'s script with `goals` added as `Solver.askPrefixed` does, except that where its abstract
variant decides nothing it leaves the exact script unasked (none): a cube that can still split is cheaper split. -/
def Solver.askOrSplit (s : Solver) (dir : System.FilePath) (p : SentPrefix) (goals : List (Term .bool)) :
    IO (Option (Answer × Keyed)) := do
  let some (a, k) := p.absAsk goals | some <$> s.askExact dir p goals
  let q := p.exact.get
  s.overApprox dir q.script.datatypes q.script.vars a.lits k (fun fixes => p.fixedAsk goals fixes)

def Solver.askPrefixed (s : Solver) (dir : System.FilePath) (p : SentPrefix) (goals : List (Term .bool)) :
    IO (Answer × Keyed) := do
  if let some r ← s.askOrSplit dir p goals then return r
  s.askExact dir p goals

def Solver.runCached (s : Solver) (dir : System.FilePath) (script : Script) : IO (Answer × Keyed) := do
  let e := script.shared
  s.askPrefixed dir (({ e with asserts := [] } : Script).sentPrefix s.header e.lits) e.asserts

def directKey (inputs name : List String) : String := Sha256.hex (frame [frame inputs, frame name]).toUTF8

def entryText (q : Keyed) (t : Tally) : String :=
  let nums (ns : List Nat) : String := " ".intercalate (ns.map toString)
  q.key ++ "\n" ++ nums q.names.back.toList ++ "\n" ++ nums q.shows ++ s!"\n{t.scripts} {t.bytes} {t.largest}"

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

def Solver.ask (s : Solver) (dir : System.FilePath) (direct : String) (script : Script) : IO Answer := do
  if let some (a, t) ← Solver.cached dir direct then
    s.count t
    return a
  let entry := dir / "direct" / direct
  let mine ← IO.mkRef ({} : Tally)
  let (a, q) ← { s with tally := mine }.runCached dir script
  let t ← mine.get
  s.count t
  if a.cacheable then
    IO.FS.createDirAll (dir / "direct")
    writeWhole entry (entryText q t)
  return a

structure Obligation (α : Type) where
  /-- Which question of its spec it is, unique among them: its direct key's part (`directKey`). -/
  name : List String
  script : Script
  read : Answer → α

end Tazuna.Smt
