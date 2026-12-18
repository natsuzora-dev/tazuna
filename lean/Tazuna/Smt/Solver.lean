import Tazuna.Smt.Sent
import Tazuna.Smt.Confirm
import Tazuna.Sha256
import Tazuna.Toolchain
import Tazuna.Dir
import Std.Sync.Semaphore

namespace Tazuna.Smt

/-- A z3 executable that passed the hash check: only an official Z3 `z3Version` build of `z3Builds`, whose answers
every platform checks, runs. `Z3.verified` is its only maker, so a `Solver`, which starts no other executable, asks no
other z3. The check holds for the file as `Z3.verified` read it; a file changed after it is outside what the type can
say. -/
structure Z3 where
  private mk ::
  path : String
  /-- Which z3 build answers, for the cache directory that keeps its answers apart from every other build's: the
  SHA-256 of its executable. -/
  digest : Dir.Digest

/-- The z3 at `path`, refused unless it is an official build. No message names the z3's path, which is the machine's;
the refusal names the cache directory the way the guarantees do, so a user whose cached z3 changed knows what to
delete. -/
def Z3.verified (path : String) : IO Z3 := do
  let refused : IO.Error := .userError s!"the z3 beside the engine is not an official Z3 {z3Version} build that tazuna \
    is checked with: where tazuna fetched the engine, delete tazuna/<version>/<platform>/ in the user cache directory, \
    which holds both, and the next run fetches them again; where TAZUNA_ENGINE names the engine, put the official Z3 \
    {z3Version} build for this platform beside it"
  let binary ← try IO.FS.readBinFile path catch _ => throw refused
  let sha := Sha256.hex binary
  unless z3Builds.contains sha do throw refused
  return ⟨path, .of sha⟩

structure Solver where
  z3 : Z3
  /-- z3's `rlimit` per question; 0 would mean none, so it is positive. -/
  resourceLimit : { n : Nat // 0 < n } := ⟨50000000, by decide⟩
  /-- z3's random seeds, fixed so the same script gets the same answer, model included, on every run (Boogie sets
  the same two options). -/
  seed : Nat := 0
  /-- A safety net against a solver that hangs: a question running longer is killed, and the run ends in an internal
  line, since wall time depends on the machine and no line may. -/
  timeoutMs : Nat := 600000
  gate : Option Std.Semaphore := none
  /-- Set once a question ran past `timeoutMs`: every running question is then killed, and no other starts. -/
  overran : IO.Ref Bool
  running : IO.Ref Nat
  /-- How many scripts the run's questions sent the solver, an answer the cache keeps counted as sent. -/
  scripts : IO.Ref Nat
  /-- Held while a z3 starts. On Windows, Lean's runtime starts a process with every inheritable handle of the engine,
  and the write end of a z3's output pipe stays inheritable until its own start returns; a z3 started in between
  would hold it, so that output would end only when both exited and a quick question could run past the safety net.
  macOS marks a pipe close-on-exec only after making it, the same window. It is one per process because the engine
  makes one Solver per run (`startRun`), whose copies share it; a global would be an initializer, which
  `#check_tazuna_links` refuses as code no proof sees. -/
  starting : Std.Mutex Unit

def Solver.new (z3 : Z3) : IO Solver :=
  return { z3, scripts := ← IO.mkRef 0, overran := ← IO.mkRef false, running := ← IO.mkRef 0, starting := ← Std.Mutex.new () }

def Solver.count (s : Solver) (scripts : Nat) : IO Unit := s.scripts.modify (· + scripts)

def Solver.drain (s : Solver) : IO Unit := do
  while (← s.running.get) > 0 do
    IO.sleep 5

def overranMessage : String :=
  "a solver question ran past the ten-minute safety net on this machine; lower the model's resource_limit"

/-- z3 runs from beside the engine, where the launcher puts the build it fetched, and from nowhere else, so no PATH
decides which z3 answers and no message names a directory of the machine. The path is made absolute once, so the file
`Z3.verified` reads is the one every process starts. -/
def Solver.find : IO Solver := do
  let beside := (← IO.appDir) / (if System.Platform.isWindows then "z3.exe" else "z3")
  unless ← beside.pathExists do
    throw (.userError s!"there is no z3 beside the engine: put the official Z3 {z3Version} build there")
  Solver.new (← Z3.verified (← IO.FS.realPath beside).toString)

/-- Runs z3 with `args` under the safety net: none where it ran past `timeoutMs`, or another question did, and was
killed; else its exit code and what it printed. -/
def Solver.runNetted (s : Solver) (args : Array String) : IO (Option (UInt32 × Except IO.Error String)) := do
  let child ← s.starting.atomically (Dir.spawn s.z3.path args)
  let out ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let deadline := (← IO.monoMsNow) + s.timeoutMs
  while !(← IO.hasFinished out) && (← IO.monoMsNow) < deadline && !(← s.overran.get) do
    IO.sleep 5
  if !(← IO.hasFinished out) then
    child.kill
    let _ ← child.wait
    return none
  return some (← child.wait, out.get)

/-- z3 prints a value with `let` aliases, which values in SMT-LIB's model syntax do not have, beyond depth 5 and for a
part of size 10 or more that occurs twice; both limits are raised so every value prints as a term. -/
def Solver.header (s : Solver) : List String :=
  [s!"(set-option :rlimit {s.resourceLimit.1})", s!"(set-option :smt.random_seed {s.seed})",
    s!"(set-option :sat.random_seed {s.seed})", "(set-option :pp.max_depth 4294967295)",
    "(set-option :pp.min_alias_size 4294967295)"]

/-- z3 reads a file about twice as fast as the same text on stdin with `-in`, so the text goes to a file of its own in
`build/tazuna/scripts`, a write target, deleted once z3 answers. -/
def Solver.runText (s : Solver) (text : String) : IO (Except Answer String) :=
  Dir.BuildFile.scripts.place.scratch ".smt2" text runFile
where
  runFile (path : System.FilePath) : IO (Except Answer String) := do
    let some gate := s.gate | runProcess path
    IO.wait (← gate.acquire).result!
    try runProcess path finally gate.release
  runProcess (path : System.FilePath) : IO (Except Answer String) := do
    s.running.modify (· + 1)
    try
      if ← s.overran.get then throw (.userError overranMessage)
      match ← s.runNetted #["-smt2", path.toString] with
      | none =>
        s.overran.set true
        throw (.userError overranMessage)
      | some (_, .ok text) => return .ok text
      | some (_, .error e) => return .error (.failed s!"the solver's output did not read: {e}")
    finally
      s.running.modify (· - 1)

-- A model values every variable; one the answer does not name is outside its script (`Answer.parse` fails an answer
-- that leaves out one the script asks for), so any value models it.
set_option linter.tazuna.silentDefault false in
def modelOf (vs : List (Nat × Val)) : SolverModel :=
  { vars := fun n => (vs.lookup n).getD default, divZero := fun _ => 0, modZero := fun _ => 0,
    selOther := fun _ _ _ _ => default, defs := fun _ => default, funs := fun _ _ => 0, params := fun _ => default,
    calls := fun _ _ => default, lets := fun _ => default }

def Solver.runKeyed (s : Solver) (q : Keyed) : IO Answer := do
  s.count 1
  let answerFile := (Dir.BuildFile.answer s.z3.digest (.of q.key)).place
  if ← answerFile.path.pathExists then
    return (Answer.parse (← IO.FS.readFile answerFile.path) q.shows).named q.names.back
  match ← s.runText (q.text ()) with
  | .error a => return a
  | .ok out =>
    let a := (Answer.parse out q.shows).named q.names.back
    if a.cacheable then answerFile.write out
    return a

/-- Over-approximate, confirm: asks the abstract variant `abs` of the exact script whose datatypes and variables are
`dts` and `vars` and whose literals are `lits`; an unsat answer is the answer, as `Unsat` reads it. A sat answer is
confirmed by the exact script with the variant's model fixed (`confirmations`, keyed by `fixed`), whose sat answer is
the answer, with the keyed script that gave it, whose kept answer it is. Where no fixing confirms it, or the variant
has no verdict, it decides nothing (none), and the exact script is the caller's to ask. Output that does not read, the
variant's or a confirmation's, is the answer, so a crash never decides which script answers. Every script asked is
cached by its own text. -/
def Solver.overApprox (s : Solver) (dts : List Datatype) (vars : List SmtSort)
    (lits : List String) (abs : Keyed) (fixed : List (Term .bool) → Keyed) : IO (Option (Answer × Keyed)) := do
  match ← s.runKeyed abs with
  | .unsat => return some (.unsat, abs)
  | .failed out => return some (.failed out, abs)
  | .sat vs =>
    for fixes in confirmations dts vars lits vs do
      let q := fixed fixes
      match ← s.runKeyed q with
      | .sat ws => return some (.sat ws, q)
      | .failed out => return some (.failed out, q)
      | .satNoLeanValue | .unsat | .solverUnknown _ => pure ()
    return none
  | .satNoLeanValue | .solverUnknown _ => return none

def Solver.askExact (s : Solver) (p : SentPrefix) (goals : List (Term .bool)) :
    IO (Answer × Keyed) := do
  let q := p.exactAsk goals
  return (← s.runKeyed q, q)

/-- Asks the prefix `p`'s script with `goals` added as `Solver.askPrefixed` does, except that where its abstract
variant decides nothing it leaves the exact script unasked (none): a cube that can still split is cheaper split. -/
def Solver.askOrSplit (s : Solver) (p : SentPrefix) (goals : List (Term .bool)) :
    IO (Option (Answer × Keyed)) := do
  let some (a, k) := p.absAsk goals | some <$> s.askExact p goals
  let q := p.exact.get
  s.overApprox q.script.datatypes q.script.vars a.lits k (fun fixes => p.fixedAsk goals fixes)

def Solver.askPrefixed (s : Solver) (p : SentPrefix) (goals : List (Term .bool)) :
    IO (Answer × Keyed) := do
  if let some r ← s.askOrSplit p goals then return r
  s.askExact p goals

/-- A question as the solver is sent it: the prefix it shares with other questions, built once for all of them where
one of them is sent, and its place among them. -/
structure Prefixed where
  {n : Nat}
  pre : Thunk (SharedPrefix n)
  place : Fin n

/-- The prefix of `s` with the goals of the questions asked after it, built where one of them is sent first. It is
made of the script and the goals alone, so the pool thread that builds it reaches only those. -/
def SharedPrefix.later (s : TreeScript) (asks : List (List (Term .bool))) (header : List String) :
    Thunk (SharedPrefix asks.length) :=
  Thunk.mk fun _ => s.sharedPrefix header asks

/-- The script as a question of its own: its prefix holds no assertion. -/
def TreeScript.prefixed (s : TreeScript) (header : List String) : Prefixed :=
  ⟨SharedPrefix.later { s with asserts := [] } [s.asserts] header, ⟨0, by simp⟩⟩

def Solver.runCached (s : Solver) (q : Prefixed) : IO (Answer × Keyed) :=
  let (p, gs) := q.pre.get.sentFor q.place
  s.askPrefixed p gs

def directKey (inputs name : List String) : String := Sha256.hex (frame [frame inputs, frame name]).toUTF8

def entryText (q : Keyed) (scripts : Nat) : String :=
  let nums (ns : List Nat) : String := " ".intercalate (ns.map toString)
  q.key ++ "\n" ++ nums q.names.back.toList ++ "\n" ++ nums q.shows ++ s!"\n{scripts}"

def entryOf (text : String) : Option (String × Array Nat × List Nat × Nat) :=
  let nums (line : String) : Option (List Nat) := ((line.splitOn " ").filter (· ≠ "")).mapM String.toNat?
  match text.splitOn "\n" with
  | [key, back, shows, scripts] => do
    pure (key, (← nums back).toArray, ← nums shows, ← scripts.toNat?)
  | _ => none

def Solver.cached (s : Solver) (direct : String) : IO (Option (Answer × Nat)) := do
  let entry := (Dir.BuildFile.direct s.z3.digest (.of direct)).place.path
  if ← entry.pathExists then
    let some (key, back, shows, t) := entryOf (← IO.FS.readFile entry) | return none
    let answerFile := (Dir.BuildFile.answer s.z3.digest (.of key)).place.path
    if ← answerFile.pathExists then
      return some ((Answer.parse (← IO.FS.readFile answerFile) shows).named back, t)
  return none

/-- The answer the cache keeps under the direct key, its scripts counted as sent. -/
def Solver.recall (s : Solver) (direct : String) : IO (Option Answer) := do
  let some (a, t) ← s.cached direct | return none
  s.count t
  return some a

/-- Asks z3 the script, without looking in the cache first, and keeps the answer under the direct key. -/
def Solver.askUncached (s : Solver) (direct : String) (script : Prefixed) : IO Answer := do
  let entry := (Dir.BuildFile.direct s.z3.digest (.of direct)).place
  let mine ← IO.mkRef 0
  let (a, q) ← { s with scripts := mine }.runCached script
  let t ← mine.get
  s.count t
  if a.cacheable then entry.write (entryText q t)
  return a

def Solver.ask (s : Solver) (direct : String) (script : Prefixed) : IO Answer := do
  if let some a ← s.recall direct then return a
  s.askUncached direct script

end Tazuna.Smt
