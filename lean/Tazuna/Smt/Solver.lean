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
part of size 10 or more that occurs twice; both limits are raised so every value prints as a term.
The default tactic simplifies under each condition before it searches, which on these scripts takes most of the time and decides nothing
that the search does not. -/
def Solver.header (s : Solver) : List String :=
  [s!"(set-option :rlimit {s.resourceLimit.1})", s!"(set-option :smt.random_seed {s.seed})",
    s!"(set-option :sat.random_seed {s.seed})", "(set-option :pp.max_depth 4294967295)",
    "(set-option :pp.min_alias_size 4294967295)",
    "(set-option :tactic.default_tactic smt)"]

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

/-- The answer the cache keeps of the script; a file that does not read as one, such as a file cut short, keeps none. -/
def Solver.recall (s : Solver) (q : Keyed) : IO (Option Answer) := do
  let path := (Dir.BuildFile.answer s.z3.digest (.of q.key)).place.path
  unless ← path.pathExists do return none
  let some text := String.fromUTF8? (← IO.FS.readBinFile path) | return none
  let a := (Answer.parse text q.shows).named q.names.back
  return if a.cacheable then some a else none

/-- Keeps z3's answer to the script `q`. Another job or run may ask the same script, and Windows replaces no file that
someone is reading, so a write that fails leaves the answer that is there. -/
def Solver.keep (s : Solver) (q : Keyed) (out : String) : IO Unit := do
  let p := (Dir.BuildFile.answer s.z3.digest (.of q.key)).place
  try p.write out catch e => unless ← p.path.pathExists do throw e

def Solver.runKeyed (s : Solver) (q : Keyed) : IO Answer := do
  s.count 1
  if let some a ← s.recall q then return a
  match ← s.runText (q.text ()) with
  | .error a => return a
  | .ok out =>
    let a := (Answer.parse out q.shows).named q.names.back
    if a.cacheable then s.keep q out
    return a

/-! A question is asked in stages, each script's answer deciding the next. `ask` answers a script: the solver, or the
cache alone. -/

section
variable {m : Type → Type} [Monad m] (ask : Keyed → m Answer)

/-- Over-approximate, confirm: asks the abstract variant `abs` of the exact script whose datatypes and variables are
`dts` and `vars` and whose literals are `lits`; an unsat answer is the answer, as `Unsat` reads it. A sat answer is
confirmed by the exact script with the variant's model fixed (`confirmations`, keyed by `fixed`), whose sat answer is
the answer. Where no fixing confirms it, or the variant has no verdict, it decides nothing (none), and the exact script
is the caller's to ask. Output that does not read, the variant's or a confirmation's, is the answer, so a crash never
decides which script answers. -/
def overApprox (dts : List Datatype) (vars : List SmtSort) (lits : List String) (abs : Keyed)
    (fixed : Fixing → Keyed) : m (Option Answer) := do
  match ← ask abs with
  | .unsat => return some .unsat
  | .failed out => return some (.failed out)
  | .sat vs =>
    for fixes in confirmations dts vars lits vs do
      match ← ask (fixed fixes) with
      | .sat ws => return some (.sat ws)
      | .failed out => return some (.failed out)
      | .satNoLeanValue | .unsat | .solverUnknown _ => pure ()
    return none
  | .satNoLeanValue | .solverUnknown _ => return none

/-- Asks the prefix `p`'s script with `goals` added as `askPrefixed` does, except that where its abstract variant
decides nothing it leaves the exact script unasked (none): a cube that can still split is cheaper split. -/
def askOrSplit {t : TermTable} (p : SentPrefix t) (goals : Goals t) : m (Option Answer) := do
  let some (a, k) := p.absAsk goals | some <$> ask (p.exactAsk goals)
  let q := p.exact.get.script
  overApprox ask q.datatypes q.vars a.lits k (fun fixes => p.fixedAsk goals fixes)

def askPrefixed {t : TermTable} (p : SentPrefix t) (goals : Goals t) : m Answer := do
  if let some a ← askOrSplit ask p goals then return a
  ask (p.exactAsk goals)

/-- Asks the weaker question `q`, whose unsat answer alone answers the full one. -/
def askFirst (q : Prefixed) : m (Option Answer) := do
  let k := match q.pre.absAsk q.goals with
    | some (_, k) => k
    | none => q.pre.exactAsk q.goals
  match ← ask k with
  | .unsat => return some .unsat
  | .failed out => return some (.failed out)
  | .sat _ | .satNoLeanValue | .solverUnknown _ => return none

def askStages (first? : Option Prefixed) (q : Unit → Prefixed) : m Answer := do
  if let some first := first? then
    if let some a ← askFirst ask first then return a
  let q := q ()
  askPrefixed ask q.pre q.goals

end

/-- How a question asked in stages comes out from the cache alone, with how many scripts that counts; none where the
cache lacks the answer of one. -/
def Solver.recallStages (s : Solver) (first? : Option Prefixed) (q : Unit → Prefixed) : IO (Option (Answer × Nat)) :=
  ((askStages (m := StateT Nat (OptionT IO)) (fun k => do modify (· + 1); OptionT.mk (s.recall k)) first? q).run 0).run

end Tazuna.Smt
