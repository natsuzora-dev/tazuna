import Tazuna.Cli.Prove
import Tazuna.Cli.Verify
import Tazuna.Explore.Walk

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Trace Tazuna.Explore

/-! ## Workers

A run of the walk reads the spec's code all the time, and tasks that read one copy of it count the references to it on the
same memory: two of them run slower than one. So each worker makes the spec again from its IR and runs on its own copy. -/

/-- A copy of the spec, which only checking the same IR makes. -/
abbrev SpecCopy (c : CheckedRoot) : Type := { s : SpecParts // s = c.spec }

def SpecCopy.make (c : CheckedRoot) : SpecCopy c :=
  match h : checkSpec c.ir c.root with
  | .ok s => ⟨s, Except.ok.inj (h.symm.trans c.checkSpec)⟩
  | .error _ => absurd (h.symm.trans c.checkSpec) nofun

def SpecCopy.run {c : CheckedRoot} (copy : SpecCopy c) (sv : CheckedService c.spec.checked)
    {In Out : {T : Ir.Program} → ServiceV T → Type} (f : {T : Ir.Program} → (v : ServiceV T) → [Runnable v] → In v → Out v)
    (x : In sv.v) : Out sv.v :=
  let ⟨s, hs⟩ := copy
  match hv : s.checked.spec.services[sv.pos]? with
  | some v =>
    have h : (⟨s.load.program, v⟩ : (T : Ir.Program) × ServiceV T) = ⟨c.spec.load.program, sv.v⟩ := by
      subst hs
      rw [Option.some.inj (hv.symm.trans sv.at_pos)]
    have := (s.checked.sound v (List.mem_of_getElem? hv)).runnable
    cast (congrArg (fun s => Out s.2) h) (f v (cast (congrArg (fun s => In s.2) h.symm) x))
  | none => absurd hv (by subst hs; simp [sv.at_pos])

/-- Threads that each run what they are asked, first asked first, on their own copy of the spec. `ready` has a permit for
each question that waits in `asked`, and once closed for each thread. -/
structure Workers (c : CheckedRoot) where
  asked : IO.Ref (List (SpecCopy c → BaseIO Unit))
  ready : Std.Semaphore
  threads : Nat

def Workers.start (c : CheckedRoot) (threads : Nat) : BaseIO (Workers c) := do
  let ws : Workers c := ⟨← IO.mkRef [], ← Std.Semaphore.new 0, threads⟩
  for _ in List.range threads do
    let _ ← BaseIO.asTask (prio := .dedicated) do
      let copy := SpecCopy.make c
      repeat
        IO.wait (← ws.ready.acquire).result!
        let next ← ws.asked.modifyGet fun asked => (asked.head?, asked.tail)
        let some job := next | break
        job copy
  return ws

/-- Only once nothing is asked any more. -/
def Workers.close {c : CheckedRoot} (ws : Workers c) : BaseIO Unit := do
  for _ in List.range ws.threads do ws.ready.release

def Workers.ask {c : CheckedRoot} (ws : Workers c) (sv : CheckedService c.spec.checked)
    {In Out : {T : Ir.Program} → ServiceV T → Type} [Nonempty (Out sv.v)]
    (f : {T : Ir.Program} → (v : ServiceV T) → [Runnable v] → In v → Out v) (x : In sv.v) : BaseIO (Task (Out sv.v)) := do
  let answer ← IO.Promise.new
  ws.asked.modify (· ++ [fun copy => answer.resolve (copy.run sv f x)])
  ws.ready.release
  return answer.result!

/-! ## Judges -/

section
variable {v : ServiceV T} [Runnable v]

/-- What the judge of the target says of the run on `xs`: it shows the target, ending in the fault for a fault target,
and `tr` is its trace. `reach_trace`, `break_trace` and `late_trace` say what that means. -/
def Aimed.Shows (chk : Ir.Checked v) (xs : List (Input v)) (tr : TraceFile) : (t : Aimed v) → t.target.MetFault → Prop
  | ⟨.behavior g, _⟩, _ => reachTrace v g chk xs = .ok tr
  | ⟨.fault g, _⟩, f => breakTrace chk g xs = .ok (tr, f)
  | ⟨.deadline _, ⟨j, _⟩⟩, _ => lateTrace chk v.deadlines[j] xs = .ok tr

/-- A run that the target's judge accepted. -/
structure Found (chk : Ir.Checked v) (t : Aimed v) where
  run : List (Input v)
  trace : TraceFile
  fault : t.target.MetFault
  shows : t.Shows chk run trace fault

def Found.of (chk : Ir.Checked v) (t : Aimed v) (xs : List (Input v)) : Except String (Found chk t) :=
  match t with
  | ⟨.behavior g, _⟩ => match h : reachTrace v g chk xs with
    | .ok tr => .ok ⟨xs, tr, (), h⟩
    | .error e => .error e
  | ⟨.fault g, _⟩ => match h : breakTrace chk g xs with
    | .ok (tr, f) => .ok ⟨xs, tr, f, h⟩
    | .error e => .error e
  | ⟨.deadline _, ⟨j, _⟩⟩ => match h : lateTrace chk v.deadlines[j] xs with
    | .ok tr => .ok ⟨xs, tr, (), h⟩
    | .error e => .error e

def Found.end {chk : Ir.Checked v} {t : Aimed v} (f : Found chk t) : ExploreEnd t.target := .met f.trace f.run.length f.fault

/-- prove's verdict on a target explore is to look for. -/
def JudgedTarget.open? (t : JudgedTarget v) : Option {p : ProveEnd T t.target // p.verdict.open = true} :=
  match t.judgment? with
  | some (.proved p) => if h : p.verdict.open then some ⟨p, h⟩ else none
  | some (.explored ..) | none => none

def JudgedTarget.explored (t : JudgedTarget v) (p : {p : ProveEnd T t.target // p.verdict.open = true})
    (e : ExploreEnd t.target) : JudgedTarget v :=
  { t with judgment? := some (.explored p.1 p.2 e) }

/-- Every fault a step ends in is of a target of the service, so no fault a walk meets goes without a line. -/
theorem faults_targeted {c : CheckedSpec T W} (p : Proven c) {sr : ServiceTargets c} (hsr : sr ∈ p.services) (s : State sr.sv.v)
    (x : Input sr.sv.v) {f : Fault} (hf : (step sr.sv.v s x).outcome = .halted (.fault f)) :
    ∀ a ∈ f.atoms, ∃ t ∈ sr.targets, t.target = .fault a :=
  fun a ha => p.faults sr hsr a (faultTargets_cover_runnable s x f hf a ha)

/-! ## The last run's examples -/

/-- The inputs of a trace a run wrote, with the names that writing them again gives. -/
def inputsAgain (chk : Ir.Checked v) : (run : Recording v) → PendingInv run.state → List Line → Option (List (Input v))
  | _, _, [] => some []
  | run, hinv, line :: lines =>
    if !line.isIn then inputsAgain chk run hinv lines else
    match readIn v run.state run.names line with
    | .error _ => none
    | .ok (x, _) =>
      if hx : (step v run.state x).outcome.taken = true then
        (x :: ·) <$> inputsAgain chk (run.input chk hinv x hx) (step_inv run.state hinv x) lines
      else some [x]

/-- The run in the target's file from an earlier run, where it still shows the target and every state before its last step
is within the model's bounds, as in a run the walk finds. -/
def exampleOf {c : CheckedSpec T W} (sv : CheckedService c) (t : Aimed sv.v) :
    IO (Option (Found (c.checked sv.v sv.mem) t)) := do
  let v := sv.v
  let chk := c.checked v sv.mem
  let .ok text ← (IO.FS.readFile (Dir.generatedAt (t.target.file v.name)).path).toBaseIO | return none
  return do
    let (of, lines) ← (readTrace c.spec text).toOption
    guard (of.1.name == v.name)
    let run ← inputsAgain chk { state := State.init v } init_inv (lines.map (·.2))
    guard (lastAttempt sv.L.written (Node.init v) run).isSome
    (Found.of chk t run).toOption

/-- The targets explore is to look for whose examples still show them end with those; the walk looks for the others. -/
def withExamples {c : CheckedSpec T W} (sr : ServiceTargets c) : IO (ServiceTargets c) := do
  let targets ← sr.targets.mapM fun t => do
    let some p := t.open? | return t
    let some f ← exampleOf sr.sv t.toAimed | return t
    return t.explored p f.end
  return { sr with targets }

end

/-! ## The stage -/

/-- Walks the service for the targets still open, and gives its targets with what the walk found, and its turns. -/
def exploreService (r : Session) (ws : Workers r.checked) (sr : ServiceTargets r.spec.checked) (tries : Tries r.program) :
    BaseIO (Except String (Nat × List (JudgedTarget sr.sv.v))) := do
  let sv := sr.sv
  let v := sv.v
  let g := Ground.of v sv.L.written tries
  let go (p : Walk v) (s : Start v) :=
    ws.ask sv (In := fun v => Ground v × Walk v × Start v) (Out := Ran) (fun _ _ (g, p, s) => s.run g p) (g, p, s)
  let short (t : Target) (path : List (TakenAt v)) :=
    ws.ask sv (In := fun v => Ground v × List (TakenAt v)) (Out := fun v => List (Input v))
      (fun _ _ (g, path) => shortRun g t path) (g, path)
  let wanted := sr.targets.filterMap fun t => t.open?.map fun _ => t.target
  let walk ← walk v wanted fun p starts => do (← starts.mapM (go p)).mapM IO.wait
  let asked ← wanted.filterMapM fun t => walk.met[t]?.mapM fun path => return (t, ← short t path)
  let runs ← asked.mapM fun (t, run) => return (t, ← IO.wait run)
  let judged (t : JudgedTarget v) : Except String (JudgedTarget v) := do
    let some p := t.open? | return t
    let some run := runs.lookup t.target | return t.explored p (.missed walk.turns)
    let f ← (Found.of (r.spec.checked.checked v sv.mem) t.toAimed run).mapError fun e =>
      s!"a run explore found for {targetId v t.target} {e}, so no run is written"
    return t.explored p f.end
  return do return (walk.turns, ← sr.targets.mapM judged)

def exploreStage (r : Session) (p : Proven r.spec.checked) : CliM (Option (List (ServiceTargets r.spec.checked))) := do
  let ws ← Workers.start r.checked r.opts.jobs
  let walks ← p.services.mapM fun sr => do
    if sr.targets.all (·.judgment?.isNone) then return ⟨sr, none⟩
    let sr ← withExamples sr
    let tries := triesOf r.spec.load.rooted.root (r.cm.scope sr.sv.v sr.sv.mem).1 sr.sv.v
    let task ← BaseIO.asTask (prio := .dedicated) (exploreService r ws sr tries)
    return (⟨sr, some (tries, task)⟩ : (sr : ServiceTargets r.spec.checked) ×
      Option (Tries r.program × Task (Except String (Nat × List (JudgedTarget sr.sv.v)))))
  for ⟨_, walk⟩ in walks do
    if let some (_, task) := walk then let _ ← IO.wait task
  ws.close
  let mut services : Array (ServiceTargets r.spec.checked) := #[]
  for ⟨sr, walk⟩ in walks do
    let some (tries, task) := walk | services := services.push sr; continue
    match task.get with
    | .error e => return ← stop e
    | .ok (turns, targets) =>
      emit (LineOf.exploreCoverage sr.sv.v.name r.name (advancesOf tries.scope) sr.sv.b (valuesTried tries sr.sv.v) turns)
      services := services.push { sr with targets }
  return some services.toList

end Tazuna.Cli
