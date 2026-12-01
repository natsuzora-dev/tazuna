import Tazuna.Cli.Explore
import Tazuna.Smt.CoverCert

/-! The search stage and the `search` command, which runs the prove and explore stages and then this one: for each
target explore left to it, the shortest run from the initial state that reaches or breaks it, found by deepening an
unrolled run one step at a time up to the scope's `steps`, each depth split into cubes (`CubesCover`), with each
depth's run built once for every search over it. -/

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

/-- How many cubes a search asks at once, in their order, taking the first with a model: fixed, so the questions asked
and the trace found are the same whatever the number of solvers. -/
def cubeChunk : Nat := 4

/-- One depth's unrolled run as every goal at that depth shares it: its base with its equation, merged into one object
per equal subterm (`shareCommon`, the identity on values) so a goal built from its steps finds its shared terms among
the assertions' at once, with the merging's state, which merges a cube's goal into the same objects, the input kinds it
refused with their refusals (no gap, by `unrollBase_ofService`), and for each smaller number `j` of steps the prefix
its cubes with `j` unfixed steps are asked with (`cubePrefix`: the run of `j` steps and this depth's declarations, with
this depth's literals for the abstract variant), written once when a cube first needs it. -/
structure DepthRun {c : CheckedSpec} (s : CheckedService c) where
  depth : Nat
  base : UnrollBase s.v s.senv.nT
  eq : unrollBase s.L c.T c.P s.v s.senv (List.replicate depth none) = .ok base
  merged : ShareCommon.State Lean.ShareCommon.persistentObjectFactory
  refused : List (SymInput s.v (shapes s.v) s.senv.nT × Refused)
  prefixes : Array (Thunk (Option SentPrefix))

abbrev Depth {c : CheckedSpec} (s : CheckedService c) := Except Refused (DepthRun s)

section
variable (solver : Solver) {c : CheckedSpec} (s : CheckedService c)

/-- The run at depth `d`, each goal aside, with its cubes' prefixes over the runs `ds` of fewer steps. -/
def depthAt (ds : Array (Task (Option (Depth s)))) (d : Nat) : Depth s :=
  match hB : unrollBase s.L c.T c.P s.v s.senv (List.replicate d none) with
  | .error r => .error (r.refused (sound_error (unrollBase_ofService s.mem c.T s.senv _) hB))
  | .ok B =>
    have hs : ∀ p ∈ B.refused, p.2.gap = false := by
      have h := unrollBase_ofService s.mem c.T s.senv (List.replicate d none)
      rw [hB] at h
      exact h
    let refused := B.refused.attach.map fun ⟨p, hp⟩ => (p.1, p.2.refused (hs p hp))
    let shared := (ShareCommon.State.mk Lean.ShareCommon.persistentObjectFactory).shareCommon B
    let ls := shared.1.script.lits
    let prefixes := (List.range d).toArray.map fun j => Thunk.mk fun _ =>
      match (ds[j]?).bind (·.get) with
      | some (.ok r) => some ((cubePrefix r.base shared.1).contextScript.sentPrefix solver.header ls)
      | _ => none
    .ok ⟨d, shared.1, hB, shared.2, refused, prefixes⟩

/-- Each depth from 0 to `k`, built by its own job holding a permit of `pool`, once for every search over it: the
jobs, and each depth as a task a search awaits when it reaches that depth; none if its job never ran, an engine bug. -/
def depthJobs (pool : Std.Semaphore) (k : Nat) : IO (Array Job × Array (Task (Option (Depth s)))) := do
  let ps ← (List.range (k + 1)).toArray.mapM fun _ => IO.Promise.new
  let ds := ps.map (·.resultD none)
  let jobs := ps.zipIdx.map fun (p, d) => ((d, fun d => withPermit pool (p.resolve (some (depthAt solver s ds d)))) : Job)
  return (jobs, ds)

/-- The depths' runs with their equations, as the certificate's checker takes them (`certOk`): none where a depth has
no run, as where its job never ran. -/
def depthBases (ds : Array (Task (Option (Depth s)))) : DepthBases s.L c.T c.P s.v s.senv := fun j =>
  match (ds[j]?).bind (·.get) with
  | some (.ok r) => if h : r.depth = j then some ⟨r.base, h ▸ r.eq⟩ else none
  | _ => none

end

/-- What a search over depths found. -/
inductive SearchResult (α : Type) where
  /-- A model at depth `steps`, played back. -/
  | found (steps : Nat) (a : α)
  /-- No model at any depth up to `steps`, as a certificate the checker read says (`certOk`); `splits` counts the cubes
  below a depth's own that split, which only `TAZUNA_STATS` shows. -/
  | noModel (steps : Nat) (splits : Nat)
  | undecided (kind : Kind) (fields : List (String × Json))

/-- What a cube's question gave. -/
inductive CubeAnswer (α : Type) where
  /-- A model, played back. -/
  | found (a : α)
  /-- Unsat. -/
  | unsat
  /-- No answer: the kind and fields of its undecided line. -/
  | open (kind : Kind) (fields : List (String × Json))
  /-- Not asked: its abstract variant decided nothing, and a cube with a step left to fix splits instead. -/
  | split

/-- How many cubes split in the tree, its root included. -/
partial def certSplits : CoverCert → Nat
  | .unsat | .settled => 0
  | .split cs => 1 + (cs.map certSplits).sum

/-- A depth's certificate (`CoverCert`) from what the driver recorded of its cubes: an unsat answer (true) or a split
(false); a cube with no record needed no question, which the checker recomputes. The tree is at most `fuel` deep. -/
def certOf {v : ServiceV} (outcomes : Std.HashMap (List (PickKind v)) Bool) : Nat → List (PickKind v) → CoverCert
  | 0, _ => .settled
  | fuel + 1, ps => match outcomes[ps]? with
    | some true => .unsat
    | some false => .split ((PickKind.all v).map fun k => certOf outcomes fuel (k :: ps))
    | none => .settled

section
variable (solver : Solver) (cache : System.FilePath) {c : CheckedSpec} (s : CheckedService c)

/-- The search over the depths 1, 2, ... of the service's unrolled run (`ds`, each awaited when the search reaches it)
for a model of a cube's question, stopping at the first, whose decoded run `play` reads. A depth is asked as cubes
(`Cover`): one per pick of its last step, and a cube with no answer splits on the step before its fixed ones, in pick
order. Each cube is what `cube` builds on the run of its unfixed steps; one whose last pick is `dead`, or that asks no
goal, needs no question. The cubes are asked `cubeChunk` at a time, and the first of a batch with a model is the one
taken, even over an earlier cube of the batch that would split, so the questions and the run found do not depend on
timing but do on `cubeChunk`. A cube with every step fixed and no answer leaves the depth undecided. A refused encoding
of a depth's run ends the search undecided; a refused input kind (which the script then lacks) leaves it undecided
unless a model is found. Where every depth's cubes have no model, the driver writes a certificate of each depth's tree
(`certOf`), and the search reads unreached only where the checker accepts it (`certOk`); else the driver is wrong, an
engine bug, as is a cube its depth's run rules out. `what` names the search in an engine bug's message. -/
def searchDepths {α : Type} (what : String) (ds : Array (Task (Option (Depth s))))
    (cube : CubeFn s.v s.senv.nT) (dead : PickKind s.v → Bool) (play : List (Input s.v) → Except String α) :
    IO (Except String (SearchResult α)) := do
  let fail (m : String) : Except String (SearchResult α) := .error s!"service {s.v.name}, {what}: {m}"
  let undecided (step : Option String) (r : Refused) : Except String (SearchResult α) :=
    match refusedLine c.T r with
    | .ok (kind, fields) => .ok (.undecided kind (step.toList.map (("step", Json.str ·)) ++ fields))
    | .error m => fail m
  let depth (j : Nat) : IO (Except (Except String (SearchResult α)) (DepthRun s)) := do
    let some t := ds[j]? | return .error (fail s!"depth {j} has no job")
    match ← IO.wait t with
    | none => return .error (fail s!"depth {j} was never built")
    | some (.error r) => return .error (undecided none r)
    | some (.ok r) => return .ok r
  -- The layout once: `CheckedService.L` derives it from the program at each use.
  let L := s.L
  let mut refused : Option (SymInput s.v (shapes s.v) s.senv.nT × Refused) := none
  let mut certs : Array CoverCert := #[]
  for d in List.range' 1 (ds.size - 1) do
    let rd ← match ← depth d with
      | .error e => return e
      | .ok r => pure r
    if refused.isNone then refused := rd.refused.head?
    -- A cube's question: the steps a model of it decodes from and its goal after the run of its unfixed steps; none
    -- where it needs no question.
    let prepare (ps : List (PickKind s.v)) : IO (Except (Except String (SearchResult α))
        (Option (List (PickKind s.v) × List (UnrollStep s.v s.senv.nT) × Term))) := do
      if ps.getLast?.any dead then return .ok none
      let rj ← match ← depth (d - ps.length) with
        | .error e => return .error e
        | .ok r => pure r
      match cube rj.base ps with
      | none => return .error (fail s!"cube {ps.map (·.pick)} of depth {d} fixes no step it needs")
      | some (.error _) =>
        return .error (fail s!"cube {ps.map (·.pick)} of depth {d} refused, which its depth's run rules out")
      | some (.ok C) =>
        if !C.refused.isEmpty && rd.refused.isEmpty then
          return .error (fail s!"cube {ps.map (·.pick)} of depth {d} refused a kind its depth's run did not")
        return .ok (C.goal.map fun q => (ps, C.steps, (rj.merged.shareCommon q).1))
    -- A cube asked with the prefix of its unfixed steps at this depth (`TypedScript.exact_text`: what is sent is
    -- `cubeAsk`'s text); the exact script only once every step is fixed.
    let ask (cube : List (PickKind s.v) × List (UnrollStep s.v s.senv.nT) × Term) :
        IO (Except (Except String (SearchResult α)) (CubeAnswer α)) := do
      let (ps, steps, q) := cube
      let j := d - ps.length
      let some pre := (rd.prefixes[j]?.map (·.get)).join | return .error (fail s!"depth {d} has no prefix for {j} steps")
      let answer ← match ← solver.askPrefixed cache pre [q] (fallback := j == 0) with
        | .answered a _ => pure a
        | .notAsked => return .ok .split
        | .noText => return .error (fail s!"depth {d}: {noText}")
      match answer with
      | .unsat => return .ok .unsat
      | .solverUnknown cause =>
        return .ok (.open (.undecided .unknown) [("depth", Lean.toJson d), ("cause", Json.str cause.name)])
      | .failed out => return .error (fail (solverFailed out))
      | .sat vs =>
        -- The model's steps decoded, a break step's as the kind it takes, and the run replayed in Lean (`play`): a
        -- written trace rests on that replay (`reach_trace`, `break_trace`), as CBMC and Kani re-run a solver's
        -- counterexample, not on the model. A model the replay rejects read z3's own values where `modelOf` reads
        -- defaults (division by zero, a declared function, a selector on another constructor), so the cube stays
        -- open. A refused step is a stutter in the unrolled run, which a trace does not write.
        let rejected (why : String) : CubeAnswer α :=
          .open (.undecided .limit) [("limit", Json.str s!"a solver model of {d} steps {why}")]
        let some xs := steps.mapM (·.decode (modelOf vs) L s.callerData) | return .ok (rejected "does not decode")
        match play (dropRefused c.T (State.init s.v) xs) with
        | .ok a => return .ok (.found a)
        | .error why => return .ok (rejected why)
    let splits (ps : List (PickKind s.v)) : List (List (PickKind s.v)) := (PickKind.all s.v).map (· :: ps)
    let mut todo := splits []
    -- What the certificate records of each cube: an unsat answer (true) or a split (false).
    let mut outcomes : Std.HashMap (List (PickKind s.v)) Bool := ({} : Std.HashMap _ Bool).insert [] false
    let mut open? : Option (Kind × List (String × Json)) := none
    while !todo.isEmpty do
      -- The next `cubeChunk` cubes in order that need the solver.
      let mut chunk := []
      while chunk.length < cubeChunk && !todo.isEmpty do
        let ps := todo.head!
        todo := todo.tail
        match ← prepare ps with
        | .error e => return e
        | .ok none => pure ()
        | .ok (some cube) => chunk := chunk ++ [cube]
      let tasks ← chunk.mapM fun cube => IO.asTask (ask cube) (prio := .dedicated)
      let mut next := []
      for ((ps, _), t) in chunk.zip tasks do
        match ← IO.ofExcept (← IO.wait t) with
        | .error e => return e
        | .ok (.found a) => return .ok (.found d a)
        | .ok .unsat => outcomes := outcomes.insert ps true
        | .ok (.open kind fields) =>
          if ps.length < d then
            next := next ++ splits ps
            outcomes := outcomes.insert ps false
          else if open?.isNone then open? := some (kind, fields)
        | .ok .split =>
          if ps.length < d then
            next := next ++ splits ps
            outcomes := outcomes.insert ps false
          else return fail s!"cube {ps.map (·.pick)} of depth {d} fixes every step and was not asked"
      todo := next ++ todo
    if let some (kind, fields) := open? then return .ok (.undecided kind fields)
    certs := certs.push (certOf outcomes (d + 1) [])
  match refused with
  | some (inp, r) => return undecided (some (inp.text (answerName (Content.sites c.T c.program.defs) (shapes s.v)))) r
  | none =>
    -- `reachCert_sound`, `breakCert_sound`: the verdict rests on the checker, not on this driver.
    if certOk cube dead (depthBases s ds) 1 certs.toList then
      -- Each depth's root is a split: its cubes are one per pick of the last step.
      return .ok (.noModel (ds.size - 1) ((certs.toList.map (certSplits · - 1)).sum))
    else return fail "the certificate of its cubes does not check"

end

/-- Whether each input kind's step breaks no target a fault breaks (its question with `breakAnyT` is unsat), in kind
order, all asked at once; every kind is asked, so which are asked does not depend on the schedule. -/
def breakAnyDead {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}
    (solver : Solver) (cache : System.FilePath) (inputs : List String) (service : String)
    (an : Fin (shapes v).length → String) (xs : List (KindAsk L T P v senv)) : IO (Except String (List Bool)) := do
  let ts ← xs.mapM fun e => IO.asTask (prio := .dedicated) do
    allUnsat solver cache inputs
      [(["breaks", service, e.inp.place an], Thunk.mk fun _ => some (e.ask.ask (breakAnyT e.inp e.ask.t.out)))]
  let mut out := #[]
  for t in ts do
    match ← IO.ofExcept (← IO.wait t) with
    | .error m => return .error m
    | .ok u => out := out.push u
  return .ok out.toList

/-- What one target's job found: a behavior target's search, or a break target's. -/
inductive Searched where
  | reach (r : SearchResult TraceFile)
  | brk (r : SearchResult (TraceFile × Fault))

/-- A target's job: its service, the target's text and file, the service's scope and firing bounds
(`ServiceV.firingTexts`), and where its result lands. -/
structure TargetJob where
  service : String
  target : Target
  file : String
  scope : List Json
  firing : List String
  result : IO.Ref (Option (Except String Searched))

/-- The search stage: for each target explore left to it (`Explored.left`), the search for the shortest run that
reaches or breaks it, and one line per target; the targets the deadline left. -/
def searchStage (cm : CheckedModel) (name dir : String) (opts : Options) (runStop : RunStop) (tally : IO.Ref Tally)
    (p : Proven) (e : Explored) : Cmd (Option (List (String × Target) × List (String × Target × Kind))) := do
  let c := cm.checked
  let model := cm.model
  let rm : RunModel := ⟨name, model⟩
  -- At most `jobs` solvers run at once, and at most `jobs` depth builds; a search builds its cubes' scripts while
  -- others' solvers run.
  let gate ← Std.Semaphore.new opts.jobs
  let solver := { (← Solver.find) with gate := some gate, rlimit := model.rlimitNat, tally := some tally }.within runStop
  let pool ← Std.Semaphore.new opts.jobs
  let cache := p.cache
  let inputs := p.inputs
  -- Each target's search is one job; a service's depths are built once for all its targets (`depthJobs`). Lines and
  -- files are written in target order once all are done.
  let mut builds : Array Job := #[]
  let mut searches : Array Job := #[]
  let mut jobs : Array TargetJob := #[]
  let info := Content.sites c.T c.program.defs
  for sv in cm.services do
    let v := sv.v
    let L := sv.L
    let taken := (e.left.filter (·.1 == v.name)).map (·.2)
    let gs := taken.filterMap fun | .behavior g => some g | _ => none
    let bs := taken.filterMap fun | .fault g => some g | _ => none
    if gs.isEmpty && bs.isEmpty then continue
    let (bjs, ds) ← depthJobs solver sv pool sv.b.stepsNat
    builds := builds ++ bjs
    let scope := scopeBounds c.T L v sv.b c.program.defs.lits
    -- Whether each kind's step breaks no target a fault breaks (`breakAnyT` unsat), asked once for all of the
    -- service's break targets by its own job; none where `BreakDead` does not apply (`kindAsks`).
    let anyDead : IO.Promise (Except String (Option ({xs // kindAsks L c.T c.P v sv.senv = some xs} × List Bool))) ←
      IO.Promise.new
    if !bs.isEmpty then
      builds := builds.push (0, fun _ => do
        let r ← match h : kindAsks L c.T c.P v sv.senv with
          | none => pure (.ok none)
          | some xs => pure ((← breakAnyDead solver cache inputs v.name (answerName info (shapes v)) xs).map fun any => some (⟨xs, h⟩, any))
        anyDead.resolve r)
    for g in gs do
      let (j, r) ← Job.of do
        return (← searchDepths solver cache sv g.text ds (reachCube L c.T c.P v sv.senv g) (fun _ => false)
          (reachTrace c.T v g (c.checked v sv.mem))).map .reach
      searches := searches.push j
      let some file := traceFile v.name (.behavior g) | return ← stop s!"service {v.name}, {g.text}: no file"
      jobs := jobs.push ⟨v.name, .behavior g, file, scope, v.firingTexts, r⟩
    for g in bs do
      -- Each kind's answers: with `breakAnyT`, and with `breakT` where neither that answer nor `breakT`'s terms rule
      -- the kind out; every such kind's question is asked, so which are asked does not depend on the schedule.
      let asks : IO (Except String (KindAnswers L c.T c.P v sv.senv)) := do
        match ← IO.wait anyDead.result? with
        | none => return .error s!"service {v.name}: its break questions never ran"
        | some (.error m) => return .error m
        | some (.ok none) => pure (.ok none)
        | some (.ok (some (xs, any))) =>
          let ts ← (xs.1.zip any).mapM fun (e, a) => do
            let goal := breakT g e.inp e.ask.t.out
            if a || goal.const?.map Val.toBool == some false then return none
            some <$> IO.asTask (prio := .dedicated) do
              allUnsat solver cache inputs
                [(["break", v.name, g.text, e.inp.place (answerName info (shapes v))], Thunk.mk fun _ => some (e.ask.ask goal))]
          let mut brk : Array Bool := #[]
          for t in ts do
            match t with
            | none => brk := brk.push false
            | some t => match ← IO.ofExcept (← IO.wait t) with
              | .error m => return .error m
              | .ok u => brk := brk.push u
          pure (.ok (some (xs, any, brk.toList)))
      -- Where every kind's question is unsat, every pick is dead, and the search finds no model at any depth.
      let (j, r) ← Job.of do
        match ← asks with
        | .error m => pure (.error m)
        | .ok asks => return (← searchDepths solver cache sv g.text ds (breakCube L c.T c.P v sv.senv g)
            (breakDead g asks) (breakTrace c.T v g)).map .brk
      searches := searches.push j
      let some file := traceFile v.name (.fault g) | return ← stop s!"service {v.name}, {g.text}: no file"
      jobs := jobs.push ⟨v.name, .fault g, file, scope, v.firingTexts, r⟩
  -- One pool: the builds first, so a search waits only on a build some worker runs. Its workers mostly wait on
  -- their cubes, so there are enough of them to keep every solver busy.
  runAll solver (opts.jobs * cubeChunk) (builds ++ searches)
  let cut ← solver.stopped
  let mut unfinished : Array (String × Target) := #[]
  let mut verdicts : Array (String × Target × Kind) := #[]
  let mut stats : Array Json := #[]
  for job in jobs do
    let common := [("service", Json.str job.service), ("target", job.target.json)]
    let res ← match ← job.result.get with
      | none =>
        -- A target the run's deadline cut off has no file in a full run, and keeps whatever file it had with
        -- `--only`: no line speaks for it.
        if cut then
          unfinished := unfinished.push (job.service, job.target)
          continue
        return ← stop s!"service {job.service}, {job.target.text}: its search never ran"
      | some (.error m) => return ← stop m
      | some (.ok res) => pure res
    match res with
    | .reach (.found d tr) =>
      writeTrace dir job.file tr
      verdicts := verdicts.push (job.service, job.target, .search .reached)
      printLine (.search .reached) (common ++ [("file", Json.str job.file), ("steps", Lean.toJson d)])
    -- T6b (`reachCert_sound`): no run of at most `k` inputs, within the bounds, shows the target at any step.
    | .reach (.noModel k splits) =>
      stats := stats.push (Json.mkObj (common ++ [("splits", Lean.toJson splits)]))
      unwriteTrace dir job.file
      verdicts := verdicts.push (job.service, job.target, .search .unreached)
      printLine (.search .unreached) (common ++ [rm.field [("bounds", Json.arr job.scope.toArray),
        ("steps", Lean.toJson k)],
        ("assumes", Json.arr ((Step.Assumption.ofRuns.map (·.text) ++ job.firing).map Json.str).toArray)])
    | .brk (.found d (tr, f)) =>
      writeTrace dir job.file tr
      verdicts := verdicts.push (job.service, job.target, .search .violated)
      printLine (.search .violated) (common ++ [("file", Json.str job.file), ("steps", Lean.toJson d),
        ("outcome", (Outcome.fault f).json)])
    -- `breakCert_sound`: no run of at most `k` inputs, within the bounds, whose steps before
    -- the last fault nowhere, breaks the target at its last step.
    | .brk (.noModel k splits) =>
      stats := stats.push (Json.mkObj (common ++ [("splits", Lean.toJson splits)]))
      unwriteTrace dir job.file
      verdicts := verdicts.push (job.service, job.target, .search .unsettled)
      printLine (.search .unsettled) (common ++ [rm.field [("bounds", Json.arr job.scope.toArray),
        ("steps", Lean.toJson k)],
        ("assumes", Json.arr ((Step.Assumption.ofBreaks.map (·.text) ++ job.firing).map Json.str).toArray)])
    | .reach (.undecided kind fields) | .brk (.undecided kind fields) =>
      unwriteTrace dir job.file
      verdicts := verdicts.push (job.service, job.target, kind)
      printLine kind (rm.undecided kind (common ++ fields))
  -- Internal statistics for tazuna's own tests (test/splits): how many cubes each target with no run split. They
  -- depend on z3's resource count and are no output a verdict rests on, so they never go to stdout.
  if let some file ← IO.getEnv "TAZUNA_STATS" then
    writeWhole file (String.join (stats.toList.map (·.compress ++ "\n")))
  return some (unfinished.toList, verdicts.toList)

/-- The `search` command: the prove stage, the explore stage for the targets prove left, then the search stage for the
targets explore left. -/
def search (root dir path : String) (opts : Options) : Cmd Unit := do
  let some (cm, name, runStop, tally) ← startRun root path opts | return
  let some p ← proveStage cm name opts runStop tally | return
  if opts.only.isNone then clearTraces dir
  let some e ← exploreStage cm name dir opts runStop p true | return
  let some (u, found) ← searchStage cm name dir opts runStop tally p e | return
  printBudgets name cm.model tally (some e.states) (p.unfinished ++ e.unfinished ++ u)
  printFinals opts p (e.verdicts ++ found) (p.unfinished ++ e.unfinished ++ u)
  finish runStop (p.unfinished ++ e.unfinished ++ u)

end Tazuna.Cli
