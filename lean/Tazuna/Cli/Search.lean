import Tazuna.Cli.Explore
import Tazuna.Smt.CoverCert

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def cubeChunk : Nat := 4

structure DepthRun {c : CheckedSpec} (s : CheckedService c) where
  depth : Nat
  base : UnrollBase s.L s.v s.senv.nT
  eq : unrollBase s.L c.P s.v s.senv (List.replicate depth none) = .ok base
  merged : ShareCommon.State Lean.ShareCommon.persistentObjectFactory
  gaps : List (SymInput s.L s.v (shapes s.v) s.senv.nT × Unencodable)
  prefixes : Array (Thunk (Option SentPrefix))

abbrev Depth {c : CheckedSpec} (s : CheckedService c) := Except Unencodable (DepthRun s)

section
variable (solver : Solver) {c : CheckedSpec} (s : CheckedService c)

def depthAt (ds : Array (Task (Option (Depth s)))) (d : Nat) : Depth s :=
  match hB : unrollBase s.L c.P s.v s.senv (List.replicate d none) with
  | .error r => .error (r.reported (sound_error (unrollBase_ofService s.mem s.senv _) hB))
  | .ok B =>
    have hs : ∀ p ∈ B.gaps, p.2.isLayout = false := by
      have h := unrollBase_ofService s.mem s.senv (List.replicate d none)
      rw [hB] at h
      exact h
    let gaps := B.gaps.attach.map fun ⟨p, hp⟩ => (p.1, p.2.reported (hs p hp))
    let shared := (ShareCommon.State.mk Lean.ShareCommon.persistentObjectFactory).shareCommon B
    let ls := shared.1.script.lits
    let prefixes := (List.range d).toArray.map fun j => Thunk.mk fun _ =>
      match (ds[j]?).bind (·.get) with
      | some (.ok r) => some ((cubePrefix r.base shared.1).contextScript.sentPrefix solver.header ls)
      | _ => none
    .ok ⟨d, shared.1, hB, shared.2, gaps, prefixes⟩

def depthJobs (pool : Std.Semaphore) (k : Nat) : IO (Array Job × Array (Task (Option (Depth s)))) := do
  let ps ← (List.range (k + 1)).toArray.mapM fun _ => IO.Promise.new
  let ds := ps.map (·.resultD none)
  let jobs := ps.zipIdx.map fun (p, d) => ((d, fun d => withPermit pool (p.resolve (some (depthAt solver s ds d)))) : Job)
  return (jobs, ds)

def depthBases (ds : Array (Task (Option (Depth s)))) : DepthBases s.L c.P s.v s.senv := fun j =>
  match (ds[j]?).bind (·.get) with
  | some (.ok r) => if h : r.depth = j then some ⟨r.base, h ▸ r.eq⟩ else none
  | _ => none

end

/-- A search that found no run within as many inputs as it has certificates: the depths' bases, a certificate of the
cubes of each length, and the check that they cover each length. -/
structure NoModel {c : CheckedSpec} (s : CheckedService c) (cube : CubeFn s.L s.v s.senv.nT) (dead : PickKind s.v → Bool)
    where
  base : DepthBases s.L c.P s.v s.senv
  certs : List CoverCert
  ok : certOk cube dead base 1 certs = true

/-- The answers the search read for its certificates' unsat cubes are Z3's: each means its cube's question has no
model. -/
def NoModel.Trusted {c : CheckedSpec} {s : CheckedService c} {cube : CubeFn s.L s.v s.senv.nT}
    {dead : PickKind s.v → Bool} (nm : NoModel s cube dead) : Prop :=
  ∀ i c, nm.certs[i]? = some c → ∀ ps ∈ c.unsats s.v [], CubeAnswered cube nm.base (1 + i) ps

inductive SearchResult {c : CheckedSpec} (s : CheckedService c) (cube : CubeFn s.L s.v s.senv.nT)
    (dead : PickKind s.v → Bool) (α : Type) where
  | found (steps : Nat) (a : α)
  | noModel (nm : NoModel s cube dead)
  | undecided (kind : UndecidedVerdict) (fields : List (LineField × Json))

section
variable {c : CheckedSpec} {s : CheckedService c}

theorem NoModel.reach_sound {g : BehaviorTarget} (nm : NoModel s (reachCube s.L c.P s.v s.senv g) (fun _ => false))
    (hL : SortedLayout s.L) (ht : nm.Trusted) {xs : List (Input s.v)} (hlen : xs.length ≤ nm.certs.length)
    (hin : RunIn s.L c.P s.v (c.checked s.v s.mem).callerData (Step.State.init s.v) xs) (firing : List Assumed)
    (has : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init s.v) xs)
    {ys zs : List (Input s.v)} {x : Input s.v} (he : xs = ys ++ x :: zs) :
    ¬ Hits s.v g x (step s.v (run s.v (Step.State.init s.v) ys).1 x) :=
  reachCert_sound (c.checked s.v s.mem) s.senv hL nm.ok ht hlen hin
    (fun a ha => has (.run a) (by simp [deadAssumes, ha])) he

theorem NoModel.break_sound {g : FaultTarget} {asks : KindAnswers s.L c.P s.v s.senv s.coded}
    (nm : NoModel s (breakCube s.L c.P s.v s.senv g) (breakDead g asks)) (hL : SortedLayout s.L)
    (hkinds : KindsAnswered g asks) (ht : nm.Trusted) {ys : List (Input s.v)} {x : Input s.v}
    (hlen : ys.length + 1 ≤ nm.certs.length)
    (hin : RunIn s.L c.P s.v (c.checked s.v s.mem).callerData (Step.State.init s.v) (ys ++ [x]))
    (firing : List Assumed) (has : ∀ a ∈ breakAssumes firing, a.Holds (Step.State.init s.v) (ys ++ [x])) {f : Fault}
    (hf : (step s.v (run s.v (Step.State.init s.v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false :=
  breakCert_sound (c.checked s.v s.mem) s.senv hL (c.equivariant s.v s.mem) hkinds nm.ok ht hlen hin
    (fun a ha => has (.run a) (by simp [breakAssumes, ha])) hf

end

inductive CubeAnswer (α : Type) where
  | found (a : α)
  | unsat
  | open (kind : UndecidedVerdict) (fields : List (LineField × Json))
  | split

def certOf {v : ServiceV} (outcomes : Std.HashMap (List (PickKind v)) Bool) : Nat → List (PickKind v) → CoverCert
  | 0, _ => .settled
  | fuel + 1, ps => match outcomes[ps]? with
    | some true => .unsat
    | some false => .split ((PickKind.all v).map fun k => certOf outcomes fuel (k :: ps))
    | none => .settled

section
variable (solver : Solver) (cache : System.FilePath) {c : CheckedSpec} (s : CheckedService c)

def searchDepths {α : Type} (what : String) (ds : Array (Task (Option (Depth s))))
    (cube : CubeFn s.L s.v s.senv.nT) (dead : PickKind s.v → Bool) (play : List (Input s.v) → Except String α) :
    IO (Except String (SearchResult s cube dead α)) := do
  let fail (m : String) : Except String (SearchResult s cube dead α) := .error s!"service {s.v.name}, {what}: {m}"
  let undecided (steps : Nat) (step : Option InputStep) (r : Unencodable) : Except String (SearchResult s cube dead α) :=
    match gapLine c.T s.L r with
    | .ok gap =>
      .ok (.undecided ⟨.unencodable, by decide⟩ (step.toList.map ((.step, ·.json)) ++ [(.steps, Lean.toJson steps), gap]))
    | .error m => fail m
  let depth (j : Nat) : IO (Except (Except String (SearchResult s cube dead α)) (DepthRun s)) := do
    let some t := ds[j]? | return .error (fail s!"depth {j} has no job")
    match ← IO.wait t with
    | none => return .error (fail s!"depth {j} was never built")
    | some (.error r) => return .error (undecided j none r)
    | some (.ok r) => return .ok r
  let L := s.L
  let mut gap : Option (Nat × SymInput s.L s.v (shapes s.v) s.senv.nT × Unencodable) := none
  let mut certs : Array CoverCert := #[]
  for d in List.range' 1 (ds.size - 1) do
    let rd ← match ← depth d with
      | .error e => return e
      | .ok r => pure r
    if gap.isNone then gap := rd.gaps.head?.map (d, ·)
    let prepare (ps : List (PickKind s.v)) : IO (Except (Except String (SearchResult s cube dead α))
        (Option (List (PickKind s.v) × List (UnrollStep s.L s.v s.senv.nT) × Term .bool))) := do
      if ps.getLast?.any dead then return .ok none
      let rj ← match ← depth (d - ps.length) with
        | .error e => return .error e
        | .ok r => pure r
      match cube rj.base ps with
      | none => return .error (fail s!"cube {ps.map (·.pick)} of depth {d} fixes no step it needs")
      | some (.error _) =>
        return .error (fail s!"cube {ps.map (·.pick)} of depth {d} has an encoding gap, which its depth's run rules out")
      | some (.ok C) =>
        if !C.gaps.isEmpty && rd.gaps.isEmpty then
          return .error (fail s!"cube {ps.map (·.pick)} of depth {d} has a gap its depth's run does not")
        return .ok (C.goal.map fun q => (ps, C.steps, (rj.merged.shareCommon q).1))
    let ask (asked : List (PickKind s.v) × List (UnrollStep s.L s.v s.senv.nT) × Term .bool) :
        IO (Except (Except String (SearchResult s cube dead α)) (CubeAnswer α)) := do
      let (ps, steps, q) := asked
      let j := d - ps.length
      let some pre := (rd.prefixes[j]?.map (·.get)).join | return .error (fail s!"depth {d} has no prefix for {j} steps")
      let answer ← if j == 0 then Prod.fst <$> solver.askPrefixed cache pre [q] else
        match ← solver.askOrSplit cache pre [q] with
        | some (a, _) => pure a
        | none => return .ok .split
      let rejected (why : String) : CubeAnswer α :=
        .open ⟨.unencodable, by decide⟩ [(.steps, Lean.toJson d), (.gap, Json.str s!"a solver model {why}")]
      match answer with
      | .unsat => return .ok .unsat
      | .solverUnknown cause =>
        return .ok (.open ⟨.unknown, by decide⟩ [(.steps, Lean.toJson d), (.cause, Json.str cause.name)])
      | .failed out => return .error (fail (solverFailed out))
      | .satNoLeanValue => return .ok (rejected noLeanValue)
      | .sat vs =>
        let some xs := steps.mapM (·.decode (modelOf vs) L s.callerData) | return .ok (rejected "does not decode")
        match play xs with
        | .ok a => return .ok (.found a)
        | .error why => return .ok (rejected why)
    let splits (ps : List (PickKind s.v)) : List (List (PickKind s.v)) := (PickKind.all s.v).map (· :: ps)
    -- Up to cubeChunk cubes from the front of the queue, asked together; a dead pick's cube is no cube.
    let nextChunk (todo : List (List (PickKind s.v))) : IO (Except (Except String (SearchResult s cube dead α))
        (List (List (PickKind s.v) × List (UnrollStep s.L s.v s.senv.nT) × Term .bool) × List (List (PickKind s.v)))) := do
      let mut chunk := []
      let mut todo := todo
      while chunk.length < cubeChunk do
        let ps :: rest := todo | break
        todo := rest
        match ← prepare ps with
        | .error e => return .error e
        | .ok none => pure ()
        | .ok (some cube) => chunk := chunk ++ [cube]
      return .ok (chunk, todo)
    let mut todo := splits []
    let mut outcomes : Std.HashMap (List (PickKind s.v)) Bool := ({} : Std.HashMap _ Bool).insert [] false
    let mut open? : Option (UndecidedVerdict × List (LineField × Json)) := none
    while !todo.isEmpty do
      let (chunk, rest) ← match ← nextChunk todo with
        | .error e => return e
        | .ok r => pure r
      todo := rest
      let answers ← waitAll (← chunk.mapM fun cube => IO.asTask (ask cube) (prio := .dedicated))
      let mut next := []
      for ((ps, _), a) in chunk.zip answers do
        match a with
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
  match gap with
  | some (d, inp, r) => return undecided d (some (inp.step (answerStep (shapes s.v)) s.source)) r
  | none =>
    if h : certOk cube dead (depthBases s ds) 1 certs.toList = true then
      return .ok (.noModel ⟨depthBases s ds, certs.toList, h⟩)
    else return fail "the certificate of its cubes does not check"

end

def breakAnyDead {L : Layout} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}
    {coded : StateCoded L v}
    (solver : Solver) (cache : System.FilePath) (inputs : List String) (service : String)
    (an : Fin (shapes v).length → InputStep) (src : Fin v.subscriptions.length → String)
    (xs : List (KindAsk L P v senv coded)) : IO (Except String
    (List Bool)) := do
  let ts ← xs.mapM fun e => IO.asTask (prio := .dedicated) do
    allUnsat solver cache inputs
      [(["breaks", service, e.inp.place an src], Thunk.mk fun _ => some (e.ask.ask (breakAnyT e.inp e.ask.t.out)))]
  return (← waitAll ts).mapM id

/-- What a target's search came to, with the cubes and dead kinds it searched by: those of `reachCube` for a
behavior target, of `breakCube` and `breakDead` for a fault target. A run it found carries the answer of the trace
builder its line's theorem reads. -/
inductive Searched {c : CheckedSpec} (s : CheckedService c) where
  | reach (g : BehaviorTarget) {cube : CubeFn s.L s.v s.senv.nT} (hc : cube = reachCube s.L c.P s.v s.senv g)
    (r : SearchResult s cube (fun _ => false) (Built (reachTrace s.v g (c.checked s.v s.mem))))
  | brk (g : FaultTarget) (asks : KindAnswers s.L c.P s.v s.senv s.coded) {cube : CubeFn s.L s.v s.senv.nT}
    {dead : PickKind s.v → Bool} (hc : cube = breakCube s.L c.P s.v s.senv g) (hd : dead = breakDead g asks)
    (r : SearchResult s cube dead (Built (breakTrace s.v g (c.checked s.v s.mem))))

structure TargetJob {c : CheckedSpec} (s : CheckedService c) where
  service : String
  target : Target
  file : String
  scope : List (LineField × Json)
  firing : List Assumed
  result : IO.Ref (Option (Except String (Searched s)))

def searchStage (r : Run) (dir : String) (p : Proven) (e : Explored) : CliM (Option StageOut) := do
  let { cm, opts, .. } := r
  let c := cm.checked
  let rm := r.rm
  let gate ← Std.Semaphore.new opts.jobs
  let solver := { r.solver with gate := some gate }
  let pool ← Std.Semaphore.new opts.jobs
  let cache := p.cache
  let inputs := p.inputs
  let mut builds : Array Job := #[]
  let mut searches : Array Job := #[]
  let mut jobs : Array ((sv : CheckedService c) × TargetJob sv) := #[]
  for sv in cm.services do
    let v := sv.v
    let L := sv.L
    let taken := (e.left.filter (·.1 == v.name)).map (·.2)
    let gs := taken.filterMap fun | .behavior g => some g | _ => none
    let bs := taken.filterMap fun | .fault g => some g | _ => none
    if gs.isEmpty && bs.isEmpty then continue
    let (bjs, ds) ← depthJobs solver sv pool sv.b.stepsNat
    builds := builds ++ bjs
    let scope := writtenFields sv.b
    let anyDead : IO.Promise (Except String (Option
    ({xs // kindAsks L c.P v sv.senv sv.coded = some xs} × List Bool))) ←
      IO.Promise.new
    if !bs.isEmpty then
      builds := builds.push (0, fun _ => do
        let r ← match h : kindAsks L c.P v sv.senv sv.coded with
          | none => pure (.ok none)
          | some xs => pure ((← breakAnyDead solver cache inputs v.name (answerStep (shapes v)) sv.source xs).map fun any => some (⟨xs, h⟩, any))
        anyDead.resolve r)
    for g in gs do
      let (j, r) ← Job.of do
        return (← searchDepths solver cache sv (Target.behavior g).key ds (reachCube L c.P v sv.senv g) (fun _ => false)
          (Built.of (reachTrace v g (c.checked v sv.mem)))).map (.reach g rfl)
      searches := searches.push j
      let file := traceFile v.name (.behavior g)
      jobs := jobs.push ⟨sv, v.name, .behavior g, file, scope, v.timerAssumptions, r⟩
    for g in bs do
      let asks : IO (Except String (KindAnswers L c.P v sv.senv sv.coded)) := do
        match ← IO.wait anyDead.result? with
        | none => return .error s!"service {v.name}: its break questions never ran"
        | some (.error m) => return .error m
        | some (.ok none) => pure (.ok none)
        | some (.ok (some (xs, any))) =>
          let ts ← (xs.1.zip any).mapM fun (e, a) => do
            let goal := breakT g e.inp e.ask.t.out
            if a || goal.isFalse then return none
            some <$> IO.asTask (prio := .dedicated) do
              allUnsat solver cache inputs
                [(["break", v.name, (Target.fault g).key, e.inp.place (answerStep (shapes v)) sv.source], Thunk.mk fun _ => some (e.ask.ask goal))]
          let mut brk : Array Bool := #[]
          for t in ts do
            match t with
            | none => brk := brk.push false
            | some t => match ← IO.ofExcept (← IO.wait t) with
              | .error m => return .error m
              | .ok u => brk := brk.push u
          pure (.ok (some (xs, any, brk.toList)))
      let (j, r) ← Job.of do
        match ← asks with
        | .error m => pure (.error m)
        | .ok asks => return (← searchDepths solver cache sv (Target.fault g).key ds (breakCube L c.P v sv.senv g)
            (breakDead g asks) (Built.of (breakTrace v g (c.checked v sv.mem)))).map (.brk g asks rfl rfl)
      searches := searches.push j
      let file := traceFile v.name (.fault g)
      jobs := jobs.push ⟨sv, v.name, .fault g, file, scope, v.timerAssumptions, r⟩
  runAll solver (opts.jobs * cubeChunk) (builds ++ searches)
  let cut ← solver.stopped
  let mut unfinished : Array (String × Target) := #[]
  let mut verdicts : Array (String × Target × Verdict) := #[]
  for ⟨_, job⟩ in jobs do
    let common := (.service, Json.str job.service) :: targetFields c.spec job.service job.target
    let written : LineField × Json := (.trace, Json.str (linePath (System.FilePath.mk dir / job.file)))
    let res ← match ← job.result.get with
      | none =>
        if cut then
          unfinished := unfinished.push (job.service, job.target)
          continue
        return ← stop s!"service {job.service}, {job.target.key}: its search never ran"
      | some (.error m) => return ← stop m
      | some (.ok res) => pure res
    match res with
    | .reach _ _ (.found d b) =>
      writeTrace dir job.file b.out
      verdicts := verdicts.push (job.service, job.target, .search .reached)
      printLine (.search .reached) (common ++ [written, (.steps, Lean.toJson d)])
    | .reach _ _ (.noModel nm) =>
      unwriteTrace dir job.file
      verdicts := verdicts.push (job.service, job.target, .search .unreached)
      printLine (.search .unreached) (common ++ [rm.field (job.scope ++ [(.stepsAtMost, Lean.toJson nm.certs.length)]),
        assumesField (deadAssumes job.firing)])
    | .brk _ _ _ _ (.found d b) =>
      let (tr, f) := b.out
      writeTrace dir job.file tr
      verdicts := verdicts.push (job.service, job.target, .search .violated)
      printLine (.search .violated) (common ++ [written, (.steps, Lean.toJson d),
        (.outcome, (Halt.fault f).json)])
    | .brk _ _ _ _ (.noModel nm) =>
      unwriteTrace dir job.file
      verdicts := verdicts.push (job.service, job.target, .search .unsettled)
      printLine (.search .unsettled) (common ++ [rm.field (job.scope ++ [(.stepsAtMost, Lean.toJson nm.certs.length)]),
        assumesField (breakAssumes job.firing)])
    | .reach _ _ (.undecided kind fields) | .brk _ _ _ _ (.undecided kind fields) =>
      unwriteTrace dir job.file
      verdicts := verdicts.push (job.service, job.target, .undecided kind)
      let question : SearchQuestion := if res matches .reach .. then .reach else .«break»
      printLine (.undecided kind.1) (rm.undecided (.undecided kind.1) (common ++ [(.stage, Json.str Stage.search.ctorName),
        (.question, Json.str question.ctorName)] ++ fields))
  return some ⟨unfinished.toList, verdicts.toList⟩

end Tazuna.Cli
