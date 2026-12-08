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
  prefixes : Array (Thunk (Option SentPrefix))

section
variable (solver : Solver) {c : CheckedSpec} (s : CheckedService c)

/-- The run of `d` steps, which encodes with no gap up to the scope's steps (`Encodes.runAt`). -/
def depthAt (ds : Array (Task (Option (DepthRun s)))) (d : Nat) (hd : d ≤ s.b.stepsNat) : DepthRun s :=
  let ⟨B, hB⟩ := okOf (unrollBase s.L c.P s.v s.senv (List.replicate d none))
    (let ⟨B, hB, _⟩ := s.encodes.runAt hd; ⟨B, hB⟩)
  let shared := (ShareCommon.State.mk Lean.ShareCommon.persistentObjectFactory).shareCommon B
  let ls := shared.1.script.lits
  let prefixes := (List.range d).toArray.map fun j => Thunk.mk fun _ =>
    ((ds[j]?).bind (·.get)).map fun r => (cubePrefix r.base shared.1).contextScript.sentPrefix solver.header ls
  ⟨d, shared.1, hB, shared.2, prefixes⟩

def depthJobs (pool : Std.Semaphore) : IO (Array (Job Unit) × Array (Task (Option (DepthRun s)))) := do
  let ps ← (List.range (s.b.stepsNat + 1)).toArray.mapM fun _ => IO.Promise.new
  let ds := ps.map (·.resultD none)
  let jobs := ps.zipIdx.map fun (p, d) => ((d, fun d => withPermit pool (p.resolve
    (if hd : d ≤ s.b.stepsNat then some (depthAt solver s ds d hd) else none))) : Job Unit)
  return (jobs, ds)

def depthBases (ds : Array (Task (Option (DepthRun s)))) : DepthBases s.L c.P s.v s.senv := fun j =>
  match (ds[j]?).bind (·.get) with
  | some r => if h : r.depth = j then some ⟨r.base, h ▸ r.eq⟩ else none
  | none => none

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
  breakCert_sound (c.checked s.v s.mem) s.senv hL (c.equivariant s.v s.mem) s.init hkinds nm.ok ht hlen hin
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
variable (solver : Solver) {c : CheckedSpec} (s : CheckedService c)

def searchDepths {α : Type} (what : String) (ds : Array (Task (Option (DepthRun s))))
    (cube : CubeFn s.L s.v s.senv.nT) (dead : PickKind s.v → Bool) (play : List (Input s.v) → Except String α) :
    IO (Except String (SearchResult s cube dead α)) := do
  let fail (m : String) : Except String (SearchResult s cube dead α) := .error s!"service {s.v.name}, {what}: {m}"
  let depth (j : Nat) : IO (Except (Except String (SearchResult s cube dead α)) (DepthRun s)) := do
    let some t := ds[j]? | return .error (fail s!"depth {j} has no job")
    match ← IO.wait t with
    | none => return .error (fail s!"depth {j} was never built")
    | some r => return .ok r
  let L := s.L
  let mut certs : Array CoverCert := #[]
  for d in List.range' 1 (ds.size - 1) do
    let rd ← match ← depth d with
      | .error e => return e
      | .ok r => pure r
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
        if !C.gaps.isEmpty then
          return .error (fail s!"cube {ps.map (·.pick)} of depth {d} has a gap its depth's run does not")
        return .ok (C.goal.map fun q => (ps, C.steps, (rj.merged.shareCommon q).1))
    let ask (asked : List (PickKind s.v) × List (UnrollStep s.L s.v s.senv.nT) × Term .bool) :
        IO (Except (Except String (SearchResult s cube dead α)) (CubeAnswer α)) := do
      let (ps, steps, q) := asked
      let j := d - ps.length
      let some pre := (rd.prefixes[j]?.map (·.get)).join | return .error (fail s!"depth {d} has no prefix for {j} steps")
      let answer ← if j == 0 then Prod.fst <$> solver.askPrefixed pre [q] else
        match ← solver.askOrSplit pre [q] with
        | some (a, _) => pure a
        | none => return .ok .split
      let rejected (why : String) : CubeAnswer α :=
        .open ⟨.unreadModel, by decide⟩ [(.steps, Lean.toJson d), (.gap, Json.str s!"a solver model {why}")]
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
  if h : certOk cube dead (depthBases s ds) 1 certs.toList = true then
    return .ok (.noModel ⟨depthBases s ds, certs.toList, h⟩)
  else return fail "the certificate of its cubes does not check"

end

def breakAnyDead {L : Layout} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}
    {coded : StateCoded L v}
    (solver : Solver) (inputs : List String) (service : String)
    (an : Fin (shapes v).length → InputStep) (src : Fin v.subscriptions.length → String)
    (xs : List (KindAsk L P v senv coded)) : IO (Except String
    (List Bool)) := do
  let ts ← xs.mapM fun e => IO.asTask (prio := .dedicated) do
    allUnsat solver inputs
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

/-- A target's search line, with the trace of a run it found. -/
structure SearchLine where
  target : Target
  file : String
  verdict : Verdict
  fields : List (LineField × Json)
  trace : Option TraceFile

/-- The line of what a target's search came to: the fields come from the search's result, as its theorem reads it. -/
def Searched.line {c : CheckedSpec} {s : CheckedService c} (rm : RunModel) (dir file : String)
    (scope : List (LineField × Json)) (firing : List Assumed) (t : Target) (res : Searched s) :
    Except String SearchLine := do
  let common := (.service, Json.str s.v.name) :: (← targetFields s.v t)
  let written : LineField × Json := (.trace, Json.str (linePath (System.FilePath.mk dir / file)))
  let (verdict, fields, trace) : Verdict × List (LineField × Json) × Option TraceFile := match res with
    | .reach _ _ (.found d b) => (.search .reached, common ++ [written, (.steps, Lean.toJson d)], some b.out)
    | .reach _ _ (.noModel nm) => (.search .unreached, common ++
      [rm.field (scope ++ [(.stepsAtMost, Lean.toJson nm.certs.length)]), assumesField (deadAssumes firing)], none)
    | .brk _ _ _ _ (.found d b) => (.search .violated, common ++ [written, (.steps, Lean.toJson d),
      (.outcome, (Halt.fault b.out.2).json)], some b.out.1)
    | .brk _ _ _ _ (.noModel nm) => (.search .notViolated, common ++
      [rm.field (scope ++ [(.stepsAtMost, Lean.toJson nm.certs.length)]), assumesField (breakAssumes firing)], none)
    | .reach _ _ (.undecided kind fields) | .brk _ _ _ _ (.undecided kind fields) =>
      let question : SearchQuestion := if res matches .reach .. then .reach else .«break»
      (.undecided kind, rm.undecided (.undecided kind.1) (common ++ [(.stage, Json.str Stage.search.ctorName),
        (.question, Json.str question.ctorName)] ++ fields), none)
  return { target := t, file, verdict, fields, trace }

def searchStage (r : Run) (dir : String) (p : Proven r.cm.checked) (e : Explored r.cm.checked) :
    CliM (Option (List (ServiceRun r.cm.checked))) := do
  let cm := r.cm
  let opts := r.opts
  let c := cm.checked
  let rm := r.rm
  let gate ← Std.Semaphore.new opts.jobs.1
  let solver := { r.solver with gate := some gate }
  let pool ← Std.Semaphore.new opts.jobs.1
  let inputs := p.inputs
  let mut builds : Array (Job Unit) := #[]
  -- Each service's targets as jobs, in their order: a search for each target search judges next, which gives its line
  -- and the target with it, and the target as it is for any other.
  let mut asked : Array (CheckedService c × Array (Job (Except String (Option SearchLine × TargetRun)))) := #[]
  for run in e.services do
    let sv := run.sv
    let v := sv.v
    let L := sv.L
    let taken := run.targets.filter (·.flow matches .toSearch ..)
    let unchanged (t : TargetRun) : Job (Except String (Option SearchLine × TargetRun)) := Job.of (pure (.ok (none, t)))
    if taken.isEmpty then
      asked := asked.push (sv, run.targets.toArray.map unchanged)
      continue
    let (bjs, ds) ← depthJobs solver sv pool
    builds := builds ++ bjs
    let scope := writtenFields sv.b
    let searched (a : Aimed) (p : ProveEnd a.target) (e : Judged) (res : Searched sv) :
        Except String (Option SearchLine × TargetRun) := do
      let l ← res.line rm dir (traceFile v.name a.target) scope v.timerAssumptions a.target
      return (some l, { toAimed := a, flow := .searched p e ⟨l.verdict, restsOf l.fields⟩ })
    let anyDead : IO.Promise (Except String (Option
    ({xs // kindAsks L c.P v sv.senv sv.coded = some xs} × List Bool))) ←
      IO.Promise.new
    if taken.any (·.target matches .fault _) then
      builds := builds.push (0, fun _ => do
        let r ← match h : kindAsks L c.P v sv.senv sv.coded with
          | none => pure (.ok none)
          | some xs => pure ((← breakAnyDead solver inputs v.name (answerStep (shapes v)) sv.source xs).map fun any => some (⟨xs, h⟩, any))
        anyDead.resolve r)
    let job (t : TargetRun) : Job (Except String (Option SearchLine × TargetRun)) := match t with
      | ⟨⟨.behavior g, o⟩, .toSearch p _ e⟩ => Job.of do
        return (← searchDepths solver sv (Target.behavior g).key ds (reachCube L c.P v sv.senv g) (fun _ => false)
          (Built.of (reachTrace v g (c.checked v sv.mem)))).bind fun res => searched ⟨.behavior g, o⟩ p e (.reach g rfl res)
      | ⟨⟨.fault g, o⟩, .toSearch p _ e⟩ =>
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
                allUnsat solver inputs
                  [(["break", v.name, (Target.fault g).key, e.inp.place (answerStep (shapes v)) sv.source], Thunk.mk fun _ => some (e.ask.ask goal))]
            let mut brk : Array Bool := #[]
            for t in ts do
              match t with
              | none => brk := brk.push false
              | some t => match ← IO.ofExcept (← IO.wait t) with
                | .error m => return .error m
                | .ok u => brk := brk.push u
            pure (.ok (some (xs, any, brk.toList)))
        Job.of do
          match ← asks with
          | .error m => pure (.error m)
          | .ok asks =>
            let res ← searchDepths solver sv (Target.fault g).key ds (breakCube L c.P v sv.senv g) (breakDead g asks)
              (Built.of (breakTrace v g (c.checked v sv.mem)))
            pure (res.bind fun res => searched ⟨.fault g, o⟩ p e (.brk g asks rfl rfl res))
      | ⟨⟨.response _, _⟩, .toSearch _ h _⟩ => absurd rfl ((Target.route_search h).1 _)
      | ⟨⟨.pair .., _⟩, .toSearch _ h _⟩ => absurd rfl ((Target.route_search h).2 _ _)
      | t => unchanged t
    asked := asked.push (sv, run.targets.toArray.map job)
  let some results ←
      runAll solver ⟨opts.jobs.1 * cubeChunk, Nat.mul_pos opts.jobs.2 (by decide)⟩ builds asked
    | return none
  let mut services : Array (ServiceRun c) := #[]
  for (sv, rs) in results do
    let mut targets : Array TargetRun := #[]
    for res in rs do
      let (l?, t) ← match res with
        | .ok r => pure r
        | .error m => return ← stop m
      if let some l := l? then
        match l.trace with
        | some tr => writeTrace dir l.file tr
        | none => unwriteTrace dir l.file
        printLine l.verdict.kind l.fields
      targets := targets.push t
    services := services.push ⟨sv, targets.toList⟩
  return some services.toList

end Tazuna.Cli
