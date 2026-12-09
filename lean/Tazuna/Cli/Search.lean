import Tazuna.Cli.Explore
import Tazuna.Smt.CoverCert

namespace Tazuna.Cli

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def cubeChunk : Nat := 4

/-- Search's run of `d` steps: its unrolled base, the state that shares its cubes' terms, and the prefix of each
shorter depth's base, as this depth's script shares it (none where that depth was never built). -/
structure DepthRun {c : CheckedSpec} (s : CheckedService c) (d : Nat) where
  base : UnrollBase s.L s.v s.senv.nT
  eq : unrollBase s.L c.P s.v s.senv (List.replicate d none) = .ok base
  merged : ShareCommon.State Lean.ShareCommon.persistentObjectFactory
  prefixes : Vector (Thunk (Option SentPrefix)) d

/-- Search's runs of each depth up to the scope's steps, each as the job that builds it gives it: none where it never
ran. -/
abbrev Depths {c : CheckedSpec} (s : CheckedService c) : Type :=
  (j : Fin (s.b.stepsNat + 1)) → Task (Option (DepthRun s j))

/-- A promise of each depth below `n`. -/
def depthPromises {c : CheckedSpec} (s : CheckedService c) :
    (n : Nat) → BaseIO ((j : Fin n) → IO.Promise (Option (DepthRun s j)))
  | 0 => pure fun j => j.elim0
  | n + 1 => do
    let ps ← depthPromises s n
    let p : IO.Promise (Option (DepthRun s n)) ← IO.Promise.new
    pure fun j => if h : j.1 < n then ps ⟨j, h⟩ else Nat.le_antisymm (Nat.not_lt.1 h) (Nat.le_of_lt_succ j.2) ▸ p

section
variable (solver : Solver) {c : CheckedSpec} (s : CheckedService c)

/-- The run of `d` steps, which encodes with no gap up to the scope's steps (`Encodes.runAt`). -/
def depthAt (ds : Depths s) (d : Nat) (hd : d ≤ s.b.stepsNat) : DepthRun s d :=
  let ⟨B, hB⟩ := okOf (unrollBase s.L c.P s.v s.senv (List.replicate d none))
    (let ⟨B, hB, _⟩ := s.encodes.runAt hd; ⟨B, hB⟩)
  let shared := (ShareCommon.State.mk Lean.ShareCommon.persistentObjectFactory).shareCommon B
  let ls := shared.1.script.lits
  let prefixes := Vector.ofFn fun (j : Fin d) => Thunk.mk fun _ =>
    (ds ⟨j, by omega⟩).get.map fun r => (cubePrefix r.base shared.1).contextScript.sentPrefix solver.header ls
  ⟨shared.1, hB, shared.2, prefixes⟩

/-- A job per depth, which builds it, and the depths the jobs give. A job finds its depth from its argument, so the
build stays in the job (`Job`). -/
def depthJobs (pool : Std.Semaphore) : IO (Array (Job Unit) × Depths s) := do
  let n := s.b.stepsNat + 1
  let ps ← depthPromises s n
  let ds : Depths s := fun j => (ps j).resultD none
  let jobs := (List.range n).toArray.map fun d => ((d, fun d =>
    let j : Fin n := ⟨d % n, Nat.mod_lt _ (Nat.succ_pos _)⟩
    withPermit pool ((ps j).resolve (some (depthAt solver s ds j (Nat.le_of_lt_succ j.2))))) : Job Unit)
  return (jobs, ds)

def depthBases (ds : Depths s) : DepthBases s.L c.P s.v s.senv := fun j =>
  if h : j < s.b.stepsNat + 1 then
    (ds ⟨j, h⟩).get.map fun r => ⟨r.base, r.eq, s.encodes.gaps_at (Nat.le_of_lt_succ h) r.eq⟩
  else none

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
  /-- The cubes of runs of `steps` inputs left a question open. -/
  | undecided (u : LineOf.Undecided) (steps : Nat)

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

/-- What a cube's question came to. `short` says the cube leaves a step free, the only cube the solver splits. -/
inductive CubeAnswer (α : Type) (short : Prop) where
  | found (a : α)
  | unsat
  | open (u : LineOf.Undecided)
  | split (h : short)

/-- The picks a cube fixes, of its last steps: at least one. -/
abbrev Cube (v : ServiceV) : Type := {ps : List (PickKind v) // ps ≠ []}

theorem Cube.length_pos {v : ServiceV} (ps : Cube v) : 0 < ps.1.length := by
  rcases ps with ⟨_ | _, h⟩
  · exact absurd rfl h
  · simp

def certOf {v : ServiceV} (outcomes : Std.HashMap (List (PickKind v)) Bool) : Nat → List (PickKind v) → CoverCert
  | 0, _ => .settled
  | fuel + 1, ps => match outcomes[ps]? with
    | some true => .unsat
    | some false => .split ((PickKind.all v).map fun k => certOf outcomes fuel (k :: ps))
    | none => .settled

section
variable (solver : Solver) {c : CheckedSpec} (s : CheckedService c)

/-- The cubes of runs of up to the scope's steps, `cube` giving each a run: it fixes a step for each pick, and it
encodes wherever the all-kinds runs as long encode (`hcube`). -/
def searchDepths {α : Type} (what : String) (ds : Depths s)
    (cube : CubeFn s.L s.v s.senv.nT)
    (hcube : ∀ j B (ps : Cube s.v), unrollBase s.L c.P s.v s.senv (List.replicate j none) = .ok B →
      (∀ n ≤ ps.1.length, ∃ Bd, unrollBase s.L c.P s.v s.senv (List.replicate (j + n) none) = .ok Bd) →
      ∃ C, cube B ps.1 = some (.ok C))
    (dead : PickKind s.v → Bool) (play : List (Input s.v) → Except String α) :
    IO (Except String (SearchResult s cube dead α)) := do
  let fail (m : String) : Except String (SearchResult s cube dead α) := .error s!"service {s.v.name}, {what}: {m}"
  let never (j : Nat) := fail s!"depth {j} was never built"
  let depth (j : Nat) (hj : j < s.b.stepsNat + 1) :
      IO (Except (Except String (SearchResult s cube dead α)) (DepthRun s j)) := do
    match ← IO.wait (ds ⟨j, hj⟩) with
    | none => return .error (never j)
    | some r => return .ok r
  let L := s.L
  let mut certs : Array CoverCert := #[]
  for hd : d in List.range' 1 s.b.stepsNat do
    have hd : 0 < d ∧ d < s.b.stepsNat + 1 := by have := List.mem_range'_1.1 hd; omega
    let rd ← match ← depth d hd.2 with
      | .error e => return e
      | .ok r => pure r
    let prepare (ps : {ps : Cube s.v // ps.1.length ≤ d}) : IO (Except (Except String (SearchResult s cube dead α))
        (Option (Cube s.v × List (UnrollStep s.L s.v s.senv.nT) × Term .bool))) := do
      let ⟨ps, hps⟩ := ps
      if ps.1.getLast?.any dead then return .ok none
      let rj ← match ← depth (d - ps.1.length) (by omega) with
        | .error e => return .error e
        | .ok r => pure r
      have henc := hcube _ rj.base ps rj.eq fun n hn =>
        let ⟨B, hB, _⟩ := s.encodes.runAt (show d - ps.1.length + n ≤ s.b.stepsNat by omega); ⟨B, hB⟩
      match h : cube rj.base ps.1 with
      | none | some (.error _) => absurd henc (by rw [h]; rintro ⟨_, ⟨⟩⟩)
      | some (.ok C) =>
        if !C.gaps.isEmpty then
          return .error (fail s!"cube {ps.1.map (·.pick)} of depth {d} has a gap its depth's run does not")
        return .ok (C.goal.map fun q => (ps, C.steps, (rj.merged.shareCommon q).1))
    let ask (asked : Cube s.v × List (UnrollStep s.L s.v s.senv.nT) × Term .bool) :
        IO (Except (Except String (SearchResult s cube dead α))
          ((ps : Cube s.v) × CubeAnswer α (ps.1.length < d))) := do
      let (ps, steps, q) := asked
      let j := d - ps.1.length
      have := ps.length_pos
      let some pre := rd.prefixes[j].get | return .error (never j)
      let answer ← if hj : j = 0 then Prod.fst <$> solver.askPrefixed pre [q] else
        match ← solver.askOrSplit pre [q] with
        | some (a, _) => pure a
        | none => return .ok ⟨ps, .split (by omega)⟩
      let rejected (why : String) : CubeAnswer α (ps.1.length < d) := .open (.unreadModel s!"a solver model {why}")
      match answer with
      | .unsat => return .ok ⟨ps, .unsat⟩
      | .solverUnknown cause =>
        return .ok ⟨ps, .open (.unknown cause)⟩
      | .failed out => return .error (fail (solverFailed out))
      | .satNoLeanValue => return .ok ⟨ps, rejected noLeanValue⟩
      | .sat vs =>
        let some xs := steps.mapM (·.decode (modelOf vs) L s.callerData) | return .ok ⟨ps, rejected "does not decode"⟩
        match play xs with
        | .ok a => return .ok ⟨ps, .found a⟩
        | .error why => return .ok ⟨ps, rejected why⟩
    let splits (ps : List (PickKind s.v)) (h : ps.length < d) : List {ps : Cube s.v // ps.1.length ≤ d} :=
      (PickKind.all s.v).map fun k => ⟨⟨k :: ps, List.cons_ne_nil _ _⟩, by simp only [List.length_cons]; omega⟩
    -- Up to cubeChunk cubes from the front of the queue, asked together; a dead pick's cube is no cube.
    let nextChunk (todo : List {ps : Cube s.v // ps.1.length ≤ d}) : IO (Except (Except String (SearchResult s cube dead α))
        (List (Cube s.v × List (UnrollStep s.L s.v s.senv.nT) × Term .bool) × List {ps : Cube s.v // ps.1.length ≤ d})) := do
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
    let mut todo := splits [] hd.1
    let mut outcomes : Std.HashMap (List (PickKind s.v)) Bool := ({} : Std.HashMap _ Bool).insert [] false
    let mut open? : Option LineOf.Undecided := none
    while !todo.isEmpty do
      let (chunk, rest) ← match ← nextChunk todo with
        | .error e => return e
        | .ok r => pure r
      todo := rest
      let answers ← waitAll (← chunk.mapM fun cube => IO.asTask (ask cube) (prio := .dedicated))
      let mut next := []
      for a in answers do
        match a with
        | .error e => return e
        | .ok ⟨_, .found a⟩ => return .ok (.found d a)
        | .ok ⟨ps, .unsat⟩ => outcomes := outcomes.insert ps.1 true
        | .ok ⟨ps, .open u⟩ =>
          if h : ps.1.length < d then
            next := next ++ splits ps.1 h
            outcomes := outcomes.insert ps.1 false
          else if open?.isNone then open? := some u
        | .ok ⟨ps, .split h⟩ =>
          next := next ++ splits ps.1 h
          outcomes := outcomes.insert ps.1 false
      todo := next ++ todo
    if let some u := open? then return .ok (.undecided u d)
    certs := certs.push (certOf outcomes (d + 1) [])
  if h : certOk cube dead (depthBases s ds) 1 certs.toList = true then
    return .ok (.noModel ⟨depthBases s ds, certs.toList, h⟩)
  else return fail "the certificate of its cubes does not check"

end

def breakAnyDead {L : Layout} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}
    {coded : StateCoded L v}
    (solver : Solver) (inputs : List String) (si : Nat) (xs : List (KindAsk L P v senv coded)) :
    IO (Except String (List Bool)) := do
  let ts ← xs.zipIdx.mapM fun (e, k) => IO.asTask (prio := .dedicated) do
    allUnsat solver inputs
      [((QName.breaks si k).words, Thunk.mk fun _ => some (e.ask.ask (breakAnyT e.inp e.ask.t.out)))]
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

/-- A target's search line, with what it rests on and the trace of a run it found. -/
structure SearchLine where
  target : Target
  file : String
  judged : Judged
  line : LineOf judged.verdict.kind
  trace : Option TraceFile

/-- The line of what a target's search came to: its fields come from the search's result, as its theorem reads it. -/
def Searched.line {c : CheckedSpec} {s : CheckedService c} (rm : RunModel) (dir file : String)
    (firing : List Assumed) (aimed : Aimed s.v) (res : Searched s) : SearchLine :=
  let t := aimed.target
  let a := aimed.aim (targetKey s.v.name t)
  let written := linePath (System.FilePath.mk dir / file)
  let unmet (nm : Nat) (as : List Assumed) (e : LineOf.SearchScoped) : SearchLine :=
    let (l, r) := LineOf.searchUnmet a rm.name s.b nm as e
    { target := t, file, judged := ⟨.search e.kind', r⟩, line := l, trace := none }
  let undecided (u : LineOf.Undecided) (reach : Bool) (d : Nat) : SearchLine :=
    let ⟨k, l, r⟩ := LineOf.undecided rm.name rm.model.resourceLimit u (.search a reach d)
    { target := t, file, judged := ⟨.undecided k, r⟩, line := l, trace := none }
  match res with
    | .reach _ _ (.found d b) =>
      { target := t, file, judged := ⟨.search .reached, {}⟩, line := LineOf.searchReached a written d,
        trace := some b.out }
    | .reach _ _ (.noModel nm) => unmet nm.certs.length (deadAssumes firing) .unreached
    | .brk _ _ _ _ (.found d b) =>
      { target := t, file, judged := ⟨.search .violated, {}⟩, line := LineOf.searchBreaks a written d b.out.2,
        trace := some b.out.1 }
    | .brk _ _ _ _ (.noModel nm) => unmet nm.certs.length (breakAssumes firing) .notViolated
    | .reach _ _ (.undecided u d) => undecided u true d
    | .brk _ _ _ _ (.undecided u d) => undecided u false d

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
  let mut asked : Batch (Array ((sv : CheckedService c) × Array (Except String (Option SearchLine × TargetRun sv.v)))) :=
    pure #[]
  for (run, si) in e.services.zipIdx do
    let sv := run.sv
    let v := sv.v
    let L := sv.L
    let taken := run.targets.filter (·.flow matches .toSearch ..)
    let unchanged (t : TargetRun v) : Job (Except String (Option SearchLine × TargetRun v)) :=
      Job.of (pure (.ok (none, t)))
    if taken.isEmpty then
      asked := (fun xs rs => xs.push ⟨sv, rs⟩) <$> asked <*> (← Batch.all (run.targets.toArray.map unchanged))
      continue
    let (bjs, ds) ← depthJobs solver sv pool
    builds := builds ++ bjs
    let searched (a : Aimed v) (p : ProveEnd a.target) (e : Judged) (res : Searched sv) :
        Option SearchLine × TargetRun v :=
      let l := res.line rm dir (traceFile v.name a.target) v.timerAssumptions a
      (some l, { toAimed := a, flow := .searched p e l.judged })
    let anyDead : IO.Promise (Except String (Option
    ({xs // kindAsks L c.P v sv.senv sv.coded = some xs} × List Bool))) ←
      IO.Promise.new
    if taken.any (·.target matches .fault _) then
      builds := builds.push (0, fun _ => do
        let r ← match h : kindAsks L c.P v sv.senv sv.coded with
          | none => pure (.ok none)
          | some xs => pure ((← breakAnyDead solver inputs si xs).map fun any => some (⟨xs, h⟩, any))
        anyDead.resolve r)
    let job (t : TargetRun v) (ti : Nat) : Job (Except String (Option SearchLine × TargetRun v)) := match t with
      | ⟨⟨.behavior g, o⟩, .toSearch p _ e⟩ => Job.of do
        return (← searchDepths solver sv (Target.behavior g).key ds (reachCube L c.P v sv.senv g) (fun _ _ _ hj hd => reachCube_encodes hj hd) (fun _ => false)
          (Built.of (reachTrace v g (c.checked v sv.mem)))).map fun res => searched ⟨.behavior g, o⟩ p e (.reach g rfl res)
      | ⟨⟨.fault g, o⟩, .toSearch p _ e⟩ =>
        let asks : IO (Except String (KindAnswers L c.P v sv.senv sv.coded)) := do
          match ← IO.wait anyDead.result? with
          | none => return .error s!"service {v.name}: its break questions never ran"
          | some (.error m) => return .error m
          | some (.ok none) => pure (.ok none)
          | some (.ok (some (xs, any))) =>
            let ts ← (xs.1.zipIdx.zip any).mapM fun ((e, k), a) => do
              let goal := breakT g e.inp e.ask.t.out
              if a || goal.isFalse then return none
              some <$> IO.asTask (prio := .dedicated) do
                allUnsat solver inputs
                  [((QName.brk si ti k).words, Thunk.mk fun _ => some (e.ask.ask goal))]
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
            let res ← searchDepths solver sv (Target.fault g).key ds (breakCube L c.P v sv.senv g)
              (fun _ _ ps hj hd => breakCube_encodes ps.2 hj hd) (breakDead g asks)
              (Built.of (breakTrace v g (c.checked v sv.mem)))
            pure (res.map fun res => searched ⟨.fault g, o⟩ p e (.brk g asks rfl rfl res))
      | ⟨⟨.response _, _⟩, .toSearch _ h _⟩ => absurd rfl ((Target.route_search h).1 _)
      | ⟨⟨.pair .., _⟩, .toSearch _ h _⟩ => absurd rfl ((Target.route_search h).2 _ _)
      | t => unchanged t
    asked := (fun xs rs => xs.push ⟨sv, rs⟩) <$> asked <*>
      (← Batch.all (run.targets.zipIdx.toArray.map fun (t, ti) => job t ti))
  let some results ←
      runAll solver ⟨opts.jobs.1 * cubeChunk, Nat.mul_pos opts.jobs.2 (by decide)⟩ builds asked
    | return none
  let mut services : Array (ServiceRun c) := #[]
  for ⟨sv, rs⟩ in results do
    let mut targets : Array (TargetRun sv.v) := #[]
    for res in rs do
      let (l?, t) ← match res with
        | .ok r => pure r
        | .error m => return ← stop m
      if let some l := l? then
        match l.trace with
        | some tr => writeTrace dir l.file tr
        | none => unwriteTrace dir l.file
        emit l.line
      targets := targets.push t
    services := services.push ⟨sv, targets.toList⟩
  return some services.toList

end Tazuna.Cli
