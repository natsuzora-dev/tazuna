import Tazuna.Cli.Explore
import Tazuna.Smt.CoverCert

namespace Tazuna.Cli

variable {T : Ir.TypeTable}

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def cubeChunk : Nat := 4

/-- Search's base of `d` steps: its unrolled base, and the table that holds its assertions at `ids`. -/
structure DepthBase {c : CheckedSpec T} (s : CheckedService c) (d : Nat) where
  base : UnrollBase s.L s.v s.lf s.senv.nT
  eq : unrollBase s.L c.P s.v s.senv (List.replicate d none) = base
  tab : TermTable
  ids : List (Tm .bool)
  lt : ∀ x ∈ ids, x.id < tab.size
  trees : ids.map (tab.unfold ·.id) = base.asserts.map fun a => ⟨.bool, a.strip⟩

/-- Search's run of `d` steps: its base and the prefix of each shorter depth's base, as this depth's script shares
it. -/
structure DepthRun {c : CheckedSpec T} (s : CheckedService c) (d : Nat) extends DepthBase s d where
  prefixes : Vector (Thunk SentPrefix) d

/-- A depth's run: built once, by the first job that needs it, which claims it; any other job waits for it. -/
structure DepthCell {c : CheckedSpec T} (s : CheckedService c) (d : Nat) where
  claimed : IO.Ref Bool
  run : IO.Promise (DepthRun s d)

abbrev Depths {c : CheckedSpec T} (s : CheckedService c) (n : Nat) : Type := (j : Fin n) → DepthCell s j

section
variable (solver : Solver) {c : CheckedSpec T} (s : CheckedService c)

/-- The base of `d` steps: the base of one step fewer with a step added, its new assertions merged and interned in a
fork of that base's table. -/
def depthBase : (d : Nat) → ((j : Fin d) → DepthRun s j) → DepthBase s d
  | 0, _ =>
    let r := TermTable.empty.internAll (ShareCommon.shareCommon' (unrollBase s.L c.P s.v s.senv []).asserts)
    ⟨_, rfl, r.1.1, r.1.2, r.2.2.1, r.2.2.2⟩
  | d + 1, shorter =>
    let p := (shorter ⟨d, by omega⟩).toDepthBase
    let B := extendBase s.L c.P s.v s.senv p.base [none]
    have hB : B.asserts = p.base.asserts ++ B.asserts.drop p.base.asserts.length := by simp [B, extendBase]
    let r := p.tab.fork.internAll (ShareCommon.shareCommon' (B.asserts.drop p.base.asserts.length))
    have hle : p.tab.Le r.1.1 := (TermTable.le_fork _).trans r.2.1
    ⟨B, by rw [List.replicate_succ']; exact extendBase_ok p.eq rfl, r.1.1, p.ids ++ r.1.2,
      by
        simp only [List.mem_append]
        rintro x (hx | hx)
        · exact hle.lt (p.lt x hx)
        · exact r.2.2.1 x hx,
      by
        have h1 : p.ids.map (r.1.1.unfold ·.id) = p.base.asserts.map fun a => ⟨.bool, a.strip⟩ :=
          (List.map_congr_left fun x hx => TermTable.unfold_le hle (p.lt x hx)).trans p.trees
        rw [List.map_append, h1, r.2.2.2, ShareCommon.shareCommon', ← List.map_append, ← hB]⟩

/-- The script of the base `Bj`'s assertions with the declarations of the base `Bd`, held in `Bj`'s table. -/
def DepthBase.cubeScript {j d : Nat} (Bj : DepthBase s j) (Bd : DepthBase s d) : Script :=
  { datatypes := Bd.base.datatypes, vars := Bd.base.vars, shows := List.range Bd.base.tys.length, tab := Bj.tab,
    asserts := Bj.ids }

theorem DepthBase.cubeScript_hasTrees {j d : Nat} (Bj : DepthBase s j) (Bd : DepthBase s d) (q : Term .bool) :
    (Bj.cubeScript s Bd).HasTrees { (cubeAsk Bj.base Bd.base q).tree with asserts := Bj.base.asserts.map Term.strip } :=
  ⟨rfl, rfl, rfl, rfl, Bj.lt, by
    simpa [DepthBase.cubeScript, List.map_map, Function.comp_def, Term.strip_strip] using Bj.trees⟩

/-- A cube's goal as goals after its prefix, merged first: the bridge's memo finds a repeated part by its pointer. -/
def cubeGoals (t : TermTable) (q : Term .bool) : Goals t := .ofTrees t (ShareCommon.shareCommon' [q])

theorem cubeGoals_trees (t : TermTable) (q : Term .bool) :
    (cubeGoals t q).ids.map ((cubeGoals t q).tab.unfold ·.id) = [q].map fun a => ⟨.bool, a.strip⟩ :=
  Goals.ofTrees_trees t [q]

/-- A cube's question, sent after its prefix in the shorter base's table, is the text of `cubeAsk`. -/
theorem DepthBase.cube_exact_text {j d : Nat} (Bj : DepthBase s j) (Bd : DepthBase s d) (header lits : List String)
    (q : Term .bool) :
    (((Bj.cubeScript s Bd).sentPrefix header lits).exactAsk (cubeGoals _ q)).text () =
      (cubeAsk Bj.base Bd.base q).tree.script.text header :=
  (Script.exact_text (Bj.cubeScript_hasTrees s Bd q) header lits _ (gts := [q.strip])
    ((cubeGoals_trees _ q).trans (by simp [Term.strip_strip]))).trans (by
      simp [cubeAsk, TypedScript.ofTrees_tree])

/-- A cube's abstract question, sent after its prefix, is the text of `cubeAsk`'s abstract variant. -/
theorem DepthBase.cube_abs_text {j d : Nat} (Bj : DepthBase s j) (Bd : DepthBase s d) {header lits : List String}
    {q : Term .bool} {a : AbstractPrefix ((Bj.cubeScript s Bd).sentPrefix header lits).exact.get} {k : Keyed}
    (h : ((Bj.cubeScript s Bd).sentPrefix header lits).absAsk (cubeGoals _ q) = some (a, k)) :
    ∃ v, (cubeAsk Bj.base Bd.base q).tree.absWith lits = some v ∧ k.text () = v.script.text header := by
  have := Script.abs_text (Bj.cubeScript_hasTrees s Bd q) (goals := [q.strip])
    ((cubeGoals_trees _ q).trans (by simp [Term.strip_strip])) h
  simpa [cubeAsk, TypedScript.ofTrees_tree] using this

/-- The run of the base's depth, from the runs of each shorter depth. -/
def DepthBase.run {d : Nat} (b : DepthBase s d) (shorter : (j : Fin d) → DepthRun s j) : DepthRun s d :=
  { b with prefixes := Vector.ofFn fun j => Thunk.mk fun _ =>
      ((shorter j).toDepthBase.cubeScript s b).sentPrefix solver.header b.base.tree.lits }

include solver in
theorem DepthRun.nonempty (d : Nat) : Nonempty (DepthRun s d) :=
  ⟨DepthBase.run solver s (depthBase s d fun j => Classical.choice (DepthRun.nonempty j))
    fun j => Classical.choice (DepthRun.nonempty j)⟩

/-- A cell per depth below `n`, none claimed. -/
def newDepths : (n : Nat) → n ≤ s.b.maxSteps + 1 → BaseIO (Depths s n)
  | 0, _ => pure fun j => j.elim0
  | n + 1, hn => do
    let ds ← newDepths n (by omega)
    have := DepthRun.nonempty solver s n
    let cell : DepthCell s n := ⟨← IO.mkRef false, ← IO.Promise.new⟩
    pure fun j => Fin.lastCases (motive := fun j => DepthCell s j) cell ds j

/-- The runs of each depth below `m`. The job that claims a depth builds it, within `builders`' permits, from the
shorter depths' runs; a depth claimed before is waited for, and its builder waits only on shorter depths. So a depth
is built only once some job needs it, and the jobs that need it wait for it. -/
def depthsUpTo (builders : Std.Semaphore) {n : Nat} (hn : n ≤ s.b.maxSteps + 1) (ds : Depths s n) :
    (m : Nat) → m ≤ n → IO ((j : Fin m) → DepthRun s j)
  | 0, _ => pure fun j => j.elim0
  | m + 1, hm => do
    let shorter ← depthsUpTo builders hn ds m (by omega)
    let cell := ds ⟨m, by omega⟩
    let r ← if ← cell.claimed.modifyGet fun c => (!c, true) then do
        let r := DepthBase.run solver s (← withPermit builders fun _ => depthBase s m shorter) shorter
        cell.run.resolve r
        pure r
      else IO.wait cell.run.result!
    pure fun j => Fin.lastCases (motive := fun j => DepthRun s j) r shorter j

def depthBases (rs : (j : Fin (s.b.maxSteps + 1)) → DepthRun s j) : DepthBases s.L c.P s.v s.senv := fun j =>
  if h : j < s.b.maxSteps + 1 then
    let r := rs ⟨j, h⟩
    some ⟨r.base, r.eq⟩
  else none

end

/-- A search that found no run within as many inputs as it has certificates: the depths' bases, a certificate of the
cubes of each length, and the check that they cover each length. -/
structure NoModel {c : CheckedSpec T} (s : CheckedService c) (cube : CubeFn s.L s.v s.lf s.senv.nT) (dead : PickKind s.v → Bool)
    where
  base : DepthBases s.L c.P s.v s.senv
  certs : List CoverCert
  ok : certOk cube dead base 1 certs = true

/-- The answers the search read for its certificates' unsat cubes are Z3's: each means its cube's question has no
model. -/
def NoModel.Trusted {c : CheckedSpec T} {s : CheckedService c} {cube : CubeFn s.L s.v s.lf s.senv.nT}
    {dead : PickKind s.v → Bool} (nm : NoModel s cube dead) : Prop :=
  ∀ i c, nm.certs[i]? = some c → ∀ ps ∈ c.unsats s.v [], CubeAnswered cube nm.base (1 + i) ps

inductive SearchEnd {c : CheckedSpec T} (s : CheckedService c) (cube : CubeFn s.L s.v s.lf s.senv.nT)
    (dead : PickKind s.v → Bool) (α : Type) where
  | found (steps : Nat) (a : α)
  | noModel (nm : NoModel s cube dead)
  /-- The cubes of runs of `steps` inputs left a question open. -/
  | undecided (u : LineOf.Undecided) (steps : Nat)

section
variable {c : CheckedSpec T} {s : CheckedService c}

theorem NoModel.reach_sound {g : BehaviorTarget} (nm : NoModel s (reachCube s.L c.P s.v s.senv g) (fun _ => false))
    (hL : SortedLayout s.L s.lf.table) (ht : nm.Trusted) {xs : List (Input s.v)} (hlen : xs.length ≤ nm.certs.length)
    (hin : RunIn s.L c.P s.v (c.checked s.v s.mem).callerStructureFree (Step.State.init s.v) xs) (firing : List Assumed)
    (has : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init s.v) xs)
    {ys zs : List (Input s.v)} {x : Input s.v} (he : xs = ys ++ x :: zs) :
    ¬ Hits s.v g x (step s.v (run s.v (Step.State.init s.v) ys).1 x) :=
  reachCert_sound (c.checked s.v s.mem) s.senv hL nm.ok ht hlen hin
    (fun a ha => has (.run a) (by simp [deadAssumes, ha])) he

theorem NoModel.break_sound {g : FaultTarget} {asks : KindAnswers s.L c.P s.v s.senv s.coded}
    (nm : NoModel s (breakCube s.L c.P s.v s.senv g) (breakDead g asks)) (hL : SortedLayout s.L s.lf.table)
    (hkinds : KindsAnswered g asks) (ht : nm.Trusted) {ys : List (Input s.v)} {x : Input s.v}
    (hlen : ys.length + 1 ≤ nm.certs.length)
    (hin : RunIn s.L c.P s.v (c.checked s.v s.mem).callerStructureFree (Step.State.init s.v) (ys ++ [x]))
    (firing : List Assumed) (has : ∀ a ∈ breakAssumes firing, a.Holds (Step.State.init s.v) (ys ++ [x])) {f : Fault}
    (hf : (step s.v (run s.v (Step.State.init s.v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false :=
  breakCert_sound (c.checked s.v s.mem) s.senv hL (c.equivariant s.v s.mem) s.initHolds s.init hkinds nm.ok ht hlen hin
    (fun a ha => has (.run a) (by simp [breakAssumes, ha])) hf

end

/-- What a cube's question came to. `short` says the cube leaves a step free, the only cube the solver splits. -/
inductive CubeAnswer (α : Type) (short : Prop) where
  | found (a : α)
  | unsat
  | open (u : LineOf.Undecided)
  | split (h : short)

/-- The picks a cube fixes, of its last steps: at least one. -/
abbrev Cube (v : ServiceV T) : Type := {ps : List (PickKind v) // ps ≠ []}

theorem Cube.length_pos {v : ServiceV T} (ps : Cube v) : 0 < ps.1.length := by
  rcases ps with ⟨_ | _, h⟩
  · exact absurd rfl h
  · simp

def certOf {v : ServiceV T} (outcomes : Std.HashMap (List (PickKind v)) Bool) : Nat → List (PickKind v) → CoverCert
  | 0, _ => .settled
  | fuel + 1, ps => match outcomes[ps]? with
    | some true => .unsat
    | some false => .split ((PickKind.all v).map fun k => certOf outcomes fuel (k :: ps))
    | none => .settled

section
variable (solver : Solver) {c : CheckedSpec T} (s : CheckedService c)

/-- The cubes of runs of up to the scope's steps, `cube` giving each a run: it fixes a step for each pick, and it
gives one for every cube (`hcube`). -/
def searchDepths {α : Type} (what : String) (builders : Std.Semaphore) (ds : Depths s (s.b.maxSteps + 1))
    (cube : CubeFn s.L s.v s.lf s.senv.nT)
    (hcube : ∀ B (ps : Cube s.v), ∃ C, cube B ps.1 = some C)
    (dead : PickKind s.v → Bool) (play : List (Input s.v) → Except String α) :
    IO (Except String (SearchEnd s cube dead α)) := do
  let fail (m : String) : Except String (SearchEnd s cube dead α) := .error s!"service {s.v.name}, {what}: {m}"
  let L := s.L
  let mut certs : Array CoverCert := #[]
  for hd : d in List.range' 1 s.b.maxSteps do
    have hd : 0 < d ∧ d < s.b.maxSteps + 1 := by have := List.mem_range'_1.1 hd; omega
    let rs ← depthsUpTo solver s builders (Nat.le_refl _) ds (d + 1) (by omega)
    let rd := rs ⟨d, by omega⟩
    let prepare (ps : {ps : Cube s.v // ps.1.length ≤ d}) :
        Option (Cube s.v × List (UnrollStep s.L s.v s.lf s.senv.nT) × Term .bool) :=
      let ⟨ps, hps⟩ := ps
      if ps.1.getLast?.any dead then none else
      let rj := rs ⟨d - ps.1.length, by omega⟩
      have henc := hcube rj.base ps
      match h : cube rj.base ps.1 with
      | none => absurd henc (by rw [h]; rintro ⟨_, ⟨⟩⟩)
      | some C => C.goal.map fun q => (ps, C.steps, q)
    let ask (asked : Cube s.v × List (UnrollStep s.L s.v s.lf s.senv.nT) × Term .bool) :
        IO (Except (Except String (SearchEnd s cube dead α))
          ((ps : Cube s.v) × CubeAnswer α (ps.1.length < d))) := do
      let (ps, steps, q) := asked
      let j := d - ps.1.length
      have := ps.length_pos
      let pre := rd.prefixes[j].get
      let answer ← if hj : j = 0 then Prod.fst <$> solver.askPrefixed pre (cubeGoals _ q) else
        match ← solver.askOrSplit pre (cubeGoals _ q) with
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
        let some xs := steps.mapM (·.decode (modelOf vs) L s.callerStructureFree) | return .ok ⟨ps, rejected "does not decode"⟩
        match play xs with
        | .ok a => return .ok ⟨ps, .found a⟩
        | .error why => return .ok ⟨ps, rejected why⟩
    let splits (ps : List (PickKind s.v)) (h : ps.length < d) : List {ps : Cube s.v // ps.1.length ≤ d} :=
      (PickKind.all s.v).map fun k => ⟨⟨k :: ps, List.cons_ne_nil _ _⟩, by simp only [List.length_cons]; omega⟩
    let nextChunk (todo : List {ps : Cube s.v // ps.1.length ≤ d}) :
        List (Cube s.v × List (UnrollStep s.L s.v s.lf s.senv.nT) × Term .bool) × List {ps : Cube s.v // ps.1.length ≤ d} :=
      Id.run do
        let mut chunk := []
        let mut todo := todo
        while chunk.length < cubeChunk do
          let ps :: rest := todo | break
          todo := rest
          if let some cube := prepare ps then chunk := chunk ++ [cube]
        return (chunk, todo)
    let mut todo := splits [] hd.1
    let mut outcomes : Std.HashMap (List (PickKind s.v)) Bool := ({} : Std.HashMap _ Bool).insert [] false
    let mut open? : Option LineOf.Undecided := none
    while !todo.isEmpty do
      let (chunk, rest) := nextChunk todo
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
  let bases := depthBases s (← depthsUpTo solver s builders (Nat.le_refl _) ds _ (Nat.le_refl _))
  if h : certOk cube dead bases 1 certs.toList = true then
    return .ok (.noModel ⟨bases, certs.toList, h⟩)
  else return fail "the certificate of its cubes does not check"

end

def breakAnyDead {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}
    {coded : StateCoded L lf}
    (solver : Solver) (inputs : List String) (si : Nat) (xs : List (KindAsk L P v senv coded)) :
    IO (Except String (List Bool)) := do
  let ts ← xs.zipIdx.mapM fun (e, k) => IO.asTask (prio := .dedicated) do
    allUnsat solver inputs
      [((QName.breaks si k).words, Thunk.mk fun _ => some (e.ask.ask (breakAnyT e.inp e.ask.t.out)))]
  return (← waitAll ts).mapM id

/-- What a target's search came to, with the cubes and dead kinds it searched by: those of `reachCube` for a
behavior target, of `breakCube` and `breakDead` for a fault target. A run it found carries the answer of the trace
builder its line's theorem reads. -/
inductive Searched {c : CheckedSpec T} (s : CheckedService c) where
  | reach (g : BehaviorTarget) {cube : CubeFn s.L s.v s.lf s.senv.nT} (hc : cube = reachCube s.L c.P s.v s.senv g)
    (r : SearchEnd s cube (fun _ => false) (Built (reachTrace s.v g (c.checked s.v s.mem))))
  | brk (g : FaultTarget) (asks : KindAnswers s.L c.P s.v s.senv s.coded) {cube : CubeFn s.L s.v s.lf s.senv.nT}
    {dead : PickKind s.v → Bool} (hc : cube = breakCube s.L c.P s.v s.senv g) (hd : dead = breakDead g asks)
    (r : SearchEnd s cube dead (Built (breakTrace (c.checked s.v s.mem) g)))

def Searched.target {c : CheckedSpec T} {s : CheckedService c} : Searched s → Target
  | .reach g .. => .behavior g
  | .brk g .. => .fault g

/-- What a target's search came to, as explore's is: its fields come from the search's end, as its theorem
reads it; and the trace of a run it found. -/
def Searched.later {c : CheckedSpec T} {s : CheckedService c} (file : String) (firing : List Assumed) :
    (res : Searched s) → Later (T := T) res.target × Option TraceFile
  | .reach _ _ (.found d b) => (.met .search (tracePath file) d (), some b.out)
  | .reach _ _ (.noModel nm) => (.looked (.searched nm.certs.length (deadAssumes firing)), none)
  | .brk _ _ _ _ (.found d b) => (.met .search (tracePath file) d b.out.2, some b.out.1)
  | .brk _ _ _ _ (.noModel nm) => (.looked (.searched nm.certs.length (breakAssumes firing)), none)
  | .reach _ _ (.undecided u _) => (.opened (u.whole .search), none)
  | .brk _ _ _ _ (.undecided u _) => (.opened (u.whole .search), none)

def searchStage (r : Session) (p : Proven r.cm.checked) (e : Explored r.cm.checked) :
    CliM (Option (List (ServiceTargets r.cm.checked))) := do
  let cm := r.cm
  let opts := r.opts
  let c := cm.checked
  let gate ← Std.Semaphore.new opts.jobs.1
  let solver := { r.solver with gate := some gate }
  let inputs := p.inputs
  -- Each service's targets as jobs, in their order: a search for each target search judges next, which gives its line
  -- and the target with it, and the target as it is for any other. The job that asks which kinds break no fault target
  -- starts ahead of every target's job.
  let asked : Batch (Array ((sv : CheckedService c) × Array (Except String (JudgedTarget sv.v)))) :=
    ⟨fun pool => do
    let builders ← Std.Semaphore.new opts.jobs.1
    let mut batch : Batch (Array ((sv : CheckedService c) × Array (Except String (JudgedTarget sv.v)))) :=
      pure #[]
    for run in e.services do
      let sv := run.sv
      let si := sv.place
      let v := sv.v
      let L := sv.L
      let taken := run.targets.filter (·.flow matches .toSearch ..)
      let unchanged (t : JudgedTarget v) : IO (Except String (JudgedTarget v)) := pure (.ok t)
      if taken.isEmpty then
        batch := (fun xs rs => xs.push ⟨sv, rs⟩) <$> batch <*> Batch.all (run.targets.toArray.map unchanged)
        continue
      let ds ← newDepths solver sv _ (Nat.le_refl _)
      let searched (res : Searched sv) (o : res.target.Objects v) (p : ProveEnd r.T res.target) (e : Later res.target) :
          JudgedTarget v :=
        let file := traceFile v res.target.exampleOf
        let (l, tr) := res.later file v.timerAssumptions
        { toAimed := ⟨res.target, o⟩, flow := .searched p e l, testInput := tr.map (file, ·) }
      -- Which kinds' steps break no fault target, asked once for the service's fault targets.
      -- The kinds' steps, built once for the service's fault targets.
      let ks : {xs // xs = kindAsks L c.P v sv.senv sv.coded} := ⟨kindAsks L c.P v sv.senv sv.coded, rfl⟩
      let anyDead : taken.any (·.target matches .fault _) → Task (Except IO.Error (Except String (List Bool))) ←
        if hf : taken.any (·.target matches .fault _) then do
          let t ← pool.start (breakAnyDead solver inputs si ks.1)
          pure fun _ => t
        else pure fun hf' => absurd hf' hf
      let job (t : JudgedTarget v) (ht : t ∈ run.targets) (ti : Nat) : IO (Except String (JudgedTarget v)) :=
        match t, ht with
        | ⟨⟨.behavior g, o⟩, .toSearch p _ e, _⟩, _ => do
          return (← searchDepths solver sv (Target.behavior g).idInService builders ds (reachCube L c.P v sv.senv g) (fun _ _ => ⟨_, rfl⟩) (fun _ => false)
            (Built.of (reachTrace v g (c.checked v sv.mem)))).map fun res => searched (.reach g rfl res) o p e
        | ⟨⟨.fault g, o⟩, .toSearch p h' e, _⟩, ht =>
          let asks : IO (Except String (KindAnswers L c.P v sv.senv sv.coded)) := do
            match ← IO.ofExcept (← IO.wait (anyDead (List.any_eq_true.2 ⟨_, List.mem_filter.2 ⟨ht, rfl⟩, rfl⟩))) with
            | .error m => return .error m
            | .ok any =>
              let ts ← (ks.1.zipIdx.zip any).mapM fun ((e, k), a) => do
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
              pure (.ok (ks, any, brk.toList))
          do
            match ← asks with
            | .error m => pure (.error m)
            | .ok asks =>
              let res ← searchDepths solver sv (Target.fault g).idInService builders ds (breakCube L c.P v sv.senv g)
                (fun B ps => breakCube_some ps.2 B) (breakDead g asks)
                (Built.of (breakTrace (c.checked v sv.mem) g))
              pure (res.map fun res => searched (.brk g asks rfl rfl res) o p e)
        | ⟨⟨.deadline _, _⟩, .toSearch _ h _, _⟩, _ => absurd rfl (Target.route_search h _)
        | t, _ => unchanged t
      batch := (fun xs rs => xs.push ⟨sv, rs⟩) <$> batch <*>
        Batch.all (run.targets.attach.zipIdx.toArray.map fun (⟨t, ht⟩, ti) => job t ht ti)
    batch.start pool⟩
  let some results ← runAll solver ⟨opts.jobs.1 * cubeChunk, Nat.mul_pos opts.jobs.2 (by decide)⟩ asked
    | return none
  let mut services : Array (ServiceTargets c) := #[]
  for ⟨sv, rs⟩ in results do
    let mut targets : Array (JudgedTarget sv.v) := #[]
    for res in rs do
      let t ← match res with
        | .ok r => pure r
        | .error m => return ← stop m
      targets := targets.push t
    services := services.push ⟨sv, targets.toList⟩
  return some services.toList

end Tazuna.Cli
