import Tazuna.Cli.Explore
import Tazuna.Smt.CoverCert

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def cubeChunk : Nat := 4

/-- Search's base of `d` steps with its table, `depthChain`'s. -/
structure DepthBase {c : CheckedSpec T W} (s : CheckedService c) (d : Nat) extends BaseIn s.L s.v s.senv where
  eq : depthChain s.L s.v s.senv d = toBuild

/-- Search's run of `d` steps: its base and the prefix of each shorter depth's base, as this depth's script shares
it, each held in that shorter base's table. -/
structure DepthRun {c : CheckedSpec T W} (s : CheckedService c) (d : Nat) extends DepthBase s d where
  prefixes : Vector ((t : TermTable) × SentPrefix t) d
  prefixes_tab : ∀ j : Fin d, prefixes[j.1].1 = (depthChain s.L s.v s.senv j).tab

/-- A depth's run: built once, by the first job that needs it, which claims it; any other job waits for it. -/
structure DepthCell {c : CheckedSpec T W} (s : CheckedService c) (d : Nat) where
  claimed : IO.Ref Bool
  run : IO.Promise (DepthRun s d)

abbrev Depths {c : CheckedSpec T W} (s : CheckedService c) (n : Nat) : Type := (j : Fin n) → DepthCell s j

section
variable (solver : Solver) {c : CheckedSpec T W} (s : CheckedService c)

/-- The base of `d` steps: the base of one step fewer with a step added in a fork of that base's table. -/
def depthBase : (d : Nat) → ((j : Fin d) → DepthRun s j) → DepthBase s d
  | 0, _ => ⟨depthChain s.L s.v s.senv 0, rfl⟩
  | d + 1, shorter =>
    let p := (shorter ⟨d, by omega⟩).toDepthBase
    ⟨BaseIn.extend s.L s.v s.senv p.toBuild,
      congrArg (BaseIn.extend s.L s.v s.senv) p.eq⟩

/-- The script of the base `Bj`'s assertions with the declarations of the base `Bd`, held in `Bj`'s table. -/
def DepthBase.cubeScript {j d : Nat} (Bj : DepthBase s j) (Bd : DepthBase s d) : Script Bj.tab :=
  { datatypes := Bd.val.val.datatypes, vars := Bd.val.val.vars, shows := List.range Bd.val.val.tys.length,
    asserts := Bj.val.val.asserts, valid := fun x hx => Bj.val.valid.1 x hx }

/-- A cube's goal `q`, of its run `C` from the base `Bj`, as goals after a prefix held in `Bj`'s table. -/
def cubeGoals {Bj : BaseIn s.L s.v s.senv} (t : TermTable) (ht : t = Bj.tab) (C : CubeRun Bj) (q : TmIn C.tab .bool) :
    Goals t :=
  ⟨C.tab, ht ▸ C.le, [q.tm], fun _ hx => (List.mem_singleton.1 hx) ▸ q.valid⟩

theorem DepthBase.cubeScript_tree {j d : Nat} (Bj : DepthBase s j) (Bd : DepthBase s d) (C : CubeRun Bj.toBuild)
    (q : TmIn C.tab .bool) :
    (Bj.cubeScript s Bd).tree = (cubeAsk Bj.toBuild Bd.val.val C q).contextScript.tree := by
  simp only [Script.tree, DepthBase.cubeScript, cubeAsk, TypedScript.contextScript, TypedScript.script,
    TreeScript.mk.injEq, and_true, true_and]
  exact List.map_congr_left fun x hx => (TermTable.tree_le C.le (Bj.val.valid.1 x hx).1).symm

/-- A cube's question, sent after its prefix in the shorter base's table, is the text of `cubeAsk`. -/
theorem DepthBase.cube_exact_text {j d : Nat} (Bj : DepthBase s j) (Bd : DepthBase s d) (header lits : List String)
    (C : CubeRun Bj.toBuild) (q : TmIn C.tab .bool) :
    (((Bj.cubeScript s Bd).sentPrefix header lits).exactAsk (cubeGoals s _ rfl C q)).text () =
      (cubeAsk Bj.toBuild Bd.val.val C q).script.text header :=
  TypedScript.exact_text _ (Bj.cubeScript_tree s Bd C q) header lits _ rfl

/-- A cube's abstract question, sent after its prefix, is the text of a script that means `cubeAsk`'s abstract
variant. -/
theorem DepthBase.cube_abs_text {j d : Nat} (Bj : DepthBase s j) (Bd : DepthBase s d) {header lits : List String}
    (C : CubeRun Bj.toBuild) (q : TmIn C.tab .bool)
    {a : AbstractPrefix ((Bj.cubeScript s Bd).sentPrefix header lits).exact.get} {k : Keyed}
    (h : ((Bj.cubeScript s Bd).sentPrefix header lits).absAsk (cubeGoals s _ rfl C q) = some (a, k)) :
    ∃ u, ∃ V : Script u, (cubeAsk Bj.toBuild Bd.val.val C q).script.tree.absWith lits = some V.tree ∧
      k.text () = V.text header :=
  TypedScript.abs_text (Bj.cubeScript_tree s Bd C q) rfl h

/-- The run of the base's depth, from the runs of each shorter depth. -/
def DepthBase.run {d : Nat} (b : DepthBase s d) (shorter : (j : Fin d) → DepthRun s j) : DepthRun s d :=
  let lits := (b.tab.litsAdd .empty b.val.val.asserts fun x hx => b.val.valid.1 x hx).sorted
  { b with
    prefixes := Vector.ofFn fun j =>
      ⟨_, ((shorter j).toDepthBase.cubeScript s b).sentPrefix solver.header lits⟩
    prefixes_tab := fun j => by
      simp only [Vector.getElem_ofFn]
      exact congrArg Build.tab (shorter j).eq.symm }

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

def depthBases (rs : (j : Fin (s.b.maxSteps + 1)) → DepthRun s j) :
    DepthBases s.L s.v s.senv := fun j =>
  if h : j < s.b.maxSteps + 1 then
    let r := rs ⟨j, h⟩
    some ⟨r.toBuild, r.eq⟩
  else none

end

/-- A search that found no run within as many inputs as it has certificates: the depths' bases, a certificate of the
cubes of each length, and the check that they cover each length. -/
structure NoModel {c : CheckedSpec T W} (s : CheckedService c) (cube : CubeFn s.L s.v s.senv)
    (dead : PickKind s.v → Bool)
    where
  base : DepthBases s.L s.v s.senv
  certs : List CoverCert
  ok : certOk cube dead base 1 certs = true

/-- The answers the search read for its certificates' unsat cubes are Z3's: each means its cube's question has no
model. -/
def NoModel.Trusted {c : CheckedSpec T W} {s : CheckedService c} {cube : CubeFn s.L s.v s.senv}
    {dead : PickKind s.v → Bool} (nm : NoModel s cube dead) : Prop :=
  ∀ i c, nm.certs[i]? = some c → ∀ ps ∈ c.unsats s.v [], CubeAnswered cube nm.base (1 + i) ps

inductive SearchEnd {c : CheckedSpec T W} (s : CheckedService c) (cube : CubeFn s.L s.v s.senv)
    (dead : PickKind s.v → Bool) (α : Type) where
  | found (steps : Nat) (a : α)
  | noModel (nm : NoModel s cube dead)
  /-- The cubes of runs of `steps` inputs left a question open. -/
  | undecided (u : LineOf.Undecided) (steps : Nat)

section
variable {c : CheckedSpec T W} {s : CheckedService c}

theorem NoModel.reach_sound {g : BehaviorTarget}
    (nm : NoModel s (reachCube s.L s.v s.senv g) (fun _ => false))
    (ht : nm.Trusted) {xs : List (Input s.v)} (hlen : xs.length ≤ nm.certs.length)
    (hin : RunIn s.L s.v (c.checked s.v s.mem).callerStructureFree (Step.State.init s.v) xs) (firing : List Assumed)
    (has : ∀ a ∈ deadAssumes firing, a.Holds (Step.State.init s.v) xs)
    {ys zs : List (Input s.v)} {x : Input s.v} (he : xs = ys ++ x :: zs) :
    ¬ Hits s.v g x (step s.v (run s.v (Step.State.init s.v) ys).1 x) :=
  reachCert_sound (c.checked s.v s.mem) s.senv nm.ok ht hlen hin
    (fun a ha => has (.run a) (by simp [deadAssumes, ha])) he

/-- prove's answers show that no step that takes `k` breaks the target. -/
def Answered.breakDead (r : Answered T) (g : FaultTarget) (k : PickKind r.sv.v) : Bool :=
  r.read.kinds.toSigma.all fun p => p.1.pick != k || p.2.targetUnsat g

theorem Answered.breakDead_dead {r : Answered T} (t : r.Trusted) {g : FaultTarget} {k : PickKind r.sv.v} (h : r.breakDead g k = true) :
    BreakDead r.sv.L g k := fun κ hw hk => by
  refine Answered.safe_of (r := r) (K := fun κ => κ.pick = k) (fun p hp hpk => ?_) κ hw hk
  obtain ⟨_, hb⟩ := t.unit hp
  have := List.all_eq_true.1 h p hp
  exact (hb.noFault (by simpa [hpk] using this)).only fun _ _ => .inl

theorem NoModel.break_sound {r : Answered T} {g : FaultTarget}
    (nm : NoModel r.sv (breakCube r.sv.L r.sv.v r.sv.senv g) (r.breakDead g))
    (t : r.Trusted) (ht : nm.Trusted) {ys : List (Input r.sv.v)} {x : Input r.sv.v}
    (hlen : ys.length + 1 ≤ nm.certs.length)
    (hin : RunIn r.sv.L r.sv.v (r.c.checked r.sv.v r.sv.mem).callerStructureFree (Step.State.init r.sv.v) (ys ++ [x]))
    (firing : List Assumed) (has : ∀ a ∈ breakAssumes firing, a.Holds (Step.State.init r.sv.v) (ys ++ [x])) {f : Fault}
    (hf : (step r.sv.v (run r.sv.v (Step.State.init r.sv.v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false :=
  breakCert_sound (r.c.checked r.sv.v r.sv.mem) r.sv.senv r.sv.coded (r.c.equivariant r.sv.v r.sv.mem) r.sv.initHolds r.sv.init
    (fun _ => Answered.breakDead_dead t) nm.ok ht hlen hin (fun a ha => has (.run a) (by simp [breakAssumes, ha])) hf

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

/-- A cube of at most `d` picks, its run from the base of its shorter depth, and the goal that run asks. -/
structure Prepared {c : CheckedSpec T W} {s : CheckedService c} {d : Nat} (rs : (j : Fin (d + 1)) → DepthRun s j) where
  ps : Cube s.v
  hps : ps.1.length ≤ d
  C : CubeRun (rs ⟨d - ps.1.length, by omega⟩).toBuild
  q : TmIn C.tab .bool

section
variable (solver : Solver) {c : CheckedSpec T W} (s : CheckedService c)

/-- The cubes of runs of up to the scope's steps, `cube` giving each a run: it fixes a step for each pick, and it
gives one for every cube (`hcube`). -/
def searchDepths {α : Type} (what : String) (builders : Std.Semaphore) (ds : Depths s (s.b.maxSteps + 1))
    (cube : CubeFn s.L s.v s.senv)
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
    let prepare (ps : {ps : Cube s.v // ps.1.length ≤ d}) : Option (Prepared rs) :=
      let ⟨ps, hps⟩ := ps
      if ps.1.getLast?.any dead then none else
      let rj := rs ⟨d - ps.1.length, by omega⟩
      have henc : (cube rj.toBuild ps.1).isSome := by
        obtain ⟨_, hC⟩ := hcube rj.toBuild ps
        rw [hC]; rfl
      let C := (cube rj.toBuild ps.1).get henc
      C.val.goal.map fun q => ⟨ps, hps, C, q⟩
    let ask (asked : Prepared rs) :
        IO (Except (Except String (SearchEnd s cube dead α))
          ((ps : Cube s.v) × CubeAnswer α (ps.1.length < d))) := do
      let ⟨ps, hps, C, q⟩ := asked
      let j := d - ps.1.length
      have := ps.length_pos
      have hjd : j < d := by omega
      let pre := (rd.prefixes[j]'hjd).2
      have ht : (rd.prefixes[j]'hjd).1 = (rs ⟨j, by omega⟩).tab :=
        (rd.prefixes_tab ⟨j, hjd⟩).trans (congrArg Build.tab (rs ⟨j, by omega⟩).eq)
      let goals := cubeGoals s _ ht C q
      let answer ← if hj : j = 0 then Prod.fst <$> solver.askPrefixed pre goals else
        match ← solver.askOrSplit pre goals with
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
        let some xs := C.val.steps.mapM (·.decode C.tab (modelOf vs) L s.callerStructureFree) | return .ok ⟨ps, rejected "does not decode"⟩
        match play xs with
        | .ok a => return .ok ⟨ps, .found a⟩
        | .error why => return .ok ⟨ps, rejected why⟩
    let splits (ps : List (PickKind s.v)) (h : ps.length < d) : List {ps : Cube s.v // ps.1.length ≤ d} :=
      (PickKind.all s.v).map fun k => ⟨⟨k :: ps, List.cons_ne_nil _ _⟩, by simp only [List.length_cons]; omega⟩
    let nextChunk (todo : List {ps : Cube s.v // ps.1.length ≤ d}) :
        List (Prepared rs) × List {ps : Cube s.v // ps.1.length ≤ d} :=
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

/-- What a target's search came to, with the cubes and dead kinds it searched by: those of `reachCube` for a
behavior target, of `breakCube` and `Answered.breakDead` for a fault target. A run it found carries the answer of the trace
builder its line's theorem reads. -/
inductive Searched {c : CheckedSpec T W} (s : CheckedService c) where
  | reach (g : BehaviorTarget) {cube : CubeFn s.L s.v s.senv} (hc : cube = reachCube s.L s.v s.senv g)
    (r : SearchEnd s cube (fun _ => false) (Built (reachTrace s.v g (c.checked s.v s.mem))))
  | brk (g : FaultTarget) {o : Only} (read : ServiceRead s o) {cube : CubeFn s.L s.v s.senv}
    {dead : PickKind s.v → Bool} (hc : cube = breakCube s.L s.v s.senv g) (hd : dead = Answered.breakDead ⟨s, o, read⟩ g)
    (r : SearchEnd s cube dead (Built (breakTrace (c.checked s.v s.mem) g)))

def Searched.target {c : CheckedSpec T W} {s : CheckedService c} : Searched s → Target
  | .reach g .. => .behavior g
  | .brk g .. => .fault g

/-- What a target's search came to, as explore's is: its fields come from the search's end, as its theorem
reads it; and the trace of a run it found. -/
def Searched.later {c : CheckedSpec T W} {s : CheckedService c} (file : String) (firing : List Assumed) :
    (res : Searched s) → Later res.target × Option TraceFile
  | .reach _ _ (.found d b) => (.met .search (tracePath file) d (), some b.out)
  | .reach _ _ (.noModel nm) => (.looked (.searched nm.certs.length (deadAssumes firing)), none)
  | .brk _ _ _ _ (.found d b) => (.met .search (tracePath file) d b.out.2, some b.out.1)
  | .brk _ _ _ _ (.noModel nm) => (.looked (.searched nm.certs.length (breakAssumes firing)), none)
  | .reach _ _ (.undecided u _) => (.opened (u.whole .search), none)
  | .brk _ _ _ _ (.undecided u _) => (.opened (u.whole .search), none)

def searchStage (r : Session) (e : Explored r.spec.checked) :
    CliM (Option (List (ServiceTargets r.spec.checked))) := do
  let cm := r.cm
  let opts := r.opts
  let c := r.spec.checked
  let gate ← Std.Semaphore.new opts.jobs.1
  let solver := { r.solver with gate := some gate }
  -- Each service's targets as jobs, in their order: a search for each target search judges next, which gives its line
  -- and the target with it, and the target as it is for any other.
  let asked : Batch (Array ((run : ServiceTargets c) × Array (Except String (JudgedTarget run.sv.v)))) :=
    ⟨fun pool => do
    let builders ← Std.Semaphore.new opts.jobs.1
    let mut batch : Batch (Array ((run : ServiceTargets c) × Array (Except String (JudgedTarget run.sv.v)))) :=
      pure #[]
    for run in e.services do
      let sv := run.sv
      let v := sv.v
      let L := sv.L
      let taken := run.targets.filter (·.flow matches .toSearch ..)
      let unchanged (t : JudgedTarget v) : IO (Except String (JudgedTarget v)) := pure (.ok t)
      if taken.isEmpty then
        batch := (fun xs rs => xs.push ⟨run, rs⟩) <$> batch <*> Batch.all (run.targets.toArray.map unchanged)
        continue
      let ds ← newDepths solver sv _ (Nat.le_refl _)
      let searched (res : Searched sv) (o : res.target.Objects v) (p : ProveEnd r.program res.target) (e : Later res.target) :
          JudgedTarget v :=
        let file := traceFile v res.target.exampleOf
        let (l, tr) := res.later file v.timerAssumptions
        { toAimed := ⟨res.target, o⟩, flow := .searched p e l, testInput := tr.map (file, ·) }
      let job (t : JudgedTarget v) : IO (Except String (JudgedTarget v)) :=
        match t with
        | ⟨⟨.behavior g, o⟩, .toSearch p _ e, _⟩ => do
          return (← searchDepths solver sv (Target.behavior g).idInService builders ds (reachCube L v sv.senv g)
              (fun _ _ => ⟨_, rfl⟩) (fun _ => false)
            (Built.of (reachTrace v g (c.checked v sv.mem)))).map fun res => searched (.reach g rfl res) o p e
        | ⟨⟨.fault g, o⟩, .toSearch p _ e, _⟩ => do
          return (← searchDepths solver sv (Target.fault g).idInService builders ds (breakCube L v sv.senv g)
              (fun B ps => breakCube_some ps.2 B) (Answered.breakDead ⟨sv, run.o, run.read⟩ g)
              (Built.of (breakTrace (c.checked v sv.mem) g))).map fun res => searched (.brk g run.read rfl rfl res) o p e
        | ⟨⟨.deadline _, _⟩, .toSearch _ h _, _⟩ => absurd rfl (Target.route_search h _)
        | t => unchanged t
      batch := (fun xs rs => xs.push ⟨run, rs⟩) <$> batch <*>
        Batch.all (run.targets.toArray.map job)
    batch.start pool⟩
  let some results ← runAll solver ⟨opts.jobs.1 * cubeChunk, Nat.mul_pos opts.jobs.2 (by decide)⟩ asked
    | return none
  let mut services : Array (ServiceTargets c) := #[]
  for ⟨run, rs⟩ in results do
    let mut targets : Array (JudgedTarget run.sv.v) := #[]
    for res in rs do
      let t ← match res with
        | .ok r => pure r
        | .error m => return ← stop m
      targets := targets.push t
    services := services.push { run with targets := targets.toList }
  return some services.toList

end Tazuna.Cli
