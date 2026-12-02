import Tazuna.Cli.Prove
import Tazuna.Cli.TargetFile
import Tazuna.Explore.Bfs

/-! The explore stage and the `explore` command, which runs the prove stage and then this one: for each service with
a target prove left, breadth-first search over the states its model's scope reaches (`Tazuna.Explore.bfs`), then
one line per such target. A behavior target is reached where some transition showed its class of out line, a target a
fault breaks is violated where some transition faulted by a fault it covers, and a response is violated where some run
broke it. The run of the first such transition is played back with the writers search uses, so the traces read as the
spec and verify replays them (`reach_trace`, `break_trace`, `response_trace`); every other target's line names what
the search covered, or, on a service whose times the tries are not shown to cover (`judgesUnmet`), that it judges
nothing. -/

namespace Tazuna.Cli

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Trace Tazuna.Explore

section
variable {P : List AnySite} {T : List TypeDecl} {v : ServiceV}

/-- The trace explore writes for a run that breaks the response: the run's trace (`foundTrace`) where, run in Lean
from the initial state, its steps violate the response. -/
def responseTrace (chk : Ir.Checked P T v) (resp : ResponseV v.records v.event) (xs : List (Input v)) :
    Except String TraceFile :=
  if ResponseV.violatedBy T resp (State.init v) xs then foundTrace chk xs
  else .error "does not violate the response"

/-- A trace explore writes for a response reads as the spec, so verify replays it as passed unless it runs out of
tries, and its run from the initial state violates the response as the semantics defines it (`ResponseV.Violated`). -/
theorem response_trace {chk : Ir.Checked P T v} (hv : v.Equivariant) {resp : ResponseV v.records v.event}
    {xs : List (Input v)} {tr : TraceFile} (h : responseTrace chk resp xs = .ok tr) :
    Reads T v { State.init v with now := origin tr.numbered } {} tr.numbered ∧ resp.Violated ((run T v (State.init v) xs).2.map Result.moment) := by
  unfold responseTrace at h
  split at h
  · rename_i hvi
    exact ⟨foundTrace_reads hv h, (resp.violated_iff _).1 hvi⟩
  · cases h

def _root_.Tazuna.Ir.Outcome.isAccepted : Outcome → Bool
  | .accepted => true
  | _ => false

/-- The trace explore writes for the pair `a then b`: the trace of the run on `ys`, `x` and `y` (`foundTrace`) where,
run in Lean from the initial state, every step takes place (none faults or is refused), `x` is of kind `a` and
accepted, and `y` is of kind `b`. -/
def pairTrace (chk : Ir.Checked P T v) (a b : InputKind) (ys : List (Input v)) (x y : Input v) :
    Except String TraceFile := do
  let tr ← foundTrace chk (ys ++ [x, y])
  let s := (run T v (State.init v) ys).1
  let r := step T v s x
  if TakenRun T (State.init v) (ys ++ [x, y]) ∧ inputKind T v s x = some a ∧ r.outcome.isAccepted = true ∧
      inputKind T v r.state y = some b then .ok tr
  else .error "does not take the pair's kinds in a row"

/-- A trace explore writes for a pair reads as the spec, so verify replays it as passed unless it runs out of tries,
and every step of its run from the initial state takes place, ending with an accepted input of the pair's first kind
and then an input of its second. -/
theorem pair_trace {chk : Ir.Checked P T v} (hv : v.Equivariant) {a b : InputKind} {ys : List (Input v)}
    {x y : Input v} {tr : TraceFile} (h : pairTrace chk a b ys x y = .ok tr) :
    Reads T v { State.init v with now := origin tr.numbered } {} tr.numbered ∧ TakenRun T (State.init v) (ys ++ [x, y]) ∧
      inputKind T v (run T v (State.init v) ys).1 x = some a ∧
      (step T v (run T v (State.init v) ys).1 x).outcome.isAccepted = true ∧
      inputKind T v (step T v (run T v (State.init v) ys).1 x).state y = some b := by
  simp only [pairTrace, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i tr' htr
    split at h
    · rename_i hp
      cases h
      exact ⟨foundTrace_reads hv htr, hp⟩
    · cases h

/-- The trace explore writes for a commute target: the trace of the run on `ys` and `x` (`foundTrace`) where, run in
Lean from the initial state, every step takes place and the cascade of the step on `x` breaks the target
(`commuteBreak`). -/
def commuteTrace (chk : Ir.Checked P T v) (k1 k2 : Ir.OwnKey) (ys : List (Input v)) (x : Input v) :
    Except String TraceFile := do
  let tr ← foundTrace chk (ys ++ [x])
  if TakenRun T (State.init v) (ys ++ [x]) ∧ (commuteBreak T (run T v (State.init v) ys).1 x k1 k2).isSome then .ok tr
  else .error "breaks no commute target of these kinds"

/-- A trace explore writes for a commute target reads as the spec, so verify replays it as passed unless it runs out
of tries, every step of its run from the initial state takes place, and some order of the cascade its last step
starts reaches, within its fuel, a step in progress with two waiting own effects of the target's kinds whose orders
show that they do not commute from it (`commute_violates`): a run reaches the state, so the order of own steps changes
an outcome of the spec. -/
theorem commute_trace {chk : Ir.Checked P T v} (hv : v.Equivariant) {k1 k2 : Ir.OwnKey} {ys : List (Input v)}
    {x : Input v} {tr : TraceFile} (h : commuteTrace chk k1 k2 ys x = .ok tr) :
    Reads T v { State.init v with now := origin tr.numbered } {} tr.numbered ∧ TakenRun T (State.init v) (ys ++ [x]) ∧
      ∃ a, begins T (run T v (State.init v) ys).1 x = some a ∧ ∃ b, Diamond.Within (ownSys T v) v.cascadeNat a b ∧ ∃ i j,
        ∃ (hi : i < b.own.length) (hj : j < b.own.length), i ≠ j ∧ ownKindOf k1 b.own[i] = true ∧
          ownKindOf k2 b.own[j] = true ∧
          (Ir.commuteOrders T { b with own := dropTwo b.own i j } b.own[i] b.own[j]).violated = true := by
  simp only [commuteTrace, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i tr' htr
    split at h
    · rename_i hp
      cases h
      obtain ⟨hr, hb⟩ := hp
      obtain ⟨⟨b, i, j⟩, hbij⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨a, ha, hb', hi, hj, hij, h1, h2, hc⟩ := commuteBreak_sound hbij
      exact ⟨foundTrace_reads hv htr, hr, a, ha, b, hb', i, j, hi, hj, hij, h1, h2, hc⟩
    · cases h

end

end Tazuna.Cli

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace Tazuna.Explore

/-- A field's values by source in an explore scope. -/
def sourcesJson {α : Type} (toJson : α → Json) (path ty : String) (s : Sources α) : Json :=
  Json.mkObj [("field", Json.str path), ("type", Json.str ty),
    ("boundaries", Json.arr (s.boundaries.map toJson).toArray),
    ("model", Json.arr (s.model.map toJson).toArray)]

def _root_.Tazuna.Explore.FieldValues.json : FieldValues → Json
  | .ints path s => sourcesJson Lean.toJson path "Int" s
  | .strs path s => sourcesJson (fun x => Json.str x.1) path "String" s
  | .dates path s => sourcesJson Lean.toJson path "Date" s

/-- An explore line's scope: the written bounds as prove's lines print them (`writtenFields`), which bound the states
explore keeps and the collections its inputs hold. The waits print ascending and the input kinds by their text, not in
the order the model writes them. -/
def exploreScope (name : String) (T : List TypeDecl) (v : ServiceV) (b : BoundsV v.records) (tries : Tries)
    (c : Coverage) (uses : List TimeUse) : List (String × Json) :=
  let sc := tries.scope
  [("model", Json.str name), ("depth", Lean.toJson c.depth), ("stopped", Json.str c.stopped.name),
    ("exploreDepth", Lean.toJson sc.exploreDepth),
    ("exploreStates", Lean.toJson sc.exploreStates),
    ("waits", Json.arr (((sc.waits.mergeSort (· ≤ ·)).eraseDups).map Lean.toJson).toArray)] ++ writtenFields b ++
  [("values", Json.arr ((kindValues T tries v).filterMap fun (k, fs, ids) =>
      let fs := fs.filter (!·.empty)
      if fs.isEmpty && ids == 0 then none
      else some (Json.mkObj [("input", Json.str k), ("fields", Json.arr (fs.map (·.json)).toArray),
        ("outsideIds", Lean.toJson ids)])).toArray),
    ("uncoveredTimes", Json.arr (uses.map (Json.str ·.name)).toArray),
    ("untried", Json.arr ((untried T tries v).map fun (k, fs) =>
      Json.mkObj [("input", Json.str k), ("fields", Json.arr (fs.map fun (path, l) =>
        Json.mkObj [("field", Json.str path), ("type", Json.str l.name)]).toArray)]).toArray)]

/-- What the explore stage gives the search stage: the targets it leaves to search, and the ones the deadline left. -/
structure Explored where
  left : List (String × Target)
  unfinished : List (String × Target)
  /-- The kind of each line explore printed about a target. -/
  verdicts : List (String × Target × Kind)
  spent : ExploreSpent

def writeTrace (dir file : String) (tr : TraceFile) : IO Unit := do
  let path := System.FilePath.mk dir / file
  if let some d := path.parent then IO.FS.createDirAll d
  Smt.writeWhole path (String.join (tr.wires.map (·.text ++ "\n")))

/-- Removes the trace at `file` under `dir`, where there is one: no line of the run reached or broke its target. -/
def unwriteTrace (dir file : String) : IO Unit := do
  let path := System.FilePath.mk dir / file
  if ← path.pathExists then IO.FS.removeFile path

/-- Removes every trace under `dir`, and each directory under it that is left empty. A run with no `--only` owns its
directory, as a build tool owns its output tree: it writes every trace its lines name, so the directory then holds
exactly those, and no trace of a target the spec renamed or removed stays for verify to replay. -/
def clearTraces (dir : String) : IO Unit := do
  let root := System.FilePath.mk dir
  unless ← root.isDir do return
  let paths ← root.walkDir
  for p in paths do
    if p.extension == some "jsonl" && !(← p.isDir) then IO.FS.removeFile p
  -- Deepest first, so a directory whose subdirectories go is empty when its turn comes.
  for d in (← paths.filterM (·.isDir)).qsort (·.components.length > ·.components.length) do
    if (← d.readDir).isEmpty then IO.FS.removeDir d

def unwriteTarget (dir service : String) (t : Target) : IO Unit := do
  if let some f := traceFile service t then unwriteTrace dir f

/-- What explore's lines say of one target: the run it found, as its trace, its number of inputs and the met line's
further fields, and the kinds of the met and unmet lines, with the assumptions the unmet line names (none: no field). -/
structure Row where
  met : Option (TraceFile × Nat × List (String × Json))
  metKind : ExploreKind
  unmetKind : ExploreKind
  assumes : Option (List String)

/-- A trace error of the run explore found, as the stop message for the target `pre` names. -/
def foundRun {α : Type} (pre : String) (r : Except String α) : Except String α :=
  r.mapError (s!"{pre}the run explore found {·}")

/-- How a service's search ended: with what it found, or at the run's deadline first, which halts the run as timed out. -/
inductive BfsEnd (v : ServiceV) where
  | found (f : Found v)
  | deadline

/-- The explore stage: for each service, the search over its states where prove left a target to it, and one line
per such target. A target whose route ends at prove (`Target.route`) gets no line, and its trace goes. A target explore
reaches or breaks ends here; one it does not gets `Explore.inconclusive` where an unmet line would not judge it
(`judgesUnmet`), and ends here unless its route goes on to search and `searches` says search runs next, which then owns
its trace. -/
def exploreStage (cm : CheckedModel) (name dir : String) (opts : Options) (runStop : RunStop) (p : Proven)
    (searches : Bool) : CliM (Option Explored) := do
  let c := cm.checked
  let mut unfinished : Array (String × Target) := #[]
  let mut left : Array (String × Target) := #[]
  let mut verdicts : Array (String × Target × Kind) := #[]
  let mut states := 0
  let mut transitions := 0
  -- A service prove did not finish keeps every pair of input kinds unfinished too: prove lists the rest.
  for (s, t) in (cm.services.filter (p.cut.contains ·.v.name)).flatMap fun sv =>
      (inputPairs c.T sv.v).map fun (a, b) => (sv.v.name, Target.pair a b) do
    if opts.keeps s t none then unfinished := unfinished.push (s, t)
  for sv in cm.services do
    let v := sv.v
    let some (_, proveds) := p.services.find? (·.1 == v.name) | continue
    let kept := proveds.filter fun pr => opts.keeps v.name pr.target none
    for pr in kept do
      if pr.target.route pr.leaves == .prove then unwriteTarget dir v.name pr.target
    let taken := kept.filter fun pr => pr.target.route pr.leaves != .prove
    if taken.isEmpty then continue
    let sc := cm.scope v sv.mem
    let tries : Tries :=
      { scope := sc, named := c.program.defs.namedIds, spans := c.program.defs.spans, limits := kindLimits v }
    -- The search is pure; past the deadline its service's lines are not printed, nor any later service's.
    let cutOff := unfinished ++ (taken.map (v.name, ·.target)).toArray
    if ← runStop.deadlinePassed then
      unfinished := cutOff
      continue
    -- Each commute target explore takes, by its two own kinds, checked on the cascades the search runs.
    let owns := sv.L.ownsOf v.event
    let mut commutes : Array (Target × Ir.OwnKey × Ir.OwnKey) := #[]
    let info := Content.sites c.T c.program.defs
    for pr in taken do
      if let .commute n1 n2 := pr.target then
        -- Kinds of one content share a name, so a target may stand for several pairs of kinds: each is checked.
        let places := (sv.L.commutePlaces v.event).filter (fun (k1, k2) =>
            ownName info owns owns[k1] == n1 && ownName info owns owns[k2] == n2)
        if places.isEmpty then
          return ← stop s!"service {v.name}, {pr.target.text}: explore finds no own kinds of the commute target"
        for (k1, k2) in places do
          commutes := commutes.push (pr.target, owns[k1], owns[k2])
    let checks := commutes.toList.map (·.2)
    -- A thunk, so the search runs in the task: `IO.asTask (pure (bfs ..))` evaluated the search before the task
    -- started, and the deadline's timer then never won.
    let task := Task.spawn (prio := .dedicated) fun _ =>
      bfs c.T v sv.b.written tries sc.exploreDepthNat sc.exploreStatesNat checks
    let ended : BfsEnd v ← match runStop.deadline with
      | none => pure (.found (← IO.wait task))
      | some d =>
        let timer ← IO.asTask (prio := .dedicated) (IO.sleep (d - (← IO.monoMsNow)).toUInt32)
        IO.ofExcept (← IO.waitAny [task.map (.ok ∘ BfsEnd.found), timer.map (·.map fun _ => BfsEnd.deadline)])
    let found ← match ended with
      | .found f => pure f
      | .deadline =>
        runStop.halt .timeout
        unfinished := cutOff
        continue
    -- `faultTargets_cover` leaves an own effect's acceptance to check's reading of the sends, so a fault no target of
    -- the service meets would print no line: it is reported as a bug instead.
    let faultTargets := proveds.filterMap fun pr => match pr.target with
      | .fault g => some g
      | _ => none
    if let some a := found.faults.findSome? fun (f, _) => f.atoms.find? fun a => !faultTargets.contains a then
      return ← stop s!"service {v.name}: explore found a run that breaks {(Target.fault a).text}, which no target names"
    let cov := found.coverage
    states := states + cov.levels.sum
    transitions := transitions + cov.transitions
    let scope := exploreScope name c.T v sv.b tries cov (timeUses v)
    let common (t : Target) := [("service", Json.str v.name), targetField c.spec v.name t]
    let chk := c.checked v sv.mem
    let assumes (texts : List String) := ("assumes", Json.arr ((texts ++ v.firingTexts).map Json.str).toArray)
    printLine (.explore .covered) [("service", Json.str v.name), ("scope", Json.mkObj scope),
      ("states", Json.arr (cov.levels.map Lean.toJson).toArray), ("transitions", Lean.toJson cov.transitions)]
    for pr in taken do
      let t := pr.target
      let some file := traceFile v.name t | return ← stop s!"service {v.name}, {t.text}: explore takes a target with no file"
      let pre := s!"service {v.name}, {t.text}: "
      let row? : Except String Row := match t with
        | .behavior g => do
          -- The first met has the fewest inputs (`Hits`).
          let met ← ((found.classes.find? (g == ·.1)).map (·.2)).mapM fun h => do
            pure (← foundRun pre (reachTrace c.T v g chk (found.hitPath h)), h.depth, [])
          pure ⟨met, .reached, .unreached, some (Assumption.ofRuns.map (·.text))⟩
        | .fault g => do
          let met ← ((found.faults.find? (g.covers ·.1)).map (·.2)).mapM fun h => do
            let (tr, f) ← foundRun pre (breakTrace c.T v g (found.hitPath h))
            pure (tr, h.depth, [("outcome", (Outcome.fault f).json)])
          pure ⟨met, .violated, .notViolated, some (Assumption.ofBreaks.map (·.text))⟩
        | .response n => do
          let some (resp, j) := v.responses.zipIdx.find? (·.1.name == n)
            | throw s!"service {v.name} has no response named {n}"
          let met ← (found.responses.lookup j).mapM fun h => do
            pure (← foundRun pre (responseTrace chk resp (found.hitPath h)), h.depth, [("outcome", Json.str "late")])
          pure ⟨met, .violated, .notViolated, some [Assumption.validInputs.text, Assumption.taken.text]⟩
        | .pair a b => do
          let met ← (found.pairs.get? (a, b)).mapM fun (i, x) => do
            let (ys, x, y) ← (found.pairRun c.T sv.b.written tries b i x).mapError (pre ++ ·)
            pure (← foundRun pre (pairTrace chk a b ys x y), ys.length + 2, [])
          pure ⟨met, .pairReached, .pairUnreached, some (Assumption.ofRuns.map (·.text))⟩
        | .commute .. => do
          let mine := commutes.toList.zipIdx.filter fun ((t', _), _) => t' == t
          if mine.isEmpty then throw (pre ++ "explore checked no own kinds of the commute target")
          let met ← (mine.findSome? fun ((_, k1, k2), cix) => (found.commutes.lookup cix).map (k1, k2, ·)).mapM
            fun (k1, k2, h) => do pure (← foundRun pre (commuteTrace chk k1 k2 (found.path h.node) h.input), h.depth, [])
          pure ⟨met, .violated, .notViolated, some [Assumption.validInputs.text, Assumption.taken.text]⟩
      let row ← match row? with
        | .ok r => pure r
        | .error m => return ← stop m
      let (kind, fields) := match row.met with
        | some (_, steps, more) => (row.metKind, [("file", Json.str file), ("steps", Lean.toJson steps)] ++ more)
        | none =>
          if judgesUnmet v then (row.unmetKind, [("scope", Json.mkObj scope)] ++ (row.assumes.map assumes).toList)
          else (.inconclusive, [("scope", Json.mkObj scope)])
      match row.met with
      | some (tr, _) => writeTrace dir file tr
      | none =>
        -- A target explore did not reach or break goes on to search where its route does and search runs next; search
        -- then owns its trace.
        if searches && t.route pr.leaves == .search then left := left.push (v.name, t)
        else unwriteTrace dir file
      verdicts := verdicts.push (v.name, t, .explore kind)
      printLine (.explore kind) (common t ++ fields)
  let spent : ExploreSpent := ⟨states, transitions⟩
  return some { left := left.toList, unfinished := unfinished.toList, verdicts := verdicts.toList, spent }

/-- The `explore` command: the prove stage, then the explore stage for the targets prove left. -/
def explore (root dir path : String) (opts : Options) : CliM Unit := do
  let some (cm, name, runStop, tally) ← startRun root path opts | return
  let some p ← proveStage cm name opts runStop tally true | return
  if opts.only.isNone then clearTraces dir
  let some e ← exploreStage cm name dir opts runStop p false | return
  printBudgets name cm.model tally (some e.spent) (p.unfinished ++ e.unfinished)
  printFinals cm.checked.spec opts p e.verdicts (p.unfinished ++ e.unfinished)
  finish cm.checked.spec runStop (p.unfinished ++ e.unfinished)

end Tazuna.Cli
