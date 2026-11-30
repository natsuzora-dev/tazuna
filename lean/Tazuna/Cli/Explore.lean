import Tazuna.Cli.Prove
import Tazuna.Cli.TargetFile
import Tazuna.Explore.Search

/-! The explore stage and the `explore` command, which runs the prove stage and then this one: for each service with
a target prove left, breadth-first search over the states its model's scope reaches (`Tazuna.Explore.search`), then
one line per such target. A behavior target is reached where some transition showed its class of out line, a target a
fault breaks is violated where some transition faulted by a fault it covers, and a response is violated where some run
broke it. The run of the first such transition is played back with the writers search uses, so the traces read as the
spec and verify replays them (`reach_trace`, `break_trace`, `response_trace`); every other target's line names what
the search covered. -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Trace Tazuna.Cli

section
variable {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} {v : ServiceV}

/-- The trace explore writes for a run that breaks the response: the run's trace (`foundTrace`) where, run in Lean
from the initial state, its steps violate the response. -/
def responseTrace (chk : Smt.Checked P E T v) (resp : ResponseV v.records v.event) (xs : List (Input v)) :
    Except String TraceFile :=
  if ResponseV.violatedBy T resp (State.init v) xs then foundTrace chk xs
  else .error "does not violate the response"

/-- A trace explore writes for a response reads as the spec, so verify replays it as passed unless it runs out of
tries, and its run from the initial state violates the response as the semantics defines it (`ResponseV.Violated`). -/
theorem response_trace {chk : Smt.Checked P E T v} (hv : v.Equivariant) {resp : ResponseV v.records v.event}
    {xs : List (Input v)} {tr : TraceFile} (h : responseTrace chk resp xs = .ok tr) :
    Reads T v (State.init v) {} tr.numbered ∧ resp.Violated ((run T v (State.init v) xs).2.map Result.moment) := by
  unfold responseTrace at h
  split at h
  · rename_i hvi
    exact ⟨foundTrace_reads hv h, (resp.violated_iff _).1 hvi⟩
  · cases h

/-- Whether a step's outcome is `accepted`. -/
def _root_.Tazuna.Ir.Outcome.isAccepted : Outcome → Bool
  | .accepted => true
  | _ => false

/-- The trace explore writes for the pair `a then b`: the trace of the run on `ys`, `x` and `y` (`foundTrace`) where,
run in Lean from the initial state, no step faults, `x` is of kind `a` and accepted, and `y` is of kind `b`. -/
def pairTrace (chk : Smt.Checked P E T v) (a b : InputKind) (ys : List (Input v)) (x y : Input v) :
    Except String TraceFile := do
  let tr ← foundTrace chk (ys ++ [x, y])
  let s := (run T v (State.init v) ys).1
  let r := step T v s x
  if TakenRun T (State.init v) (ys ++ [x, y]) ∧ inputKind T v s x = some a ∧ r.outcome.isAccepted = true ∧
      inputKind T v r.state y = some b then .ok tr
  else .error "does not take the pair's kinds in a row"

/-- A trace explore writes for a pair reads as the spec, so verify replays it as passed unless it runs out of tries,
and its run from the initial state faults nowhere and ends with an accepted input of the pair's first kind and then
an input of its second. -/
theorem pair_trace {chk : Smt.Checked P E T v} (hv : v.Equivariant) {a b : InputKind} {ys : List (Input v)}
    {x y : Input v} {tr : TraceFile} (h : pairTrace chk a b ys x y = .ok tr) :
    Reads T v (State.init v) {} tr.numbered ∧ TakenRun T (State.init v) (ys ++ [x, y]) ∧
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
Lean from the initial state, no step faults and the cascade of the step on `x` breaks the target (`commuteBreak`). -/
def commuteTrace (chk : Smt.Checked P E T v) (k1 k2 : Smt.OwnKey) (ys : List (Input v)) (x : Input v) :
    Except String TraceFile := do
  let tr ← foundTrace chk (ys ++ [x])
  if TakenRun T (State.init v) (ys ++ [x]) ∧ (commuteBreak T (run T v (State.init v) ys).1 x k1 k2).isSome then .ok tr
  else .error "breaks no commute target of these kinds"

/-- A trace explore writes for a commute target reads as the spec, so verify replays it as passed unless it runs out
of tries, its run from the initial state faults nowhere, and the cascade its last step starts passes, in the
semantics' order, a step in progress with two waiting own effects of the target's kinds whose orders show that they
do not commute from it (`commute_violates`): a run reaches the state, so the order of own steps changes an outcome of
the spec. -/
theorem commute_trace {chk : Smt.Checked P E T v} (hv : v.Equivariant) {k1 k2 : Smt.OwnKey} {ys : List (Input v)}
    {x : Input v} {tr : TraceFile} (h : commuteTrace chk k1 k2 ys x = .ok tr) :
    Reads T v (State.init v) {} tr.numbered ∧ TakenRun T (State.init v) (ys ++ [x]) ∧
      ∃ a, Begins T (run T v (State.init v) ys).1 x a ∧ ∃ b ∈ cascadeStates T v.cascadeNat a, ∃ i j,
        ∃ (hi : i < b.own.length) (hj : j < b.own.length), i ≠ j ∧ ownKindOf k1 b.own[i] = true ∧
          ownKindOf k2 b.own[j] = true ∧
          (Smt.commuteOrders T { b with own := dropTwo b.own i j } b.own[i] b.own[j]).violated = true := by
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

end Tazuna.Explore

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace Tazuna.Explore

/-- The earliest of the hits: fewest inputs, then first met. -/
def earliest {v : ServiceV} (hs : List (Hit v)) : Option (Hit v) :=
  hs.foldl (fun best h => match best with
    | some b => if h.depth < b.depth || (h.depth == b.depth && h.order < b.order) then some h else some b
    | none => some h) none

/-- The scope fields of a service's explore lines: the model, what the search covered, what its inputs try, and the
input kinds whose inputs with a field of some leaf type it never tries. -/
def exploreScope (name : String) (v : ServiceV) (sc : ScopeV) (c : Coverage) : List (String × Json) :=
  [("model", Json.str name), ("depth", Lean.toJson c.depth), ("exhausted", Json.bool (c.stopped == .exhausted)),
    ("capped", Json.bool (c.stopped == .capped)), ("exploreDepth", Lean.toJson sc.exploreDepth),
    ("exploreStates", Lean.toJson sc.exploreStates), ("waits", Json.arr (sc.waits.map Lean.toJson).toArray),
    ("othersAtMost", Lean.toJson sc.items),
    ("values", Json.arr (sc.values.map fun vs => Json.mkObj [("input", Json.str (vs.input.kind.text ++ " " ++ vs.input.name)),
      ("ints", Json.arr (vs.ints.map Lean.toJson).toArray),
      ("strings", Json.arr (vs.strings.map (Json.str ·.1)).toArray),
      ("dates", Json.arr (vs.dates.map (Json.str <| Trace.renderDate ·)).toArray),
      ("outsideIds", Lean.toJson vs.outsideIds)]).toArray),
    ("untried", Json.arr ((untried sc v).map fun (k, ts) =>
      Json.mkObj [("input", Json.str k), ("types", Json.arr (ts.map (Json.str ·.name)).toArray)]).toArray)]

/-- What the explore stage gives the search stage: the targets it leaves to search, and the ones the deadline left. -/
structure Explored where
  left : List (String × Target)
  unfinished : List (String × Target)
  /-- The kind of each line explore printed about a target. -/
  verdicts : List (String × Target × Kind)

/-- Writes a trace to `file` under `dir`. -/
def writeTrace (dir file : String) (tr : TraceFile) : IO Unit := do
  let path := System.FilePath.mk dir / file
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path (String.join (tr.wires.map (·.text ++ "\n")))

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

/-- Removes the trace of a target, where it has a file. -/
def unwriteTarget (dir service : String) (t : Target) : IO Unit := do
  if let some f := traceFile service t then unwriteTrace dir f

/-- The explore stage: for each service, the search over its states where prove left a target to it, and one line
per such target. A target whose route ends at prove (`Target.route`) gets no line, and its trace goes. A target explore
reaches or breaks ends here; one it does not ends here too unless its route goes on to search and `searches` says
search runs next, which then owns its trace. -/
def exploreStage (cm : CheckedModel) (name dir : String) (opts : Options) (deadline : Option Nat) (p : Proven)
    (searches : Bool) : Cmd (Option Explored) := do
  let c := cm.checked
  let mut unfinished : Array (String × Target) := #[]
  let mut left : Array (String × Target) := #[]
  let mut verdicts : Array (String × Target × Kind) := #[]
  -- A service prove did not finish keeps every pair of input kinds unfinished too: prove lists the rest.
  for (s, t) in (cm.services.filter (p.cut.contains ·.v.name)).flatMap fun sv =>
      (inputPairs c.T sv.v).map fun (a, b) => (sv.v.name, Target.pair a b) do
    if opts.keeps (s ++ "/" ++ t.text) then unfinished := unfinished.push (s, t)
  for sv in cm.services do
    let v := sv.v
    let some (_, proveds) := p.services.find? (·.1 == v.name) | continue
    let kept := proveds.filter fun pr => opts.keeps (v.name ++ "/" ++ pr.target.text)
    for pr in kept do
      if pr.target.route pr.leaves == .prove then unwriteTarget dir v.name pr.target
    let taken := kept.filter fun pr => pr.target.route pr.leaves != .prove
    if taken.isEmpty then continue
    let sc := cm.scope v sv.mem
    let tries : Tries := ⟨sc, c.program.defs.namedIds, c.program.defs.spans⟩
    -- The search is pure; past the deadline its service's lines are not printed, nor any later service's.
    let cutOff := unfinished ++ (taken.map (v.name, ·.target)).toArray
    if let some d := deadline then
      if d ≤ (← IO.monoMsNow) then
        unfinished := cutOff
        continue
    -- Each commute target explore takes, by its two own kinds, checked on the cascades the search runs.
    let owns := sv.L.ownsOf v.event
    let mut commutes : Array (Target × Smt.OwnKey × Smt.OwnKey) := #[]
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
    let task ← IO.asTask (prio := .dedicated)
      (pure (search c.T v tries sc.exploreDepthNat sc.exploreStatesNat checks))
    let found? ← match deadline with
      | none => pure (some (← IO.ofExcept (← IO.wait task)))
      | some d =>
        let timer ← IO.asTask (prio := .dedicated) (IO.sleep (d - (← IO.monoMsNow)).toUInt32)
        match ← IO.waitAny [task.map (·.map some), timer.map (·.map fun _ => none)] with
        | .ok (some f) => pure (some f)
        | _ => pure none
    if found?.isNone then
      unfinished := cutOff
      continue
    let some found := found? | return ← stop s!"service {v.name}: explore's search gave nothing"
    let cov := found.coverage
    let scope := exploreScope name v sc cov
    let common (t : Target) := [("service", Json.str v.name), ("target", t.json)]
    let chk := c.checked v sv.mem
    let assumes (texts : List String) := ("assumes", Json.arr ((texts ++ v.firingTexts).map Json.str).toArray)
    printLine (.explore .covered) [("service", Json.str v.name), ("scope", Json.mkObj scope),
      ("states", Json.arr (cov.levels.map Lean.toJson).toArray), ("transitions", Lean.toJson cov.transitions)]
    -- A target explore did not reach or break goes on to search where its route does and search runs next; search
    -- then owns its trace.
    let unmet (pr : Proved) (file : String) : IO Bool := do
      if searches && pr.target.route pr.leaves == .search then return true
      unwriteTrace dir file
      return false
    for pr in taken do
      let t := pr.target
      let some file := traceFile v.name t | return ← stop s!"service {v.name}, {t.text}: explore takes a target with no file"
      match t with
      | .behavior g =>
        match earliest (found.classes.filterMap fun (cl, h) => if g.covers cl then some h else none) with
        | some h =>
          match reachTrace c.T v g chk (found.hitPath h) with
          | .ok tr =>
            writeTrace dir file tr
            verdicts := verdicts.push (v.name, t, .explore .reached)
            printLine (.explore .reached) (common t ++ [("file", Json.str file), ("steps", Lean.toJson h.depth)])
          | .error m => return ← stop s!"service {v.name}, {t.text}: the run explore found {m}"
        | none =>
          verdicts := verdicts.push (v.name, t, .explore .unreached)
          printLine (.explore .unreached) (common t ++ [("scope", Json.mkObj scope), assumes (Assumption.ofRuns.map (·.text))])
          if ← unmet pr file then left := left.push (v.name, t)
      | .fault g =>
        match earliest (found.faults.filterMap fun (f, h) => if g.covers f then some h else none) with
        | some h =>
          match breakTrace c.T v g (found.hitPath h) with
          | .ok (tr, f) =>
            writeTrace dir file tr
            verdicts := verdicts.push (v.name, t, .explore .violated)
            printLine (.explore .violated) (common t ++ [("file", Json.str file), ("steps", Lean.toJson h.depth),
              ("outcome", (Outcome.fault f).json)])
          | .error m => return ← stop s!"service {v.name}, {t.text}: the run explore found {m}"
        | none =>
          verdicts := verdicts.push (v.name, t, .explore .notViolated)
          printLine (.explore .notViolated) (common t ++ [("scope", Json.mkObj scope),
            assumes (Assumption.ofBreaks.map (·.text))])
          if ← unmet pr file then left := left.push (v.name, t)
      | .response n =>
        let some (resp, j) := v.responses.zipIdx.find? (·.1.name == n)
          | return ← stop s!"service {v.name} has no response named {n}"
        match found.responses.lookup j with
        | some h =>
          match responseTrace chk resp (found.hitPath h) with
          | .ok tr =>
            writeTrace dir file tr
            verdicts := verdicts.push (v.name, t, .explore .violated)
            printLine (.explore .violated) (common t ++ [("file", Json.str file), ("steps", Lean.toJson h.depth),
              ("outcome", Json.str "late")])
          | .error m => return ← stop s!"service {v.name}, {t.text}: the run explore found {m}"
        | none =>
          unwriteTrace dir file
          verdicts := verdicts.push (v.name, t, .explore .notViolated)
          printLine (.explore .notViolated) (common t ++ [("scope", Json.mkObj scope),
            assumes [Assumption.validInputs.text, Assumption.taken.text]])
      | .pair a b =>
        let kinds := common t
        match found.pairs.get? (a, b) with
        | some (i, x) =>
          let ys := found.path i
          let some m := (ys ++ [x]).foldlM (fun n z => (move c.T n z).next) (Node.init v)
            | return ← stop s!"service {v.name}, {t.text}: the run explore found faults"
          -- The second step changes the state where an input of its kind can, else it is the first that does not fault.
          let seconds := (inputsOf tries m).filter fun y => inputKind c.T v m.state y == some b
          let moves := seconds.filterMap fun y => ((move c.T m y).next.map (y, ·.key != m.key))
          let second? := ((moves.find? (·.2)).or moves.head?).map (·.1)
          let some y := second? | return ← stop s!"service {v.name}, {t.text}: explore found no second step"
          match pairTrace chk a b ys x y with
          | .ok tr =>
            writeTrace dir file tr
            verdicts := verdicts.push (v.name, t, .explore .pairReached)
            printLine (.explore .pairReached) (kinds ++ [("file", Json.str file), ("steps", Lean.toJson (ys.length + 2))])
          | .error m => return ← stop s!"service {v.name}, {t.text}: the run explore found {m}"
        | none =>
          unwriteTrace dir file
          verdicts := verdicts.push (v.name, t, .explore .pairUnseen)
          printLine (.explore .pairUnseen) (kinds ++ [("scope", Json.mkObj scope)])
      | .commute .. =>
        let mine := commutes.toList.zipIdx.filter fun ((t', _), _) => t' == t
        if mine.isEmpty then
          return ← stop s!"service {v.name}, {t.text}: explore checked no own kinds of the commute target"
        match mine.findSome? (fun ((_, k1, k2), cix) => (found.commutes.lookup cix).map (k1, k2, ·)) with
        | some (k1, k2, h) =>
          match commuteTrace chk k1 k2 (found.path h.node) h.input with
          | .ok tr =>
            writeTrace dir file tr
            verdicts := verdicts.push (v.name, t, .explore .violated)
            printLine (.explore .violated) (common t ++ [("file", Json.str file), ("steps", Lean.toJson h.depth)])
          | .error m => return ← stop s!"service {v.name}, {t.text}: the run explore found {m}"
        | none =>
          unwriteTrace dir file
          verdicts := verdicts.push (v.name, t, .explore .notViolated)
          printLine (.explore .notViolated) (common t ++ [("scope", Json.mkObj scope),
            assumes [Assumption.validInputs.text, Assumption.taken.text]])
  return some { left := left.toList, unfinished := unfinished.toList, verdicts := verdicts.toList }

/-- The `explore` command: the prove stage, then the explore stage for the targets prove left. -/
def explore (root dir path : String) (opts : Options) : Cmd Unit := do
  let some (cm, name, deadline) ← startRun root path opts | return
  let some p ← proveStage cm name opts deadline | return
  if opts.only.isNone then clearTraces dir
  let some e ← exploreStage cm name dir opts deadline p false | return
  printFinals opts p e.verdicts (p.unfinished ++ e.unfinished)
  finish deadline (p.unfinished ++ e.unfinished)

end Tazuna.Cli
