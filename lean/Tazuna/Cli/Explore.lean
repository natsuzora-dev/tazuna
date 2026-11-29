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
from the initial state, its clock lines pass no waiting timer and its steps violate the response. -/
def responseTrace (chk : Smt.Checked P E T v) (resp : ResponseV v.records v.event) (xs : List (Input v)) :
    Except String TraceFile :=
  if TimelyRun T (State.init v) xs then
    if ResponseV.violatedBy T resp (State.init v) xs then foundTrace chk xs
    else .error "does not violate the response"
  else .error "has a clock line past a waiting timer"

/-- A trace explore writes for a response reads as the spec, so verify replays it as passed unless it runs out of
tries, and its run from the initial state has timely clock lines and violates the response as the semantics defines
it (`ResponseV.Violated`). -/
theorem response_trace {chk : Smt.Checked P E T v} (hv : v.Equivariant) {resp : ResponseV v.records v.event}
    {xs : List (Input v)} {tr : TraceFile} (h : responseTrace chk resp xs = .ok tr) :
    Reads T v (State.init v) {} tr.numbered ∧ TimelyRun T (State.init v) xs ∧
      resp.Violated ((run T v (State.init v) xs).2.map Result.moment) := by
  unfold responseTrace at h
  split at h
  · rename_i ht
    split at h
    · rename_i hvi
      exact ⟨foundTrace_reads hv h, ht, (resp.violated_iff _).1 hvi⟩
    · cases h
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
  if NoFaultRun T (State.init v) (ys ++ [x, y]) ∧ inputKind T v s x = some a ∧ r.outcome.isAccepted = true ∧
      inputKind T v r.state y = some b then .ok tr
  else .error "does not take the pair's kinds in a row"

/-- A trace explore writes for a pair reads as the spec, so verify replays it as passed unless it runs out of tries,
and its run from the initial state faults nowhere and ends with an accepted input of the pair's first kind and then
an input of its second. -/
theorem pair_trace {chk : Smt.Checked P E T v} (hv : v.Equivariant) {a b : InputKind} {ys : List (Input v)}
    {x y : Input v} {tr : TraceFile} (h : pairTrace chk a b ys x y = .ok tr) :
    Reads T v (State.init v) {} tr.numbered ∧ NoFaultRun T (State.init v) (ys ++ [x, y]) ∧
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

end

end Tazuna.Explore

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace Tazuna.Explore

/-- The targets a fault breaks, read off the service's code: each rule name of its invariants and its machines'
invariants (none for a name the code computes), each rule name of each command's `ensures`, the cascade bound, and
each own command or query its sends can name. -/
def faultTargets (v : ServiceV) : List Target :=
  dedupBy (· == ·) <|
    (v.invariants.ruleNames.map (.invariant none ·)) ++
    (v.machines.flatMap fun m => m.invariants.ruleNames.map (.invariant (some m.name) ·)) ++
    (v.commands.flatMap fun c => c.ensures.ruleNames.map (.ensures c.name ·)) ++ [.cascade] ++
    (v.sentHandles.filterMap fun h => if h.kind == "command" || h.kind == "query" then h.name.map .effect else none)

/-- The earliest of the hits: fewest inputs, then first met. -/
def earliest {v : ServiceV} (hs : List (Hit v)) : Option (Hit v) :=
  hs.foldl (fun best h => match best with
    | some b => if h.depth < b.depth || (h.depth == b.depth && h.order < b.order) then some h else some b
    | none => some h) none

/-- The scope fields of a service's explore lines: the model, what the search covered, and what its inputs try. -/
def exploreScope (name : String) (sc : ScopeV) (c : Coverage) : List (String × Json) :=
  [("model", Json.str name), ("depth", Lean.toJson c.depth), ("exhausted", Json.bool c.exhausted),
    ("capped", Json.bool c.capped), ("exploreDepth", Lean.toJson sc.exploreDepth),
    ("exploreStates", Lean.toJson sc.exploreStates), ("waits", Json.arr (sc.waits.map Lean.toJson).toArray),
    ("othersAtMost", Lean.toJson sc.items),
    ("values", Json.arr (sc.values.map fun vs => Json.mkObj [("input", Json.str (vs.input.kind ++ " " ++ vs.input.name)),
      ("ints", Json.arr (vs.ints.map Lean.toJson).toArray),
      ("strings", Json.arr (vs.strings.map (Json.str ·.1)).toArray)]).toArray)]

/-- What the explore stage gives the search stage: the targets it leaves to search, each as `--only` names it, and
the ones the deadline left. -/
structure Explored where
  left : List String
  unfinished : List String

/-- Writes a trace to `file` under `dir`. -/
def writeTrace (dir file : String) (tr : TraceFile) : IO Unit := do
  let path := System.FilePath.mk dir / file
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path (String.join (tr.wires.map (·.text ++ "\n")))

/-- Removes the trace at `file` under `dir`, where there is one: no line of the run reached or broke its target. -/
def unwriteTrace (dir file : String) : IO Unit := do
  let path := System.FilePath.mk dir / file
  if ← path.pathExists then IO.FS.removeFile path

/-- The explore stage: for each service, the search over its states where prove left a target to it, and one line
per such target. A target prove settled gets no line, and its trace goes. A target explore reaches or breaks ends
here; one it does not ends here too unless prove left it open, search can look for it (`Target.byFault`: not a
response) and `searches` says search runs next, which then owns its trace. -/
def exploreStage (cm : CheckedModel) (name dir : String) (opts : Options) (deadline : Option Nat) (p : Proven)
    (searches : Bool) : Cmd (Option Explored) := do
  let c := cm.checked
  let mut unfinished : Array String := #[]
  let mut left : Array String := #[]
  for sv in cm.services do
    let v := sv.v
    if p.cut.contains v.name then continue
    let rules := ruleNamesOf v
    let keeps (t : String) := opts.keeps (v.name ++ "/" ++ t)
    let gs := dedupBy (· == ·) ((targets c.T v rules).filter (keeps ·.text))
    let bs := (faultTargets v).filter (keeps ·.text)
    let rs := v.responses.zipIdx.filter fun (r, _) => keeps (Target.response r.name).text
    for g in gs do
      if p.behavior v.name g == .settled then unwriteTrace dir (targetFile v.name g)
    for g in bs do
      if p.fault v.name g == .settled then unwriteTrace dir (breakFile v.name g.text)
    for (r, _) in rs do
      if p.fault v.name (.response r.name) == .settled then unwriteTrace dir (breakFile v.name (Target.response r.name).text)
    let gs := gs.filter (p.behavior v.name · != .settled)
    let bs := bs.filter (p.fault v.name · != .settled)
    let rs := rs.filter fun (r, _) => p.fault v.name (.response r.name) != .settled
    let pairText (ab : InputKind × InputKind) := ab.1.text ++ " then " ++ ab.2.text
    let ps := (inputPairs c.T v).filter (keeps <| pairText ·)
    let names := gs.map (·.text) ++ bs.map (·.text) ++ (rs.map fun (r, _) => (Target.response r.name).text) ++
      ps.map pairText
    if names.isEmpty then continue
    let some sc := cm.model.scopeOf v | return ← stop s!"service {v.name}: no scope after check"
    -- The search is pure; past the deadline its service's lines are not printed, nor any later service's.
    let cutOff := unfinished ++ (names.map (v.name ++ "/" ++ ·)).toArray
    if let some d := deadline then
      if d ≤ (← IO.monoMsNow) then
        unfinished := cutOff
        continue
    let task ← IO.asTask (prio := .dedicated) (pure (search c.T v sc sc.exploreDepth.toNat sc.exploreStates.toNat))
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
    let scope := exploreScope name sc cov
    let common (target : String) := [("service", Json.str v.name), ("target", Json.str target)]
    let chk := c.checked v sv.mem
    let assumes (as : List Assumption) := ("assumes", Json.arr (as.map (Json.str ·.text)).toArray)
    -- A target explore did not reach or break goes on to search where search runs next, prove left it open and
    -- search can look for it; search then owns its trace.
    let pass (t : String) (leaves : Leaves) (searchable : Bool) : Bool := searches && leaves == .open && searchable
    printLine (.explore .covered) [("service", Json.str v.name), ("scope", Json.mkObj scope),
      ("states", Json.arr (cov.levels.map Lean.toJson).toArray), ("transitions", Lean.toJson cov.transitions)]
    for g in gs do
      let file := targetFile v.name g
      match earliest (found.classes.filterMap fun (cl, h) => if g.covers rules cl then some h else none) with
      | some h =>
        match reachTrace c.T v rules g chk (found.hitPath h) with
        | .ok tr =>
          writeTrace dir file tr
          printLine (.explore .reached) (common g.text ++ [("file", Json.str file), ("steps", Lean.toJson h.depth)])
        | .error m => return ← stop s!"service {v.name}, {g.text}: the run explore found {m}"
      | none =>
        printLine (.explore .unreached) (common g.text ++ [("scope", Json.mkObj scope), assumes Assumption.ofRuns])
        if pass g.text (p.behavior v.name g) true then left := left.push (v.name ++ "/" ++ g.text)
        else unwriteTrace dir file
    for g in bs do
      let file := breakFile v.name g.text
      match earliest (found.faults.filterMap fun (f, h) => if g.covers f then some h else none) with
      | some h =>
        match breakTrace c.T v g (found.hitPath h) with
        | .ok (.ok (tr, f)) =>
          writeTrace dir file tr
          printLine (.explore .violated) (common g.text ++ [("file", Json.str file), ("steps", Lean.toJson h.depth),
            ("outcome", Json.str (Outcome.fault f).summary)])
        | .ok (.error m) | .error m => return ← stop s!"service {v.name}, {g.text}: the run explore found {m}"
      | none =>
        printLine (.explore .notViolated) (common g.text ++ [("scope", Json.mkObj scope),
          ("assumes", Json.arr #[Json.str Assumption.validInputs.text, Json.str "no step before the last faults"])])
        if pass g.text (p.fault v.name g) g.byFault then left := left.push (v.name ++ "/" ++ g.text)
        else unwriteTrace dir file
    for (resp, j) in rs do
      let text := (Target.response resp.name).text
      let file := breakFile v.name text
      match found.responses.lookup j with
      | some h =>
        match responseTrace chk resp (found.hitPath h) with
        | .ok tr =>
          writeTrace dir file tr
          printLine (.explore .violated) (common text ++ [("file", Json.str file), ("steps", Lean.toJson h.depth),
            ("outcome", Json.str "late")])
        | .error m => return ← stop s!"service {v.name}, {text}: the run explore found {m}"
      | none =>
        unwriteTrace dir file
        printLine (.explore .notViolated) (common text ++ [("scope", Json.mkObj scope),
          assumes [.validInputs, .noFault, .timelyClock]])
    for (a, b) in ps do
      let file := pairFile v.name a b
      let kinds := common (pairText (a, b)) ++ [("first", Json.str a.text), ("second", Json.str b.text)]
      match found.pairs.get? (a, b) with
      | some (i, x) =>
        let ys := found.path i
        let some m := (ys ++ [x]).foldlM (fun n z => (move c.T n z).next) (Node.init v)
          | return ← stop s!"service {v.name}, {pairText (a, b)}: the run explore found faults"
        -- The second step changes the state where an input of its kind can, else it is the first that does not fault.
        let seconds := (inputsOf sc m).filter fun y => inputKind c.T v m.state y == some b
        let moves := seconds.filterMap fun y => ((move c.T m y).next.map (y, ·.key != m.key))
        let second? := ((moves.find? (·.2)).or moves.head?).map (·.1)
        let some y := second? | return ← stop s!"service {v.name}, {pairText (a, b)}: explore found no second step"
        match pairTrace chk a b ys x y with
        | .ok tr =>
          writeTrace dir file tr
          printLine (.explore .pairReached) (kinds ++ [("file", Json.str file), ("steps", Lean.toJson (ys.length + 2))])
        | .error m => return ← stop s!"service {v.name}, {pairText (a, b)}: the run explore found {m}"
      | none =>
        unwriteTrace dir file
        printLine (.explore .pairUnseen) (kinds ++ [("scope", Json.mkObj scope)])
  return some { left := left.toList, unfinished := unfinished.toList }

/-- The `explore` command: the prove stage, then the explore stage for the targets prove left. -/
def explore (root dir path : String) (opts : Options) : Cmd Unit := do
  let some (cm, name, deadline) ← startRun root path opts | return
  let some p ← proveStage cm name path opts deadline | return
  let some e ← exploreStage cm name dir opts deadline p false | return
  finish deadline (p.unfinished ++ e.unfinished)

end Tazuna.Cli
