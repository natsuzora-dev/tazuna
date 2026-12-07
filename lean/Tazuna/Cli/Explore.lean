import Tazuna.Cli.Prove
import Tazuna.Cli.TargetFile
import Tazuna.Explore.Sound

namespace Tazuna.Cli

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Trace Tazuna.Explore

section
variable {P : List AnySite} {T : List TypeDecl} {v : ServiceV}

def responseTrace (chk : Ir.Checked P v) (resp : ResponseV v.records v.event) (xs : List (Input v)) :
    Except String TraceFile :=
  if ResponseV.violatedBy resp (State.init v) xs then foundTrace chk xs
  else .error "does not violate the response"

theorem response_trace {chk : Ir.Checked P v} (hv : v.Equivariant) {resp : ResponseV v.records v.event}
    {xs : List (Input v)} {tr : TraceFile} (h : responseTrace chk resp xs = .ok tr) :
    Reads v { State.init v with now := origin tr.numbered } {} tr.numbered ∧ resp.Violated ((run v (State.init v) xs).2.map Result.moment) := by
  unfold responseTrace at h
  split at h
  · rename_i hvi
    exact ⟨foundTrace_reads hv h, (resp.violated_iff _).1 hvi⟩
  · cases h

def _root_.Tazuna.Ir.Outcome.isAccepted : Outcome → Bool
  | .accepted => true
  | _ => false

def pairTrace (chk : Ir.Checked P v) (a b : InputKind) (ys : List (Input v)) (x y : Input v) :
    Except String TraceFile := do
  let tr ← foundTrace chk (ys ++ [x, y])
  let s := (run v (State.init v) ys).1
  let r := step v s x
  if TakenRun (State.init v) (ys ++ [x, y]) ∧ inputKind v s x = some a ∧ r.outcome.isAccepted = true ∧
      inputKind v r.state y = some b then .ok tr
  else .error "does not take the pair's kinds in a row"

theorem pair_trace {chk : Ir.Checked P v} (hv : v.Equivariant) {a b : InputKind} {ys : List (Input v)}
    {x y : Input v} {tr : TraceFile} (h : pairTrace chk a b ys x y = .ok tr) :
    Reads v { State.init v with now := origin tr.numbered } {} tr.numbered ∧ TakenRun (State.init v) (ys ++ [x, y]) ∧
      inputKind v (run v (State.init v) ys).1 x = some a ∧
      (step v (run v (State.init v) ys).1 x).outcome.isAccepted = true ∧
      inputKind v (step v (run v (State.init v) ys).1 x).state y = some b := by
  simp only [pairTrace, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i tr' htr
    split at h
    · rename_i hp
      cases h
      exact ⟨foundTrace_reads hv htr, hp⟩
    · cases h

def commuteTrace (chk : Ir.Checked P v) (k1 k2 : Ir.OwnKey) (ys : List (Input v)) (x : Input v) :
    Except String TraceFile := do
  let tr ← foundTrace chk (ys ++ [x])
  if TakenRun (State.init v) (ys ++ [x]) ∧ (commuteBreak (run v (State.init v) ys).1 x k1 k2).isSome then .ok tr
  else .error "breaks no commute target of these kinds"

theorem commute_trace {chk : Ir.Checked P v} (hv : v.Equivariant) {k1 k2 : Ir.OwnKey} {ys : List (Input v)}
    {x : Input v} {tr : TraceFile} (h : commuteTrace chk k1 k2 ys x = .ok tr) :
    Reads v { State.init v with now := origin tr.numbered } {} tr.numbered ∧ TakenRun (State.init v) (ys ++ [x]) ∧
      ∃ a, begins (run v (State.init v) ys).1 x = some a ∧ ∃ b, Diamond.Within (ownSys v) v.cascadeNat a b ∧ ∃ i j,
        ∃ (hi : i < b.own.length) (hj : j < b.own.length), i ≠ j ∧ ownKindOf k1 b.own[i] = true ∧
          ownKindOf k2 b.own[j] = true ∧
          (Ir.commuteOrders { b with own := dropTwo b.own i j } b.own[i] b.own[j]).violated = true := by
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

/-- A trace builder's answer on the run a stage found, with the equation its theorem reads. -/
structure Built {β α : Type} (build : β → Except String α) where
  run : β
  out : α
  eq : build run = .ok out

def Built.of {β α : Type} (build : β → Except String α) (b : β) : Except String (Built build) :=
  match h : build b with
  | .ok a => .ok ⟨b, a, h⟩
  | .error m => .error m

/-- explore's search on a service: what `bfs` found on its written bounds and tries, which every explore line on the
service reads. -/
structure BfsRun (v : ServiceV) where
  w : Written
  sc : Tries
  depth : Nat
  cap : Nat
  checks : List (Ir.OwnKey × Ir.OwnKey)
  found : Found v
  eq : found = bfs v w sc depth cap checks

/-- The assumptions an explore line on what no covered run reaches or breaks prints, and its theorem takes: each
machine's timers fire as written, and on a pair the run's last step takes place, which `explore_pairs_sound` reads. -/
def exploreAssumes (firing : List Assumed) : ExploreKind → List Assumed
  | .pairUnreached => .run .lastStepTaken :: firing
  | _ => firing

namespace BfsRun

section
variable {P : List AnySite} {v : ServiceV} (e : BfsRun v)

/-- A run of `len` inputs is one the coverage covers: of at most its depth of inputs, or of any length where it stopped
`exhausted`. -/
def Covers (len : Nat) : Prop := len ≤ e.found.coverage.depth ∨ e.found.coverage.stopped = .exhausted

/-- What an `Explore.unreached` line claims: no run explore covered from the initial state, of the runs it tries on
which the line's `assumes` hold, shows the target's class at its last step. -/
theorem unreached_sound (chk : Ir.Checked P v) (hv : v.Equivariant) {g : BehaviorTarget}
    (h : e.w.state (State.init v) = true ∧ ∀ hit, (g, hit) ∉ e.found.classes) (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, e.Covers (ys.length + 1) →
      (∀ a ∈ exploreAssumes firing .unreached, a.Holds (State.init v) (ys ++ [x])) →
      ¬ Smt.Hits v g x (step v (run v (State.init v) ys).1 x) := by
  obtain ⟨w, sc, depth, cap, checks, found, rfl⟩ := e
  intro ys n ht x hx hcov _ ⟨c, hc, hgc⟩
  dsimp only [Covers] at *
  have hr := ht.reach (.init h.1)
  rw [Nat.zero_add] at hr
  have hs : n.state = (run v (State.init v) ys).1 := ht.state
  rw [← hs] at hc
  obtain ⟨hit, hh⟩ := (explore_sound chk hv sc depth cap hr (hcov.imp_left fun h => by omega) hx).1 c hc
  exact h.2 hit (hgc ▸ hh)

/-- What an `Explore.notViolated` line on a fault target claims: no run explore covered from the initial state, of the
runs it tries on which the line's `assumes` hold, faults at its last step by a fault the target covers. -/
theorem notBroken_sound (chk : Ir.Checked P v) (hv : v.Equivariant) {g : FaultTarget}
    (h : e.w.state (State.init v) = true ∧ ∀ p ∈ e.found.faults, g.covers p.1 = false) (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, e.Covers (ys.length + 1) →
      (∀ a ∈ exploreAssumes firing .notViolated, a.Holds (State.init v) (ys ++ [x])) →
      ∀ f, (step v (run v (State.init v) ys).1 x).outcome = .halted (.fault f) → g.covers f = false := by
  obtain ⟨w, sc, depth, cap, checks, found, rfl⟩ := e
  intro ys n ht x hx hcov _ f hf
  dsimp only [Covers] at *
  have hr := ht.reach (.init h.1)
  rw [Nat.zero_add] at hr
  have hs : n.state = (run v (State.init v) ys).1 := ht.state
  rw [← hs] at hf
  obtain ⟨hit, hh⟩ := (explore_sound chk hv sc depth cap hr (hcov.imp_left fun h => by omega) hx).2 f hf
  exact h.2 _ hh

/-- What an `Explore.notViolated` line on a response claims: no run explore covered from the initial state, of the
runs it tries on which the line's `assumes` hold, violates the response. -/
theorem respNotViolated_sound (chk : Ir.Checked P v) (hv : v.Equivariant) {j : Nat}
    {resp : ResponseV v.records v.event} (hr : v.responses[j]? = some resp)
    (h : e.w.state (State.init v) = true ∧ ∀ hit, (j, hit) ∉ e.found.responses) (firing : List Assumed) :
    ∀ xs n, Tried e.w e.sc (Node.init v) xs n → e.Covers xs.length →
      (∀ a ∈ exploreAssumes firing .notViolated, a.Holds (State.init v) xs) →
      ¬ resp.Violated ((run v (State.init v) xs).2.map Result.moment) := by
  obtain ⟨w, sc, depth, cap, checks, found, rfl⟩ := e
  intro xs n ht hcov _ hviol
  obtain ⟨hit, hh⟩ := explore_response_sound chk hv sc depth cap h.1 ht hcov hr hviol
  exact h.2 hit hh

/-- What an `Explore.notViolated` line on a commute target claims: of the runs explore covered from the initial state
on which the line's `assumes` hold, no accepted last step's cascade, in some order, reaches two waiting own effects of
two kinds the target names whose two orders end differently. -/
theorem commuteNotViolated_sound (chk : Ir.Checked P v) (hv : v.Equivariant) {ps : List (Ir.OwnKey × Ir.OwnKey)}
    (h : e.w.state (State.init v) = true ∧ (∀ k ∈ ps, k ∈ e.checks) ∧
      ∀ c (hc : c < e.checks.length), e.checks[c] ∈ ps → (e.found.commutes.lookup c).isNone = true)
    (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, e.Covers (ys.length + 1) →
      (∀ a ∈ exploreAssumes firing .notViolated, a.Holds (State.init v) (ys ++ [x])) →
      (step v (run v (State.init v) ys).1 x).outcome = .accepted → ∀ k1 k2, (k1, k2) ∈ ps →
      ∀ a, begins (run v (State.init v) ys).1 x = some a → ∀ b, Diamond.Within (ownSys v) v.cascadeNat a b →
      ∀ i j (hi : i < b.own.length) (hj : j < b.own.length), i ≠ j → ownKindOf k1 b.own[i] = true →
        ownKindOf k2 b.own[j] = true →
        (Ir.commuteOrders { b with own := dropTwo b.own i j } b.own[i] b.own[j]).violated = false := by
  obtain ⟨w, sc, depth, cap, checks, found, rfl⟩ := e
  intro ys n ht x hx hcov _ hacc k1 k2 hk a ha b hb i j hi hj hij h1 h2
  dsimp only [Covers] at *
  have hr := ht.reach (.init h.1)
  rw [Nat.zero_add] at hr
  have hs : n.state = (run v (State.init v) ys).1 := ht.state
  rw [← hs] at hacc ha
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 (h.2.1 _ hk)
  cases hviol : (Ir.commuteOrders { b with own := dropTwo b.own i j } b.own[i] b.own[j]).violated with
  | false => rfl
  | true =>
    obtain ⟨hit, hh⟩ := explore_commute_covers chk hv sc depth cap hr (hcov.imp_left fun h => by omega) x hx hacc c
      k1 k2 hc a ha b hb i j hi hj hij h1 h2 hviol
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hc
    have hn := List.lookup_eq_none_iff.1 (Option.isNone_iff_eq_none.1 (h.2.2 c hlt (he ▸ hk))) _ hh
    simp at hn

/-- What an `Explore.pairUnreached` line claims: no run explore covered from the initial state, of the runs it tries on
which the line's `assumes` hold, takes an input of the pair's first kind, which the service accepts and which changes
its state (no renaming relates the nodes before and after it), and right after it one of the second kind. -/
theorem pairUnreached_sound (chk : Ir.Checked P v) (hv : v.Equivariant) {a b : InputKind}
    (h : e.w.state (State.init v) = true ∧ e.found.pairs.contains (a, b) = false) (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, ∀ n', (move e.w n x).next = some n' →
      ∀ y ∈ inputsOf e.sc n', e.Covers (ys.length + 2) →
      (∀ as ∈ exploreAssumes firing .pairUnreached, as.Holds (State.init v) (ys ++ [x, y])) →
      inputKind v n.state x = some a → (step v n.state x).outcome = .accepted → ¬ Sim P n n' →
      inputKind v n'.state y ≠ some b := by
  obtain ⟨w, sc, depth, cap, checks, found, rfl⟩ := e
  intro ys n ht x hx n' hn y hy hcov has ha hacc hch hb
  dsimp only [Covers] at *
  have hr := ht.reach (.init h.1)
  rw [Nat.zero_add] at hr
  have hs : n.state = (run v (State.init v) ys).1 := ht.state
  have htk' := has (.run .lastStepTaken) (by simp [exploreAssumes]) (ys ++ [x]) y (by simp)
  rw [run_snoc] at htk'
  rw [← hs, ← move_next_state hn] at htk'
  have := explore_pairs_sound chk hv sc depth cap hr (hcov.imp_left fun h => by omega) hx ha hacc hn hch hy hb htk'
  rw [h.2] at this
  cases this

end

end BfsRun

end Tazuna.Cli

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace Tazuna.Explore

def fieldPath (path : String) : Json := Json.arr ((path.splitOn ".").map Json.str).toArray

def sourcesJson {α : Type} (toJson : α → Json) (path ty : String) (s : Sources α) : Json :=
  LineField.object [(.field, fieldPath path), (.type, Json.str ty),
    (.boundaries, Json.arr (s.boundaries.map toJson).toArray),
    (.modelValues, Json.arr (s.model.map toJson).toArray)]

def _root_.Tazuna.Explore.FieldValues.json : FieldValues → Json
  | .ints path s => sourcesJson Lean.toJson path "Int" s
  | .strs path s => sourcesJson (fun x => Json.str x.1) path "String" s
  | .dates path s => sourcesJson Lean.toJson path "Date" s

def exploreScope {v : ServiceV} (name : String) (b : BoundsV v.records) (tries : Tries) : List (LineField × Json) :=
  let sc := tries.scope
  [(.model, Json.str name), (.exploreDepth, Lean.toJson sc.exploreDepth),
    (.exploreStates, Lean.toJson sc.exploreStates),
    (.itemsAtMost, Lean.toJson sc.itemsAtMost),
    (.waits, Json.arr (((sc.waits.mergeSort (· ≤ ·)).eraseDups).map Lean.toJson).toArray)] ++ writtenFields b

def exploreCoverage (v : ServiceV) (tries : Tries) (c : Coverage) (uses : List TimeUse) :
    List (LineField × Json) :=
  [(.depth, Lean.toJson c.depth), (.stopped, Json.str c.stopped.name),
    (.values, Json.arr ((kindValues tries v).filterMap fun (k, fs, ids) =>
      let fs := fs.filter (!·.empty)
      if fs.isEmpty && ids == 0 then none
      else some (LineField.object [(.inputKind, k.json), (.inputFields, Json.arr (fs.map (·.json)).toArray),
        (.outsideIds, Lean.toJson ids)])).toArray),
    (.uncoveredTimes, Json.arr (uses.map (Json.str ·.name)).toArray),
    (.untried, Json.arr ((untried tries v).map fun (k, fs) =>
      LineField.object [(.inputKind, k.json), (.inputFields, Json.arr (fs.map fun (path, l) =>
        LineField.object [(.field, fieldPath path), (.type, Json.str l.name)]).toArray)]).toArray)]

structure ExploreSpent where
  states : Nat
  transitions : Nat

structure Explored where
  left : List (String × Target)
  out : StageOut
  spent : ExploreSpent

def writeTrace (dir file : String) (tr : TraceFile) : IO Unit := do
  let path := System.FilePath.mk dir / file
  if let some d := path.parent then IO.FS.createDirAll d
  Smt.writeWhole path (String.join (tr.wires.map (·.print ++ "\n")))

def unwriteTrace (dir file : String) : IO Unit := do
  let path := System.FilePath.mk dir / file
  if ← path.pathExists then IO.FS.removeFile path

/-- Removes the `.jsonl` files under `dir` and the directories that leaves empty. A symlink is an entry of its own and
never followed, as `rm -r` does, so no file outside `dir` is touched. -/
def clearTraces (dir : String) : IO Unit := do
  let root := System.FilePath.mk dir
  unless ← root.isDir do return
  let mut todo := [root]
  -- Each directory comes before the one it was found in, so emptying in this order reaches children first.
  let mut found : List System.FilePath := []
  repeat
    match todo with
    | [] => break
    | d :: rest =>
      todo := rest
      found := d :: found
      for e in ← d.readDir do
        if (← e.path.symlinkMetadata).type == .dir then todo := e.path :: todo
        else if e.path.extension == some "jsonl" then IO.FS.removeFile e.path
  for d in found do
    if d != root && (← d.readDir).isEmpty then IO.FS.removeDir d

def unwriteTarget (dir service : String) (t : Target) : IO Unit := do
  unwriteTrace dir (traceFile service t)

/-- explore's line on a target: met with the trace builder's answer its trace theorem reads, unmet with the facts its
theorem turns into a claim about every run explore covered, or inconclusive with neither. -/
inductive TargetLine {β α : Type} (build : β → Except String α) (Unmet : Prop) where
  | met (b : Built build) (steps : Nat)
  | unmet (h : Unmet)
  | inconclusive

/-- The unmet line from the absence its theorem reads, where explore judges the service and its initial state is within
the written bounds: else inconclusive, since a run explore never tried may reach or break the target. -/
def TargetLine.unmetOr {v : ServiceV} {β α : Type} {build : β → Except String α} {A : Prop} (e : BfsRun v) (a : A) :
    TargetLine build (e.w.state (State.init v) = true ∧ A) :=
  if h0 : e.w.state (State.init v) = true then if judgesUnmet v then .unmet ⟨h0, a⟩ else .inconclusive
  else .inconclusive

/-- A target's line as explore prints it: its kind, the trace, steps and further fields of a met line, and the
assumptions of an unmet one. -/
structure Row where
  kind : ExploreVerdict
  met : Option (TraceFile × Nat × List (LineField × Json))
  assumes : Option (List Assumed)

def TargetLine.row {β α : Type} {build : β → Except String α} {U : Prop} (l : TargetLine build U)
    (metKind unmetKind : ExploreVerdict) (trace : α → TraceFile) (more : α → List (LineField × Json))
    (firing : List Assumed) : Row :=
  match l with
  | .met b steps => ⟨metKind, some (trace b.out, steps, more b.out), none⟩
  | .unmet _ => ⟨unmetKind, none, some (exploreAssumes firing unmetKind.1)⟩
  | .inconclusive => ⟨⟨.inconclusive, by decide⟩, none, none⟩

def foundRun {α : Type} (pre : String) (r : Except String α) : Except String α :=
  r.mapError (s!"{pre}the run explore found {·}")

inductive BfsEnd (v : ServiceV) where
  | found (e : BfsRun v)
  | deadline

def exploreStage (r : Run) (dir : String) (p : Proven) (searches : Bool) : CliM (Option Explored) := do
  let { cm, name, opts, .. } := r
  let runStop := r.solver.stop
  let c := cm.checked
  let mut unfinished : Array (String × Target) := #[]
  let mut left : Array (String × Target) := #[]
  let mut verdicts : Array (String × Target × Verdict) := #[]
  let mut states := 0
  let mut transitions := 0
  for (s, t) in (cm.services.filter (p.cut.contains ·.v.name)).flatMap fun sv =>
      (inputPairs sv.v).map fun (a, b) => (sv.v.name, Target.pair a b) do
    if opts.keeps s t none then unfinished := unfinished.push (s, t)
  for sv in cm.services do
    let v := sv.v
    let some (_, proveds) := p.services.find? (·.1 == v.name) | continue
    let kept := proveds.filter fun pr => opts.keeps v.name pr.target none
    for pr in kept do
      if pr.target.route pr.verdict == .prove then unwriteTarget dir v.name pr.target
    let taken := kept.filter fun pr => pr.target.route pr.verdict != .prove
    if taken.isEmpty then continue
    let sc := cm.scope v sv.mem
    let tries : Tries :=
      { scope := sc, named := c.program.defs.namedIds, spans := c.program.defs.spans, limits := kindLimits v }
    let cutOff := unfinished ++ (taken.map (v.name, ·.target)).toArray
    if ← runStop.deadlinePassed then
      unfinished := cutOff
      continue
    let placesOf (pr : Proved) : List (Ir.OwnKey × Ir.OwnKey) :=
      let ⟨⟨t, objects⟩, _⟩ := pr
      match t, objects with
      | .commute .., ps => ps
      | _, _ => []
    let checks := taken.flatMap placesOf
    -- A thunk, so the search runs in the task: `IO.asTask (pure (bfs ..))` evaluated the search before the task
    -- started, and the deadline's timer then never won.
    let task := Task.spawn (prio := .dedicated) fun _ =>
      (⟨sv.b.written, tries, sc.exploreDepthNat, sc.exploreStatesNat, checks, _, rfl⟩ : BfsRun v)
    let ended : BfsEnd v ← match runStop.timer with
      | none => pure (.found (← IO.wait task))
      | some timer =>
        IO.ofExcept (← IO.waitAny [task.map (.ok ∘ BfsEnd.found), timer.map (·.map fun _ => BfsEnd.deadline)])
    let e ← match ended with
      | .found e => pure e
      | .deadline =>
        unfinished := cutOff
        continue
    let found := e.found
    let faultTargets := proveds.filterMap fun pr => match pr.target with
      | .fault g => some g
      | _ => none
    if let some a := found.faults.findSome? fun (f, _) => f.atoms.find? fun a => !faultTargets.contains a then
      return ← stop s!"service {v.name}: explore found a run that breaks {(Target.fault a).key}, which no target names"
    let cov := found.coverage
    states := states + cov.levels.sum
    transitions := transitions + cov.transitions
    let scope := [(.scope, LineField.object (exploreScope name sv.b tries)),
      (.coverage, LineField.object (exploreCoverage v tries cov (timeUses v)))]
    let common (t : Target) := (.service, Json.str v.name) :: targetFields c.spec v.name t
    let chk := c.checked v sv.mem
    printLine (.explore .covered) ([(.service, Json.str v.name)] ++ scope ++ [
      (.states, Json.arr (cov.levels.map Lean.toJson).toArray), (.transitions, Lean.toJson cov.transitions)])
    for pr in taken do
      let ⟨⟨t, objects⟩, _⟩ := pr
      let file := traceFile v.name t
      let pre := s!"service {v.name}, {t.key}: "
      let row? : Except String Row := match t, objects with
        | .behavior g, _ => do
          let l : TargetLine (reachTrace v g chk) (_ ∧ ∀ hit, (g, hit) ∉ e.found.classes) ←
            match hm : e.found.classes.find? (g == ·.1) with
            | some (_, h) => do pure (.met (← foundRun pre (Built.of (reachTrace v g chk) h.run)) h.depth)
            | none => pure (.unmetOr e fun hit hh => by simpa using List.find?_eq_none.1 hm _ hh)
          pure (l.row ⟨.reached, by decide⟩ ⟨.unreached, by decide⟩ id (fun _ => []) v.timerAssumptions)
        | .fault g, _ => do
          let l : TargetLine (breakTrace v g chk) (_ ∧ ∀ p ∈ e.found.faults, g.covers p.1 = false) ←
            match hm : e.found.faults.find? (g.covers ·.1) with
            | some (_, h) => do pure (.met (← foundRun pre (Built.of (breakTrace v g chk) h.run)) h.depth)
            | none => pure (.unmetOr e fun p hp => by simpa using List.find?_eq_none.1 hm p hp)
          pure (l.row ⟨.violated, by decide⟩ ⟨.notViolated, by decide⟩ (·.1) (fun (_, f) => [(.outcome, (Halt.fault f).json)])
            v.timerAssumptions)
        | .response _, j => do
          let some resp := v.responses[j]? | throw s!"service {v.name} has no response at {j}"
          let l : TargetLine (responseTrace chk resp) (_ ∧ ∀ hit, (j, hit) ∉ e.found.responses) ←
            match hm : e.found.responses.lookup j with
            | some h => do pure (.met (← foundRun pre (Built.of (responseTrace chk resp) h.run)) h.depth)
            | none => pure (.unmetOr e fun hit hh => by simpa using List.lookup_eq_none_iff.1 hm _ hh)
          pure (l.row ⟨.violated, by decide⟩ ⟨.notViolated, by decide⟩ id (fun _ => []) v.timerAssumptions)
        | .pair a b, _ => do
          let build (r : List (Input v) × Input v × Input v) := pairTrace chk a b r.1 r.2.1 r.2.2
          let l : TargetLine build (_ ∧ e.found.pairs.contains (a, b) = false) ←
            match hm : e.found.pairs.get? (a, b) with
            | some (_, path, x) => do
              let r ← (Found.pairRun sv.b.written tries b path x).mapError (pre ++ ·)
              pure (.met (← foundRun pre (Built.of build r)) (r.1.length + 2))
            | none => pure (.unmetOr e (by
                rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hm]; rfl))
          pure (l.row ⟨.pairReached, by decide⟩ ⟨.pairUnreached, by decide⟩ id (fun _ => []) v.timerAssumptions)
        | .commute .., ps => do
          let build (r : Ir.OwnKey × Ir.OwnKey × List (Input v) × Input v) := commuteTrace chk r.1 r.2.1 r.2.2.1 r.2.2.2
          let hit := e.checks.zipIdx.findSome? fun ((k1, k2), c) =>
            if ps.contains (k1, k2) then (e.found.commutes.lookup c).map (k1, k2, ·) else none
          let l : TargetLine build (_ ∧ (∀ k ∈ ps, k ∈ e.checks) ∧
              ∀ c (hc : c < e.checks.length), e.checks[c] ∈ ps → (e.found.commutes.lookup c).isNone = true) ←
            match hit with
            | some (k1, k2, h) => do
              pure (.met (← foundRun pre (Built.of build (k1, k2, h.path.reverse, h.input))) h.depth)
            | none =>
              if ha : (∀ k ∈ ps, k ∈ e.checks) ∧
                  ∀ c (hc : c < e.checks.length), e.checks[c] ∈ ps → (e.found.commutes.lookup c).isNone = true then
                pure (.unmetOr e ha)
              else throw s!"{pre}explore broke no place of the target it checks, yet does not judge it unbroken"
          pure (l.row ⟨.violated, by decide⟩ ⟨.notViolated, by decide⟩ id (fun _ => []) v.timerAssumptions)
      let row ← match row? with
        | .ok r => pure r
        | .error m => return ← stop m
      let fields := match row.met, row.assumes with
        | some (_, steps, more), _ =>
          [(.trace, Json.str (linePath (System.FilePath.mk dir / file))), (.steps, Lean.toJson steps)] ++ more
        | none, some as => scope ++ [assumesField as]
        | none, none => scope
      let kind := row.kind
      match row.met with
      | some (tr, _) => writeTrace dir file tr
      | none =>
        if searches && pr.target.route pr.verdict == .search then left := left.push (v.name, t)
        else unwriteTrace dir file
      verdicts := verdicts.push (v.name, t, .explore kind)
      printLine (.explore kind.1) (common t ++ fields)
  let spent : ExploreSpent := ⟨states, transitions⟩
  return some { left := left.toList, out := ⟨unfinished.toList, verdicts.toList⟩, spent }

end Tazuna.Cli
