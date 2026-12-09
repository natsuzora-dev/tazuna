import Tazuna.Cli.Prove
import Tazuna.Cli.Target
import Tazuna.Explore.Witness

namespace Tazuna.Cli

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Trace Tazuna.Explore

section
variable {P : List AnySite} {v : ServiceV} [Runnable v]

/-- A run explore met a target by, whose steps all take place and whose inputs name only ids an earlier line of its
trace wrote, so its trace is written without a check; `Claim` holds of it. -/
structure Witness (v : ServiceV) [Runnable v] (Claim : List (Input v) → Prop) where
  run : List (Input v)
  taken : TakenRun (State.init v) run
  known : knownRun [] (State.init v) run = true
  claim : Claim run

def Witness.trace {Claim : List (Input v) → Prop} (chk : Ir.Checked P v) (m : Witness v Claim) : TraceFile :=
  traceOf chk m.run m.taken

/-- What an explore line that met its target claims of its trace: read with the names its lines show, it replays
the run, and the claim holds of the run. -/
theorem Witness.trace_reads {Claim : List (Input v) → Prop} (chk : Ir.Checked P v) (hv : v.Equivariant)
    (m : Witness v Claim) :
    Reads v { State.init v with now := origin (m.trace chk).numbered } {} (m.trace chk).numbered ∧ Claim m.run :=
  ⟨traceOf_reads chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ m.taken m.known, m.claim⟩

/-- The run's last step shows a class the target aims at. -/
def Reaches (v : ServiceV) [Runnable v] (g : BehaviorTarget) (xs : List (Input v)) : Prop :=
  ∃ ys x, xs = ys ++ [x] ∧ Smt.Hits v g x (step v (run v (State.init v) ys).1 x)

/-- The run violates the response. -/
def Violates (resp : ResponseV v.records v.event) (xs : List (Input v)) : Prop :=
  resp.Violated ((run v (State.init v) xs).2.map Result.moment)

/-- The run's last two steps take an input of the first kind, which the service accepts and which changes explore's
node (no chain of renamings relates the nodes before and after it), and then one of the second. -/
def TakesPair (v : ServiceV) [Runnable v] (P : List AnySite) (w : Written) (a b : InputKind) (xs : List (Input v)) : Prop :=
  ∃ ys x y, xs = ys ++ [x, y] ∧ inputKind v (run v (State.init v) ys).1 x = some a ∧
    (step v (run v (State.init v) ys).1 x).outcome = .accepted ∧ ChangesNode P w ys x ∧
    inputKind v (step v (run v (State.init v) ys).1 x).state y = some b

/-- A run explore broke a fault target by: the steps of `ys` take place, `x`'s step faults by `f`, a fault the target
covers, and every input names only ids an earlier line wrote. -/
structure Broken (v : ServiceV) [Runnable v] (g : FaultTarget) where
  ys : List (Input v)
  x : Input v
  f : Fault
  taken : TakenRun (State.init v) ys
  known : knownRun [] (State.init v) (ys ++ [x]) = true
  faults : (step v (run v (State.init v) ys).1 x).outcome = .halted (.fault f)
  covers : g.covers f = true

def Broken.trace {g : FaultTarget} (chk : Ir.Checked P v) (m : Broken v g) : TraceFile :=
  faultTrace chk m.ys m.x m.taken m.faults

/-- What an explore line that broke a fault target claims of its trace: read with the names its lines show, each line
before the last takes place and the last faults by a fault the target covers. -/
theorem Broken.trace_reads {g : FaultTarget} (chk : Ir.Checked P v) (hv : v.Equivariant) (m : Broken v g) :
    TakenRun (State.init v) m.ys ∧ (step v (run v (State.init v) m.ys).1 m.x).outcome = .halted (.fault m.f) ∧
      g.covers m.f = true ∧
      FaultReads v m.f { State.init v with now := origin (m.trace chk).numbered } {} (m.trace chk).numbered :=
  ⟨m.taken, m.faults, m.covers, faultTrace_reads chk hv m.known⟩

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
structure BfsRun (v : ServiceV) [Runnable v] where
  w : Written
  sc : Tries
  depth : Nat
  cap : Nat
  found : Found v
  eq : found = bfs v w sc depth cap
  /-- The initial state is within the written bounds, as check refuses a model otherwise. -/
  init : w.state (State.init v) = true
  /-- The service's kept functions make no id but from a fresh source, which `bfs` reads to show every key it tries
  a timer line on is one a trace can name. -/
  facts : IdFacts v

/-- The assumptions an explore line on what no covered run reaches or breaks prints, and its theorem takes: each
machine's timers fire as written, and on a pair the run's last step takes place, which `explore_pairs_sound` reads. -/
def exploreAssumes (firing : List Assumed) : ExploreKind → List Assumed
  | .pairUnreached => .run .lastStepTaken :: firing
  | .reached | .unreached | .violated | .notViolated | .pairReached | .inconclusive | .coverage => firing

namespace BfsRun

section
variable {P : List AnySite} {v : ServiceV} [Runnable v] (e : BfsRun v)

/-- A run of `len` inputs is one the coverage covers: of at most its depth of inputs, or of any length where it stopped
`exhausted`. -/
def Covers (len : Nat) : Prop := len ≤ e.found.coverage.depth ∨ e.found.coverage.stopped = .exhausted

/-- What an `Explore.unreached` line claims: no run explore covered from the initial state, of the runs it tries on
which the line's `assumes` hold, shows the target's class at its last step. -/
theorem unreached_sound (chk : Ir.Checked P v) (hv : v.Equivariant) {g : BehaviorTarget}
    (h : ∀ hit, (g, hit) ∉ e.found.classes) (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, e.Covers (ys.length + 1) →
      (∀ a ∈ exploreAssumes firing .unreached, a.Holds (State.init v) (ys ++ [x])) →
      ¬ Smt.Hits v g x (step v (run v (State.init v) ys).1 x) := by
  obtain ⟨w, sc, depth, cap, found, rfl, h0, _⟩ := e
  intro ys n ht x hx hcov _ ⟨c, hc, hgc⟩
  dsimp only [Covers] at *
  have hr := ht.reach (.init h0)
  rw [Nat.zero_add] at hr
  have hs : n.state = (run v (State.init v) ys).1 := ht.state
  rw [← hs] at hc
  obtain ⟨hit, hh⟩ := (explore_sound chk hv sc depth cap hr (hcov.imp_left fun h => by omega) hx).1 c hc
  exact h hit (hgc ▸ hh)

/-- What an `Explore.notViolated` line on a fault target claims: no run explore covered from the initial state, of the
runs it tries on which the line's `assumes` hold, faults at its last step by a fault the target covers. -/
theorem notBroken_sound (chk : Ir.Checked P v) (hv : v.Equivariant) {g : FaultTarget}
    (h : ∀ p ∈ e.found.faults, g.covers p.1 = false) (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, e.Covers (ys.length + 1) →
      (∀ a ∈ exploreAssumes firing .notViolated, a.Holds (State.init v) (ys ++ [x])) →
      ∀ f, (step v (run v (State.init v) ys).1 x).outcome = .halted (.fault f) → g.covers f = false := by
  obtain ⟨w, sc, depth, cap, found, rfl, h0, _⟩ := e
  intro ys n ht x hx hcov _ f hf
  dsimp only [Covers] at *
  have hr := ht.reach (.init h0)
  rw [Nat.zero_add] at hr
  have hs : n.state = (run v (State.init v) ys).1 := ht.state
  rw [← hs] at hf
  obtain ⟨hit, hh⟩ := (explore_sound chk hv sc depth cap hr (hcov.imp_left fun h => by omega) hx).2 f hf
  exact h _ hh

/-- What an `Explore.notViolated` line on a response claims: no run explore covered from the initial state, of the
runs it tries on which the line's `assumes` hold, violates the response. -/
theorem respNotViolated_sound (chk : Ir.Checked P v) (hv : v.Equivariant) {j : Nat}
    {resp : ResponseV v.records v.event} (hr : v.responses[j]? = some resp)
    (h : ∀ hit, (j, hit) ∉ e.found.responses) (firing : List Assumed) :
    ∀ xs n, Tried e.w e.sc (Node.init v) xs n → e.Covers xs.length →
      (∀ a ∈ exploreAssumes firing .notViolated, a.Holds (State.init v) xs) →
      ¬ resp.Violated ((run v (State.init v) xs).2.map Result.moment) := by
  obtain ⟨w, sc, depth, cap, found, rfl, h0, _⟩ := e
  intro xs n ht hcov _ hviol
  obtain ⟨hit, hh⟩ := explore_response_sound chk hv sc depth cap h0 ht hcov hr hviol
  exact h hit hh

/-- What an `Explore.pairUnreached` line claims: no run explore covered from the initial state, of the runs it tries on
which the line's `assumes` hold, takes an input of the pair's first kind, which the service accepts and which changes
its state (no renaming relates the nodes before and after it), and right after it one of the second kind. -/
theorem pairUnreached_sound (chk : Ir.Checked P v) (hv : v.Equivariant) {a b : InputKind}
    (h : e.found.pairs.contains (a, b) = false) (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, ∀ n', (move e.w n x).next = some n' →
      ∀ y ∈ inputsOf e.sc n', e.Covers (ys.length + 2) →
      (∀ as ∈ exploreAssumes firing .pairUnreached, as.Holds (State.init v) (ys ++ [x, y])) →
      inputKind v n.state x = some a → (step v n.state x).outcome = .accepted → ¬ Sim P n n' →
      inputKind v n'.state y ≠ some b := by
  obtain ⟨w, sc, depth, cap, found, rfl, h0, _⟩ := e
  intro ys n ht x hx n' hn y hy hcov has ha hacc hch hb
  dsimp only [Covers] at *
  have hr := ht.reach (.init h0)
  rw [Nat.zero_add] at hr
  have hs : n.state = (run v (State.init v) ys).1 := ht.state
  have htk' := has (.run .lastStepTaken) (by simp [exploreAssumes]) (ys ++ [x]) y (by simp)
  rw [run_snoc] at htk'
  rw [← hs, ← move_next_state hn] at htk'
  have := explore_pairs_sound chk hv sc depth cap hr (hcov.imp_left fun h => by omega) hx ha hacc hn hch hy hb htk'
  rw [h] at this
  cases this

/-- The run of a hit explore met a behavior target by. -/
def reached {g : BehaviorTarget} (h : Hit v) (c : BehaviorTarget) (hm : (c, h) ∈ e.found.classes) (hg : g = c) :
    Witness v (Reaches v g) where
  run := h.run
  taken := by
    obtain ⟨n, hw, -, hc⟩ := bfs_classes e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact hw.taken_snoc (classes_taken hc)
  known := by
    obtain ⟨n, hw, hx, -⟩ := bfs_classes e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact hw.known_snoc hx
  claim := by
    obtain ⟨n, hw, -, hc⟩ := bfs_classes e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact ⟨h.path.reverse, h.input, rfl, c, by rw [← hw.state]; exact hc, hg⟩

/-- The run of a hit explore broke a fault target by. -/
def broken {g : FaultTarget} (h : Hit v) (f : Fault) (hm : (f, h) ∈ e.found.faults) (hc : g.covers f = true) :
    Broken v g where
  ys := h.path.reverse
  x := h.input
  f := f
  taken := by
    obtain ⟨n, hw, -, -⟩ := bfs_faults e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact hw.taken
  known := by
    obtain ⟨n, hw, hx, -⟩ := bfs_faults e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact hw.known_snoc hx
  faults := by
    obtain ⟨n, hw, -, hf⟩ := bfs_faults e.facts e.depth e.cap _ (e.eq ▸ hm)
    rw [← hw.state]; exact hf
  covers := hc

/-- The run of a hit explore broke a response by. -/
def violated {j : Nat} {resp : ResponseV v.records v.event} (hr : v.responses[j]? = some resp) (h : Hit v)
    (hm : (j, h) ∈ e.found.responses) : Witness v (Violates resp) where
  run := h.run
  taken := by
    obtain ⟨n, hw, -, hj⟩ := bfs_responses e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact hw.taken_snoc (hw.broken hr hj).2
  known := by
    obtain ⟨n, hw, hx, -⟩ := bfs_responses e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact hw.known_snoc hx
  claim := by
    obtain ⟨n, hw, -, hj⟩ := bfs_responses e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact (hw.broken hr hj).1

/-- The run of a pair explore found. -/
def pairReached (chk : Ir.Checked P v) (hv : v.Equivariant) {a b : InputKind} {i : Nat} {path : List (Input v)}
    {x : Input v} (hm : e.found.pairs.get? (a, b) = some (i, path, x)) : Witness v (TakesPair v P e.w a b) :=
  let r := Found.pairRun P e.facts e.w e.sc a b path x (bfs_pairs chk hv e.init (e.eq ▸ hm))
  ⟨r.ys ++ [r.x, r.y], r.taken, r.known, r.ys, r.x, r.y, rfl, r.first, r.accepted, r.changes, r.second⟩

/-- What an `Explore.reached` line claims of the class explore met: explore tried the run's inputs, its trace, read
with the names its lines show, replays the run, and the run's last step shows the target's class. -/
theorem reached_trace (chk : Ir.Checked P v) (hv : v.Equivariant) {g c : BehaviorTarget} {h : Hit v}
    (hm : (c, h) ∈ e.found.classes) (hg : g = c) :
    (∃ n, Tried e.w e.sc (Node.init v) h.path.reverse n ∧ h.input ∈ inputsOf e.sc n) ∧
      Reads v { State.init v with now := origin ((e.reached h c hm hg).trace chk).numbered } {}
        ((e.reached h c hm hg).trace chk).numbered ∧ Reaches v g h.run := by
  obtain ⟨n, hw, hx, -⟩ := bfs_classes e.facts e.depth e.cap _ (e.eq ▸ hm)
  exact ⟨⟨n, hw.tried, hx⟩, Witness.trace_reads chk hv (e.reached h c hm hg)⟩

/-- What an `Explore.violated` line on a fault target claims of the fault explore met: explore tried the run's inputs,
each step before the last takes place, the last faults by a fault the target covers, and the trace, read with the
names its lines show, says so. -/
theorem broken_trace (chk : Ir.Checked P v) (hv : v.Equivariant) {g : FaultTarget} {f : Fault} {h : Hit v}
    (hm : (f, h) ∈ e.found.faults) (hc : g.covers f = true) :
    (∃ n, Tried e.w e.sc (Node.init v) h.path.reverse n ∧ h.input ∈ inputsOf e.sc n) ∧
      TakenRun (State.init v) h.path.reverse ∧
      (step v (run v (State.init v) h.path.reverse).1 h.input).outcome = .halted (.fault f) ∧ g.covers f = true ∧
      FaultReads v f { State.init v with now := origin ((e.broken h f hm hc).trace chk).numbered } {}
        ((e.broken h f hm hc).trace chk).numbered := by
  obtain ⟨n, hw, hx, -⟩ := bfs_faults e.facts e.depth e.cap _ (e.eq ▸ hm)
  exact ⟨⟨n, hw.tried, hx⟩, Broken.trace_reads chk hv (e.broken h f hm hc)⟩

/-- What an `Explore.violated` line on a response claims of the run explore found breaking it: explore tried the run's
inputs, its trace, read with the names its lines show, replays the run, and the run violates the response. -/
theorem violated_trace (chk : Ir.Checked P v) (hv : v.Equivariant) {j : Nat} {resp : ResponseV v.records v.event}
    (hr : v.responses[j]? = some resp) {h : Hit v} (hm : (j, h) ∈ e.found.responses) :
    (∃ n, Tried e.w e.sc (Node.init v) h.path.reverse n ∧ h.input ∈ inputsOf e.sc n) ∧
      Reads v { State.init v with now := origin ((e.violated hr h hm).trace chk).numbered } {}
        ((e.violated hr h hm).trace chk).numbered ∧ Violates resp h.run := by
  obtain ⟨n, hw, hx, -⟩ := bfs_responses e.facts e.depth e.cap _ (e.eq ▸ hm)
  exact ⟨⟨n, hw.tried, hx⟩, Witness.trace_reads chk hv (e.violated hr h hm)⟩

/-- What an `Explore.pairReached` line claims of the pair explore found: explore tried the run's inputs up to the
pair's first, its trace, read with the names its lines show, replays the run, and its last two steps take the pair,
the first moving explore to a node that no chain of renamings of ids, wire ids and instants relates to the one before
(`ChangesNode`). -/
theorem pairReached_trace (chk : Ir.Checked P v) (hv : v.Equivariant) {a b : InputKind} {i : Nat}
    {path : List (Input v)} {x : Input v} (hm : e.found.pairs.get? (a, b) = some (i, path, x)) :
    (∃ n, Tried e.w e.sc (Node.init v) path.reverse n ∧ x ∈ inputsOf e.sc n) ∧
      Reads v { State.init v with now := origin ((e.pairReached chk hv hm).trace chk).numbered } {}
        ((e.pairReached chk hv hm).trace chk).numbered ∧ TakesPair v P e.w a b (e.pairReached chk hv hm).run := by
  obtain ⟨n, -, hw, hx, -⟩ := bfs_pairs chk hv e.init (e.eq ▸ hm)
  exact ⟨⟨n, hw.tried, hx⟩, Witness.trace_reads chk hv (e.pairReached chk hv hm)⟩

end

end BfsRun

end Tazuna.Cli

namespace Tazuna.Cli

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace Tazuna.Explore

def exploreCaps (name : String) (tries : Tries) : LineOf.ExploreCaps :=
  let sc := tries.scope
  { model := name, exploreDepth := sc.exploreDepth, exploreStates := sc.exploreStates, itemsAtMost := sc.itemsAtMost,
    waits := (sc.waits.mergeSort (· ≤ ·)).eraseDups }

def exploreCoverage {k : Kind} (v : ServiceV) (tries : Tries) (c : Coverage) (uses : List TimeUse) :
    FieldEl 4 4 k coverageShape :=
  LineOf.coverage ((kindValues tries v).filterMap fun (i, fs, ids) =>
      let fs := fs.filter (!·.empty)
      if fs.isEmpty && ids == 0 then none else some (i, fs, ids))
    ((untried tries v).map fun (i, fs) => (i, fs.map fun (path, l) => (path, l.name))) c uses

structure ExploreSpent where
  states : Nat
  transitions : Nat

structure Explored (c : CheckedSpec) where
  services : List (ServiceRun c)
  spent : ExploreSpent

def writeTrace (dir file : String) (tr : TraceFile) : IO Unit :=
  ((Dir.Tree.testInputs dir).at file).write (String.join (tr.wires.map (·.print ++ "\n")))

def unwriteTrace (dir file : String) : IO Unit :=
  ((Dir.Tree.testInputs dir).at file).remove

/-- explore's line on a target: met with the run its trace theorem reads, unmet with the facts its theorem turns into a
claim about every run explore covered, or inconclusive with neither. -/
inductive TargetLine (Met : Type) (Unmet : Prop) where
  | met (m : Met) (steps : Nat)
  | unmet (h : Unmet)
  | inconclusive

/-- The unmet line from the absence its theorem reads, where explore judges the service: else inconclusive, since a run
explore never tried may reach or break the target. -/
def TargetLine.unmetOr {v : ServiceV} [Runnable v] {Met : Type} {A : Prop} (e : BfsRun v) (a : A) : TargetLine Met A :=
  if judgesUnmet e.sc v then .unmet a else .inconclusive

/-- A target's line as explore prints it: a met one's trace, inputs and, for a fault target, the fault its run ends in;
or the verdict of an unmet or inconclusive one, with an unmet one's assumptions. -/
inductive Row (t : Target) where
  | met (trace : TraceFile) (steps : Nat) (fault : t.MetFault)
  | unmet (verdict : LineOf.ExploreUnmet) (assumes : List Assumed)

def TargetLine.row {Met : Type} {U : Prop} {t : Target} (l : TargetLine Met U) (unmet : LineOf.ExploreUnmet)
    (trace : Met → TraceFile) (fault : Met → t.MetFault) (firing : List Assumed) : Row t :=
  match l with
  | .met m steps => .met (trace m) steps (fault m)
  | .unmet _ => .unmet unmet (exploreAssumes firing unmet.kind)
  | .inconclusive => .unmet .inconclusive []

/-- Every fault explore meets breaks only targets prove gave the service: a step's fault breaks only targets of
`faultTargetsOf` (`faultTargets_cover_runnable`), and prove gives each of those a target. Which of them gets a line
is `--only`'s choice; none of them is missing from the service's targets. -/
theorem explored_faults_targeted {c : CheckedSpec} (p : Proven c) {sr : ServiceRun c} (hsr : sr ∈ p.services)
    (e : BfsRun sr.sv.v) : ∀ q ∈ e.found.faults, ∀ a ∈ q.1.atoms, ∃ t ∈ sr.targets, t.target = .fault a := by
  intro q hq a ha
  rw [e.eq] at hq
  obtain ⟨n, -, -, hf⟩ := bfs_faults e.facts _ _ q hq
  exact p.faults sr hsr a (faultTargets_cover_runnable n.state _ _ hf a ha)

def exploreStage (r : Run) (dir : String) (p : Proven r.cm.checked) : CliM (Option (Explored r.cm.checked)) := do
  let cm := r.cm
  let name := r.name
  let c := cm.checked
  let mut services : Array (ServiceRun c) := #[]
  let mut states := 0
  let mut transitions := 0
  for ⟨sv, runs⟩ in p.services do
    let v := sv.v
    for pr in runs do
      if pr.flow matches .settled .. then unwriteTrace dir (traceFile v.name pr.target)
    if !runs.any (·.flow matches .toExplore _) then
      services := services.push ⟨sv, runs⟩
      continue
    let sc := cm.scope v sv.mem
    let tries : Tries :=
      { scope := sc, named := c.program.defs.namedIds, spans := c.program.defs.spans, limits := kindLimits v }
    let e : BfsRun v := ⟨sv.L.written, tries, sc.exploreDepthNat, sc.exploreStatesNat, _, rfl,
      by have := sv.init; simp only [initFits, Bool.and_eq_true] at this; exact this.2,
      IdFacts.of (c.checked v sv.mem) (c.equivariant v sv.mem)⟩
    let found := e.found
    let cov := found.coverage
    states := states + cov.levels.sum
    transitions := transitions + cov.transitions
    let caps := exploreCaps name tries
    let uses := timeUses v
    let chk := c.checked v sv.mem
    emit (LineOf.exploreCoverage v.name caps sv.b (exploreCoverage v tries cov uses) cov.levels cov.transitions)
    let mut judged : Array (TargetRun v) := #[]
    for pr in runs do
      let ⟨⟨t, objects⟩, .toExplore prior⟩ := pr
        | do judged := judged.push pr; continue
      let aim := Aimed.aim ⟨t, objects⟩ (targetKey v.name t)
      have haim : aim.target = t := Aimed.aim_target ..
      let file := traceFile v.name t
      let row : Row t := match t, objects with
        | .behavior g, _ =>
          let l : TargetLine (Witness v (Reaches v g)) (∀ hit, (g, hit) ∉ e.found.classes) :=
            match hm : e.found.classes.find? (g == ·.1) with
            | some (c, h) => .met (e.reached h c (List.mem_of_find?_eq_some hm) (by simpa using List.find?_some hm))
                h.depth
            | none => .unmetOr e fun hit hh => by simpa using List.find?_eq_none.1 hm _ hh
          l.row .unreached (·.trace chk) (fun _ => ()) v.timerAssumptions
        | .fault g, _ =>
          let l : TargetLine (Broken v g) (∀ p ∈ e.found.faults, g.covers p.1 = false) :=
            match hm : e.found.faults.find? (g.covers ·.1) with
            | some (f, h) => .met (e.broken h f (List.mem_of_find?_eq_some hm) (by simpa using List.find?_some hm)) h.depth
            | none => .unmetOr e fun p hp => by simpa using List.find?_eq_none.1 hm p hp
          l.row .notViolated (·.trace chk) (·.f) v.timerAssumptions
        | .response _, ⟨j, _⟩ =>
          let l : TargetLine (Witness v (Violates v.responses[j])) (∀ hit, (j.1, hit) ∉ e.found.responses) :=
            match hm : e.found.responses.lookup j.1 with
            | some h => .met (e.violated (List.getElem?_eq_getElem j.2) h (by
                obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 hm
                rw [he]; simp)) h.depth
            | none => .unmetOr e fun hit hh => by simpa using List.lookup_eq_none_iff.1 hm _ hh
          l.row .notViolated (·.trace chk) (fun _ => ()) v.timerAssumptions
        | .pair a b, _ =>
          let l : TargetLine (Witness v (TakesPair v c.P e.w a b)) (e.found.pairs.contains (a, b) = false) :=
            match hm : e.found.pairs.get? (a, b) with
            | some (_, _, _) => let m := e.pairReached chk (c.equivariant v sv.mem) hm; .met m m.run.length
            | none => .unmetOr e (by
                rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hm]; rfl)
          l.row .pairUnreached (·.trace chk) (fun _ => ()) v.timerAssumptions
      let ⟨line, printed⟩ : (j : Judged) × LineOf j.verdict.kind := match row with
        | .met _ steps fault =>
          let ⟨k, l⟩ := LineOf.exploreMet aim (linePath (System.FilePath.mk dir / file)) steps (haim ▸ fault)
          ⟨⟨.explore k, {}⟩, l⟩
        | .unmet u as =>
          let ⟨k, l, rests⟩ := LineOf.exploreUnmet aim caps sv.b (fun _ => exploreCoverage v tries cov uses) as u
          ⟨⟨.explore k, rests⟩, l⟩
      let met := match row with
        | .met tr .. => some tr
        | .unmet .. => none
      -- A run explore met ends the target, and so does the last stage a command runs; else search judges it next.
      let flow : Flow t := match prior, met, r.stages with
        | .judged p _, none, .search =>
          if h : t.route (some p.verdict) = .search then .toSearch p h line else .explored prior line
        | _, _, _ => .explored prior line
      match met, flow with
      | some tr, _ => writeTrace dir file tr
      | none, .toSearch .. => pure ()
      | none, _ => unwriteTrace dir file
      emit printed
      judged := judged.push ⟨⟨t, objects⟩, flow⟩
    services := services.push ⟨sv, judged.toList⟩
  return some { services := services.toList, spent := ⟨states, transitions⟩ }

end Tazuna.Cli
