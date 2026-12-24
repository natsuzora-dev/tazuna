import Tazuna.Cli.Prove
import Tazuna.Cli.Target
import Tazuna.Explore.Run

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Trace Tazuna.Explore

section
variable {v : ServiceV T} [Runnable v]

/-- A run explore met a target by, whose steps all take place and whose inputs name only ids an earlier line of its
trace wrote, so its trace is written without a check; `Claim` holds of it. -/
structure Witness (v : ServiceV T) [Runnable v] (Claim : List (Input v) → Prop) where
  run : List (Input v)
  taken : TakenRun (State.init v) run
  known : knownRun [] (State.init v) run = true
  claim : Claim run

def Witness.trace {Claim : List (Input v) → Prop} (chk : Ir.Checked v) (m : Witness v Claim) : TraceFile :=
  traceOf chk m.run m.taken

theorem Witness.trace_reads {Claim : List (Input v) → Prop} (chk : Ir.Checked v) (hv : v.Equivariant)
    (m : Witness v Claim) :
    Reads v (State.init v) {} (m.trace chk).numbered ∧ Claim m.run :=
  ⟨traceOf_reads chk hv m.taken m.known, m.claim⟩

def Reaches (v : ServiceV T) [Runnable v] (g : BehaviorTarget) (xs : List (Input v)) : Prop :=
  ∃ ys x, xs = ys ++ [x] ∧ Smt.Hits v g x (step v (run v (State.init v) ys).1 x)

def Violates (deadline : DeadlineV T Nat v.data v.event) (xs : List (Input v)) : Prop :=
  deadline.Violated ((run v (State.init v) xs).2.map Stepped.moment)

/-- The run's last two steps take an input of the first kind, which the service accepts and which changes explore's
node (no chain of renamings relates the nodes before and after it), and then one of the second. -/
def TakesPair (v : ServiceV T) [Runnable v] (w : Written) (a b : InputKind) (xs : List (Input v)) : Prop :=
  ∃ ys x y, xs = ys ++ [x, y] ∧ inputKind v (run v (State.init v) ys).1 x = some a ∧
    (step v (run v (State.init v) ys).1 x).outcome = .accepted ∧ ChangesNode w ys x ∧
    inputKind v (step v (run v (State.init v) ys).1 x).state y = some b

/-- A run explore broke a fault target by: the steps of `ys` take place, `x`'s step faults by `f`, a fault the target
covers, and every input names only ids an earlier line wrote. -/
structure Broken (v : ServiceV T) [Runnable v] (g : FaultTarget) where
  ys : List (Input v)
  x : Input v
  f : Fault
  taken : TakenRun (State.init v) ys
  known : knownRun [] (State.init v) (ys ++ [x]) = true
  faults : (step v (run v (State.init v) ys).1 x).outcome = .halted (.fault f)
  covers : g.covers f = true

def Broken.trace {g : FaultTarget} (chk : Ir.Checked v) (m : Broken v g) : TraceFile :=
  faultTrace chk m.ys m.x m.taken m.faults

theorem Broken.trace_reads {g : FaultTarget} (chk : Ir.Checked v) (hv : v.Equivariant) (m : Broken v g) :
    TakenRun (State.init v) m.ys ∧ (step v (run v (State.init v) m.ys).1 m.x).outcome = .halted (.fault m.f) ∧
      g.covers m.f = true ∧
      FaultReads v m.f (State.init v) {} (m.trace chk).numbered :=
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
structure BfsRun (v : ServiceV T) [Runnable v] where
  w : Written
  sc : Tries T
  depth : Nat
  cap : Nat
  found : Found v
  eq : found = bfs v w sc depth cap
  /-- The initial state is within the written bounds, as check refuses a model otherwise. -/
  init : w.state (State.init v) = true
  /-- The service's kept functions make no id but by `fresh`, which `bfs` reads to show every key it tries
  a timer line on is one a trace can name. -/
  facts : IdFacts v

/-- The assumptions of the runs explore looked in where it found none, which its theorems take: each machine's timers
fire as written, and for a pair the run's last step takes place, which `pairUncovered_sound` reads. -/
def exploreAssumes (firing : List Assumed) (pair : Bool) : List Assumed :=
  if pair then .run .lastStepTaken :: firing else firing

namespace BfsRun

section
variable {v : ServiceV T} [Runnable v] (e : BfsRun v)

def Covers (len : Nat) : Prop := len ≤ e.found.coverage.depth ∨ e.found.coverage.stopped = .exhausted

theorem unreached_sound (chk : Ir.Checked v) (hv : v.Equivariant) {g : BehaviorTarget}
    (h : ∀ hit, (g, hit) ∉ e.found.classes) (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, e.Covers (ys.length + 1) →
      (∀ a ∈ exploreAssumes firing false, a.Holds (State.init v) (ys ++ [x])) →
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

theorem notBroken_sound (chk : Ir.Checked v) (hv : v.Equivariant) {g : FaultTarget}
    (h : ∀ p ∈ e.found.faults, g.covers p.1 = false) (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, e.Covers (ys.length + 1) →
      (∀ a ∈ exploreAssumes firing false, a.Holds (State.init v) (ys ++ [x])) →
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

theorem deadlineNotViolated_sound (chk : Ir.Checked v) (hv : v.Equivariant) {j : Nat}
    {deadline : DeadlineV T Nat v.data v.event} (hr : v.deadlines[j]? = some deadline)
    (h : ∀ hit, (j, hit) ∉ e.found.deadlines) (firing : List Assumed) :
    ∀ xs n, Tried e.w e.sc (Node.init v) xs n → e.Covers xs.length →
      (∀ a ∈ exploreAssumes firing false, a.Holds (State.init v) xs) →
      ¬ deadline.Violated ((run v (State.init v) xs).2.map Stepped.moment) := by
  obtain ⟨w, sc, depth, cap, found, rfl, h0, _⟩ := e
  intro xs n ht hcov _ hviol
  obtain ⟨hit, hh⟩ := explore_deadline_sound chk hv sc depth cap h0 ht hcov hr hviol
  exact h hit hh

theorem pairUncovered_sound (chk : Ir.Checked v) (hv : v.Equivariant) {a b : InputKind}
    (h : e.found.pairs.contains (a, b) = false) (firing : List Assumed) :
    ∀ ys n, Tried e.w e.sc (Node.init v) ys n → ∀ x ∈ inputsOf e.sc n, ∀ n', (move e.w n x).next = some n' →
      ∀ y ∈ inputsOf e.sc n', e.Covers (ys.length + 2) →
      (∀ as ∈ exploreAssumes firing true, as.Holds (State.init v) (ys ++ [x, y])) →
      inputKind v n.state x = some a → (step v n.state x).outcome = .accepted → ¬ Sim n n' →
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

def violated {j : Nat} {deadline : DeadlineV T Nat v.data v.event} (hr : v.deadlines[j]? = some deadline) (h : Hit v)
    (hm : (j, h) ∈ e.found.deadlines) : Witness v (Violates deadline) where
  run := h.run
  taken := by
    obtain ⟨n, hw, -, hj⟩ := bfs_deadlines e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact hw.taken_snoc (hw.broken hr hj).2
  known := by
    obtain ⟨n, hw, hx, -⟩ := bfs_deadlines e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact hw.known_snoc hx
  claim := by
    obtain ⟨n, hw, -, hj⟩ := bfs_deadlines e.facts e.depth e.cap _ (e.eq ▸ hm)
    exact (hw.broken hr hj).1

def pairCovered (chk : Ir.Checked v) (hv : v.Equivariant) {a b : InputKind} {s : NodeStep v}
    (hm : e.found.pairs.get? (a, b) = some s) : Witness v (TakesPair v e.w a b) :=
  let r := Found.pairRun e.facts e.w e.sc a b s.path s.input (bfs_pairs chk hv e.init (e.eq ▸ hm))
  ⟨r.ys ++ [r.x, r.y], r.taken, r.known, r.ys, r.x, r.y, rfl, r.first, r.accepted, r.changes, r.second⟩

theorem reached_trace (chk : Ir.Checked v) (hv : v.Equivariant) {g c : BehaviorTarget} {h : Hit v}
    (hm : (c, h) ∈ e.found.classes) (hg : g = c) :
    (∃ n, Tried e.w e.sc (Node.init v) h.path.reverse n ∧ h.input ∈ inputsOf e.sc n) ∧
      Reads v (State.init v) {}
        ((e.reached h c hm hg).trace chk).numbered ∧ Reaches v g h.run := by
  obtain ⟨n, hw, hx, -⟩ := bfs_classes e.facts e.depth e.cap _ (e.eq ▸ hm)
  exact ⟨⟨n, hw.tried, hx⟩, Witness.trace_reads chk hv (e.reached h c hm hg)⟩

theorem broken_trace (chk : Ir.Checked v) (hv : v.Equivariant) {g : FaultTarget} {f : Fault} {h : Hit v}
    (hm : (f, h) ∈ e.found.faults) (hc : g.covers f = true) :
    (∃ n, Tried e.w e.sc (Node.init v) h.path.reverse n ∧ h.input ∈ inputsOf e.sc n) ∧
      TakenRun (State.init v) h.path.reverse ∧
      (step v (run v (State.init v) h.path.reverse).1 h.input).outcome = .halted (.fault f) ∧ g.covers f = true ∧
      FaultReads v f (State.init v) {}
        ((e.broken h f hm hc).trace chk).numbered := by
  obtain ⟨n, hw, hx, -⟩ := bfs_faults e.facts e.depth e.cap _ (e.eq ▸ hm)
  exact ⟨⟨n, hw.tried, hx⟩, Broken.trace_reads chk hv (e.broken h f hm hc)⟩

theorem violated_trace (chk : Ir.Checked v) (hv : v.Equivariant) {j : Nat}
    {deadline : DeadlineV T Nat v.data v.event}
    (hr : v.deadlines[j]? = some deadline) {h : Hit v} (hm : (j, h) ∈ e.found.deadlines) :
    (∃ n, Tried e.w e.sc (Node.init v) h.path.reverse n ∧ h.input ∈ inputsOf e.sc n) ∧
      Reads v (State.init v) {}
        ((e.violated hr h hm).trace chk).numbered ∧ Violates deadline h.run := by
  obtain ⟨n, hw, hx, -⟩ := bfs_deadlines e.facts e.depth e.cap _ (e.eq ▸ hm)
  exact ⟨⟨n, hw.tried, hx⟩, Witness.trace_reads chk hv (e.violated hr h hm)⟩

theorem pairCovered_trace (chk : Ir.Checked v) (hv : v.Equivariant) {a b : InputKind} {s : NodeStep v}
    (hm : e.found.pairs.get? (a, b) = some s) :
    (∃ n, Tried e.w e.sc (Node.init v) s.path.reverse n ∧ s.input ∈ inputsOf e.sc n) ∧
      Reads v (State.init v) {}
        ((e.pairCovered chk hv hm).trace chk).numbered ∧ TakesPair v e.w a b (e.pairCovered chk hv hm).run := by
  obtain ⟨n, -, hw, hx, -⟩ := bfs_pairs chk hv e.init (e.eq ▸ hm)
  exact ⟨⟨n, hw.tried, hx⟩, Witness.trace_reads chk hv (e.pairCovered chk hv hm)⟩

end

end BfsRun

end Tazuna.Cli

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace Tazuna.Explore

def exploreCaps (name : String) (tries : Tries T) : LineOf.ExploreCaps :=
  let sc := tries.scope
  { model := name, maxDepth := sc.maxDepth, maxStates := sc.maxStates,
    advances := (sc.advances.mergeSort (· ≤ ·)).eraseDups }

def exploreCoverage {k : Kind} (v : ServiceV T) (tries : Tries T) (c : Coverage) (uses : List TimeUse) :
    FieldEl 4 4 k coverageShape :=
  LineOf.coverage ((kindValues tries v).filterMap fun (i, fs, ids) =>
      let fs := fs.filter (!·.empty)
      if fs.isEmpty && ids == 0 then none else some (i, fs, ids))
    c uses

structure ExploreSpent where
  states : Nat
  stepsRun : Nat

structure Explored (c : CheckedSpec T W) where
  services : List (ServiceTargets c)
  spent : ExploreSpent

def writeTrace (file : String) (tr : TraceFile) : IO Unit :=
  (Dir.generatedAt file).write (String.join (tr.wires.map (·.print ++ "\n")))

def unwriteTrace (file : String) : IO Unit :=
  (Dir.generatedAt file).remove

def tracePath (file : String) : String := linePath (Dir.WriteTarget.generated.root / file)

/-- What explore found of a target: a run its trace theorem reads, or none, with the facts its theorem turns into a
claim about every run explore covered. -/
inductive ExploreFound (Met : Type) (Unmet : Prop) where
  | met (m : Met) (steps : Nat)
  | unmet (h : Unmet)

def ExploreFound.later {Met : Type} {U : Prop} {t : Target} (l : ExploreFound Met U) (path : String)
    (trace : Met → TraceFile) (fault : Met → t.MetFault) (looked : LineOf.Looked) : Later t × Option TraceFile :=
  match l with
  | .met m steps => (.met .explore path steps (fault m), some (trace m))
  | .unmet _ => (.looked looked, none)

theorem explored_faults_targeted {c : CheckedSpec T W} (p : Proven c) {sr : ServiceTargets c} (hsr : sr ∈ p.services)
    (e : BfsRun sr.sv.v) : ∀ q ∈ e.found.faults, ∀ a ∈ q.1.atoms, ∃ t ∈ sr.targets, t.target = .fault a := by
  intro q hq a ha
  rw [e.eq] at hq
  obtain ⟨n, -, -, hf⟩ := bfs_faults e.facts _ _ q hq
  exact p.faults sr hsr a (faultTargets_cover_runnable n.state _ _ hf a ha)

/-- A task's own copy of the service: check's work on the same IR again. -/
def copyOf (c : CheckedRoot) (sv : CheckedService c.spec.checked) : Copy sv.v := fun _ =>
  match h : checkSpec c.ir c.root with
  | .ok s =>
    have hs : s = c.spec := Except.ok.inj (h.symm.trans c.checkSpec)
    match hv : s.checked.spec.services[sv.pos]? with
    | some v => ⟨⟨_, v, (s.checked.sound v (List.mem_of_getElem? hv)).runnable⟩, by
        subst hs
        obtain rfl : v = sv.v := Option.some.inj (hv.symm.trans sv.at_pos)
        rfl⟩
    | none => absurd hv (by subst hs; simp [sv.at_pos])
  | .error _ => absurd (h.symm.trans c.checkSpec) nofun

def exploreStage (r : Session) (p : Proven r.spec.checked) : CliM (Option (Explored r.spec.checked)) := do
  let cm := r.cm
  let name := r.name
  let c := r.spec.checked
  let mut services : Array (ServiceTargets c) := #[]
  let mut states := 0
  let mut stepsRun := 0
  for sr in p.services do
    let sv := sr.sv
    let runs := sr.targets
    let v := sv.v
    -- No file of a target the run judges is left from an earlier run: one is written only with its line.
    for pr in runs do
      unless pr.flow matches .omitted do unwriteTrace (traceFile v pr.target.exampleOf)
    -- explore covers every service `--only` keeps a target of, for its pairs of input kinds too.
    if r.opts.only.isSome && runs.all (·.flow matches .omitted) then
      services := services.push sr
      continue
    let sc := (cm.scope v sv.mem).1
    let tries := triesOf r.spec.load.rooted.root sc v
    let chk := c.checked v sv.mem
    have h0 : sv.L.written.state (State.init v) = true := by
      have := sv.init; simp only [initFits, Bool.and_eq_true] at this; exact this.2
    let e : BfsRun v := ⟨sv.L.written, tries, sc.maxDepth, sc.maxStates, _,
      bfsRun_eq chk sv.sound.equivariant (copyOf r.checked sv) r.opts.jobs sv.L.written tries sc.maxDepth sc.maxStates h0,
      h0, IdFacts.of chk sv.sound.equivariant⟩
    let found := e.found
    let cov := found.coverage
    states := states + cov.levels.sum
    stepsRun := stepsRun + cov.stepsRun
    let caps := exploreCaps name tries
    let firing := v.timerAssumptions
    let pairs : List (InputKind × InputKind × Option (TraceFile × Nat)) := (inputPairs v).map fun (a, b) =>
      match hm : e.found.pairs.get? (a, b) with
      | some _ => let m := e.pairCovered chk sv.sound.equivariant hm; (a, b, some (m.trace chk, m.run.length))
      | none => (a, b, none)
    let pairPath (a b : InputKind) : String := tracePath (traceFile v (.pair a b))
    for (a, b, met) in pairs do
      match met with
      | some (tr, _) => writeTrace (traceFile v (.pair a b)) tr
      | none => unwriteTrace (traceFile v (.pair a b))
    emit (LineOf.exploreCoverage v.name caps sv.b (exploreCoverage v tries cov (timeUses v)) cov.levels cov.stepsRun
      (pairs.filterMap fun (a, b, met) => met.map fun (_, steps) => (a, b, pairPath a b, steps))
      (pairs.filterMap fun (a, b, met) => if met.isNone then some (a, b) else none) (exploreAssumes firing true))
    let mut judged : Array (JudgedTarget v) := #[]
    for pr in runs do
      let ⟨⟨t, objects⟩, .toExplore p _, _⟩ := pr
        | do judged := judged.push pr; continue
      let file := traceFile v t.exampleOf
      let path := tracePath file
      let looked : LineOf.Looked := .explored caps (exploreAssumes firing false)
      let (later, met) : Later t × Option TraceFile := match t, objects with
        | .behavior g, _ =>
          let l : ExploreFound (Witness v (Reaches v g)) (∀ hit, (g, hit) ∉ e.found.classes) :=
            match hm : e.found.classes.find? (g == ·.1) with
            | some (c, h) => .met (e.reached h c (List.mem_of_find?_eq_some hm) (by simpa using List.find?_some hm))
                h.depth
            | none => .unmet fun hit hh => by simpa using List.find?_eq_none.1 hm _ hh
          l.later path (·.trace chk) (fun _ => ()) looked
        | .fault g, _ =>
          let l : ExploreFound (Broken v g) (∀ p ∈ e.found.faults, g.covers p.1 = false) :=
            match hm : e.found.faults.find? (g.covers ·.1) with
            | some (f, h) => .met (e.broken h f (List.mem_of_find?_eq_some hm) (by simpa using List.find?_some hm)) h.depth
            | none => .unmet fun p hp => by simpa using List.find?_eq_none.1 hm p hp
          l.later path (·.trace chk) (·.f) looked
        | .deadline _, ⟨j, _⟩ =>
          let l : ExploreFound (Witness v (Violates v.deadlines[j])) (∀ hit, (j.1, hit) ∉ e.found.deadlines) :=
            match hm : e.found.deadlines.lookup j.1 with
            | some h => .met (e.violated (List.getElem?_eq_getElem j.2) h (by
                obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 hm
                rw [he]; simp)) h.depth
            | none => .unmet fun hit hh => by simpa using List.lookup_eq_none_iff.1 hm _ hh
          l.later path (·.trace chk) (fun _ => ()) looked
      let flow : Flow r.program t := match met, r.stages with
        | none, .search => if h : t.route (some p.verdict) = .search then .toSearch p h later else .explored p later
        | _, _ => .explored p later
      judged := judged.push { toAimed := ⟨t, objects⟩, flow, testInput := met.map (file, ·) }
    services := services.push { sr with targets := judged.toList }
  return some { services := services.toList, spent := ⟨states, stepsRun⟩ }

end Tazuna.Cli
