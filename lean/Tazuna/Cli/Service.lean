import Tazuna.Cli.Output
import Tazuna.Cli.Assumes
import Tazuna.Smt.Bounds
import Tazuna.Cli.Target
import Tazuna.Smt.Reached
import Tazuna.Smt.Boundary
import Tazuna.Smt.Shows
import Tazuna.Trace.ReplayOk
import Tazuna.Trace.Verify


namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def noLeanValue : String := "holds a string with a surrogate code point, which no Lean string holds"

/-- What explore tries of the service in the scope `sc`. -/
def triesOf (root : T.Global (.fn [] Ty.spec)) (sc : ScopeV T Nat) (v : ServiceV T) : Explore.Tries T :=
  { scope := sc, named := T.namedIds root, spans := T.spans root, limits := Explore.kindLimits v }

/-- The scope's `advances` as a line prints them. -/
def advancesOf (sc : ScopeV T Nat) : List Int := (sc.advances.mergeSort (· ≤ ·)).eraseDups

/-- What the inputs of explore and generate try, per input kind that tries a value or an outside id. -/
def valuesTried (tries : Explore.Tries T) (v : ServiceV T) : List (InputKind × List Explore.FieldValues × Nat) :=
  (Explore.kindValues tries v).filterMap fun (i, fs, ids) =>
    let fs := fs.filter (!·.empty)
    if fs.isEmpty && ids == 0 then none else some (i, fs, ids)

structure CheckedService (c : CheckedSpec T W) where
  v : ServiceV T
  pos : Nat
  at_pos : c.spec.services[pos]? = some v
  /-- Holds the service's pending shapes and layout table. -/
  lf : LayoutFacts v
  b : BoundsV T Nat v.data
  L : Layout T
  L_eq : L = Layout.ofService lf (.ofBounds lf b)
  senv : ServiceEnv L v lf
  /-- The initial state is within the bounds and has an encoding at them: check refuses the model otherwise. -/
  init : initFits L lf = true
  /-- Whether every input the service takes fits the bounds (`inputsFit`), read by every verdict of the service. -/
  fits : Bool
  fits_eq : fits = inputsFit L lf

theorem CheckedService.mem {c : CheckedSpec T W} (s : CheckedService c) : s.v ∈ c.spec.services := List.mem_of_getElem? s.at_pos

theorem CheckedService.sound {c : CheckedSpec T W} (s : CheckedService c) : s.v.Sound := c.sound s.v s.mem

instance {c : CheckedSpec T W} (s : CheckedService c) : Runnable s.v := s.sound.runnable

theorem CheckedService.coded {c : CheckedSpec T W} (s : CheckedService c) : StateCoded s.L s.lf :=
  s.L_eq ▸ stateCoded_ofService s.sound.checked s.lf

theorem CheckedService.initHolds {c : CheckedSpec T W} (s : CheckedService c) :
    Step.invariants (Step.State.init s.v) = [] :=
  Step.invariants_init (c.checked s.v s.mem).initHolds

theorem CheckedService.callerStructureFree {c : CheckedSpec T W} (s : CheckedService c) :
    s.v.caller.isStructureFree T = true :=
  (c.checked s.v s.mem).callerStructureFree

section
def requesterText : RequesterShape T → String
  | .machine m .. => m
  | .reaction r => r

end

/-- The shortest prefix of `d`, at least 4 characters, that starts no digest of `others`: one character past the
longest prefix it shares with any of them. -/
def abbrevDigest (d : String) (others : List String) : String :=
  let shared (o : String) : Nat := ((d.toList.zip o.toList).takeWhile fun (a, b) => a == b).length
  String.ofList (d.toList.take (others.foldl (fun n o => max n (shared o + 1)) 4))

#guard abbrevDigest "abcdef" ["abcdxx", "axxxxx"] == "abcde"
#guard abbrevDigest "abcdef" ["xbcdef"] == "abcd"

def responseStep (I : T.code.SiteInfos) {ds : List (String × ExternalHandle)} {e : Ty} (shs : List (PendingShape T ds e))
    (k : Fin shs.length) : InputStep :=
  let base (sh : PendingShape T ds e) : String × String × String × String :=
    (sh.external, sh.name, requesterText sh.requester, (I.of sh.onResponse.2.site).label)
  let dig (sh : PendingShape T ds e) : String := (I.of sh.onResponse.2.site).digest
  let others := ((shs.filter fun o => base o == base shs[k]).map dig).filter (· != dig shs[k])
  let (x, n, r, p) := base shs[k]
  .response x n r p (if others.isEmpty then none else some (abbrevDigest (dig shs[k]) others))

/-- Prove asks none of a query, whose step changes no state. -/
def _root_.Tazuna.Ir.StepKind.step (I : T.code.SiteInfos) {v : ServiceV T} (lf : LayoutFacts v) : (k : StepKind v) → k.writes = true → InputStep
  | .command i, _ => .command (v.commands.get i).name
  | .response k, _ => responseStep I lf.shapes (lf.shapeAt k)
  | .event i, _ => .event (v.subscriptions.get i).declaredBy (v.subscriptions.get i).name
  | .clock, _ => .clock
  | .timer j _, _ => .timer (v.machines.get j).name

def _root_.Tazuna.Smt.Unencodable.text : Unencodable → String
  | .function t => s!"a function of type {Elab.showTy t} is picked by a value or read out of one, where the solver needs the code to fix it"
  | .equality t => s!"`==` on {Elab.showTy t}, which holds functions or a type variable"
  | .builtin n => s!"the built-in {n} builds a structure value, which the solver has no value for"
  | .requestClosure => "a function that returns requests is built as a value, which the solver has no value for"
  | .unsortable t => s!"a value of {Elab.showTy t} holds a structure value or a type variable, which the solver has no value for"
  | .slots t => s!"a value of {Elab.showTy t} the spec writes holds more items than the scope's bounds give"

def foundTrace {v : ServiceV T} [Runnable v]
    (chk : Ir.Checked v) (xs : List (Input v)) : Except String TraceFile :=
  if hnf : TakenRun (State.init v) xs then
    if knownRun [] (State.init v) xs then .ok (traceOf chk xs hnf)
    else .error "carries an id no earlier out line showed"
  else
    match (run v (State.init v) xs).2.zipIdx.find? (!·.1.outcome.taken) with
    | some (r, k) => .error s!"{r.outcome.summary} at step {k + 1}"
    | none => .error "does not take every step"

theorem foundTrace_reads {v : ServiceV T} [Runnable v]
    {chk : Ir.Checked v} (hv : v.Equivariant) {xs : List (Input v)} {tr : TraceFile}
    (h : foundTrace chk xs = .ok tr) : Reads v (State.init v) {} tr.numbered := by
  unfold foundTrace at h
  split at h
  · rename_i hnf
    split at h
    · rename_i hkn
      cases h
      exact traceOf_reads chk hv hnf hkn
    · cases h
  · split at h <;> cases h

theorem foundTrace_service {v : ServiceV T} [Runnable v] {chk : Ir.Checked v} {xs : List (Input v)} {tr : TraceFile}
    (h : foundTrace chk xs = .ok tr) : tr.service = v.name := by
  unfold foundTrace at h
  split at h
  · split at h <;> cases h
    rfl
  · split at h <;> cases h

/-- A path as a line prints it: its components joined by `/`, so a line names a file alike on every platform
(`System.FilePath` joins and walks with `\` on Windows). -/
def linePath (p : System.FilePath) : String :=
  "/".intercalate p.components

section
variable (v : ServiceV T) (g : BehaviorTarget)

/-- Whether the last step of the run on `xs` from the initial state shows a class the target aims at, by running the
run in Lean. A written trace rests on this replay (`reach_trace`), not on the solver's model: `modelOf` reads
`(div a 0)`, `(mod a 0)`, a declared function and a selector on a value of another constructor as fixed defaults,
where z3 picks its own values. -/
def lastHits [Runnable v] (xs : List (Input v)) : Bool :=
  match xs.getLast? with
  | some x => (classes v x (step v (run v (State.init v) xs.dropLast).1 x)).contains g
  | none => false

def reachTrace [Runnable v] (chk : Checked v) (xs : List (Input v)) :
    Except String TraceFile := do
  let tr ← foundTrace chk xs
  if lastHits v g xs then .ok tr else .error "misses the target"

theorem reach_trace [Runnable v] {chk : Checked v} (hv : v.Equivariant)
    {xs : List (Input v)} {tr : TraceFile} (h : reachTrace v g chk xs = .ok tr) :
    Reads v (State.init v) {} tr.numbered ∧
      ∃ ys x, xs = ys ++ [x] ∧ Hits v g x (step v (run v (State.init v) ys).1 x) := by
  simp only [reachTrace, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i tr' htr
    split at h
    · rename_i hit
      cases h
      refine ⟨foundTrace_reads hv htr, ?_⟩
      unfold lastHits at hit
      split at hit
      · rename_i x hx
        obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hx
        refine ⟨ys, x, rfl, ?_⟩
        simp only [List.dropLast_concat, List.contains_iff_mem] at hit
        exact ⟨g, hit, rfl⟩
      · cases hit
    · cases h

end

section
variable {v : ServiceV T} (chk : Ir.Checked v)

/-- The run on `ys` and then `x` as a trace, where `x`'s step faults: the lines of `ys`, then `x`'s line. It rests on
a theorem (`faultTrace_reads`), not on replaying the trace: the run that writes the trace binds its names to the ids,
which a replay would have to search for. -/
def faultTrace [Runnable v] (ys : List (Input v)) (x : Input v) (hnf : TakenRun (State.init v) ys) {f : Fault}
    (ho : (step v (run v (State.init v) ys).1 x).outcome = .halted (.fault f)) : TraceFile :=
  let w := runOf chk { state := State.init v } init_inv ys hnf
  ⟨v.name, w.lines ++ [(w.inLine chk (runOf_inv chk _ _ _ hnf) x fun h => by
    rw [runOf_state] at h; exact nomatch ho.symm.trans h).line]⟩

theorem faultTrace_reads [Runnable v] (hv : v.Equivariant) {ys : List (Input v)} {x : Input v} {hnf : TakenRun (State.init v) ys}
    {f : Fault} {ho : (step v (run v (State.init v) ys).1 x).outcome = .halted (.fault f)}
    (hkn : knownRun [] (State.init v) (ys ++ [x]) = true) :
    FaultReads v f (State.init v) {}
      (faultTrace chk ys x hnf ho).numbered := by
  have hsim : Sim ({ state := State.init v } : Recording v) (State.init v) [] :=
    ⟨⟨PartialBinding.ok_empty, .nil, .nil, rfl⟩, init_same chk.dataComparable, init_inv, by simp [State.init], nofun, init_inv⟩
  have ho' : (step v (runOf chk { state := State.init v } hsim.inv ys hnf).state x).outcome = .halted (.fault f) := by
    rw [runOf_state]; exact ho
  obtain ⟨L, hL, -, hreads⟩ := run_faults chk hv x ys _ _ [] hsim hkn hnf ho'
  simp only [List.nil_append] at hL
  have := hreads 0
  rw [← hL] at this
  exact this

variable (g : FaultTarget)

/-- The run on `xs` as a trace, where its last step faults by a fault the target covers. -/
def breakTrace [Runnable v] (xs : List (Input v)) : Except String (TraceFile × Fault) :=
  match xs.getLast? with
  | none => .error "is empty"
  | some x =>
    if hnf : TakenRun (State.init v) xs.dropLast then
      match ho : (step v (run v (State.init v) xs.dropLast).1 x).outcome with
      | .halted (.fault f) =>
        if !g.covers f then .error s!"faults by {(Halt.fault (T := T) f).summary}, which the target does not name"
        else if !knownRun [] (State.init v) xs then .error "carries an id no earlier out line showed"
        else .ok (faultTrace chk xs.dropLast x hnf ho, f)
      | _ => .error "does not fault at its last step"
    else .error "does not take a step before its last"

theorem break_trace [Runnable v] (hv : v.Equivariant) {xs : List (Input v)} {tr : TraceFile} {f : Fault}
    (h : breakTrace chk g xs = .ok (tr, f)) :
    ∃ ys x, xs = ys ++ [x] ∧ TakenRun (State.init v) ys ∧
      (step v (run v (State.init v) ys).1 x).outcome = .halted (.fault f) ∧ g.covers f = true ∧
      FaultReads v f (State.init v) {} tr.numbered := by
  unfold breakTrace at h
  split at h
  · cases h
  rename_i x hx
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hx
  split at h
  · rename_i hnf
    split at h
    · rename_i f0 ho
      split at h
      · cases h
      split at h
      · cases h
      rename_i hcov hkn
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hcov hkn
      cases h
      refine ⟨(ys ++ [x]).dropLast, x, by simp, hnf, ho, hcov, faultTrace_reads chk hv ?_⟩
      simpa only [List.dropLast_concat] using hkn
    · cases h
  · cases h

end

section
variable {v : ServiceV T} (chk : Ir.Checked v) (deadline : DeadlineV T Nat v.data v.event)

/-- The run on `xs` as a trace, where it leaves a trigger of the deadline waiting past its time. -/
def lateTrace [Runnable v] (xs : List (Input v)) : Except String TraceFile := do
  let tr ← foundTrace chk xs
  if deadline.violatedBy (State.init v) xs then .ok tr else .error "meets the deadline"

theorem late_trace [Runnable v] {chk : Ir.Checked v} {deadline : DeadlineV T Nat v.data v.event} (hv : v.Equivariant)
    {xs : List (Input v)} {tr : TraceFile} (h : lateTrace chk deadline xs = .ok tr) :
    Reads v (State.init v) {} tr.numbered ∧ deadline.Violated ((run v (State.init v) xs).2.map Stepped.moment) := by
  simp only [lateTrace, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i htr
    split at h
    · rename_i hl
      cases h
      exact ⟨foundTrace_reads hv htr, (deadline.violated_iff _).1 hl⟩
    · cases h

end

end Tazuna.Cli
