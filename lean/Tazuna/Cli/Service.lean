import Tazuna.Cli.Output
import Tazuna.Cli.Assumes
import Tazuna.Smt.Break
import Lean.Util.ShareCommon
import Tazuna.Smt.Bounds
import Tazuna.Cli.Target
import Tazuna.Smt.Reached
import Tazuna.Smt.Boundary
import Tazuna.Trace.ReplayOk
import Tazuna.Smt.SearchGoal
import Tazuna.Trace.Verify
import Tazuna.Smt.Encodes


namespace Tazuna.Cli

variable {T : Ir.TypeTable}

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def noLeanValue : String := "holds a string with a surrogate code point, which no Lean string holds"

/-- What explore tries of the service in the scope `sc`. -/
def triesOf (c : CheckedSpec T) (sc : ScopeV T Nat) (v : ServiceV T) : Explore.Tries T :=
  { scope := sc, named := c.program.defs.namedIds, spans := c.program.defs.spans, limits := Explore.kindLimits v }

/-- A checked service at a model's bounds, whose encodings all have terms. -/
structure CheckedService (c : CheckedSpec T) where
  v : ServiceV T
  /-- Its place among the spec's services, which names its questions in the answer cache whatever `--only` keeps. -/
  place : Nat
  mem : v ∈ c.spec.services
  b : BoundsV T Nat v.data
  /-- Built once with the service, as `L` is: it holds the service's pending shapes and layout table. -/
  lf : LayoutFacts v
  /-- Stored with the service so no question rebuilds it: rebuilding it per question dominated prove. -/
  L : Layout
  L_eq : L = Layout.ofService lf b
  senv : ServiceEnv L c.P v lf
  /-- Every encoding of the service that prove and search build has terms at its bounds, so no judging command meets
  a construct it cannot encode: check refuses the model otherwise (`encodes_of_gaps`). -/
  encodes : Encodes L c.P v senv (L_eq ▸ stateCoded_ofService c.program.defs (c.checked v mem) lf) b.maxSteps
  /-- The initial state is within the bounds and has an encoding at them: check refuses the model otherwise. -/
  init : initFits L lf = true
  /-- Whether every input the service takes fits the bounds (`inputsFit`), read by every verdict of the service. -/
  fits : Bool
  fits_eq : fits = inputsFit L lf

instance {c : CheckedSpec T} (sv : CheckedService c) : Runnable sv.v := c.runnable sv.mem

def serviceEnvOf {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {tys : TermTys v} {lf : LayoutFacts v}
    (h : ∃ senv, ServiceEnv.of L P v tys lf = .ok senv) : ServiceEnv L P v lf :=
  match e : ServiceEnv.of L P v tys lf with
  | .ok senv => senv
  | .error _ => False.elim (by obtain ⟨_, h⟩ := h; rw [e] at h; cases h)

theorem CheckedService.coded {c : CheckedSpec T} (s : CheckedService c) : StateCoded s.L s.lf :=
  s.L_eq ▸ stateCoded_ofService c.program.defs (c.checked s.v s.mem) s.lf

theorem CheckedService.initHolds {c : CheckedSpec T} (s : CheckedService c) :
    Step.invariants (Step.State.init s.v) = [] :=
  Step.invariants_init (c.checked s.v s.mem).initHolds

theorem CheckedService.callerStructureFree {c : CheckedSpec T} (s : CheckedService c) : s.v.caller.isStructureFree T = true :=
  (c.checked s.v s.mem).callerStructureFree

section
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

def requesterText : {ks : List Ty} → RequesterShape ks → String
  | _, .machine m _ => m
  | _, .reaction r => r

/-- The step a symbolic input is, with `an` naming each response shape: none for a query or an unmatched response, which
prove never asks about (`step?_of_proveInputs`). -/
def _root_.Tazuna.Smt.SymInput.step? {L : Layout} (an : Fin lf.shapes.length → InputStep) :
    SymInput L v lf n → Option InputStep
  | .command i .. => some (.command (v.commands.get i).name)
  | .query .. | .unmatched .. => none
  | .response k .. => some (an k)
  | .event i _ => some (.event (v.subscriptions.get i).declaredBy (v.subscriptions.get i).name)
  | .clock _ => some .clock
  | .timer j _ => some (.timer (v.machines.get j).name)

/-- How a line's text names a symbolic input: by its step, or, for a query, which only search's run takes, by its input
kind. -/
def _root_.Tazuna.Smt.SymInput.text {L : Layout} (an : Fin lf.shapes.length → InputStep)
    (inp : SymInput L v lf n) : String :=
  match inp.step? an, inp with
  | some s, _ => s.text
  | none, .query i .. => (InputKind.query (v.queries.get i).name none).text
  | none, _ => "unmatched response"

theorem step?_of_proveInputs {L : Layout} {an : Fin lf.shapes.length → InputStep}
    {b : Nat} {inp : SymInput L v lf n} (h : inp ∈ proveInputs v lf n b) : (inp.step? an).isSome := by
  rcases mem_proveInputs h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> rfl

def _root_.Tazuna.Smt.SymInput.place {L : Layout} (an : Fin lf.shapes.length → InputStep)
    (inp : SymInput L v lf n) : String :=
  match inp with
  | .response k j .. => s!"{inp.text an} {(k : Nat)} {(j : Nat)}"
  | .command .. | .query .. | .unmatched .. | .event .. | .clock .. | .timer .. => inp.text an

end

/-- The shortest prefix of `d`, at least 4 characters, that starts no digest of `others`: one character past the
longest prefix it shares with any of them. -/
def abbrevDigest (d : String) (others : List String) : String :=
  let shared (o : String) : Nat := ((d.toList.zip o.toList).takeWhile fun (a, b) => a == b).length
  String.ofList (d.toList.take (others.foldl (fun n o => max n (shared o + 1)) 4))

def responseStep {e : Ty} (shs : List (PendingShape T e)) (k : Fin shs.length) :
    InputStep :=
  let base (sh : PendingShape T e) : String × String × String × String :=
    (sh.external, sh.name, requesterText sh.requester, sh.onResponse.site.label)
  let dig (sh : PendingShape T e) : String := sh.onResponse.site.digest
  let others := ((shs.filter fun o => base o == base shs[k]).map dig).filter (· != dig shs[k])
  let (x, n, r, p) := base shs[k]
  .response x n r p (if others.isEmpty then none else some (abbrevDigest (dig shs[k]) others))

/-- A declared type's name in a line: its short name, followed by the shortest prefix of its fingerprint that tells it
apart where another type in `scope` shares the short name. None where `i` or an index in `scope` is past the
declarations' keys `ks`. -/
def typeName (ks : Array DeclKey) (scope : List Nat) (i : Nat) : Option String := do
  let k ← ks[i]?
  let namesakes := (← scope.mapM (ks[·]?)).filter (shortName ·.name == shortName k.name)
  let others := (namesakes.map (·.fingerprint)).filter (· != k.fingerprint)
  return if others.isEmpty then shortName k.name else s!"{shortName k.name}~{abbrevDigest k.fingerprint others}"

def _root_.Tazuna.Smt.Layout.declared (L : Layout) : List Nat :=
  L.types.filterMap fun (t, _) => match t with
    | .adt i .. => some i
    | _ => none

section
private def eventOf (module ctor : String) : TypeDecl := ⟨s!"{module}.Event", [], [⟨ctor, [⟨none, .int⟩]⟩]⟩
private def events (b : String) : List TypeDecl := [eventOf "a" "Added", eventOf "b" b]
private def named (b : String) (scope : List Nat) (i : Nat) : Option String :=
  typeName (TypeText.declKeys (events b)) scope i

#guard named "Removed" [0] 0 == some "Event"
#guard ((named "Removed" [0, 1] 0).map (·.startsWith "Event~")) == some true
#guard named "Removed" [0, 1] 0 != named "Removed" [0, 1] 1
-- The fingerprint holds the module, so namesakes alike in their variants still differ.
#guard named "Added" [0, 1] 0 != named "Added" [0, 1] 1
#guard named "Added" [0, 2] 0 == none
end

def _root_.Tazuna.Smt.Unencodable.text (name : Nat → Option String) : Unencodable → Option String
  | .function t => return s!"a function of type {← t.textBy name} is picked by a value or read out of one, where the solver needs the code to fix it"
  | .equality t => return s!"`==` on {← t.textBy name}, which holds functions or a type variable"
  | .builtin n => pure s!"the built-in {n} builds a structure value, which the solver has no value for"
  | .requestClosure => pure "a function that returns requests is built as a value, which the solver has no value for"
  | .unsortable t => return s!"a value of {← t.textBy name} holds a structure value or a type variable, which the solver has no value for"
  | .slots t => return s!"a value of {← t.textBy name} the spec writes holds more items than the scope's bounds give"

theorem _root_.Tazuna.Smt.Unencodable.text_isSome {name : Nat → Option String} {n : Nat}
    (hname : ∀ i, i < n → (name i).isSome = true) {l : Unencodable} (h : l.within n = true) : (l.text name).isSome = true := by
  have ht : ∀ t : Ty, t.within n = true → (t.textBy name).isSome = true := fun t ht =>
    Ty.textBy_isSome hname (sizeOf t + 1) t (Nat.lt_succ_self _) ht
  cases l <;> simp only [Unencodable.within] at h
  all_goals first
    | rfl
    | (obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (ht _ h); simp [Unencodable.text, hx])

theorem typeName_isSome {ks : Array DeclKey} {scope : List Nat} (hs : ∀ j ∈ scope, j < ks.size) {i : Nat}
    (hi : i < ks.size) : (typeName ks scope i).isSome = true := by
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 (mapM_isSome_of (f := (ks[·]?)) scope fun j hj => by simp [hs j hj])
  simp [typeName, hi, hds]

def foundTrace {P : List (AnySite T)} {v : ServiceV T} [Runnable v]
    (chk : Ir.Checked P v) (xs : List (Input v)) : Except String TraceFile :=
  if hnf : TakenRun (State.init v) xs then
    if knownRun [] (State.init v) xs then .ok (traceOf chk xs hnf)
    else .error "carries an id no earlier out line showed"
  else
    match (run v (State.init v) xs).2.zipIdx.find? (!·.1.outcome.taken) with
    | some (r, k) => .error s!"{r.outcome.summary} at step {k + 1}"
    | none => .error "does not take every step"

theorem foundTrace_reads {P : List (AnySite T)} {v : ServiceV T} [Runnable v]
    {chk : Ir.Checked P v} (hv : v.Equivariant) {xs : List (Input v)} {tr : TraceFile}
    (h : foundTrace chk xs = .ok tr) : Reads v (State.init v) {} tr.numbered := by
  unfold foundTrace at h
  split at h
  · rename_i hnf
    split at h
    · rename_i hkn
      cases h
      exact traceOf_reads chk ⟨hv, fun m hm => chk.keyComparable m hm⟩ hnf hkn
    · cases h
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

def reachTrace [Runnable v] {P : List (AnySite T)} (chk : Checked P v) (xs : List (Input v)) :
    Except String TraceFile := do
  let tr ← foundTrace chk xs
  if lastHits v g xs then .ok tr else .error "misses the target"

theorem reach_trace [Runnable v] {P : List (AnySite T)} {chk : Checked P v} (hv : v.Equivariant)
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
variable {v : ServiceV T} {P : List (AnySite T)} (chk : Ir.Checked P v)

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
  have hsim : Sim P ({ state := State.init v } : Recording v) (State.init v) [] :=
    ⟨⟨PartialBinding.ok_empty, .nil, .nil, rfl⟩, init_same chk.dataComparable, init_inv, by simp [State.init], nofun, init_inv⟩
  have ho' : (step v (runOf chk { state := State.init v } hsim.inv ys hnf).state x).outcome = .halted (.fault f) := by
    rw [runOf_state]; exact ho
  obtain ⟨L, hL, -, hreads⟩ := run_faults chk ⟨hv, fun m hm => chk.keyComparable m hm⟩ x ys _ _ [] hsim hkn hnf ho'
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

end Tazuna.Cli
