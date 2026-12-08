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

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def noLeanValue : String := "holds a string with a surrogate code point, which no Lean string holds"

/-- A checked service at a model's bounds, whose encodings all have terms. -/
structure CheckedService (c : CheckedSpec) where
  v : ServiceV
  mem : v ∈ c.spec.services
  b : BoundsV v.records
  senv : ServiceEnv (Layout.ofService v b) v (shapes v)
  encodes : Encodes (Layout.ofService v b) c.P v senv (stateCoded_ofService c.program.defs (c.checked v mem)) b.stepsNat
  init : initFits (Layout.ofService v b) v = true

def serviceEnvOf {L : Layout} {v : ServiceV} {tys : TermTys v} (h : ∃ senv, ServiceEnv.of L v tys (shapes v) = .ok senv) :
    ServiceEnv L v (shapes v) :=
  match e : ServiceEnv.of L v tys (shapes v) with
  | .ok senv => senv
  | .error _ => False.elim (by obtain ⟨_, h⟩ := h; rw [e] at h; cases h)

abbrev CheckedService.L {c : CheckedSpec} (s : CheckedService c) : Layout := Layout.ofService s.v s.b

theorem CheckedService.coded {c : CheckedSpec} (s : CheckedService c) : StateCoded s.L s.v :=
  stateCoded_ofService c.program.defs (c.checked s.v s.mem)

theorem CheckedService.callerData {c : CheckedSpec} (s : CheckedService c) : s.v.caller.isData = true :=
  (c.checked s.v s.mem).callerData

def CheckedService.source {c : CheckedSpec} (s : CheckedService c) (i : Fin s.v.subscriptions.length) : String :=
  (s.v.subscriptions.get i).source.get ((c.checked s.v s.mem).sourced _ (List.get_mem _ _))

section
variable {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

def requesterText : {ks : List Ty} → RequesterShape ks → String
  | _, .machine m _ => m
  | _, .reaction r => r

/-- The step a symbolic input is, with `an` naming each answer shape and `src` each subscription's source: none for a
query or an unmatched answer, which prove never asks about (`step?_of_proveInputs`). -/
def _root_.Tazuna.Smt.SymInput.step? {L : Layout} (an : Fin shs.length → InputStep) (src : Fin v.subscriptions.length → String) :
    SymInput L v shs n → Option InputStep
  | .command i .. => some (.command (v.commands.get i).name)
  | .query .. | .unmatched .. => none
  | .answer k .. => some (an k)
  | .event i _ => some (.event (src i) (v.subscriptions.get i).name)
  | .clock _ none => some (.clock none)
  | .clock _ (some ⟨j, _⟩) => some (.clock (some (v.machines.get j).name))

/-- How a line's text names a symbolic input: by its step, or, for a query, which only search's run takes, by its input
kind. -/
def _root_.Tazuna.Smt.SymInput.text {L : Layout} (an : Fin shs.length → InputStep) (src : Fin v.subscriptions.length → String)
    (inp : SymInput L v shs n) : String :=
  match inp.step? an src, inp with
  | some s, _ => s.text
  | none, .query i .. => (InputKind.query (v.queries.get i).name none).text
  | none, _ => "unmatched answer"

theorem step?_of_proveInputs {L : Layout} {an : Fin shs.length → InputStep} {src : Fin v.subscriptions.length → String}
    {b : Nat} {inp : SymInput L v shs n} (h : inp ∈ proveInputs v shs n b) : (inp.step? an src).isSome := by
  rcases mem_proveInputs h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> rfl

def _root_.Tazuna.Smt.SymInput.place {L : Layout} (an : Fin shs.length → InputStep) (src : Fin v.subscriptions.length → String)
    (inp : SymInput L v shs n) : String :=
  match inp with
  | .answer k j .. => s!"{inp.text an src} {(k : Nat)} {(j : Nat)}"
  | .command .. | .query .. | .unmatched .. | .event .. | .clock .. => inp.text an src

end

/-- The shortest prefix of `d`, at least 4 characters, that starts no digest of `others`: one character past the
longest prefix it shares with any of them. -/
def abbrevDigest (d : String) (others : List String) : String :=
  let shared (o : String) : Nat := ((d.toList.zip o.toList).takeWhile fun (a, b) => a == b).length
  String.ofList (d.toList.take (others.foldl (fun n o => max n (shared o + 1)) 4))

def answerStep {e : Ty} (shs : List (PendingShape e)) (k : Fin shs.length) :
    InputStep :=
  let base (sh : PendingShape e) : String × String × String × String :=
    (sh.external, sh.name, requesterText sh.requester, sh.onAnswer.site.label)
  let dig (sh : PendingShape e) : String := sh.onAnswer.site.digest
  let others := ((shs.filter fun o => base o == base shs[k]).map dig).filter (· != dig shs[k])
  let (x, n, r, p) := base shs[k]
  .answer x n r p (if others.isEmpty then none else some (abbrevDigest (dig shs[k]) others))

/-- A declared type's name in a line: its short name, followed by the shortest prefix of its digest that tells it apart
where another type in `scope` shares the short name. None where `i` or an index in `scope` is past the type table. -/
def typeName (T : List TypeDecl) (scope : List Nat) (i : Nat) : Option String := do
  let d ← T[i]?
  let digest (d : TypeDecl) : String := Sha256.hex (Content.declText d).toUTF8
  let namesakes := (← scope.mapM (T[·]?)).filter (shortName ·.name == shortName d.name)
  let others := (namesakes.map digest).filter (· != digest d)
  return if others.isEmpty then shortName d.name else s!"{shortName d.name}~{abbrevDigest (digest d) others}"

def _root_.Tazuna.Smt.Layout.declared (L : Layout) : List Nat :=
  L.types.filterMap fun (t, _) => match t with
    | .adt i .. => some i
    | _ => none

section
private def eventOf (module ctor : String) : TypeDecl := ⟨s!"{module}.Event", [], [⟨ctor, [⟨none, .int⟩]⟩]⟩
private def events (b : String) : List TypeDecl := [eventOf "a" "Added", eventOf "b" b]
private def named (b : String) (scope : List Nat) (i : Nat) : Option String := typeName (events b) scope i

#guard named "Removed" [0] 0 == some "Event"
#guard ((named "Removed" [0, 1] 0).map (·.startsWith "Event~")) == some true
#guard named "Removed" [0, 1] 0 != named "Removed" [0, 1] 1
#guard named "Added" [0, 1] 0 == some "Event"
#guard named "Added" [0, 2] 0 == none
end

def _root_.Tazuna.Smt.Unencodable.text (name : Nat → Option String) : Unencodable → Option String
  | .function t => return s!"a function of type {← t.textBy name} is picked by a value or read out of data, where the solver needs the code to fix it"
  | .equality t => return s!"`==` on {← t.textBy name}, which holds functions or a type variable"
  | .dynamicName => pure "a handle, command or query is named by a value that is no literal"
  | .builtin n => pure s!"the built-in {n} builds a structure value, which the solver has no value for"
  | .effectClosure => pure "a function that returns effects is built as a value, which the solver has no value for"
  | .unsortable t => return s!"a value of {← t.textBy name} holds a structure value or a type variable, which the solver has no value for"
  | .slots t => return s!"a value of {← t.textBy name} the spec writes holds more items than the scope's bounds give"
  | .tableKey t => return s!"a value of {← t.textBy name} holds a table whose key is no plain value"

def writtenFields {r : Ty} (b : BoundsV r) : List (LineField × Json) :=
  [(.bounds, LineField.object [(.atMost, Lean.toJson b.atMostNat), (.except, Json.arr (b.except.map fun c =>
    LineField.object [(match c.of with
      | .instances m _ _ => (.machine, Json.str m)
      | col => (.field, Json.arr (col.reads.toList.map Json.str).toArray)), (.atMost, Lean.toJson c.atMostNat)]).toArray)])]

structure RunModel where
  name : String
  model : ModelV

def RunModel.field (m : RunModel) (values : List (LineField × Json)) : LineField × Json :=
  (.scope, LineField.object ((.model, Json.str m.name) :: values))

def RunModel.undecided (m : RunModel) (k : Kind) (fields : List (LineField × Json)) : List (LineField × Json) :=
  if limitScoped.any (·.name == k.name) then fields ++ [m.field [(.resourceLimit, Json.num m.model.resourceLimit)]]
  else fields

def foundTrace {P : List AnySite} {v : ServiceV}
    (chk : Ir.Checked P v) (xs : List (Input v)) : Except String TraceFile :=
  if hnf : TakenRun (State.init v) xs then
    if knownRun [] (State.init v) xs then .ok (traceOf chk xs hnf)
    else .error "carries an id no earlier out line showed"
  else
    match (run v (State.init v) xs).2.zipIdx.find? (!·.1.outcome.taken) with
    | some (r, k) => .error s!"{r.outcome.summary} at step {k + 1}"
    | none => .error "does not take every step"

theorem foundTrace_reads {P : List AnySite} {v : ServiceV}
    {chk : Ir.Checked P v} (hv : v.Equivariant) {xs : List (Input v)} {tr : TraceFile}
    (h : foundTrace chk xs = .ok tr) : Reads v { State.init v with now := origin tr.numbered } {} tr.numbered := by
  unfold foundTrace at h
  split at h
  · rename_i hnf
    split at h
    · rename_i hkn
      cases h
      exact traceOf_reads chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ hnf hkn
    · cases h
  · split at h <;> cases h

def variantField : Option String → List (LineField × Json)
  | some k => [(.variant, .str k)]
  | none => []

def _root_.Tazuna.Ir.FaultTarget.json (g : FaultTarget) : Json :=
  LineField.object ((.tag, .str g.tag.name) :: match g with
    | .invariant m r => (m.map ((.machine, Json.str ·))).toList ++ [(.rule, .str r)]
    | .ensures c r => [(.command, .str c), (.rule, .str r)]
    | .cascade => []
    | .effect c => [(.request, .str c)])

def _root_.Tazuna.Ir.BehaviorTarget.json (g : BehaviorTarget) : Json :=
  LineField.object ((.tag, .str g.tag.name) :: match g with
    | .accepted c => [(.command, .str c)]
    | .rejected c k => (.command, .str c) :: variantField k
    | .invalidCaller q => [(.request, .str q)]
    | .invalid q r => [(.request, .str q), (.rule, .str r)]
    | .answered q => [(.query, .str q)]
    | .event k => variantField k
    | .request x n => [(.external, .str x), (.name, .str n)])

def _root_.Tazuna.Ir.InputKind.json (k : InputKind) : Json :=
  LineField.object ((.tag, .str k.tag.name) :: match k with
    | .command n v | .query n v => (.name, .str n) :: variantField v
    | .answer x n v => [(.external, .str x), (.name, .str n)] ++ variantField v
    | .event o n v => [(.source, .str o), (.name, .str n)] ++ variantField v
    | .clock m => (m.map ((.machine, Json.str ·))).toList)

def InputStep.json : InputStep → Json
  | .command n => LineField.object [(.tag, .str InputStep.Tag.command.name), (.name, .str n)]
  | .answer x n r p d => LineField.object ([(.tag, .str InputStep.Tag.answer.name), (.external, .str x), (.name, .str n),
    (.requester, .str r), (.payload, .str p)] ++ (d.map ((.digest, Json.str ·))).toList)
  | .event o n => LineField.object [(.tag, .str InputStep.Tag.event.name), (.source, .str o), (.name, .str n)]
  | .clock m => LineField.object ([(.tag, .str InputStep.Tag.clock.name)] ++ (m.map ((.machine, Json.str ·))).toList)

def Target.json : Target → Json
  | .fault g => g.json
  | .response n => LineField.object [(.tag, .str Target.Tag.response.name), (.response, .str n)]
  | .behavior g => g.json
  | .pair a b => LineField.object [(.tag, .str Target.Tag.pair.name), (.firstInput, a.json), (.secondInput, b.json)]

/-- The target as a line names it: a response with its `within`, read off the service's response of its name, which
every response target has (`serviceItems` makes one per response). -/
def targetField (v : ServiceV) (t : Target) : Except String (LineField × Json) :=
  match t with
  | .response n => match v.responses.find? (·.name == n) with
    | some r => .ok (.target,
      LineField.object [(.tag, .str Target.Tag.response.name), (.response, .str n), (.within, Lean.toJson r.within)])
    | none => .error s!"service {v.name} has no response {n}, which a target names"
  | .fault _ | .behavior _ | .pair .. => .ok (.target, t.json)

/-- A target-level line's target and its key, which `--only` keeps the line by. -/
def targetFields (v : ServiceV) (t : Target) : Except String (List (LineField × Json)) :=
  return [← targetField v t, (.only, Json.str (targetKey v.name t))]

/-- A path as a line prints it: its components joined by `/`, so a line names a file alike on every platform
(`System.FilePath` joins and walks with `\` on Windows). -/
def linePath (p : System.FilePath) : String :=
  "/".intercalate p.components

section
variable (v : ServiceV) (g : BehaviorTarget)

/-- Whether the last step of the run on `xs` from the initial state shows a class the target aims at, by running the
run in Lean. A written trace rests on this replay (`reach_trace`), not on the solver's model: `modelOf` reads
`(div a 0)`, `(mod a 0)`, a declared function and a selector on a value of another constructor as fixed defaults,
where z3 picks its own values. -/
def lastHits (xs : List (Input v)) : Bool :=
  match xs.getLast? with
  | some x => (classes v x (step v (run v (State.init v) xs.dropLast).1 x)).contains g
  | none => false

def reachTrace {P : List AnySite} (chk : Checked P v) (xs : List (Input v)) :
    Except String TraceFile := do
  let tr ← foundTrace chk xs
  if lastHits v g xs then .ok tr else .error "misses the target"

theorem reach_trace {P : List AnySite} {chk : Checked P v} (hv : v.Equivariant)
    {xs : List (Input v)} {tr : TraceFile} (h : reachTrace v g chk xs = .ok tr) :
    Reads v { State.init v with now := origin tr.numbered } {} tr.numbered ∧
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
variable (v : ServiceV) (g : FaultTarget) {P : List AnySite} (chk : Ir.Checked P v)

/-- The run on `xs` as a trace, where its last step faults by a fault the target covers. Like `foundTrace`, it rests
on a theorem (`break_trace`), not on replaying the trace: the run that writes the trace binds its names to the ids,
which a replay would have to search for. -/
def breakTrace (xs : List (Input v)) : Except String (TraceFile × Fault) :=
  match xs.getLast? with
  | none => .error "is empty"
  | some x =>
    if hnf : TakenRun (State.init v) xs.dropLast then
      let w := runOf chk { state := State.init v } init_inv xs.dropLast hnf
      match ho : (step v w.state x).outcome with
      | .halted (.fault f) =>
        if !g.covers f then .error s!"faults by {(Halt.fault f).summary}, which the target does not name"
        else if !knownRun [] (State.init v) xs then .error "carries an id no earlier out line showed"
        else .ok (⟨v.name, w.lines ++ [(w.inLine chk (runOf_inv chk _ _ _ hnf) x (by rw [ho]; nofun)).line]⟩, f)
      | _ => .error "does not fault at its last step"
    else .error "does not take a step before its last"

theorem break_trace (hv : v.Equivariant) {xs : List (Input v)} {tr : TraceFile} {f : Fault}
    (h : breakTrace v g chk xs = .ok (tr, f)) :
    ∃ ys x, xs = ys ++ [x] ∧ TakenRun (State.init v) ys ∧
      (step v (run v (State.init v) ys).1 x).outcome = .halted (.fault f) ∧ g.covers f = true ∧
      FaultReads v f { State.init v with now := origin tr.numbered } {} tr.numbered := by
  unfold breakTrace at h
  split at h
  · cases h
  rename_i x hx
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hx
  split at h
  · rename_i hnf
    dsimp only at h
    split at h
    · rename_i f0 ho
      split at h
      · cases h
      split at h
      · cases h
      rename_i hcov hkn
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hcov hkn
      cases h
      have hsim : Sim P ({ state := State.init v } : Run v) (State.init v) [] :=
        ⟨⟨Bind.ok_empty, .nil, .nil, rfl⟩, init_same chk.recordsComparable, init_inv, by simp [State.init], nofun, init_inv⟩
      have hnf' : TakenRun (State.init v) ys := by simpa only [List.dropLast_concat] using hnf
      have ho' : (step v (runOf chk { state := State.init v } hsim.inv ys hnf').state x).outcome =
          .halted (.fault f) := by
        simp only [List.dropLast_concat] at ho
        exact ho
      obtain ⟨L, hL, -, hreads⟩ :=
        run_faults chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ x ys _ _ [] hsim hkn hnf' ho'
      refine ⟨ys, x, rfl, hnf', by rw [runOf_state] at ho'; exact ho', hcov, ?_⟩
      simp only [List.nil_append] at hL
      simp only [List.dropLast_concat]
      have := hreads 0
      rw [← hL] at this
      exact faultReads_origin this
    · cases h
  · cases h

end

end Tazuna.Cli
