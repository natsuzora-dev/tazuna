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

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

def noLeanValue : String := "holds a string with a surrogate code point, which no Lean string holds"

/-- A checked service at a model's bounds, whose encodings all have terms. -/
structure CheckedService (c : CheckedSpec) where
  v : ServiceV
  mem : v ∈ c.spec.services
  b : BoundsV v.records
  senv : ServiceEnv (Layout.ofService v b) c.P v (shapes v)
  encodes : Encodes (Layout.ofService v b) c.P v senv (stateCoded_ofService c.program.defs (c.checked v mem)) b.stepsNat
  init : initFits (Layout.ofService v b) v = true

instance {c : CheckedSpec} (sv : CheckedService c) : Runnable sv.v := c.runnable sv.mem

def serviceEnvOf {L : Layout} {P : List AnySite} {v : ServiceV} {tys : TermTys v}
    (h : ∃ senv, ServiceEnv.of L P v tys (shapes v) = .ok senv) : ServiceEnv L P v (shapes v) :=
  match e : ServiceEnv.of L P v tys (shapes v) with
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

theorem mapM_isSome {α β : Type} {f : α → Option β} : (xs : List α) → (∀ x ∈ xs, (f x).isSome = true) →
    (xs.mapM f).isSome = true
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 (mapM_isSome xs fun x' hx' => h x' (by simp [hx']))
    simp [List.mapM_cons, hy, hys]

theorem within_head {n : Nat} : {t : Ty} → t.within n = true → ∀ u ∈ t.head.parts, u.within n = true
  | .point .day, _, _, hu | .point .ms, _, _, hu | .int, _, _, hu | .str, _, _, hu | .bool, _, _, hu | .span, _, _, hu
  | .id, _, _, hu | .param _, _, _, hu => by simp [Ty.head, TyHead.parts] at hu
  | .list _, h, _, hu | .bag _, h, _, hu => by simp [Ty.head, TyHead.parts] at hu; subst hu; simpa using h
  | .table _ _, h, _, hu => by
    simp [Ty.head, TyHead.parts] at hu
    rcases hu with rfl | rfl
    · exact (Ty.within_table.1 h).1
    · exact (Ty.within_table.1 h).2
  | .tuple _, h, u, hu => by simp only [Ty.head, TyHead.parts] at hu; exact Ty.within_tuple.1 h u hu
  | .dsl _ _, h, u, hu => by simp only [Ty.head, TyHead.parts] at hu; exact Ty.within_dsl.1 h u hu
  | .adt _ _ _, h, u, hu => by simp only [Ty.head, TyHead.parts] at hu; exact (Ty.within_adt.1 h).2.1 u hu
  | .fn _ _, h, u, hu => by
    simp only [Ty.head, TyHead.parts, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact (Ty.within_fn.1 h).2
    · exact (Ty.within_fn.1 h).1 u hu

theorem decl_lt {n i : Nat} {args : List Ty} : {t : Ty} → t.head = .decl i args → t.within n = true → i < n
  | .adt _ _ _, hh, h => by simp only [Ty.head, TyHead.decl.injEq] at hh; obtain ⟨rfl, -⟩ := hh; exact (Ty.within_adt.1 h).1
  | .point .day, hh, _ | .point .ms, hh, _ | .int, hh, _ | .str, hh, _ | .bool, hh, _ | .span, hh, _ | .id, hh, _
  | .param _, hh, _ | .list _, hh, _ | .bag _, hh, _ | .table _ _, hh, _ | .tuple _, hh, _ | .dsl _ _, hh, _
  | .fn _ _, hh, _ => by simp [Ty.head] at hh

/-- A type within a table names only declared types `name` finds, so it has a text. -/
theorem Ty.textBy_isSome {name : Nat → Option String} {n : Nat} (hname : ∀ i, i < n → (name i).isSome = true) :
    (k : Nat) → (t : Ty) → sizeOf t < k → t.within n = true → (t.textBy name).isSome = true
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, t, hk, h => by
    have ih : ∀ u ∈ t.head.parts, (u.textBy name).isSome = true := fun u hu =>
      Ty.textBy_isSome hname k u (by have := Ty.sizeOf_head t u hu; omega) (within_head h u hu)
    rw [Ty.textBy]
    split
    · rename_i i args hh
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hname i (decl_lt hh h))
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mapM_isSome (f := fun x : {u // u ∈ args} => Ty.textBy name x.1)
        args.attach fun x _ => ih x.1 (by rw [hh]; exact x.2))
      simp [ha, hb]
    · rename_i nm args hh
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mapM_isSome (f := fun x : {u // u ∈ args} => Ty.textBy name x.1)
        args.attach fun x _ => ih x.1 (by rw [hh]; exact x.2))
      simp [hb]
    · rename_i ts hh
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mapM_isSome (f := fun x : {u // u ∈ ts} => Ty.textBy name x.1)
        ts.attach fun x _ => ih x.1 (by rw [hh]; exact x.2))
      simp [hb]
    · rename_i ps r hh
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mapM_isSome (f := fun x : {u // u ∈ ps} => Ty.textBy name x.1)
        ps.attach fun x _ => ih x.1 (by rw [hh]; exact List.mem_cons_of_mem _ x.2))
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (ih r (by rw [hh]; exact List.mem_cons_self))
      simp [hb, hc]
    · rfl

theorem _root_.Tazuna.Smt.Unencodable.text_isSome {name : Nat → Option String} {n : Nat}
    (hname : ∀ i, i < n → (name i).isSome = true) {l : Unencodable} (h : l.within n = true) : (l.text name).isSome = true := by
  have ht : ∀ t : Ty, t.within n = true → (t.textBy name).isSome = true := fun t ht =>
    Ty.textBy_isSome hname (sizeOf t + 1) t (Nat.lt_succ_self _) ht
  cases l <;> simp only [Unencodable.within] at h
  all_goals first
    | rfl
    | (obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (ht _ h); simp [Unencodable.text, hx])

/-- A type index the table holds has a name where each index of `scope` does too. -/
theorem typeName_isSome {T : List TypeDecl} {scope : List Nat} (hs : ∀ j ∈ scope, j < T.length) {i : Nat}
    (hi : i < T.length) : (typeName T scope i).isSome = true := by
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 (mapM_isSome (f := (T[·]?)) scope fun j hj => by simp [hs j hj])
  simp [typeName, hi, hds]

def foundTrace {P : List AnySite} {v : ServiceV} [Runnable v]
    (chk : Ir.Checked P v) (xs : List (Input v)) : Except String TraceFile :=
  if hnf : TakenRun (State.init v) xs then
    if knownRun [] (State.init v) xs then .ok (traceOf chk xs hnf)
    else .error "carries an id no earlier out line showed"
  else
    match (run v (State.init v) xs).2.zipIdx.find? (!·.1.outcome.taken) with
    | some (r, k) => .error s!"{r.outcome.summary} at step {k + 1}"
    | none => .error "does not take every step"

theorem foundTrace_reads {P : List AnySite} {v : ServiceV} [Runnable v]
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
def lastHits [Runnable v] (xs : List (Input v)) : Bool :=
  match xs.getLast? with
  | some x => (classes v x (step v (run v (State.init v) xs.dropLast).1 x)).contains g
  | none => false

def reachTrace [Runnable v] {P : List AnySite} (chk : Checked P v) (xs : List (Input v)) :
    Except String TraceFile := do
  let tr ← foundTrace chk xs
  if lastHits v g xs then .ok tr else .error "misses the target"

theorem reach_trace [Runnable v] {P : List AnySite} {chk : Checked P v} (hv : v.Equivariant)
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
variable {v : ServiceV} {P : List AnySite} (chk : Ir.Checked P v)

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
    FaultReads v f { State.init v with now := origin (faultTrace chk ys x hnf ho).numbered } {}
      (faultTrace chk ys x hnf ho).numbered := by
  have hsim : Sim P ({ state := State.init v } : Run v) (State.init v) [] :=
    ⟨⟨Bind.ok_empty, .nil, .nil, rfl⟩, init_same chk.recordsComparable, init_inv, by simp [State.init], nofun, init_inv⟩
  have ho' : (step v (runOf chk { state := State.init v } hsim.inv ys hnf).state x).outcome = .halted (.fault f) := by
    rw [runOf_state]; exact ho
  obtain ⟨L, hL, -, hreads⟩ := run_faults chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ x ys _ _ [] hsim hkn hnf ho'
  simp only [List.nil_append] at hL
  have := hreads 0
  rw [← hL] at this
  exact faultReads_origin this

variable (g : FaultTarget)

/-- The run on `xs` as a trace, where its last step faults by a fault the target covers. -/
def breakTrace [Runnable v] (xs : List (Input v)) : Except String (TraceFile × Fault) :=
  match xs.getLast? with
  | none => .error "is empty"
  | some x =>
    if hnf : TakenRun (State.init v) xs.dropLast then
      match ho : (step v (run v (State.init v) xs.dropLast).1 x).outcome with
      | .halted (.fault f) =>
        if !g.covers f then .error s!"faults by {(Halt.fault f).summary}, which the target does not name"
        else if !knownRun [] (State.init v) xs then .error "carries an id no earlier out line showed"
        else .ok (faultTrace chk xs.dropLast x hnf ho, f)
      | _ => .error "does not fault at its last step"
    else .error "does not take a step before its last"

theorem break_trace [Runnable v] (hv : v.Equivariant) {xs : List (Input v)} {tr : TraceFile} {f : Fault}
    (h : breakTrace chk g xs = .ok (tr, f)) :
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
