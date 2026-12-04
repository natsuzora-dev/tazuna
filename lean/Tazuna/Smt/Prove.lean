import Tazuna.Smt.Step
import Tazuna.Smt.Solver
import Tazuna.Smt.Names
import Tazuna.Smt.Shape
import Tazuna.Semantics.FaultTarget

/-! The questions `prove` asks the solver. A target is one named rule: a service invariant, a machine's instance
invariant, or a command's `ensures`. For each kind of input that can break it, one question asks for a state of the
right shape (its slots well-formed, every wire id below the next, every invariant holding) and an input whose step
breaks the target: induction's step, with the counterexample to induction read from the model (Ivy, Apalache's
`--inv` induction checks). The initial state is concrete, so the base case is evaluation, not a question. A second
question per input kind asks whether such a state can make the step leave the slots or a side condition fail; then
the step questions do not cover every step, and the verdict cannot be Proved. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The names of the rules, each once, in their order. -/
def ruleNames (rules : List (String × TTerm .bool)) : List String := dedupBy (· == ·) (rules.map (·.1))

/-- Whether a rule of the name `sel` is broken. -/
def brokenT (sel : String) (rules : List (String × TTerm .bool)) : TTerm .bool :=
  anyT (rules.filterMap fun r => if r.1 = sel then some (.not r.2) else none)

/-- Whether an instance's rule of the name `sel` is broken. -/
def instBrokenT (sel : String) (checks : List InstChecks) : TTerm .bool :=
  anyT (checks.flatMap fun cs => cs.slots.map fun c => .and c.occupied (brokenT sel c.rules))

/-- Whether every instance's rules hold. -/
def instHoldT (checks : InstChecks) : TTerm .bool :=
  allT (checks.slots.map fun c => .or (.not c.occupied) (allT (c.rules.map (·.2))))

/-- The invariant targets of a step's end: the names of the service's rules, then each machine's. They are read from
the end, not from the state before, since a rule broken there is what the step's fault names. -/
def invariantTargets {v : ServiceV} (rules : List (String × TTerm .bool)) (checks : PerMachine (fun _ => InstChecks) v.machines) :
    List FaultTarget :=
  (ruleNames rules).map (.invariant none) ++
    checks.toSigma.flatMap fun ⟨m, cs⟩ => (ruleNames (cs.slots.flatMap (·.rules))).map (.invariant (some m.name))

section
variable {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

/-- The types of an input's terms, in the order of its constants. -/
def SymInput.tys : SymInput L v shs n → List Ty
  | .command i .. => [v.caller, (v.commands.get i).input]
  | .query i .. => [v.caller, (v.queries.get i).input]
  | .answer k .. => [.int, answerTy shs[k].output shs[k].rejection]
  | .unmatched t .. => [.int, t]
  | .event i _ => [(v.subscribes.get i).event]
  | .clock _ none => [.int]
  | .clock _ (some ⟨j, _⟩) => [.int, (v.machines.get j).key]

/-- The terms of an input, in the order of `SymInput.tys`. -/
def SymInput.terms : SymInput L v shs n → List Term
  | .command _ caller input | .query _ caller input => [caller.raw, input.raw]
  | .answer _ _ to value | .unmatched _ to value => [to.raw, value.raw]
  | .event _ value => [value.raw]
  | .clock time none => [time.raw]
  | .clock time (some ⟨_, k⟩) => [time.raw, k.raw]

/-- The clock lines with their terms the constants from `v<b>` on: one that names no timer, and one per machine with a
timer that names one of its instances, by its key. -/
def clockInputs (v : ServiceV) {shs : List (PendingShape v.event)} {n : Nat} (b : Nat) : List (SymInput L v shs n) :=
  .clock (.var b) none :: v.timed.map fun j => .clock (.var b) (some ⟨j, .var (b + 1)⟩)

/-- The inputs whose step can break a rule, with their terms the constants from `v<b>` on: each command, an answer
at each pending shape and each slot, each subscription, the clock lines. A query or an answer that
matches no request leaves the state as it is. -/
def stepInputs (v : ServiceV) (shs : List (PendingShape v.event)) (n b : Nat) : List (SymInput L v shs n) :=
  (List.finRange v.commands.length).map (fun i => .command i (.var b) (.var (b + 1))) ++
    (List.finRange shs.length).flatMap (fun k => (List.finRange n).map fun j => .answer k j (.var b) (.var (b + 1))) ++
    (List.finRange v.subscribes.length).map (fun i => .event i (.var b)) ++ clockInputs v b

/-- Whether an input is no answer at a slot after the first. -/
def SymInput.atFirst : SymInput L v shs n → Bool
  | .answer _ j _ _ => j.1 == 0
  | _ => true

/-- The inputs `prove` asks about: `stepInputs` with an answer at each pending shape only at the first slot. No step
reads where its request waits, so moving the request an answer names to the first slot (`State.front`) keeps the
step (`covered_front`). -/
def proveInputs (v : ServiceV) (shs : List (PendingShape v.event)) (n b : Nat) : List (SymInput L v shs n) :=
  (stepInputs v shs n b).filter SymInput.atFirst

theorem proveInputs_sub {v : ServiceV} {shs : List (PendingShape v.event)} {n b : Nat} {inp : SymInput L v shs n}
    (h : inp ∈ proveInputs v shs n b) : inp ∈ stepInputs v shs n b :=
  (List.mem_filter.1 h).1

end

/-- Where a step gets to the check of its end, so a rule broken there is the step's fault: a command admitted,
accepted and with its `ensures` holding; an answer whose rules hold; a clock line forward whose timer is found. -/
def StepOut.reached {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {k : StepKind} : StepOut L v shs k → TTerm .bool
  | .command o => andT o.callerOk (andT (allT (o.rules.map (·.2)))
      (andT o.decided.ok (allT (o.decided.ensures.map (·.2)))))
  | .answer o => allT (o.rules.map (·.2))
  | .clock o => o.taken
  | _ => tt

/-- The end of the step, where it has one. -/
def StepOut.finish? {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {k : StepKind} : StepOut L v shs k → Option (FinishOut L v shs)
  | .command o => some o.finish
  | .answer o => some o.finish
  | .event o => some o
  | .clock o => some o.finish
  | _ => none

/-- The rules of the machine `name` the checks of a step's end read. -/
def machineChecks {v : ServiceV} (name : String) (checks : PerMachine (fun _ => InstChecks) v.machines) :
    List InstChecks :=
  checks.toSigma.filterMap fun ⟨m, cs⟩ => if m.name = name then some cs else none

/-- Whether a step's end breaks the invariant rule `rule` of the service (`mach` none) or of the machine `mach`. -/
def FinishOut.broken {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (fo : FinishOut L v shs) (mach : Option String) (rule : String) : TTerm .bool :=
  match mach with
  | none => brokenT rule fo.invariants
  | some m => instBrokenT rule (machineChecks m fo.checks)

/-- The invariant targets of a step's terms: those of its end. -/
def StepOut.invTargets {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) : List FaultTarget :=
  match o.finish? with
  | some fo => invariantTargets fo.invariants fo.checks
  | none => []

section
variable {L : Layout} {v : ServiceV}

/-- What an own kind's internal step can break: its `ensures` rules, and its input, caller or presence. -/
def OwnKindOut.targets {L : Layout} {shs : List (PendingShape v.event)} : OwnKindOut L v shs → List FaultTarget
  | .command name o => (ruleNames o.decided.ensures).map (.ensures name) ++ [.effect name]
  | .query name _ | .missing name => [.effect name]

/-- Whether the internal step breaks the target, as its fault names it (`OwnKindOut.fault?`). -/
def OwnKindOut.breaks {L : Layout} {shs : List (PendingShape v.event)} : OwnKindOut L v shs → FaultTarget → TTerm .bool
  | .command name o, .ensures c rule =>
    if name = c then andT o.callerOk (andT (allT (o.rules.map (·.2))) (andT o.decided.ok (brokenT rule o.decided.ensures)))
    else .bool false
  | .command name o, .effect c => if name = c then .or (.not o.callerOk) (.not (allT (o.rules.map (·.2)))) else .bool false
  | .query name o, .effect c => if name = c then .or (.not o.callerOk) (.not (allT (o.rules.map (·.2)))) else .bool false
  | .missing name, .effect c => if name = c then tt else .bool false
  | _, _ => .bool false

/-- What the cascade can break: the targets of each own kind the step can queue (`ownLive`, the cone of influence of
its effects), in the order of the kinds, and its bound. -/
def SettleOut.targets {L : Layout} {shs : List (PendingShape v.event)} (o : SettleOut L v shs) : List FaultTarget :=
  o.steps.flatMap (fun st => st.2.kinds.flatMap (·.2.targets)) ++ [.cascade]

/-- Whether the cascade faults by the target: a place past the bound is occupied, or an internal step that runs
breaks it in the kind its effect is. -/
def SettleOut.breaks {L : Layout} {shs : List (PendingShape v.event)} (o : SettleOut L v shs) : FaultTarget → TTerm .bool
  | .cascade => o.over
  | g => anyT (o.steps.map fun st => andT st.1 (anyT (st.2.kinds.map fun k => andT k.1 (k.2.breaks g))))

/-- What the input itself can break, where it is the command `cmd`: the command's `ensures` rules. -/
def StepOut.topTargets {L : Layout} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) (cmd : Option String) : List FaultTarget :=
  match o, cmd with
  | .command co, some c => (ruleNames co.decided.ensures).map (.ensures c)
  | _, _ => []

/-- Whether the input itself breaks the target. -/
def StepOut.topBreaks {L : Layout} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) (cmd : Option String) : FaultTarget → List (TTerm .bool)
  | .ensures c rule => match o with
    | .command co => if cmd = some c then
        [andT co.callerOk (andT (allT (co.rules.map (·.2))) (andT co.decided.ok (brokenT rule co.decided.ensures)))]
      else []
    | _ => []
  | _ => []

/-- What the step can break, where its input is the command `cmd`. -/
def StepOut.targets {L : Layout} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) (cmd : Option String) : List FaultTarget :=
  o.invTargets ++ o.topTargets cmd ++ match o.finish? with
    | some fo => fo.settle.targets
    | none => []

/-- Whether the step breaks the target, where its input is the command `cmd`: an invariant at the step's end, or a
fault of the input itself or of the cascade once the step gets to its end. -/
def StepOut.breaks {L : Layout} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) (cmd : Option String) : FaultTarget → TTerm .bool
  | .invariant mach rule => match o.finish? with
    | some fo => andT o.reached (andT (.not fo.settle.faultT) (fo.broken mach rule))
    | none => .bool false
  | g => anyT (o.topBreaks cmd g ++ match o.finish? with
    | some fo => [andT o.reached (fo.settle.breaks g)]
    | none => [])

end

/-- The command an input names. -/
def SymInput.command? {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} : SymInput L v shs n → Option String
  | .command i .. => some (v.commands.get i).name
  | _ => none

/-- A question's script with the types its variables hold, and the context its family assumes kept apart from the
question's own assertions: `Unsat` reads the types from it, and smt-check asks the context alone to be sat. The
builders declare `vars` as the sorts of `tys`. -/
structure TypedScript where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  context : List Term
  asserts : List Term

/-- The script the solver reads: the context, then the question's assertions; a sat answer shows every variable. -/
def TypedScript.script (q : TypedScript) : Script :=
  { datatypes := q.datatypes, vars := q.vars, asserts := q.context ++ q.asserts, shows := List.range q.tys.length }

/-- The script of the context alone. -/
def TypedScript.contextScript (q : TypedScript) : Script := { q.script with asserts := q.context }

/-- One question to the solver: the input kind it is about, the target it asks to break (none: whether a step of
the kind can leave the slots or a side condition fail), and its script. -/
structure Question (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) (n : Nat) where
  input : SymInput L v shs n
  target : Option FaultTarget
  ask : TypedScript
  /-- The goal is false in every model, so the question has none (`questions_decided`) and needs no solver. -/
  decided : Bool

abbrev Question.script {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} (q : Question L v shs n) : Script :=
  q.ask.script

/-- The types of the state's terms, in the order of `SymState.vars`. -/
def stateTys (v : ServiceV) (shs : List (PendingShape v.event)) : List Ty :=
  [v.records, .int, .int, .int, pendingTable shs] ++ v.machines.map (·.table)

/-- How many variables the state takes: an input's variables, and a commute question's effects, come after them. -/
def stateWidth (v : ServiceV) : Nat := (stateTys v (shapes v)).length

theorem stateWidth_eq (v : ServiceV) : stateWidth v = 5 + v.machines.length := by
  simp [stateWidth, stateTys]; omega

/-- The gap of a lookup that needs a value term of the type `t` (its well-formedness, its names): the limit that
it has none where `t` holds a function, a type variable or a structure value, or a table whose key is no plain value;
else a gap. -/
def lacksData (t : Ty) : EncodeGap :=
  if !t.embeddable then .unencodable (.unsortable t) else if !t.plainKeys then .unencodable (.tableKey t) else .layout (.type t)

/-- The gap of a lookup over values of the types `ts`: the first one's that has no term (`lacksData`), else a
gap. -/
def lacksDatas (ts : List Ty) : EncodeGap :=
  match ts.find? fun t => !(t.embeddable && t.plainKeys) with
  | some t => lacksData t
  | none => .layout (.type (.tuple ts))

section
variable {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

/-- The types of an input's values, whose well-formedness `SymInput.wf` asserts. -/
def SymInput.dataTys : SymInput L v shs n → List Ty
  | .command i .. => [v.caller, (v.commands.get i).input]
  | .query i .. => [v.caller, (v.queries.get i).input]
  | .answer k .. => [answerTy shs[k].output shs[k].rejection]
  | .unmatched t .. => [t]
  | .event i _ => [(v.subscribes.get i).event]
  | .clock _ none => []
  | .clock _ (some ⟨j, _⟩) => [(v.machines.get j).key]

end

section
variable {L : Layout} {D : Dsl → List Ty → Prop} (n : TTerm .int)

mutual
/-- The names term of a value of a type with an SMT value is built wherever the layout holds the type's datatypes. -/
theorem namesT_isSome : (t : Ty) → Layout.HasWith L D t → t.embeddable = true → (x : TTerm (L.sort t)) →
    (namesT L n t x).isSome = true
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .bool, _, _, _ | .span, _, _, _ => rfl
  | .id, hh, _, _ => by simp only [namesT, Option.isSome_map]; exact hh
  | .dsl k a, _, he, x => by simp only [Ty.embeddable, beq_iff_eq] at he; subst he; rfl
  | .adt i a vs, ⟨hvs, hf⟩, he, x => by
    obtain ⟨⟨d, m⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    simp only [Ty.embeddable] at he
    simp only [namesT, hd, Option.bind_some]
    exact namesAlts_isSome _ 0 vs hvs he x
  | .tuple ts, ⟨hts, hf⟩, he, x => by
    obtain ⟨⟨d, m⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    simp only [Ty.embeddable] at he
    simp only [namesT, hd, Option.bind_some]
    exact namesFields_isSome _ 0 ts hts he x 0
  | .bag t, ⟨ht, hf1, hf2⟩, he, x => by
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
    obtain ⟨⟨d, k⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
    simp only [Ty.embeddable] at he
    simp only [namesT, Layout.coll?_of hd hdt, Option.isSome_map]
    exact mapM_some_of fun sl _ => by rw [Option.isSome_map]; exact namesT_isSome t ht he _
  | .list t, ⟨ht, hf1, hf2⟩, he, x => by
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
    obtain ⟨⟨d, k⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
    simp only [Ty.embeddable] at he
    simp only [namesT, Layout.coll?_of hd hdt, Option.isSome_map]
    exact mapM_some_of fun sl _ => by rw [Option.isSome_map]; exact namesT_isSome t ht he _
  | .table k w, ⟨hk, hw, hf1, hf2⟩, he, x => by
    obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
    obtain ⟨⟨d, j⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
    simp only [Ty.embeddable, Bool.and_eq_true] at he
    simp only [namesT, Layout.coll?_of hd hdt, Option.isSome_map]
    refine mapM_some_of fun sl _ => ?_
    rw [Option.isSome_map]
    obtain ⟨ck, hck⟩ := Option.isSome_iff_exists.1 (namesT_isSome k hk he.1 sl.2.1)
    obtain ⟨cw, hcw⟩ := Option.isSome_iff_exists.1 (namesT_isSome w hw he.2 sl.2.2.1)
    simp [hck, hcw]
  | .fn .., _, he, _ | .param _, _, he, _ => by simp [Ty.embeddable] at he
theorem namesFields_isSome (d k : Nat) : (ts : List Ty) → Layout.HasWiths L D ts → Ty.embeddables ts = true →
    (x : TTerm (.dt d)) → (j : Nat) → (namesFields L n d k ts x j).isSome = true
  | [], _, _, _, _ => rfl
  | t :: ts, ⟨ht, hts⟩, he, x, j => by
    simp only [Ty.embeddables, Bool.and_eq_true] at he
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (namesT_isSome t ht he.1 (.sel d k j x))
    simp only [namesFields, hc, Option.bind_some, Option.isSome_map]
    exact namesFields_isSome d k ts hts he.2 x (j + 1)
theorem namesAlts_isSome (d : Nat) : (k : Nat) → (vs : List (List Ty)) → Layout.HasWithss L D vs →
    Ty.embeddabless vs = true → (x : TTerm (.dt d)) → (namesAlts L n d k vs x).isSome = true
  | _, [], _, _, _ => rfl
  | k, fs :: vs, ⟨hfs, hvs⟩, he, x => by
    simp only [Ty.embeddabless, Bool.and_eq_true] at he
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (namesFields_isSome d k fs hfs he.1 x 0)
    simp only [namesAlts, hc, Option.bind_some, Option.isSome_map]
    exact namesAlts_isSome d (k + 1) vs hvs he.2 x
end

end

section
variable {L : Layout} {r e : Ty}

theorem namesMachinesT_isSome (n : TTerm .int) : (ms : List (MachineV r e)) → (∀ m ∈ ms, L.Has m.table ∧ m.table.embeddable = true) →
    (xs : PerMachine (fun m => TTerm (L.sort m.table)) ms) → (namesMachinesT L n ms xs).isSome = true
  | [], _, .nil => rfl
  | m :: ms, h, .cons x xs => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (namesT_isSome n m.table (h m (by simp)).1 (h m (by simp)).2 x)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (namesMachinesT_isSome n ms (fun m' hm' => h m' (by simp [hm'])) xs)
    simp [namesMachinesT, hc, hd]

end

/-- What a question asserts of the symbolic state, as every state on valid inputs has it: well-formed slots, every
pending wire id below the next (`State.pending_lt`) and names below the counter (`Step.run_supp`), so each model decodes and
no fresh name meets one the state holds. -/
structure StateContext where
  wf : TTerm .bool
  below : TTerm .bool
  names : TTerm .bool

section
variable {L : Layout} {v : ServiceV}

theorem namesStateT_isSome (coded : StateCoded L v) (S : SymState L v (shapes v)) : (namesStateT L S).isSome = true := by
  obtain ⟨⟨her, -⟩, hms, -, -, -⟩ := stateTysOk_iff.1 coded.ok
  obtain ⟨c1, h1⟩ := Option.isSome_iff_exists.1
    (namesT_isSome S.fresh v.records (coded.has _ (by simp [stepTys])) her S.records)
  obtain ⟨c2, h2⟩ := Option.isSome_iff_exists.1 (namesMachinesT_isSome S.fresh v.machines
    (fun m hm => ⟨coded.has _ (table_mem_stepTys hm), (hms m hm).1⟩) S.machines)
  simp [namesStateT, h1, h2]

/-- The context of the symbolic state at `v0`, built in a layout that codes the state, so none of its terms is
missing. -/
def stateContext (coded : StateCoded L v) : StateContext :=
  let S : SymState L v (shapes v) := SymState.vars (L := L) 0
  ⟨(S.wf L).get (wf_isSome coded S),
    (pendingBelowT L (shapes v) S.pending S.nextId).toOption.get (pendingBelowT_isSome coded _ _),
    (namesStateT L S).get (namesStateT_isSome coded S)⟩

theorem stateContext_ok (coded : StateCoded L v) :
    (SymState.vars (L := L) 0 : SymState L v (shapes v)).wf L = some (stateContext coded).wf ∧
      pendingBelowT L (shapes v) (SymState.vars (L := L) (v := v) (shs := shapes v) 0).pending (SymState.vars (L := L) (v := v) (shs := shapes v) 0).nextId =
        .ok (stateContext coded).below ∧
      namesStateT L (SymState.vars (L := L) 0 : SymState L v (shapes v)) = some (stateContext coded).names := by
  refine ⟨by simp [stateContext], ?_, by simp [stateContext]⟩
  have get : ∀ (x : Except EncodeGap (TTerm .bool)) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h)
    | .ok _, _ => rfl
  exact get _ _

/-- The state's context holds wherever the symbolic state decodes to a state whose names are below its counter. -/
theorem stateContext_holds {M : Model} {T : List TypeDecl} {P : List AnySite}
    (chk : Checked P T v) (coded : StateCoded L v) {s : State v}
    (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s) (hsupp : Step.StateSupp s) :
    Holds M (stateContext coded).wf ∧ Holds M (stateContext coded).below ∧ Holds M (stateContext coded).names := by
  obtain ⟨hwf, hb, hn⟩ := stateContext_ok coded
  have hR := decode_state hS
  exact ⟨wf_of_decodeState hwf hS, (pendingBelow_iff hR.pending hR.nextId hb).2 s.pending_lt,
    stateSupp_names hR hsupp chk.recordsComparable chk.machinesComparable hn⟩

end

section
variable (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))

/-- What every question about an input kind shares, from the state at `v0` on and the input's terms after it: the
step's terms, the side conditions (the codes and sites fit, the invariants' codes and instance checks run), the
invariants holding on the state, and the script around a question's own assertions. Its context asserts the state's
(`stateContext`), the input's well-formed slots, an instance for exactly the keys `instances` gives at the records
(`shapesT`, as every state a run reaches has, `Step.KeysOk`), the case the questions are about, and the state and the
input within the written bounds (`boundsT`, `inputT`). -/
structure StepAsk (v : ServiceV) (k : StepKind) where
  t : EncodedStep L v k
  side : TTerm .bool
  held : TTerm .bool
  base : TypedScript

def stepAsk (coded : StateCoded L v) (inp : SymInput L v (shapes v) senv.nT) : Except EncodeGap
    (StepAsk L v inp.stepKind) := do
  let S : SymState L v (shapes v) := SymState.vars (L := L) 0
  let t ← encodeStep L T P v senv S inp
  let ctx := stateContext coded
  let iwf ← need (lacksDatas inp.dataTys) (inp.wf L)
  let shape ← shapesT L senv.tys.records v.machines senv.tys.keys S.machines S.records
  let (rules, ci) ← encodeInvariants L senv.rules senv.tys.records t.service.invariants S.records
  let (checks, ck) ← encodeInstChecks L T senv.rules v.machines senv.machines S.machines S.records.raw S.now.raw
  let held := andT (allT (rules.map (·.2))) (allT (checks.toList.map instHoldT))
  let side := andT t.codes (andT t.sites (andT t.service.invariantsFits (andT ci ck)))
  let tys := stateTys v (shapes v) ++ inp.tys
  let vars ← tys.mapM fun ty => need (lacks ty) (L.srt? ty)
  let dts ← need (.layout (.type v.records)) L.datatypes?
  pure ⟨t, side, held, ⟨dts, tys, vars, [ctx.wf.raw, iwf.raw, ctx.below.raw, ctx.names.raw, t.out.case.raw, shape.raw] ++
    (asking [boundsT L S.records S.machines, inputT L inp]).map TTerm.raw, []⟩⟩

variable {L} in
/-- A question about the input kind: the shared script with the question's own assertions. -/
def StepAsk.script {w : ServiceV} {k : StepKind} (a : StepAsk L w k) (asserts : List (TTerm .bool)) : TypedScript :=
  { a.base with asserts := asserts.map TTerm.raw }

end

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}
  {coded : StateCoded L v}

theorem mapM_need {α : Type} {w : Ty → EncodeGap} {f : Ty → Option α} : {tys : List Ty} → {xs : List α} →
    tys.mapM (fun t => need (w t) (f t)) = .ok xs → tys.mapM f = some xs
  | [], xs, h => by simp only [List.mapM_nil] at h ⊢; cases pure_ok.1 h; rfl
  | t :: tys, xs, h => by
    simp only [List.mapM_cons] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok.1 h
    obtain ⟨ys, hys, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    simp [need_ok.1 hx, mapM_need hys]

/-- What `stepAsk` built an input kind's questions from, by name: the step's terms, the script's variables and
datatypes, its context's parts, and the invariants' terms that `held` and `side` read. -/
structure StepAskOk (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v) (inp : SymInput L v (shapes v) senv.nT) (a : StepAsk L v inp.stepKind) : Prop where
  step : encodeStep L T P v senv (SymState.vars (L := L) 0) inp = .ok a.t
  tys : a.base.tys = stateTys v (shapes v) ++ inp.tys
  dts : L.datatypes? = some a.base.datatypes
  vars : a.base.tys.mapM L.srt? = some a.base.vars
  context : ∃ iwf shape, inp.wf L = some iwf ∧
    shapesT L senv.tys.records v.machines senv.tys.keys (SymState.vars (L := L) (v := v) (shs := shapes v) 0).machines
      (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records = .ok shape ∧
    a.base.context = [(stateContext coded).wf.raw, iwf.raw, (stateContext coded).below.raw,
      (stateContext coded).names.raw, a.t.out.case.raw, shape.raw] ++
      (asking [boundsT L (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records (SymState.vars (L := L) (v := v) (shs := shapes v) 0).machines, inputT L inp]).map TTerm.raw
  invariants : ∃ rules ci checks ck,
    encodeInvariants L senv.rules senv.tys.records a.t.service.invariants (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records =
      .ok (rules, ci) ∧
    encodeInstChecks L T senv.rules v.machines senv.machines (SymState.vars (L := L) (v := v) (shs := shapes v) 0).machines (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records.raw
      (SymState.vars (L := L) (v := v) (shs := shapes v) 0).now.raw = .ok (checks, ck) ∧
    a.held = andT (allT (rules.map (·.2))) (allT (checks.toList.map instHoldT)) ∧
    a.side = andT a.t.codes (andT a.t.sites (andT a.t.service.invariantsFits (andT ci ck)))

theorem stepAsk_ok {inp : SymInput L v (shapes v) senv.nT} {a : StepAsk L v inp.stepKind}
    (ha : stepAsk L T P v senv coded inp = .ok a) : StepAskOk L T P v senv coded inp a := by
  simp only [stepAsk] at ha
  obtain ⟨t, ht, ha⟩ := bind_ok.1 ha
  obtain ⟨iwf, hiwf, ha⟩ := bind_ok.1 ha
  obtain ⟨shape, hshape, ha⟩ := bind_ok.1 ha
  obtain ⟨⟨rules, ci⟩, hrules, ha⟩ := bind_ok.1 ha
  obtain ⟨⟨checks, ck⟩, hchecks, ha⟩ := bind_ok.1 ha
  obtain ⟨vars, hvars, ha⟩ := bind_ok.1 ha
  obtain ⟨dts, hdts, ha⟩ := bind_ok.1 ha
  cases pure_ok.1 ha
  exact ⟨ht, rfl, need_ok.1 hdts, mapM_need hvars, ⟨iwf, shape, need_ok.1 hiwf, hshape, rfl⟩,
    ⟨rules, ci, checks, ck, hrules, hchecks, rfl, rfl⟩⟩

end

section
variable (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))

variable {L} in
/-- The bound question of an input kind: the side conditions fail or, with the invariants, the step's condition. -/
def StepAsk.bound {w : ServiceV} {k : StepKind} (a : StepAsk L w k) : TypedScript := a.script [.or (.not a.side) (andT a.held (.not a.t.cond))]

variable {L} in
/-- A question that the step from a state whose invariants hold, within the side conditions and the step's
condition, does what `goal` says. -/
def StepAsk.ask {w : ServiceV} {k : StepKind} (a : StepAsk L w k) (goal : TTerm .bool) : TypedScript := a.script [a.side, a.held, a.t.cond, goal]

/-- The targets of a service and their questions for one input kind: the bound question, and for each target the
step's terms name (`StepOut.targets`: the invariants of its end, its command's `ensures` rules, the targets of the own
kinds its cascade can queue and the cascade bound) a step question that the step breaks it. So where every question
is unsat, no state of that shape with its invariants holding has a step of the kind that breaks the target. Which
targets get a question is read off the step's structure; a goal false by its terms only marks its question decided. -/
def questions (coded : StateCoded L v) (inp : SymInput L v (shapes v) senv.nT) :
    Except EncodeGap (List FaultTarget × List (Question L v (shapes v) senv.nT)) := do
  let a ← stepAsk L T P v senv coded inp
  let cmd := inp.command?
  let targets := dedupBy (· == ·) (a.t.out.targets cmd)
  pure (targets, ⟨inp, none, a.bound, false⟩ :: targets.map fun g =>
    ⟨inp, some g, a.ask (a.t.out.breaks cmd g), (a.t.out.breaks cmd g).raw.const?.map Val.toBool == some false⟩)

/-- A decided question has no model: its goal is false in every one. -/
theorem questions_decided {coded : StateCoded L v} {inp : SymInput L v (shapes v) senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v (shapes v) senv.nT)} (hq : questions L T P v senv coded inp = .ok (gs, qs)) :
    ∀ q ∈ qs, q.decided = true → ∀ M, ∃ a ∈ q.script.asserts, ¬ HoldsRaw M a := by
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  have hx : ∀ X, (a.script X).asserts = X.map TTerm.raw := fun _ => rfl
  intro q hq' hd M
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · cases hd
  · simp only [beq_iff_eq, Option.map_eq_some_iff] at hd
    obtain ⟨w, hw, hwf⟩ := hd
    refine ⟨(a.t.out.breaks inp.command? g).raw, ?_, ?_⟩
    · simp only [Question.script, TypedScript.script, StepAsk.ask, List.mem_append, hx]
      exact .inr (by simp)
    · simp [HoldsRaw, Term.const?_denote M _ hw, hwf]

theorem questions_dts {coded : StateCoded L v} {inp : SymInput L v (shapes v) senv.nT} {gs : List FaultTarget} {qs : List (Question L v (shapes v) senv.nT)}
    (hq : questions L T P v senv coded inp = .ok (gs, qs)) : ∀ q ∈ qs, L.datatypes? = some q.ask.datatypes := by
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  intro q hq'
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · exact (stepAsk_ok ha).dts
  · exact (stepAsk_ok ha).dts

theorem questions_vars {coded : StateCoded L v} {inp : SymInput L v (shapes v) senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v (shapes v) senv.nT)} (hq : questions L T P v senv coded inp = .ok (gs, qs)) :
    ∀ q ∈ qs, q.ask.tys.mapM L.srt? = some q.ask.vars := by
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  intro q hq'
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · exact (stepAsk_ok ha).vars
  · exact (stepAsk_ok ha).vars

theorem questions_tys {coded : StateCoded L v} {inp : SymInput L v (shapes v) senv.nT} {gs : List FaultTarget} {qs : List (Question L v (shapes v) senv.nT)}
    (hq : questions L T P v senv coded inp = .ok (gs, qs)) : ∀ q ∈ qs, q.ask.tys = stateTys v
    (shapes v) ++ inp.tys := by
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  intro q hq'
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · exact (stepAsk_ok ha).tys
  · exact (stepAsk_ok ha).tys

end

end Tazuna.Smt
