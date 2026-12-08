import Tazuna.Smt.Step
import Tazuna.Smt.Solver
import Tazuna.Smt.Names
import Tazuna.Smt.Shape
import Tazuna.Semantics.FaultTarget

namespace Tazuna.Smt

open Tazuna.Ir

def ruleNames (rules : List (String × Term .bool)) : List String := dedupBy (· == ·) (rules.map (·.1))

def brokenT (sel : String) (rules : List (String × Term .bool)) : Term .bool :=
  anyT (rules.filterMap fun r => if r.1 = sel then some (.not r.2) else none)

def instBrokenT (sel : String) (checks : List InstanceChecks) : Term .bool :=
  anyT (checks.flatMap fun cs => cs.slots.map fun c => .and c.occupied (brokenT sel c.rules))

def instHoldT (checks : InstanceChecks) : Term .bool :=
  allT (checks.slots.map fun c => .or (.not c.occupied) (allT (c.rules.map (·.2))))

def invariantTargets {v : ServiceV} (rules : List (String × Term .bool)) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List FaultTarget :=
  (ruleNames rules).map (.invariant none) ++
    checks.toSigma.flatMap fun ⟨m, cs⟩ => (ruleNames (cs.slots.flatMap (·.rules))).map (.invariant (some m.name))

section
variable {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

inductive SlotRole where
  | int | data
deriving DecidableEq

def SymInput.slots : SymInput L v shs n → List (Ty × SlotRole)
  | .command i .. => [(v.caller, .data), ((v.commands.get i).input, .data)]
  | .query i .. => [(v.caller, .data), ((v.queries.get i).input, .data)]
  | .answer k .. => [(.int, .int), (answerTy shs[k].output shs[k].rejection, .data)]
  | .unmatched t .. => [(.int, .int), (t, .data)]
  | .event i _ => [((v.subscriptions.get i).event, .data)]
  | .clock _ none => [(.int, .int)]
  | .clock _ (some ⟨j, _⟩) => [(.int, .int), ((v.machines.get j).key, .data)]

def SymInput.tys (inp : SymInput L v shs n) : List Ty := inp.slots.map (·.1)

def SymInput.dataTys (inp : SymInput L v shs n) : List Ty := (inp.slots.filter (·.2 == .data)).map (·.1)

theorem SymInput.mem_tys_of_dataTys {inp : SymInput L v shs n} {t : Ty} (h : t ∈ inp.dataTys) : t ∈ inp.tys := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact List.mem_map_of_mem (List.mem_filter.1 hx).1

def SymInput.terms : SymInput L v shs n → List (Σ s, Term s)
  | .command _ caller input | .query _ caller input => [⟨_, caller⟩, ⟨_, input⟩]
  | .answer _ _ to value | .unmatched _ to value => [⟨_, to⟩, ⟨_, value⟩]
  | .event _ value => [⟨_, value⟩]
  | .clock time none => [⟨_, time⟩]
  | .clock time (some ⟨_, k⟩) => [⟨_, time⟩, ⟨_, k⟩]

def PickKind.all (v : ServiceV) : List (PickKind v) :=
  (List.finRange _).map .command ++ (List.finRange _).map .query ++ [.answer] ++ (List.finRange _).map .event ++
    .clock :: (List.finRange _).map .timer

theorem PickKind.mem_all {v : ServiceV} (k : PickKind v) : k ∈ PickKind.all v := by
  cases k <;> simp [PickKind.all]

def PickKind.inputs {L : Layout} {v : ServiceV} (shs : List (PendingShape v.event)) (n : Nat) (answers : Bool) :
    PickKind v → List (Nat → SymInput L v shs n)
  | .command i => [fun b => .command i (.var b) (.var (b + 1))]
  | .query i => [fun b => .query i (.var b) (.var (b + 1))]
  | .answer => if answers then (List.finRange shs.length).flatMap fun k => (List.finRange n).map fun j =>
      fun b => .answer k j (.var b) (.var (b + 1)) else []
  | .event i => [fun b => .event i (.var b)]
  | .clock => [fun b => .clock (.var b) none]
  | .timer j => if (v.machines.get j).timers.isSome then [fun b => .clock (.var b) (some ⟨j, .var (b + 1)⟩)] else []

def PickKind.writes {v : ServiceV} : PickKind v → Bool
  | .query _ => false
  | .command _ | .answer | .event _ | .clock | .timer _ => true

def stepInputs (v : ServiceV) (shs : List (PendingShape v.event)) (n b : Nat) : List (SymInput L v shs n) :=
  ((PickKind.all v).filter PickKind.writes).flatMap fun k => (k.inputs shs n true).map (· b)

theorem mem_stepInputs {v : ServiceV} {shs : List (PendingShape v.event)} {n b : Nat} {inp : SymInput L v shs n} :
    inp ∈ stepInputs v shs n b ↔
      (((∃ i, i ∈ List.finRange v.commands.length ∧ .command i (.var b) (.var (b + 1)) = inp) ∨
          ∃ k, k ∈ List.finRange shs.length ∧ ∃ j, j ∈ List.finRange n ∧ .answer k j (.var b) (.var (b + 1)) = inp) ∨
        ∃ i, i ∈ List.finRange v.subscriptions.length ∧ .event i (.var b) = inp) ∨
        inp = .clock (.var b) none ∨ ∃ j, j ∈ v.timed ∧ .clock (.var b) (some ⟨j, .var (b + 1)⟩) = inp := by
  have mem (k : PickKind v) (f : Nat → SymInput L v shs n) (hw : k.writes = true) (hf : f ∈ k.inputs shs n true) :
      f b ∈ stepInputs v shs n b :=
    List.mem_flatMap.2 ⟨k, List.mem_filter.2 ⟨k.mem_all, hw⟩, List.mem_map.2 ⟨f, hf, rfl⟩⟩
  constructor
  · intro h
    obtain ⟨k, hk, f, hf, rfl⟩ : ∃ k ∈ (PickKind.all v).filter PickKind.writes, ∃ f ∈ k.inputs shs n true, f b = inp := by
      simpa [stepInputs] using h
    cases k <;> simp [PickKind.inputs, PickKind.writes, ServiceV.timed] at hf hk ⊢
    · subst hf; exact .inl (.inl (.inl ⟨_, rfl⟩))
    · obtain ⟨k, j, rfl⟩ := hf; exact .inl (.inl (.inr ⟨k, j, rfl⟩))
    · subst hf; exact .inl (.inr ⟨_, rfl⟩)
    · subst hf; exact .inr (.inl rfl)
    · obtain ⟨ht, rfl⟩ := hf; exact .inr (.inr ⟨_, ht, rfl⟩)
  · rintro (((⟨i, -, rfl⟩ | ⟨k, -, j, -, rfl⟩) | ⟨i, -, rfl⟩) | rfl | ⟨j, hj, rfl⟩)
    · exact mem (.command i) (fun b => .command i (.var b) (.var (b + 1))) rfl (List.mem_singleton_self _)
    · exact mem .answer (fun b => .answer k j (.var b) (.var (b + 1))) rfl
        (List.mem_flatMap.2 ⟨k, List.mem_finRange k, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    · exact mem (.event i) (fun b => .event i (.var b)) rfl (List.mem_singleton_self _)
    · exact mem .clock (fun b => .clock (.var b) none) rfl (List.mem_singleton_self _)
    · exact mem (.timer j) (fun b => .clock (.var b) (some ⟨j, .var (b + 1)⟩)) rfl (by simp only [PickKind.inputs, (List.mem_filter.1 hj).2, ite_true, List.mem_singleton])

def SymInput.atFirst : SymInput L v shs n → Bool
  | .answer _ j _ _ => j.1 == 0
  | .command .. | .query .. | .unmatched .. | .event .. | .clock .. => true

/-- Whether an outside caller can send the step's inputs, as `Input.Routed` says of an input: not those of a command no
outside caller is listed for, which `step_command_own` settles without a question. -/
def SymInput.routed : SymInput L v shs n → Bool
  | .command i .. => hasOutside (v.commands.get i).callers
  | .query .. | .answer .. | .unmatched .. | .event .. | .clock .. => true

/-- The steps prove asks about: one per input an outside caller can send, an answer's at the first pending slot. -/
def proveInputs (v : ServiceV) (shs : List (PendingShape v.event)) (n b : Nat) : List (SymInput L v shs n) :=
  (stepInputs v shs n b).filter fun inp => inp.atFirst && inp.routed

theorem proveInputs_sub {v : ServiceV} {shs : List (PendingShape v.event)} {n b : Nat} {inp : SymInput L v shs n}
    (h : inp ∈ proveInputs v shs n b) : inp ∈ stepInputs v shs n b :=
  (List.mem_filter.1 h).1

end

def StepOut.reached {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {k : StepKind} : StepOut L v shs k → Term .bool
  | .command o => o.admittedAnd (andT o.decided.ok (allT (o.decided.ensures.map (·.2))))
  | .answer o => o.holds
  | .clock o => o.taken
  | _ => tt

abbrev AdmitOut.ensuresBroken {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {rej : Ty} (a : AdmitOut)
    (d : DecideOut L v shs rej) (rule : String) : Term .bool :=
  a.admittedAnd (andT d.ok (brokenT rule d.ensures))

def StepOut.finish? {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {k : StepKind} : StepOut L v shs k → Option (FinishOut L v shs)
  | .command o => some o.finish
  | .answer o => some o.finish
  | .event o => some o
  | .clock o => some o.finish
  | _ => none

def machineChecks {v : ServiceV} (name : String) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List InstanceChecks :=
  checks.toSigma.filterMap fun ⟨m, cs⟩ => if m.name = name then some cs else none

def FinishOut.broken {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (fo : FinishOut L v shs) (mach : Option String) (rule : String) : Term .bool :=
  match mach with
  | none => brokenT rule fo.invariants
  | some m => instBrokenT rule (machineChecks m fo.checks)

def StepOut.invTargets {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) : List FaultTarget :=
  match o.finish? with
  | some fo => invariantTargets fo.invariants fo.checks
  | none => []

section
variable {L : Layout} {v : ServiceV}

def OwnKindOut.targets {L : Layout} {shs : List (PendingShape v.event)} : OwnKindOut L v shs → List FaultTarget
  | .command name o => (ruleNames o.decided.ensures).map (.ensures name) ++ [.effect name]
  | .query name _ | .missing name => [.effect name]

def OwnKindOut.breaks {L : Layout} {shs : List (PendingShape v.event)} : OwnKindOut L v shs → FaultTarget → Term .bool
  | .command name o, .ensures c rule =>
    if name = c then o.ensuresBroken o.decided rule
    else .bool false
  | .command name o, .effect c => if name = c then o.refused else .bool false
  | .query name o, .effect c => if name = c then o.refused else .bool false
  | .missing name, .effect c => if name = c then tt else .bool false
  | _, _ => .bool false

def SettleOut.targets {L : Layout} {shs : List (PendingShape v.event)} (o : SettleOut L v shs) : List FaultTarget :=
  o.steps.flatMap (fun st => st.2.kinds.flatMap (·.2.targets)) ++ [.cascade]

def SettleOut.breaks {L : Layout} {shs : List (PendingShape v.event)} (o : SettleOut L v shs) : FaultTarget → Term .bool
  | .cascade => o.over
  | g => anyT (o.steps.map fun st => andT st.1 (anyT (st.2.kinds.map fun k => andT k.1 (k.2.breaks g))))

def StepOut.topTargets {L : Layout} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) (cmd : Option String) : List FaultTarget :=
  match o, cmd with
  | .command co, some c => (ruleNames co.decided.ensures).map (.ensures c)
  | _, _ => []

def StepOut.topBreaks {L : Layout} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) (cmd : Option String) : FaultTarget → List (Term .bool)
  | .ensures c rule => match o with
    | .command co => if cmd = some c then
        [co.ensuresBroken co.decided rule]
      else []
    | _ => []
  | _ => []

def StepOut.targets {L : Layout} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) (cmd : Option String) : List FaultTarget :=
  o.invTargets ++ o.topTargets cmd ++ match o.finish? with
    | some fo => fo.settle.targets
    | none => []

def StepOut.breaks {L : Layout} {shs : List (PendingShape v.event)} {k : StepKind} (o : StepOut L v shs k) (cmd : Option String) : FaultTarget → Term .bool
  | .invariant mach rule => match o.finish? with
    | some fo => andT o.reached (andT (.not fo.settle.faultT) (fo.broken mach rule))
    | none => .bool false
  | g => anyT (o.topBreaks cmd g ++ match o.finish? with
    | some fo => [andT o.reached (fo.settle.breaks g)]
    | none => [])

end

def SymInput.command? {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} : SymInput L v shs n → Option String
  | .command i .. => some (v.commands.get i).name
  | _ => none

structure TypedScript where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  context : List (Term .bool)
  asserts : List (Term .bool)

def TypedScript.script (q : TypedScript) : Script :=
  { datatypes := q.datatypes, vars := q.vars, asserts := q.context ++ q.asserts, shows := List.range q.tys.length }

def TypedScript.contextScript (q : TypedScript) : Script := { q.script with asserts := q.context }

structure Question (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) (n : Nat) where
  input : SymInput L v shs n
  target : Option FaultTarget
  ask : TypedScript
  goalFalse : Bool

abbrev Question.script {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} (q : Question L v shs n) : Script :=
  q.ask.script

def stateTys (v : ServiceV) (shs : List (PendingShape v.event)) : List Ty :=
  StateField.all.map (StateField.ty v shs) ++ v.machines.map (·.table)

def stateWidth (v : ServiceV) : Nat := (stateTys v (shapes v)).length

theorem stateWidth_eq (v : ServiceV) : stateWidth v = StateField.all.length + v.machines.length := by
  simp [stateWidth, stateTys]

def lacksData (t : Ty) : EncodeGap :=
  if !t.embeddable then .unencodable (.unsortable t) else if !t.plainKeys then .unencodable (.tableKey t) else .layout (.type t)

def lacksDatas (ts : List Ty) : EncodeGap :=
  match ts.find? fun t => !(t.embeddable && t.plainKeys) with
  | some t => lacksData t
  | none => .layout (.type (.tuple ts))

structure StateContext where
  wf : Term .bool
  below : Term .bool
  names : Term .bool

section
variable {L : Layout} {v : ServiceV}

theorem namesStateT_isSome (coded : StateCoded L v) (S : SymState L v (shapes v)) : (namesStateT L S).isSome = true := by
  obtain ⟨⟨her, -⟩, hms, -, -, -⟩ := stateTysOk_iff.1 coded.ok
  obtain ⟨c1, h1⟩ := Option.isSome_iff_exists.1
    (atomsT_isSome (W := .names S.fresh) v.records (coded.has _ (by simp [stepTys])) her nofun S.records)
  obtain ⟨c2, h2⟩ := Option.isSome_iff_exists.1 (atomsMachinesT_isSome (W := .names S.fresh) v.machines
    (fun m hm => ⟨coded.has _ (table_mem_stepTys hm), (hms m hm).1, nofun⟩) S.machines)
  simp [namesStateT, h1, h2]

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
  have get : ∀ (x : Except EncodeGap (Term .bool)) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h)
    | .ok _, _ => rfl
  exact get _ _

theorem stateContext_holds {M : Model} {P : List AnySite}
    (chk : Checked P v) (coded : StateCoded L v) {s : State v}
    (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L = some s) (hsupp : Step.StateBelowCounter s) :
    Holds M (stateContext coded).wf ∧ Holds M (stateContext coded).below ∧ Holds M (stateContext coded).names := by
  obtain ⟨hwf, hb, hn⟩ := stateContext_ok coded
  have hR := decode_state hS
  exact ⟨wf_of_decodeState hwf hS, (pendingBelow_iff hR.pending hR.nextId hb).2 s.pending_lt,
    stateBelowCounter_names hR hsupp chk.recordsComparable chk.machinesComparable hn⟩

end

section
variable (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))

structure StepAsk (v : ServiceV) (k : StepKind) where
  t : EncodedStep L v k
  side : Term .bool
  held : Term .bool
  base : TypedScript

def stepAsk (coded : StateCoded L v) (inp : SymInput L v (shapes v) senv.nT) : Except EncodeGap
    (StepAsk L v inp.stepKind) := do
  let S : SymState L v (shapes v) := SymState.vars (L := L) 0
  let t ← encodeStep L P v senv S inp
  let ctx := stateContext coded
  let iwf ← need (lacksDatas inp.dataTys) (inp.wf L)
  let shape ← shapesT L senv.tys.records v.machines senv.tys.keys S.machines S.records
  let (rules, ci) ← encodeInvariants L senv.tys.records t.service.invariants S.records
  let (checks, ck) ← encodeInstChecks L v.machines senv.machines S.machines S.records S.now
  let held := andT (allT (rules.map (·.2))) (allT (checks.toList.map instHoldT))
  let side := andT t.codes (andT t.sites (andT t.service.invariantsFits (andT ci ck)))
  let tys := stateTys v (shapes v) ++ inp.tys
  let vars ← tys.mapM fun ty => need (lacks ty) (L.sort? ty)
  let dts ← need (.layout (.type v.records)) L.datatypes?
  pure ⟨t, side, held, ⟨dts, tys, vars, [ctx.wf, iwf, ctx.below, ctx.names, t.out.case, shape] ++
    asking [boundsT L S.records S.machines, inputT L inp], []⟩⟩

variable {L} in
def StepAsk.script {w : ServiceV} {k : StepKind} (a : StepAsk L w k) (asserts : List (Term .bool)) : TypedScript :=
  { a.base with asserts }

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

structure StepAskOk (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v) (inp : SymInput L v (shapes v) senv.nT) (a : StepAsk L v inp.stepKind) : Prop where
  step : encodeStep L P v senv (SymState.vars (L := L) 0) inp = .ok a.t
  tys : a.base.tys = stateTys v (shapes v) ++ inp.tys
  dts : L.datatypes? = some a.base.datatypes
  vars : a.base.tys.mapM L.sort? = some a.base.vars
  context : ∃ iwf shape, inp.wf L = some iwf ∧
    shapesT L senv.tys.records v.machines senv.tys.keys (SymState.vars (L := L) (v := v) (shs := shapes v) 0).machines
      (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records = .ok shape ∧
    a.base.context = [(stateContext coded).wf, iwf, (stateContext coded).below,
      (stateContext coded).names, a.t.out.case, shape] ++
      asking [boundsT L (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records (SymState.vars (L := L) (v := v) (shs := shapes v) 0).machines, inputT L inp]
  invariants : ∃ rules ci checks ck,
    encodeInvariants L senv.tys.records a.t.service.invariants (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records =
      .ok (rules, ci) ∧
    encodeInstChecks L v.machines senv.machines (SymState.vars (L := L) (v := v) (shs := shapes v) 0).machines (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records
      (SymState.vars (L := L) (v := v) (shs := shapes v) 0).now = .ok (checks, ck) ∧
    a.held = andT (allT (rules.map (·.2))) (allT (checks.toList.map instHoldT)) ∧
    a.side = andT a.t.codes (andT a.t.sites (andT a.t.service.invariantsFits (andT ci ck)))

theorem stepAsk_ok {inp : SymInput L v (shapes v) senv.nT} {a : StepAsk L v inp.stepKind}
    (ha : stepAsk L P v senv coded inp = .ok a) : StepAskOk L P v senv coded inp a := by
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
def StepAsk.bound {w : ServiceV} {k : StepKind} (a : StepAsk L w k) : TypedScript := a.script [.or (.not a.side) (andT a.held (.not a.t.cond))]

variable {L} in
def StepAsk.ask {w : ServiceV} {k : StepKind} (a : StepAsk L w k) (goal : Term .bool) : TypedScript := a.script [a.side, a.held, a.t.cond, goal]

def questions (coded : StateCoded L v) (inp : SymInput L v (shapes v) senv.nT) :
    Except EncodeGap (List FaultTarget × List (Question L v (shapes v) senv.nT)) := do
  let a ← stepAsk L P v senv coded inp
  let cmd := inp.command?
  let targets := dedupBy (· == ·) (a.t.out.targets cmd)
  pure (targets, ⟨inp, none, a.bound, false⟩ :: targets.map fun g =>
    ⟨inp, some g, a.ask (a.t.out.breaks cmd g), (a.t.out.breaks cmd g).isFalse⟩)

theorem questions_goalFalse {coded : StateCoded L v} {inp : SymInput L v (shapes v) senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v (shapes v) senv.nT)} (hq : questions L P v senv coded inp = .ok (gs, qs)) :
    ∀ q ∈ qs, q.goalFalse = true → ∀ M, ∃ a ∈ q.script.asserts, ¬ Holds M a := by
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  have hx : ∀ X, (a.script X).asserts = X := fun _ => rfl
  intro q hq' hd M
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · cases hd
  · refine ⟨a.t.out.breaks inp.command? g, ?_, Term.not_holds_of_isFalse M hd⟩
    simp only [Question.script, TypedScript.script, StepAsk.ask, List.mem_append, hx]
    exact .inr (by simp)

theorem questions_dts {coded : StateCoded L v} {inp : SymInput L v (shapes v) senv.nT} {gs : List FaultTarget} {qs : List (Question L v (shapes v) senv.nT)}
    (hq : questions L P v senv coded inp = .ok (gs, qs)) : ∀ q ∈ qs, L.datatypes? = some q.ask.datatypes := by
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  intro q hq'
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · exact (stepAsk_ok ha).dts
  · exact (stepAsk_ok ha).dts

theorem questions_vars {coded : StateCoded L v} {inp : SymInput L v (shapes v) senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v (shapes v) senv.nT)} (hq : questions L P v senv coded inp = .ok (gs, qs)) :
    ∀ q ∈ qs, q.ask.tys.mapM L.sort? = some q.ask.vars := by
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  intro q hq'
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · exact (stepAsk_ok ha).vars
  · exact (stepAsk_ok ha).vars

theorem questions_tys {coded : StateCoded L v} {inp : SymInput L v (shapes v) senv.nT} {gs : List FaultTarget} {qs : List (Question L v (shapes v) senv.nT)}
    (hq : questions L P v senv coded inp = .ok (gs, qs)) : ∀ q ∈ qs, q.ask.tys = stateTys v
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
