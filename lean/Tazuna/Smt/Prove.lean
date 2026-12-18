import Tazuna.Smt.Step
import Tazuna.Smt.Solver
import Tazuna.Smt.Names
import Tazuna.Smt.Shape
import Tazuna.Semantics.FaultTarget

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def ruleNames (rules : List (String × Term .bool)) : List String := dedupBy (· == ·) (rules.map (·.1))

def brokenT (sel : String) (rules : List (String × Term .bool)) : Term .bool :=
  anyT (rules.filterMap fun r => if r.1 = sel then some (.not r.2) else none)

def instBrokenT (sel : String) (checks : List InstanceChecks) : Term .bool :=
  anyT (checks.flatMap fun cs => cs.slots.map fun c => .and c.occupied (brokenT sel c.rules))

def instHoldT (checks : InstanceChecks) : Term .bool :=
  allT (checks.slots.map fun c => .or (.not c.occupied) (allT (c.rules.map (·.2))))

def invariantTargets {v : ServiceV T} (rules : List (String × Term .bool)) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List FaultTarget :=
  (ruleNames rules).map (.invariant none) ++
    checks.toSigma.flatMap fun ⟨m, cs⟩ => (ruleNames (cs.slots.flatMap (·.rules))).map (.invariant (some m.name))

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

inductive SlotRole where
  | int | value
deriving DecidableEq

def SymInput.slots : SymInput L v lf n → List (Ty × SlotRole)
  | .command i .. => [(v.caller, .value), ((v.commands.get i).payload, .value)]
  | .query i .. => [(v.caller, .value), ((v.queries.get i).payload, .value)]
  | .response k .. => [(.int, .int), (responseTy lf.shapes[k].result lf.shapes[k].rejection, .value)]
  | .event i _ => [((v.subscriptions.get i).event, .value)]
  | .clock _ => [(.int, .int)]
  | .timer j _ => [((v.machines.get j).key, .value)]

def SymInput.tys (inp : SymInput L v lf n) : List Ty := inp.slots.map (·.1)

theorem SymInput.sorts_eq (h : InputsCoded L lf) : (inp : SymInput L v lf n) → inp.tys.mapM L.sort? = some (inp.sorts h)
  | .command i .. => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, h.caller.sort_eq, (h.command i).sort_eq]; rfl
  | .query i .. => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, h.caller.sort_eq, (h.query i).sort_eq]; rfl
  | .response k .. => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, (h.response k).sort_eq]; rfl
  | .event i _ => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, (h.event i).sort_eq]; rfl
  | .clock _ => rfl
  | .timer j _ => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, (h.key j).sort_eq]; rfl

def SymInput.valueTys (inp : SymInput L v lf n) : List Ty := (inp.slots.filter (·.2 == .value)).map (·.1)

theorem SymInput.mem_tys_of_valueTys {inp : SymInput L v lf n} {t : Ty} (h : t ∈ inp.valueTys) : t ∈ inp.tys := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact List.mem_map_of_mem (List.mem_filter.1 hx).1

def SymInput.terms : SymInput L v lf n → List (Σ s, Term s)
  | .command _ caller payload | .query _ caller payload => [⟨_, caller⟩, ⟨_, payload⟩]
  | .response _ _ to value => [⟨_, to⟩, ⟨_, value⟩]
  | .event _ value => [⟨_, value⟩]
  | .clock advance => [⟨_, advance⟩]
  | .timer _ k => [⟨_, k⟩]

def PickKind.all (v : ServiceV T) : List (PickKind v) :=
  (List.finRange _).map .command ++ (List.finRange _).map .query ++ [.response] ++ (List.finRange _).map .event ++
    .clock :: (List.finRange _).map .timer

theorem PickKind.mem_all {v : ServiceV T} (k : PickKind v) : k ∈ PickKind.all v := by
  cases k <;> simp [PickKind.all]

def PickKind.inputs {L : Layout} {v : ServiceV T} (lf : LayoutFacts v) (n : Nat) (responses : Bool) :
    PickKind v → List (Nat → SymInput L v lf n)
  | .command i => [fun b => .command i (.var b) (.var (b + 1))]
  | .query i => [fun b => .query i (.var b) (.var (b + 1))]
  | .response => if responses then (List.finRange lf.shapes.length).flatMap fun k => (List.finRange n).map fun j =>
      fun b => .response k j (.var b) (.var (b + 1)) else []
  | .event i => [fun b => .event i (.var b)]
  | .clock => [fun b => .clock (.var b)]
  | .timer j => if (v.machines.get j).timers.isSome then [fun b => .timer j (.var b)] else []

def PickKind.writes {v : ServiceV T} : PickKind v → Bool
  | .query _ => false
  | .command _ | .response | .event _ | .clock | .timer _ => true

def stepInputs (v : ServiceV T) (lf : LayoutFacts v) (n b : Nat) : List (SymInput L v lf n) :=
  ((PickKind.all v).filter PickKind.writes).flatMap fun k => (k.inputs lf n true).map (· b)

theorem mem_stepInputs {n b : Nat} {inp : SymInput L v lf n} :
    inp ∈ stepInputs v lf n b ↔
      (((∃ i, i ∈ List.finRange v.commands.length ∧ .command i (.var b) (.var (b + 1)) = inp) ∨
          ∃ k, k ∈ List.finRange lf.shapes.length ∧ ∃ j, j ∈ List.finRange n ∧ .response k j (.var b) (.var (b + 1)) = inp) ∨
        ∃ i, i ∈ List.finRange v.subscriptions.length ∧ .event i (.var b) = inp) ∨
        inp = .clock (.var b) ∨ ∃ j, j ∈ v.timed ∧ .timer j (.var b) = inp := by
  have mem (k : PickKind v) (f : Nat → SymInput L v lf n) (hw : k.writes = true) (hf : f ∈ k.inputs lf n true) :
      f b ∈ stepInputs v lf n b :=
    List.mem_flatMap.2 ⟨k, List.mem_filter.2 ⟨k.mem_all, hw⟩, List.mem_map.2 ⟨f, hf, rfl⟩⟩
  constructor
  · intro h
    obtain ⟨k, hk, f, hf, rfl⟩ : ∃ k ∈ (PickKind.all v).filter PickKind.writes, ∃ f ∈ k.inputs lf n true, f b = inp := by
      simpa [stepInputs] using h
    cases k <;> simp [PickKind.inputs, PickKind.writes, ServiceV.timed] at hf hk ⊢
    · subst hf; exact .inl (.inl (.inl ⟨_, rfl⟩))
    · obtain ⟨k, j, rfl⟩ := hf; exact .inl (.inl (.inr ⟨k, j, rfl⟩))
    · subst hf; exact .inl (.inr ⟨_, rfl⟩)
    · subst hf; exact .inr (.inl rfl)
    · obtain ⟨ht, rfl⟩ := hf; exact .inr (.inr ⟨_, ht, rfl⟩)
  · rintro (((⟨i, -, rfl⟩ | ⟨k, -, j, -, rfl⟩) | ⟨i, -, rfl⟩) | rfl | ⟨j, hj, rfl⟩)
    · exact mem (.command i) (fun b => .command i (.var b) (.var (b + 1))) rfl (List.mem_singleton_self _)
    · exact mem .response (fun b => .response k j (.var b) (.var (b + 1))) rfl
        (List.mem_flatMap.2 ⟨k, List.mem_finRange k, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    · exact mem (.event i) (fun b => .event i (.var b)) rfl (List.mem_singleton_self _)
    · exact mem .clock (fun b => .clock (.var b)) rfl (List.mem_singleton_self _)
    · exact mem (.timer j) (fun b => .timer j (.var b)) rfl (by simp only [PickKind.inputs, (List.mem_filter.1 hj).2, ite_true, List.mem_singleton])

def SymInput.atFirst : SymInput L v lf n → Bool
  | .response _ j _ _ => j.1 == 0
  | .command .. | .query .. | .event .. | .clock .. | .timer .. => true

/-- The steps prove asks about: one per input, a response's at the first pending slot. -/
def proveInputs (v : ServiceV T) (lf : LayoutFacts v) (n b : Nat) : List (SymInput L v lf n) :=
  (stepInputs v lf n b).filter (·.atFirst)

theorem proveInputs_sub {n b : Nat} {inp : SymInput L v lf n}
    (h : inp ∈ proveInputs v lf n b) : inp ∈ stepInputs v lf n b :=
  (List.mem_filter.1 h).1

end

def StepOut.reached {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind} : StepOut L v lf k → Term .bool
  | .command o => o.admittedAnd (andT o.decided.ok (allT (o.decided.ensures.map (·.2))))
  | .response o => o.holds
  | .clock o => o.taken
  | _ => tt

abbrev AdmitOut.ensuresBroken {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} (a : AdmitOut)
    (d : DecideOut L v lf rej) (rule : String) : Term .bool :=
  a.admittedAnd (andT d.ok (brokenT rule d.ensures))

def StepOut.finish? {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind} : StepOut L v lf k → Option (FinishOut L v lf)
  | .command o => some o.finish
  | .response o => some o.finish
  | .event o => some o
  | .clock o => some o.finish
  | _ => none

def machineChecks {v : ServiceV T} (name : String) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List InstanceChecks :=
  checks.toSigma.filterMap fun ⟨m, cs⟩ => if m.name = name then some cs else none

def FinishOut.broken {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (fo : FinishOut L v lf) (mach : Option String) (rule : String) : Term .bool :=
  match mach with
  | none => brokenT rule fo.invariants
  | some m => instBrokenT rule (machineChecks m fo.checks)

def StepOut.invTargets {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) : List FaultTarget :=
  match o.finish? with
  | some fo => invariantTargets fo.invariants fo.checks
  | none => []

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

def OwnKindOut.targets {L : Layout} {lf : LayoutFacts v} : OwnKindOut L v lf → List FaultTarget
  | .command name o => (ruleNames o.decided.ensures).map (.ensures name) ++ [.ownRequest name]
  | .query name _ => [.ownRequest name]

def OwnKindOut.breaks {L : Layout} {lf : LayoutFacts v} : OwnKindOut L v lf → FaultTarget → Term .bool
  | .command name o, .ensures c rule =>
    if name = c then andT (allT (o.rules.map (·.2))) (andT o.decided.ok (brokenT rule o.decided.ensures))
    else .bool false
  | .command name o, .ownRequest c => if name = c then o.inadmissible else .bool false
  | .query name o, .ownRequest c => if name = c then o.inadmissible else .bool false
  | _, _ => .bool false

def SettleOut.targets {L : Layout} {lf : LayoutFacts v} (o : SettleOut L v lf) : List FaultTarget :=
  o.steps.flatMap (fun st => st.2.kinds.flatMap (·.2.targets)) ++ [.cascade]

def SettleOut.breaks {L : Layout} {lf : LayoutFacts v} (o : SettleOut L v lf) : FaultTarget → Term .bool
  | .cascade => o.over
  | g => anyT (o.steps.map fun st => andT st.1 (anyT (st.2.kinds.map fun k => andT k.1 (k.2.breaks g))))

def StepOut.topTargets {L : Layout} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) : List FaultTarget :=
  match o, cmd with
  | .command co, some c => (ruleNames co.decided.ensures).map (.ensures c)
  | _, _ => []

def StepOut.topBreaks {L : Layout} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) : FaultTarget → List (Term .bool)
  | .ensures c rule => match o with
    | .command co => if cmd = some c then
        [co.ensuresBroken co.decided rule]
      else []
    | _ => []
  | _ => []

def StepOut.targets {L : Layout} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) : List FaultTarget :=
  o.invTargets ++ o.topTargets cmd ++ match o.finish? with
    | some fo => fo.settle.targets
    | none => []

def StepOut.breaks {L : Layout} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) : FaultTarget → Term .bool
  | .invariant mach rule => match o.finish? with
    | some fo => andT o.reached (andT (.not fo.settle.faultT) (fo.broken mach rule))
    | none => .bool false
  | g => anyT (o.topBreaks cmd g ++ match o.finish? with
    | some fo => [andT o.reached (fo.settle.breaks g)]
    | none => [])

end

def SymInput.command? {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} : SymInput L v lf n → Option String
  | .command i .. => some (v.commands.get i).name
  | _ => none

structure TypedScript where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  context : List (Term .bool)
  asserts : List (Term .bool)

/-- The question with its assertions as trees, as the solver is asked it. -/
def TypedScript.tree (q : TypedScript) : TreeScript :=
  { datatypes := q.datatypes, vars := q.vars, asserts := q.context ++ q.asserts, shows := List.range q.tys.length }

/-- The question's script, its assertions interned. -/
def TypedScript.script (q : TypedScript) : Script := q.tree.script

def TypedScript.contextScript (q : TypedScript) : TreeScript := { q.tree with asserts := q.context }

/-- The question sent after its context, built for it alone. -/
def TypedScript.prefixed (q : TypedScript) (header : List String) : Prefixed :=
  ⟨SharedPrefix.later q.contextScript [q.asserts] header, ⟨0, by simp⟩⟩

structure Question (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  input : SymInput L v lf n
  target : Option FaultTarget
  ask : TypedScript
  goalFalse : Bool

abbrev Question.tree {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (q : Question L v lf n) : TreeScript :=
  q.ask.tree

def stateTys (v : ServiceV T) : List Ty :=
  StateField.all.map (StateField.ty v) ++ v.machines.map (·.table)

def stateWidth (v : ServiceV T) : Nat := (stateTys v).length

theorem stateWidth_eq (v : ServiceV T) : stateWidth v = StateField.all.length + v.machines.length := by
  simp [stateWidth, stateTys]

structure StateContext where
  wf : Term .bool
  below : Term .bool
  names : Term .bool

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem namesStateT_isSome (lf : LayoutFacts v) (coded : StateCoded L lf) (S : SymState L v) :
    (namesStateT L S).isSome = true := by
  obtain ⟨⟨her, -⟩, hms, -, -, -⟩ := stateTysOk_iff.1 coded.ok
  obtain ⟨c1, h1⟩ := Option.isSome_iff_exists.1 (atomsT_isSome (W := .names S.fresh) v.data
    (lf.has_state data_mem_stateTys (coded.has _ (by simp [stepTys]))) her nofun S.data)
  obtain ⟨c2, h2⟩ := Option.isSome_iff_exists.1 (atomsMachinesT_isSome (W := .names S.fresh) v.machines
    (fun m hm => ⟨lf.has_state (table_mem_stateTys hm) (coded.has _ (table_mem_stepTys hm)), (hms m hm).1, nofun⟩)
    S.machines)
  simp [namesStateT, h1, h2]

theorem stateTys_sorted (lf : LayoutFacts v) (coded : StateCoded L lf) : ∀ t ∈ stateTys v, (L.sort? t).isSome = true := by
  obtain ⟨⟨her, -⟩, hms, hep, -, -⟩ := stateTysOk_iff.1 coded.ok
  intro t ht
  simp only [stateTys, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨f, -, rfl⟩ | ⟨m, hm, rfl⟩
  · cases f
    · exact sort?_of_has _ (coded.has _ (by simp [stepTys, StateField.ty])) (lf.sorted_state data_mem_stateTys her)
    · rfl
    · rfl
    · rfl
    · exact sort?_of_has _ (coded.has _ (by simp [stepTys, StateField.ty]))
        (sorted_of_embeddable _ (embeddable_pending (lf.entry_embeddable fun t ht => (hep t ht).1)))
  · exact sort?_of_has _ (coded.has _ (table_mem_stepTys hm)) (lf.sorted_state (table_mem_stateTys hm) (hms m hm).1)

/-- The sorts of the state's terms. -/
def stateSorts (lf : LayoutFacts v) (coded : StateCoded L lf) : List SmtSort :=
  ((stateTys v).mapM L.sort?).get ((mapM_isSome_iff _ _).2 (stateTys_sorted lf coded))

theorem stateSorts_eq (lf : LayoutFacts v) (coded : StateCoded L lf) :
    (stateTys v).mapM L.sort? = some (stateSorts (L := L) lf coded) :=
  (Option.some_get _).symm

def stateContext (lf : LayoutFacts v) (coded : StateCoded L lf) : StateContext :=
  let S : SymState L v := SymState.vars (L := L) 0
  ⟨(S.wf L lf).get (wf_isSome lf coded S),
    (pendingBelowT L lf S.pending S.nextId).toOption.get (pendingBelowT_isSome coded _ _),
    (namesStateT L S).get (namesStateT_isSome lf coded S)⟩

theorem stateContext_ok {lf : LayoutFacts v} (coded : StateCoded L lf) :
    (SymState.vars (L := L) 0 : SymState L v).wf L lf = some (stateContext lf coded).wf ∧
      pendingBelowT L lf (SymState.vars (L := L) (v := v) 0).pending (SymState.vars (L := L) (v := v) 0).nextId =
        .ok (stateContext lf coded).below ∧
      namesStateT L (SymState.vars (L := L) 0 : SymState L v) = some (stateContext lf coded).names := by
  refine ⟨by simp [stateContext], ?_, by simp [stateContext]⟩
  have get : ∀ (x : Except EncodeGaps (Term .bool)) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h)
    | .ok _, _ => rfl
  exact get _ _

theorem stateContext_holds {M : SolverModel} {P : List (AnySite T)} {lf : LayoutFacts v}
    (chk : Checked P v) (coded : StateCoded L lf) {s : State v}
    (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s) (hsupp : Step.StateBelowCounter s) :
    Holds M (stateContext lf coded).wf ∧ Holds M (stateContext lf coded).below ∧ Holds M (stateContext lf coded).names := by
  obtain ⟨hwf, hb, hn⟩ := stateContext_ok coded
  have hR := decode_state hS
  exact ⟨wf_of_decodeState hwf hS, (pendingBelow_iff hR.pending hR.nextId hb).2 s.pending_lt,
    stateBelowCounter_names hR hsupp chk.dataComparable chk.machinesComparable hn⟩

end

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)

structure StepAsk (v : ServiceV T) (lf : LayoutFacts v) (k : StepKind) where
  t : EncodedStep L v lf k
  side : Term .bool
  held : Term .bool
  base : TypedScript

def stepAsk (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) : StepAsk L v lf inp.stepKind :=
  let S : SymState L v := SymState.vars (L := L) 0
  let t := encodeStep L P v senv S inp
  let ctx := stateContext lf coded
  let iwf := inp.wfT senv.inputs
  let shape := shapesT L senv.tys.data v.machines senv.machines S.machines S.data
  let (rules, ci) := encodeInvariants L senv.tys.data t.service.invariants S.data
  let (checks, ck) := encodeInstChecks L v.machines senv.machines S.machines S.data S.now
  let held := andT (allT (rules.map (·.2))) (allT (checks.toList.map instHoldT))
  let side := andT t.codes (andT t.sites (andT t.service.invariantsFits (andT ci ck)))
  let tys := stateTys v ++ inp.tys
  let vars := stateSorts lf coded ++ inp.sorts senv.inputs
  ⟨t, side, held, ⟨senv.datatypes, tys, vars, [ctx.wf, iwf, ctx.below, ctx.names, t.out.case, shape] ++
    asking [boundsT L S.data S.machines, inputT L inp], []⟩⟩

variable {L} in
def StepAsk.script {w : ServiceV T} {lf : LayoutFacts w} {k : StepKind} (a : StepAsk L w lf k) (asserts : List (Term .bool)) : TypedScript :=
  { a.base with asserts }

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}
  {coded : StateCoded L lf}

structure StepAskOk (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) (a : StepAsk L v lf inp.stepKind) : Prop where
  step : encodeStep L P v senv (SymState.vars (L := L) 0) inp = a.t
  tys : a.base.tys = stateTys v ++ inp.tys
  dts : L.datatypes? lf.table = some a.base.datatypes
  vars : a.base.tys.mapM L.sort? = some a.base.vars
  context : ∃ iwf, inp.wf L = some iwf ∧
    a.base.context = [(stateContext lf coded).wf, iwf, (stateContext lf coded).below,
      (stateContext lf coded).names, a.t.out.case,
      shapesT L senv.tys.data v.machines senv.machines (SymState.vars (L := L) (v := v) 0).machines
        (SymState.vars (L := L) (v := v) 0).data] ++
      asking [boundsT L (SymState.vars (L := L) (v := v) 0).data (SymState.vars (L := L) (v := v) 0).machines, inputT L inp]
  invariants : ∃ rules ci checks ck,
    encodeInvariants L senv.tys.data a.t.service.invariants (SymState.vars (L := L) (v := v) 0).data =
      (rules, ci) ∧
    encodeInstChecks L v.machines senv.machines (SymState.vars (L := L) (v := v) 0).machines (SymState.vars (L := L) (v := v) 0).data
      (SymState.vars (L := L) (v := v) 0).now = (checks, ck) ∧
    a.held = andT (allT (rules.map (·.2))) (allT (checks.toList.map instHoldT)) ∧
    a.side = andT a.t.codes (andT a.t.sites (andT a.t.service.invariantsFits (andT ci ck)))

theorem stepAsk_ok {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv coded inp = a) : StepAskOk L P v lf senv coded inp a := by
  subst ha
  simp only [stepAsk]
  generalize hrules : encodeInvariants _ _ _ _ = ri
  obtain ⟨rules, ci⟩ := ri
  generalize hchecks : encodeInstChecks _ _ _ _ _ _ = rc
  obtain ⟨checks, ck⟩ := rc
  exact ⟨rfl, rfl, senv.hdatatypes, by rw [List.mapM_append, stateSorts_eq, SymInput.sorts_eq senv.inputs]; rfl,
    ⟨_, inp.wf_eq senv.inputs, rfl⟩, ⟨rules, ci, checks, ck, hrules, hchecks, rfl, rfl⟩⟩

end

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)

variable {L} in
def StepAsk.bound {w : ServiceV T} {lf : LayoutFacts w} {k : StepKind} (a : StepAsk L w lf k) : TypedScript := a.script [.or (.not a.side) (andT a.held (.not a.t.cond))]

variable {L} in
/-- What the step's questions about targets share: its context with its side conditions, its held invariants and its
condition, so their goals are asked after one prefix. -/
def StepAsk.targets {w : ServiceV T} {lf : LayoutFacts w} {k : StepKind} (a : StepAsk L w lf k) : TypedScript :=
  { a.base with context := a.base.context ++ [a.side, a.held, a.t.cond] }

variable {L} in
def StepAsk.ask {w : ServiceV T} {lf : LayoutFacts w} {k : StepKind} (a : StepAsk L w lf k) (goal : Term .bool) :
    TypedScript :=
  { a.targets with asserts := [goal] }

def questions (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  let a := stepAsk L P v senv coded inp
  let cmd := inp.command?
  let targets := dedupBy (· == ·) (a.t.out.targets cmd)
  (targets, ⟨inp, none, a.bound, false⟩ :: targets.map fun g =>
    ⟨inp, some g, a.ask (a.t.out.breaks cmd g), (a.t.out.breaks cmd g).isFalse⟩)

/-- `questions` from the step's parts `a`, read once, with the targets' goals judged false together
(`Term.falses`). -/
def questionsOf (inp : SymInput L v lf senv.nT) (a : StepAsk L v lf inp.stepKind) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  let cmd := inp.command?
  let targets := dedupBy (· == ·) (a.t.out.targets cmd)
  let gbs := targets.map fun g => (g, a.t.out.breaks cmd g)
  (targets, ⟨inp, none, a.bound, false⟩ ::
    (gbs.zip (Term.falses (gbs.map (·.2)))).map fun ((g, b), f) => ⟨inp, some g, a.ask b, f⟩)

theorem map_zip_map {α β γ δ : Type} (xs : List α) (f : α → β) (h : α → γ) (F : β × γ → δ) :
    ((xs.map f).zip (xs.map h)).map F = xs.map fun x => F (f x, h x) := by
  induction xs <;> simp_all

theorem questionsOf_eq (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    questionsOf L P v senv inp (stepAsk L P v senv coded inp) = questions L P v senv coded inp := by
  simp only [questionsOf, questions, Term.falses_eq, List.map_map, Function.comp_def, map_zip_map]

theorem questions_goalFalse {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.goalFalse = true → ∀ M, ∃ a ∈ q.tree.asserts, ¬ Holds M a := by
  simp only [questions] at hq
  generalize ha : stepAsk L P v senv coded inp = a at hq
  cases hq
  have hx : ∀ X, (a.script X).asserts = X := fun _ => rfl
  intro q hq' hd M
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · cases hd
  · refine ⟨a.t.out.breaks inp.command? g, ?_, Term.not_holds_of_isFalse M hd⟩
    simp only [Question.tree, TypedScript.tree, StepAsk.ask, List.mem_append]
    exact .inr (by simp)

theorem questions_dts {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv coded inp = (gs, qs)) : ∀ q ∈ qs, L.datatypes? lf.table = some q.ask.datatypes := by
  simp only [questions] at hq
  generalize ha : stepAsk L P v senv coded inp = a at hq
  cases hq
  intro q hq'
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · exact (stepAsk_ok ha).dts
  · exact (stepAsk_ok ha).dts

theorem questions_vars {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.ask.tys.mapM L.sort? = some q.ask.vars := by
  simp only [questions] at hq
  generalize ha : stepAsk L P v senv coded inp = a at hq
  cases hq
  intro q hq'
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · exact (stepAsk_ok ha).vars
  · exact (stepAsk_ok ha).vars

/-- Each question about a target is the step's `targets` with its goal, so its goal is asked after their prefix. -/
theorem questions_targets {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.target.isSome = true →
      q.ask.contextScript = (stepAsk L P v senv coded inp).targets.contextScript := by
  simp only [questions] at hq
  generalize stepAsk L P v senv coded inp = a at hq ⊢
  cases hq
  intro q hq' ht
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · cases ht
  · rfl

/-- A question about a target, sent after its step's `targets` prefix at its place among the step's questions, is
sent as the prefix of its own context would send it, with its whole script's literals: `TypedScript.exact_text` and
`TypedScript.abs_text` give its texts. -/
theorem questions_sent {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs)) (header : List String)
    (i : Fin (qs.map (·.ask.asserts)).length) (ht : (qs[i]'(by simpa using i.2)).target.isSome = true) :
    ((stepAsk L P v senv coded inp).targets.contextScript.sharedPrefix header (qs.map (·.ask.asserts))).sentFor i =
      ((qs[i]'(by simpa using i.2)).ask.contextScript.sentPrefix header (qs[i]'(by simpa using i.2)).ask.tree.lits,
        (qs[i]'(by simpa using i.2)).ask.asserts) := by
  rw [TreeScript.sentFor_eq, ← questions_targets L P v senv hq _ (List.getElem_mem _) ht]
  simp [TypedScript.contextScript, TypedScript.tree]

theorem questions_tys {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv coded inp = (gs, qs)) : ∀ q ∈ qs, q.ask.tys = stateTys v ++ inp.tys := by
  simp only [questions] at hq
  generalize ha : stepAsk L P v senv coded inp = a at hq
  cases hq
  intro q hq'
  simp only [List.mem_cons, List.mem_map] at hq'
  rcases hq' with rfl | ⟨g, -, rfl⟩
  · exact (stepAsk_ok ha).tys
  · exact (stepAsk_ok ha).tys

end

end Tazuna.Smt
