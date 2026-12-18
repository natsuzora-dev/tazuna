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

/-- A question's assertions as nodes of one table: its context, then its own. -/
structure Asked where
  tab : TermTable
  context : List (Tm .bool)
  asserts : List (Tm .bool)
  valid : ∀ x ∈ context ++ asserts, x.Valid tab

namespace Asked

def empty : Asked := ⟨.empty, [], [], by simp⟩

/-- `a` with the trees `ctx` added to its context and `goals` to its own assertions, interned in a fork of its table:
the bridge, for trees a lower layer built, merged first so the memo finds their repeats by pointer. -/
def add (a : Asked) (ctx goals : List (Term .bool)) : Asked :=
  let r := B.internAll (ShareCommon.shareCommon' (ctx ++ goals)) (Interning.on a.tab.fork)
  have h := B.internAll_spec (st := Interning.on a.tab.fork) (ShareCommon.shareCommon' (ctx ++ goals))
  have hle : a.tab.Le r.2.tab := (TermTable.le_fork _).trans h.1
  ⟨r.2.tab, a.context ++ r.1.take ctx.length, a.asserts ++ r.1.drop ctx.length, by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx | hx
    · exact (a.valid x (List.mem_append_left _ hx)).le hle
    · exact h.2.1 x (List.mem_of_mem_take hx)
    · exact (a.valid x (List.mem_append_right _ hx)).le hle
    · exact h.2.1 x (List.mem_of_mem_drop hx)⟩

theorem add_trees (a : Asked) (ctx goals : List (Term .bool)) :
    (a.add ctx goals).context.map (a.add ctx goals).tab.tree = a.context.map a.tab.tree ++ ctx.map Term.strip ∧
      (a.add ctx goals).asserts.map (a.add ctx goals).tab.tree = a.asserts.map a.tab.tree ++ goals.map Term.strip := by
  have h := B.internAll_spec (st := Interning.on a.tab.fork) (ShareCommon.shareCommon' (ctx ++ goals))
  have hle : a.tab.Le (B.internAll (ShareCommon.shareCommon' (ctx ++ goals)) (Interning.on a.tab.fork)).2.tab :=
    (TermTable.le_fork _).trans h.1
  have hm := h.2.2
  simp only [ShareCommon.shareCommon'] at hm
  have old : ∀ xs : List (Tm .bool), (∀ x ∈ xs, x.Valid a.tab) →
      xs.map (B.internAll (ctx ++ goals) (Interning.on a.tab.fork)).2.tab.tree = xs.map a.tab.tree :=
    fun xs hx => List.map_congr_left fun x hx' => TermTable.tree_le hle (hx x hx').1
  simp only [add, ShareCommon.shareCommon', List.map_append]
  refine ⟨?_, ?_⟩
  · rw [old _ fun x hx => a.valid x (List.mem_append_left _ hx), List.map_take, hm, List.map_append,
      List.take_left' (by simp)]
  · rw [old _ fun x hx => a.valid x (List.mem_append_right _ hx), List.map_drop, hm, List.map_append,
      List.drop_left' (by simp)]

end Asked

structure TypedScript where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  /-- Built where the question is first sent or read. -/
  asked : Thunk Asked

namespace TypedScript
variable (q : TypedScript)

/-- The question's script: its assertions as nodes of its table. -/
def script : Script :=
  { datatypes := q.datatypes, vars := q.vars, shows := List.range q.tys.length, tab := q.asked.get.tab,
    asserts := q.asked.get.context ++ q.asked.get.asserts }

/-- The prefix the question's own assertions are asked after. -/
def contextScript : Script := { q.script with asserts := q.asked.get.context }

/-- The context, as trees. -/
noncomputable def context : List (Term .bool) := q.asked.get.context.map q.asked.get.tab.tree

/-- The question's own assertions, as trees. -/
noncomputable def asserts : List (Term .bool) := q.asked.get.asserts.map q.asked.get.tab.tree

/-- What the question asks, as trees. -/
noncomputable def tree : TreeScript :=
  { datatypes := q.datatypes, vars := q.vars, asserts := q.context ++ q.asserts, shows := List.range q.tys.length }

theorem asserts_lt : ∀ x ∈ q.asked.get.asserts, x.id < q.contextScript.tab.size :=
  fun x hx => (q.asked.get.valid x (List.mem_append_right _ hx)).1

/-- The question sent after its context, built for it alone. -/
def prefixed (header : List String) : Prefixed :=
  ⟨Thunk.mk fun _ => q.contextScript.sharedPrefix header 1 (fun _ => q.asked.get.asserts) fun _ => q.asserts_lt,
    ⟨0, by decide⟩⟩

/-- A question of trees: the bridge, for questions whose parts a lower layer built. -/
def ofTrees (datatypes : List Datatype) (tys : List Ty) (vars : List SmtSort) (context asserts : List (Term .bool)) :
    TypedScript :=
  ⟨datatypes, tys, vars, Thunk.mk fun _ => Asked.empty.add context asserts⟩

theorem ofTrees_trees (datatypes : List Datatype) (tys : List Ty) (vars : List SmtSort)
    (context asserts : List (Term .bool)) :
    (ofTrees datatypes tys vars context asserts).context = context.map Term.strip ∧
      (ofTrees datatypes tys vars context asserts).asserts = asserts.map Term.strip := by
  have h := Asked.add_trees Asked.empty context asserts
  simp only [Asked.empty, List.map_nil, List.nil_append] at h
  exact h

theorem ofTrees_tree (datatypes : List Datatype) (tys : List Ty) (vars : List SmtSort)
    (context asserts : List (Term .bool)) :
    (ofTrees datatypes tys vars context asserts).tree =
      { datatypes, vars, asserts := (context ++ asserts).map Term.strip, shows := List.range tys.length } := by
  simp only [tree, (ofTrees_trees datatypes tys vars context asserts).1,
    (ofTrees_trees datatypes tys vars context asserts).2, List.map_append]
  rfl

/-- The context holds the trees it was built from. -/
theorem contextScript_hasTrees : q.contextScript.HasTrees { q.tree with asserts := q.context } where
  datatypes := rfl
  vars := rfl
  abstract := rfl
  shows := rfl
  lt x hx := (q.asked.get.valid x (List.mem_append_left _ hx)).1
  asserts := by
    simp only [contextScript, script, context, List.map_map]
    exact List.map_congr_left fun x hx =>
      TermTable.unfold_tree (q.asked.get.valid x (List.mem_append_left _ hx))

theorem asserts_unfold :
    q.asked.get.asserts.map (q.asked.get.tab.unfold ·.id) = q.asserts.map fun a => ⟨.bool, a.strip⟩ := by
  simp only [asserts, List.map_map]
  exact List.map_congr_left fun x hx => TermTable.unfold_tree (q.asked.get.valid x (List.mem_append_right _ hx))

end TypedScript

structure Question (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  input : SymInput L v lf n
  target : Option FaultTarget
  ask : TypedScript
  goalFalse : Bool

noncomputable abbrev Question.tree {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}
    (q : Question L v lf n) : TreeScript :=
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

theorem holds_tableTree {t : TermTable} {x : Tm .bool} (hx : x.Valid t) (M : SolverModel) :
    Holds M (t.tree x) ↔ t.Holds M x :=
  TermTable.holds_tree hx M

theorem holds_strip (M : SolverModel) (c : Term .bool) : Holds M c.strip ↔ Holds M c := by
  simp only [Holds, Term.denote_strip]

/-- What a step's table is built from: the trees the step's encoders built. -/
structure KindTrees where
  context : List (Term .bool)
  codes : Term .bool
  sites : Term .bool
  fits : Term .bool
  ci : Term .bool
  ck : Term .bool
  rules : List (String × Term .bool)
  checks : List InstanceChecks
  cond : Term .bool
  goals : List (Term .bool)

/-- A step's questions as nodes of one table: its context, its side conditions, its held invariants, its condition,
the bound question's assertion, and each target's goal. -/
structure KindNodes where
  tab : TermTable
  context : List (Tm .bool)
  side : Tm .bool
  held : Tm .bool
  cond : Tm .bool
  bound : Tm .bool
  goals : List (Tm .bool)

structure KindTable extends KindNodes where
  valid : ∀ x ∈ context ++ [side, held, cond, bound] ++ goals, x.Valid tab

namespace KindTable
variable (K : KindTable)

theorem valid_context {x : Tm .bool} (h : x ∈ K.context) : x.Valid K.tab := K.valid x (by simp [h])
theorem valid_side : K.side.Valid K.tab := K.valid _ (by simp)
theorem valid_held : K.held.Valid K.tab := K.valid _ (by simp)
theorem valid_cond : K.cond.Valid K.tab := K.valid _ (by simp)
theorem valid_bound : K.bound.Valid K.tab := K.valid _ (by simp)
theorem valid_goal {x : Tm .bool} (h : x ∈ K.goals) : x.Valid K.tab := K.valid x (by simp [h])

/-- The context with the side conditions, the held invariants and the condition: what the questions about targets
are asked after. -/
def targetsContext : List (Tm .bool) := K.context ++ [K.side, K.held, K.cond]

theorem valid_targetsContext {x : Tm .bool} (h : x ∈ K.targetsContext) : x.Valid K.tab := by
  simp only [targetsContext, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | rfl | rfl | rfl
  · exact K.valid_context h
  · exact K.valid_side
  · exact K.valid_held
  · exact K.valid_cond

end KindTable

namespace KindTrees

/-- `¬ x`, `x` interned. -/
def notOf (x : Term .bool) : B (Tm .bool) := fun st =>
  match B.intern x st with
  | (o, st') => B.not o st'

/-- `instHoldT`. -/
def instHold (ic : InstanceChecks) : B (Tm .bool) :=
  B.allMap (fun c => B.both B.or (notOf c.occupied) (B.allMap (fun r => B.intern r.2) c.rules)) ic.slots

def side (k : KindTrees) : B (Tm .bool) :=
  B.both B.and (B.intern k.codes) (B.both B.and (B.intern k.sites)
    (B.both B.and (B.intern k.fits) (B.both B.and (B.intern k.ci) (B.intern k.ck))))

def held (k : KindTrees) : B (Tm .bool) :=
  B.both B.and (B.allMap (fun r => B.intern r.2) k.rules) (B.allMap instHold k.checks)

/-- The bound question's assertion: the side conditions fail, or the invariants hold and the condition does not. -/
def bound (side held cond : Tm .bool) : B (Tm .bool) := fun st =>
  match B.not side st with
  | (ns, st1) => match B.not cond st1 with
    | (nc, st2) => match B.and held nc st2 with
      | (h, st3) => B.or ns h st3

section
variable {M : SolverModel}

theorem notOf_builds (st : Interning) (x : Term .bool) : Builds st (notOf x st) fun M => ¬ Holds M x := by
  unfold notOf
  have h1 := Builds.intern st x
  generalize B.intern x st = r1 at h1
  obtain ⟨o, st1⟩ := r1
  have h2 := B.not_builds st1 o _ h1.valid h1.holds
  exact ⟨⟨h1.le.trans h2.le, h2.valid⟩, h2.holds⟩

theorem both_and {x y : B (Tm .bool)} {P Q : SolverModel → Prop} (hx : ∀ st, Builds st (x st) P)
    (hy : ∀ st, Builds st (y st) Q) (st : Interning) : Builds st (B.both B.and x y st) fun M => P M ∧ Q M :=
  B.both_spec (R := fun P Q M => P M ∧ Q M) B.and_builds hx hy st

theorem both_or {x y : B (Tm .bool)} {P Q : SolverModel → Prop} (hx : ∀ st, Builds st (x st) P)
    (hy : ∀ st, Builds st (y st) Q) (st : Interning) : Builds st (B.both B.or x y st) fun M => P M ∨ Q M :=
  B.both_spec (R := fun P Q M => P M ∨ Q M) B.or_builds hx hy st

theorem instHold_builds (st : Interning) (ic : InstanceChecks) :
    Builds st (instHold ic st) fun M => Holds M (instHoldT ic) := by
  have h := B.allMap_spec (fun st c => both_or (fun st => notOf_builds st c.occupied)
    (fun st => B.allMap_spec (fun st r => Builds.intern st r.2) st c.rules) st) st ic.slots
  refine ⟨h.toBuilt, fun M => (h.holds M).trans ?_⟩
  simp only [instHoldT, holds_allT, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  simp only [Holds, Term.denote, Val.toBool, allT_denote]
  cases (c.occupied.denote M) <;> simp

theorem side_builds (k : KindTrees) (st : Interning) :
    Builds st (k.side st) fun M => Holds M (andT k.codes (andT k.sites (andT k.fits (andT k.ci k.ck)))) := by
  have h := both_and (fun st => Builds.intern st k.codes) (both_and (fun st => Builds.intern st k.sites)
    (both_and (fun st => Builds.intern st k.fits) (both_and (fun st => Builds.intern st k.ci)
      (fun st => Builds.intern st k.ck)))) st
  exact ⟨h.toBuilt, fun M => (h.holds M).trans (by simp only [holds_andT]; rfl)⟩

theorem held_builds (k : KindTrees) (st : Interning) :
    Builds st (k.held st) fun M => Holds M (andT (allT (k.rules.map (·.2))) (allT (k.checks.map instHoldT))) := by
  have h := both_and (fun st => B.allMap_spec (fun st (r : String × Term .bool) => Builds.intern st r.2) st k.rules)
    (fun st => B.allMap_spec (fun st ic => instHold_builds st ic) st k.checks) st
  refine ⟨h.toBuilt, fun M => (h.holds M).trans ?_⟩
  rw [holds_andT, holds_allT, holds_allT]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

theorem bound_builds {st : Interning} {side held cond : Tm .bool} (hs : side.Valid st.tab) (hh : held.Valid st.tab)
    (hc : cond.Valid st.tab) :
    Builds st (bound side held cond st) fun M =>
      ¬ st.tab.Holds M side ∨ (st.tab.Holds M held ∧ ¬ st.tab.Holds M cond) := by
  unfold bound
  have h1 := B.not_builds st side _ hs fun _ => Iff.rfl
  generalize B.not side st = r1 at h1
  obtain ⟨ns, st1⟩ := r1
  dsimp only
  have h2 := B.not_builds st1 cond _ (hc.le h1.le) fun M => TermTable.Holds.le h1.le hc.1
  generalize B.not cond st1 = r2 at h2
  obtain ⟨nc, st2⟩ := r2
  dsimp only
  have h3 := B.and_builds st2 held nc _ _ (hh.le (h1.le.trans h2.le)) h2.valid
    (fun M => TermTable.Holds.le (h1.le.trans h2.le) hh.1) h2.holds
  generalize B.and held nc st2 = r3 at h3
  obtain ⟨hn, st3⟩ := r3
  dsimp only
  have h4 := B.or_builds st3 ns hn _ _ (h1.valid.le (h2.le.trans h3.le)) h3.valid
    (fun M => (TermTable.Holds.le (h2.le.trans h3.le) h1.lt).trans (h1.holds M)) h3.holds
  exact ⟨⟨h1.le.trans (h2.le.trans (h3.le.trans h4.le)), h4.valid⟩, h4.holds⟩

end

/-- The step's nodes: its context and goals interned, the bridge at the trees its callees built; its side
conditions, held invariants and bound built here. -/
def nodes (k0 : KindTrees) : KindNodes :=
  let k := ShareCommon.shareCommon' k0
  let r1 := B.internAll k.context Interning.empty
  let r2 := k.side r1.2
  let r3 := k.held r2.2
  let r4 := B.intern k.cond r3.2
  let r5 := bound r2.1 r3.1 r4.1 r4.2
  let r6 := B.internAll k.goals r5.2
  ⟨r6.2.tab, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1⟩

/-- What the nodes mean: valid, and the trees they were built from. -/
theorem nodes_spec (k : KindTrees) :
    (∀ x ∈ k.nodes.context ++ [k.nodes.side, k.nodes.held, k.nodes.cond, k.nodes.bound] ++ k.nodes.goals,
      x.Valid k.nodes.tab) ∧
    (k.nodes.context.map k.nodes.tab.tree = k.context.map Term.strip) ∧
    (k.nodes.goals.map k.nodes.tab.tree = k.goals.map Term.strip) ∧
    (k.nodes.tab.tree k.nodes.cond = k.cond.strip) ∧
    ∀ M, (k.nodes.tab.Holds M k.nodes.side ↔ Holds M (andT k.codes (andT k.sites (andT k.fits (andT k.ci k.ck))))) ∧
      (k.nodes.tab.Holds M k.nodes.held ↔
        Holds M (andT (allT (k.rules.map (·.2))) (allT (k.checks.map instHoldT)))) ∧
      (k.nodes.tab.Holds M k.nodes.bound ↔
        ¬ k.nodes.tab.Holds M k.nodes.side ∨ (k.nodes.tab.Holds M k.nodes.held ∧ ¬ k.nodes.tab.Holds M k.nodes.cond)) := by
  simp only [nodes, ShareCommon.shareCommon']
  generalize hr1 : B.internAll k.context Interning.empty = r1
  have h1 := B.internAll_spec (st := Interning.empty) k.context
  rw [hr1] at h1
  have h2 := k.side_builds r1.2
  generalize k.side r1.2 = r2 at h2
  have h3 := k.held_builds r2.2
  generalize k.held r2.2 = r3 at h3
  have h4 := Builds.intern r3.2 k.cond
  have h4t := B.intern_tree (st := r3.2) k.cond
  generalize B.intern k.cond r3.2 = r4 at h4 h4t
  have h5 := bound_builds (st := r4.2) (h2.valid.le (h3.le.trans h4.le)) (h3.valid.le h4.le) h4.valid
  generalize bound r2.1 r3.1 r4.1 r4.2 = r5 at h5
  have h6 := B.internAll_spec (st := r5.2) k.goals
  generalize B.internAll k.goals r5.2 = r6 at h6
  have l2 : r2.2.tab.Le r6.2.tab := h3.le.trans (h4.le.trans (h5.le.trans h6.1))
  have l3 : r3.2.tab.Le r6.2.tab := h4.le.trans (h5.le.trans h6.1)
  have l4 : r4.2.tab.Le r6.2.tab := h5.le.trans h6.1
  refine ⟨?_, ?_, h6.2.2, ?_, fun M => ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | rfl | rfl | rfl | rfl) | hx
    · exact (h1.2.1 x hx).le (h2.le.trans l2)
    · exact h2.valid.le l2
    · exact h3.valid.le l3
    · exact h4.valid.le l4
    · exact h5.valid.le h6.1
    · exact h6.2.1 x hx
  · rw [← h1.2.2]
    exact List.map_congr_left fun x hx => TermTable.tree_le (h2.le.trans l2) (h1.2.1 x hx).1
  · rw [TermTable.tree_le l4 h4.lt]; exact h4t
  · exact (TermTable.Holds.le l2 h2.lt).trans (h2.holds M)
  · exact (TermTable.Holds.le l3 h3.lt).trans (h3.holds M)
  · rw [TermTable.Holds.le h6.1 h5.lt, h5.holds M, TermTable.Holds.le l2 h2.lt, TermTable.Holds.le l3 h3.lt,
      TermTable.Holds.le l4 h4.lt, ← TermTable.Holds.le (h3.le.trans h4.le) h2.lt,
      ← TermTable.Holds.le h4.le h3.lt]

def build (k : KindTrees) : KindTable := ⟨k.nodes, (nodes_spec k).1⟩

end KindTrees

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)

structure StepAsk (v : ServiceV T) (lf : LayoutFacts v) (k : StepKind) where
  t : EncodedStep L v lf k
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  /-- Built where one of the step's questions is first sent or read. Its closure holds only the step's trees, and the
questions' closures hold only it: a closure the pool or a forced thunk marks thread-shared marks all it reaches, and
reaching the service's IR would make every later walk of the IR count references atomically. -/
  kind : Thunk KindTable

/-- The targets a step's questions are about, in their order. -/
def stepTargets {lf : LayoutFacts v} {n : Nat} {inp : SymInput L v lf n} (t : EncodedStep L v lf inp.stepKind) :
    List FaultTarget :=
  dedupBy (· == ·) (t.out.targets inp.command?)

def kindTrees (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) (t : EncodedStep L v lf inp.stepKind) :
    KindTrees :=
  let S : SymState L v := SymState.vars (L := L) 0
  let ctx := stateContext lf coded
  let shape := shapesT L senv.tys.data v.machines senv.machines S.machines S.data
  let (rules, ci) := encodeInvariants L senv.tys.data t.service.invariants S.data
  let (checks, ck) := encodeInstChecks L v.machines senv.machines S.machines S.data S.now
  ⟨[ctx.wf, inp.wfT senv.inputs, ctx.below, ctx.names, t.out.case, shape] ++
      asking [boundsT L S.data S.machines, inputT L inp],
    t.codes, t.sites, t.service.invariantsFits, ci, ck, rules, checks.toList, t.cond,
    (stepTargets L v t).map (t.out.breaks inp.command?)⟩

def stepAsk (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) : StepAsk L v lf inp.stepKind :=
  let t := encodeStep L P v senv (SymState.vars (L := L) 0) inp
  let k := kindTrees L P v senv coded inp t
  ⟨t, senv.datatypes, stateTys v ++ inp.tys, stateSorts lf coded ++ inp.sorts senv.inputs, Thunk.mk fun _ => k.build⟩

end

namespace StepAsk
variable {L : Layout} {w : ServiceV T} {lf : LayoutFacts w} {k : StepKind} (a : StepAsk L w lf k)

/-- The step's context, as trees. -/
noncomputable def context : List (Term .bool) := a.kind.get.context.map a.kind.get.tab.tree
noncomputable def side : Term .bool := a.kind.get.tab.tree a.kind.get.side
noncomputable def held : Term .bool := a.kind.get.tab.tree a.kind.get.held
noncomputable def cond : Term .bool := a.kind.get.tab.tree a.kind.get.cond
noncomputable def boundT : Term .bool := a.kind.get.tab.tree a.kind.get.bound

/-- The question whether the step's side conditions fail, or its invariants hold and its condition does not. -/
def bound : TypedScript :=
  let k := a.kind
  ⟨a.datatypes, a.tys, a.vars, Thunk.mk fun _ =>
    ⟨k.get.tab, k.get.context, [k.get.bound], fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact k.get.valid_context hx
      · exact k.get.valid_bound⟩⟩

/-- What the step's questions about targets share: its context with its side conditions, its held invariants and its
condition. -/
def targetsAsked (K : KindTable) : Asked :=
  ⟨K.tab, K.targetsContext, [], fun x hx => K.valid_targetsContext (by simpa using hx)⟩

/-- The question of `goal` after the step's targets' prefix. -/
def ask (goal : Term .bool) : TypedScript :=
  let k := a.kind
  ⟨a.datatypes, a.tys, a.vars, Thunk.mk fun _ => (targetsAsked k.get).add [] [goal]⟩

/-- The question of the `j`th target's goal after the step's targets' prefix. -/
def target (j : Nat) : TypedScript :=
  let k := a.kind
  ⟨a.datatypes, a.tys, a.vars, Thunk.mk fun _ =>
    ⟨k.get.tab, k.get.targetsContext, k.get.goals[j]?.toList, fun x hx => by
      simp only [List.mem_append, Option.mem_toList] at hx
      rcases hx with hx | hx
      · exact k.get.valid_targetsContext hx
      · exact k.get.valid_goal (List.mem_of_getElem? hx)⟩⟩

/-- The script a step's questions about targets are asked after. -/
def _root_.Tazuna.Smt.KindTable.targetsScript (K : KindTable) (datatypes : List Datatype) (tys : List Ty)
    (vars : List SmtSort) : Script :=
  { datatypes := datatypes, vars := vars, shows := List.range tys.length, tab := K.tab,
    asserts := (targetsAsked K).context }

/-- The goals of `n` questions, the first the bound's and the others the targets', each asked after the targets'
prefix. -/
def _root_.Tazuna.Smt.KindTable.targetAsks (K : KindTable) (n : Nat) (i : Fin n) : List (Tm .bool) := match i.1 with
  | 0 => []
  | j + 1 => K.goals[j]?.toList

theorem _root_.Tazuna.Smt.KindTable.targetAsks_lt (K : KindTable) (datatypes : List Datatype) (tys : List Ty)
    (vars : List SmtSort) (n : Nat) (i : Fin n) :
    ∀ x ∈ K.targetAsks n i, x.id < (K.targetsScript datatypes tys vars).tab.size := by
  intro x hx
  unfold KindTable.targetAsks at hx
  split at hx
  · cases hx
  · simp only [Option.mem_toList] at hx
    exact (K.valid_goal (List.mem_of_getElem? hx)).1

/-- The prefix the step's questions about targets share, built where one of them is sent first. -/
def sharedPrefix (header : List String) (n : Nat) : Thunk (SharedPrefix n) :=
  let k := a.kind
  let d := a.datatypes
  let ts := a.tys
  let vs := a.vars
  Thunk.mk fun _ => (k.get.targetsScript d ts vs).sharedPrefix header n (k.get.targetAsks n) (k.get.targetAsks_lt d ts vs n)

theorem bound_trees : a.bound.context = a.context ∧ a.bound.asserts = [a.boundT] := ⟨rfl, rfl⟩

theorem ask_trees (goal : Term .bool) :
    (a.ask goal).context = a.context ++ [a.side, a.held, a.cond] ∧ (a.ask goal).asserts = [goal.strip] := by
  have h := Asked.add_trees (targetsAsked a.kind.get) [] [goal]
  simp only [List.map_nil, List.append_nil, List.map_cons] at h
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp [targetsAsked, KindTable.targetsContext, context, side, held, cond]
  · simp [targetsAsked]

theorem target_trees (j : Nat) :
    (a.target j).context = a.context ++ [a.side, a.held, a.cond] ∧
      (a.target j).asserts = (a.kind.get.goals[j]?.map a.kind.get.tab.tree).toList := by
  refine ⟨?_, ?_⟩
  · show a.kind.get.targetsContext.map a.kind.get.tab.tree = _
    simp [KindTable.targetsContext, context, side, held, cond]
  · show a.kind.get.goals[j]?.toList.map a.kind.get.tab.tree = _
    cases a.kind.get.goals[j]? <;> rfl

end StepAsk

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}
  {coded : StateCoded L lf}

structure StepAskOk (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) (a : StepAsk L v lf inp.stepKind) : Prop where
  step : encodeStep L P v senv (SymState.vars (L := L) 0) inp = a.t
  tys : a.tys = stateTys v ++ inp.tys
  dts : L.datatypes? lf.table = some a.datatypes
  vars : a.tys.mapM L.sort? = some a.vars
  kind : a.kind.get = (kindTrees L P v senv coded inp a.t).build

theorem stepAsk_ok {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv coded inp = a) : StepAskOk L P v lf senv coded inp a := by
  subst ha
  exact ⟨rfl, rfl, senv.hdatatypes, by
    simp only [stepAsk]; rw [List.mapM_append, stateSorts_eq, SymInput.sorts_eq senv.inputs]; rfl, rfl⟩

variable {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}

theorem StepAskOk.context (ok : StepAskOk L P v lf senv coded inp a) :
    ∃ iwf, inp.wf L = some iwf ∧
      a.context = ([(stateContext lf coded).wf, iwf, (stateContext lf coded).below,
        (stateContext lf coded).names, a.t.out.case,
        shapesT L senv.tys.data v.machines senv.machines (SymState.vars (L := L) (v := v) 0).machines
          (SymState.vars (L := L) (v := v) 0).data] ++
        asking [boundsT L (SymState.vars (L := L) (v := v) 0).data (SymState.vars (L := L) (v := v) 0).machines,
          inputT L inp]).map Term.strip := by
  refine ⟨_, inp.wf_eq senv.inputs, ?_⟩
  simp only [StepAsk.context, ok.kind]
  rw [KindTrees.build, (KindTrees.nodes_spec _).2.1]
  simp only [kindTrees]

theorem StepAskOk.invariants (ok : StepAskOk L P v lf senv coded inp a) : ∃ rules ci checks ck,
    encodeInvariants L senv.tys.data a.t.service.invariants (SymState.vars (L := L) (v := v) 0).data =
      (rules, ci) ∧
    encodeInstChecks L v.machines senv.machines (SymState.vars (L := L) (v := v) 0).machines
      (SymState.vars (L := L) (v := v) 0).data (SymState.vars (L := L) (v := v) 0).now = (checks, ck) ∧
    (∀ M, Holds M a.held ↔ Holds M (andT (allT (rules.map (·.2))) (allT (checks.toList.map instHoldT)))) ∧
    (∀ M, Holds M a.side ↔ Holds M (andT a.t.codes (andT a.t.sites (andT a.t.service.invariantsFits (andT ci ck))))) := by
  generalize hrules : encodeInvariants L senv.tys.data a.t.service.invariants _ = ri
  obtain ⟨rules, ci⟩ := ri
  generalize hchecks : encodeInstChecks L v.machines senv.machines _ _ _ = rc
  obtain ⟨checks, ck⟩ := rc
  have hk : (kindTrees L P v senv coded inp a.t).rules = rules ∧ (kindTrees L P v senv coded inp a.t).ci = ci ∧
      (kindTrees L P v senv coded inp a.t).checks = checks.toList ∧ (kindTrees L P v senv coded inp a.t).ck = ck ∧
      (kindTrees L P v senv coded inp a.t).codes = a.t.codes ∧ (kindTrees L P v senv coded inp a.t).sites = a.t.sites ∧
      (kindTrees L P v senv coded inp a.t).fits = a.t.service.invariantsFits := by
    simp only [kindTrees, hrules, hchecks, and_self]
  have hb := KindTrees.nodes_spec (kindTrees L P v senv coded inp a.t)
  refine ⟨rules, ci, checks, ck, rfl, rfl, fun M => ?_, fun M => ?_⟩
  · simp only [StepAsk.held]
    rw [holds_tableTree a.kind.get.valid_held, ok.kind, KindTrees.build, (hb.2.2.2.2 M).2.1, hk.1, hk.2.2.1]
  · simp only [StepAsk.side]
    rw [holds_tableTree a.kind.get.valid_side, ok.kind, KindTrees.build, (hb.2.2.2.2 M).1, hk.2.1, hk.2.2.2.1,
      hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2]

theorem StepAskOk.cond (ok : StepAskOk L P v lf senv coded inp a) (M : SolverModel) :
    Holds M a.cond ↔ Holds M a.t.cond := by
  simp only [StepAsk.cond, ok.kind, KindTrees.build, (KindTrees.nodes_spec _).2.2.2.1, Holds, Term.denote_strip]
  rfl

theorem StepAskOk.bound (ok : StepAskOk L P v lf senv coded inp a) (M : SolverModel) :
    Holds M a.boundT ↔ ¬ Holds M a.side ∨ (Holds M a.held ∧ ¬ Holds M a.cond) := by
  simp only [StepAsk.boundT, StepAsk.side, StepAsk.held, StepAsk.cond]
  have e : ∀ {x : Tm .bool}, x.Valid a.kind.get.tab → (Holds M (a.kind.get.tab.tree x) ↔ a.kind.get.tab.Holds M x) :=
    fun h => TermTable.holds_tree h M
  rw [e a.kind.get.valid_bound, e a.kind.get.valid_side, e a.kind.get.valid_held, e a.kind.get.valid_cond, ok.kind]
  exact ((KindTrees.nodes_spec _).2.2.2.2 M).2.2

/-- The `j`th target's goal is the tree its outcome breaks it with. -/
theorem StepAskOk.goal (ok : StepAskOk L P v lf senv coded inp a) {j : Nat} (hj : j < (stepTargets L v a.t).length) :
    a.kind.get.goals[j]?.map a.kind.get.tab.tree = some (a.t.out.breaks inp.command? (stepTargets L v a.t)[j]).strip := by
  have h := congrArg (·[j]?) (KindTrees.nodes_spec (kindTrees L P v senv coded inp a.t)).2.2.1
  simp only [List.getElem?_map] at h
  rw [ok.kind, KindTrees.build]
  refine h.trans ?_
  simp [kindTrees, hj]

end

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)

def questions (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  let a := stepAsk L P v senv coded inp
  let targets := stepTargets L v a.t
  (targets, ⟨inp, none, a.bound, false⟩ :: targets.mapIdx fun j g =>
    ⟨inp, some g, a.target j, (a.t.out.breaks inp.command? g).isFalse⟩)

/-- `questions` from the step's parts `a`, read once, with the targets' goals judged false together
(`Term.falses`). -/
def questionsOf (inp : SymInput L v lf senv.nT) (a : StepAsk L v lf inp.stepKind) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  let targets := stepTargets L v a.t
  let fs := Term.falses (targets.map (a.t.out.breaks inp.command?))
  (targets, ⟨inp, none, a.bound, false⟩ :: (targets.zip fs).mapIdx fun j (g, f) => ⟨inp, some g, a.target j, f⟩)

theorem map_zip_map {α β γ δ : Type} (xs : List α) (f : α → β) (h : α → γ) (F : β × γ → δ) :
    ((xs.map f).zip (xs.map h)).map F = xs.map fun x => F (f x, h x) := by
  induction xs <;> simp_all

theorem questionsOf_eq (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    questionsOf L P v senv inp (stepAsk L P v senv coded inp) = questions L P v senv coded inp := by
  simp only [questionsOf, questions, Term.falses_eq, List.map_map, Prod.mk.injEq, List.cons.injEq, true_and]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp

variable {L P v senv} in
theorem mem_questions {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs)) {q : Question L v lf senv.nT}
    (h : q ∈ qs) :
    q = ⟨inp, none, (stepAsk L P v senv coded inp).bound, false⟩ ∨
      ∃ j, ∃ hj : j < (stepTargets L v (stepAsk L P v senv coded inp).t).length,
        q = ⟨inp, some (stepTargets L v (stepAsk L P v senv coded inp).t)[j], (stepAsk L P v senv coded inp).target j,
          ((stepAsk L P v senv coded inp).t.out.breaks inp.command? (stepTargets L v (stepAsk L P v senv coded inp).t)[j]).isFalse⟩ := by
  simp only [questions] at hq
  cases hq
  simp only [List.mem_cons, List.mem_mapIdx] at h
  rcases h with rfl | ⟨j, hj, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨j, hj, rfl⟩

theorem questions_goalFalse {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.goalFalse = true → ∀ M, ∃ a ∈ q.tree.asserts, ¬ Holds M a := by
  intro q hq' hd M
  rcases mem_questions hq hq' with rfl | ⟨j, hj, rfl⟩
  · cases hd
  · have ok := stepAsk_ok (L := L) (P := P) (v := v) (senv := senv) (coded := coded) (inp := inp) rfl
    refine ⟨((stepAsk L P v senv coded inp).t.out.breaks inp.command?
      (stepTargets L v (stepAsk L P v senv coded inp).t)[j]).strip, ?_,
      fun h => Term.not_holds_of_isFalse M hd ((holds_strip M _).1 h)⟩
    simp only [Question.tree, TypedScript.tree, List.mem_append, ((stepAsk L P v senv coded inp).target_trees j).2,
      ok.goal hj, Option.toList_some, List.mem_singleton]
    exact .inr trivial

theorem questions_dts {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv coded inp = (gs, qs)) : ∀ q ∈ qs, L.datatypes? lf.table = some q.ask.datatypes := by
  intro q hq'
  rcases mem_questions hq hq' with rfl | ⟨j, hj, rfl⟩ <;> exact (stepAsk_ok (coded := coded) (inp := inp) rfl).dts

theorem questions_vars {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.ask.tys.mapM L.sort? = some q.ask.vars := by
  intro q hq'
  rcases mem_questions hq hq' with rfl | ⟨j, hj, rfl⟩ <;> exact (stepAsk_ok (coded := coded) (inp := inp) rfl).vars

theorem questions_tys {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv coded inp = (gs, qs)) : ∀ q ∈ qs, q.ask.tys = stateTys v ++ inp.tys := by
  intro q hq'
  rcases mem_questions hq hq' with rfl | ⟨j, hj, rfl⟩ <;> exact (stepAsk_ok (coded := coded) (inp := inp) rfl).tys

/-- A question about a target, sent after its step's targets' prefix at its place among the step's questions, is
sent as the prefix of its own context would send it, with its whole script's literals, and with its own goals:
`TypedScript.exact_text` and `TypedScript.abs_text` give its texts. -/
theorem questions_sent {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT} {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs)) (header : List String)
    (i : Fin qs.length) (ht : qs[i].target.isSome = true) :
    ∃ lits, (((stepAsk L P v senv coded inp).sharedPrefix header qs.length).get.sentFor i).1 =
        qs[i].ask.contextScript.sentPrefix header lits ∧
      (((stepAsk L P v senv coded inp).sharedPrefix header qs.length).get.sentFor i).2.tab = qs[i].ask.asked.get.tab ∧
      (((stepAsk L P v senv coded inp).sharedPrefix header qs.length).get.sentFor i).2.ids =
        qs[i].ask.asked.get.asserts := by
  have hs := Script.sentFor_eq _ header qs.length _
    ((stepAsk L P v senv coded inp).kind.get.targetAsks_lt (stepAsk L P v senv coded inp).datatypes
      (stepAsk L P v senv coded inp).tys (stepAsk L P v senv coded inp).vars qs.length) i
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    have h0 : qs[0].target = none := by
      simp only [questions, Prod.mk.injEq] at hq
      obtain ⟨-, rfl⟩ := hq
      rfl
    simp [h0] at ht
  | succ j =>
    have hq1 : qs[j + 1].ask = (stepAsk L P v senv coded inp).target j := by
      simp only [questions, Prod.mk.injEq] at hq
      obtain ⟨-, rfl⟩ := hq
      simp only [List.getElem_cons_succ, List.getElem_mapIdx]
    simp only [Fin.getElem_fin, hq1]
    exact ⟨_, hs.1, hs.2.1, hs.2.2⟩

end

end Tazuna.Smt
