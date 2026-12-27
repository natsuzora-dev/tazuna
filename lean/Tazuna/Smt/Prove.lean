import Tazuna.Smt.Progress
import Tazuna.Smt.Sent
import Tazuna.Smt.Asks
import Tazuna.Smt.Solver
import Tazuna.Smt.Names
import Tazuna.Smt.Shape
import Tazuna.Semantics.FaultTarget

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

namespace TermTable

def foldsFalse (t : TermTable) (g : Tm .bool) : Bool := t.litAt? g.id == some (.bool false)

def falses (t : TermTable) (gs : List (Tm .bool)) : List Bool := gs.map t.foldsFalse

theorem not_holds_of_folds {t : TermTable} {g : Tm .bool} (h : t.foldsFalse g = true) (M : SolverModel) :
    ¬ t.Holds M g := by
  simp only [foldsFalse, beq_iff_eq] at h
  simp [Holds, litAt?_den (.refl t) h M, Lit.val, Val.toBool]

end TermTable

def TmIn.unlessFalse {t : TermTable} (q : TmIn t .bool) : Option (TmIn t .bool) :=
  if t.foldsFalse q.tm then none else some q

theorem TmIn.unlessFalse_none {t : TermTable} {q : TmIn t .bool} (h : q.unlessFalse = none) (M : SolverModel) :
    ¬ (q.den M).toBool = true := by
  unfold TmIn.unlessFalse at h
  split at h
  · rename_i hf
    exact TermTable.not_holds_of_folds hf M
  · cases h

theorem TmIn.unlessFalse_some {t : TermTable} {q q' : TmIn t .bool} (h : q.unlessFalse = some q') : q' = q := by
  unfold TmIn.unlessFalse at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

def ruleNames (rules : List (String × Tm .bool)) : List String := dedupBy (· == ·) (rules.map (·.1))

def boundT {t : TermTable} (side held cond : TmIn t .bool) : Build t (TmIn · .bool) :=
  (G.not side).bind fun h1 ns =>
  (G.not (cond.lift h1)).bind fun h2 nc =>
  (G.and (held.lift (by le_chain)) nc).bind fun h3 a =>
  G.or (ns.lift (by le_chain)) a

def invariantTargets {v : ServiceV T} (rules : List (String × Tm .bool)) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List FaultTarget :=
  (ruleNames rules).map (.invariant none) ++
    checks.toSigma.flatMap fun ⟨m, cs⟩ => (ruleNames (cs.slots.flatMap (·.rules))).map (.invariant (some m.name))

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

theorem _root_.Tazuna.Ir.StepKind.sorts_eq (h : InputsCoded L lf) (k : StepKind v) :
    (k.tys lf).mapM L.sort? = some (k.sorts h) := by
  cases k <;> simp only [StepKind.tys, StepKind.values, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
    h.caller.sort_eq, (h.command _).sort_eq, (h.query _).sort_eq, (h.response _).sort_eq, (h.event _).sort_eq,
    (h.key _).sort_eq] <;> rfl

theorem _root_.Tazuna.Ir.StepKind.tys_isStructureFree (hc : v.caller.isStructureFree T = true) (k : StepKind v) :
    ∀ t ∈ k.tys lf, t.isStructureFree T = true := by
  cases k <;> simp only [StepKind.tys, StepKind.values, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  · exact ⟨hc, CommandEntry.payload_isStructureFree _⟩
  · exact ⟨hc, QueryEntry.payload_isStructureFree _⟩
  · exact ⟨rfl, (lf.shape _).response_isStructureFree⟩
  · exact SubscriptionV.event_isStructureFree _
  · rfl
  · exact MachineV.key_isStructureFree _

theorem _root_.Tazuna.Ir.StepKind.tys_within (k : StepKind v) : ∀ t ∈ k.tys lf, t.within T.has = true := by
  cases k <;> simp only [StepKind.tys, StepKind.values, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  · exact ⟨lf.tys.caller, lf.command_within (List.get_mem _ _)⟩
  · exact ⟨lf.tys.caller, lf.query_within (List.get_mem _ _)⟩
  · exact ⟨rfl, (lf.shapesWithin _ (List.getElem_mem _)).2⟩
  · exact lf.tys.subscriptions _ (List.get_mem _ _)
  · rfl
  · exact (lf.tys.machines _ (List.get_mem _ _)).1

/-- The types of a step's values but its request's id and its clock's advance. -/
def _root_.Tazuna.Ir.StepKind.valueTys (lf : LayoutFacts v) (k : StepKind v) : List Ty :=
  ((k.values lf).filter (·.2 == .value)).map (·.1)

theorem _root_.Tazuna.Ir.StepKind.mem_tys_of_valueTys {k : StepKind v} {t : Ty} (h : t ∈ k.valueTys lf) : t ∈ k.tys lf := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact List.mem_map_of_mem (List.mem_filter.1 hx).1

/-- In the order questions are asked. -/
def _root_.Tazuna.Ir.StepKind.all (lf : LayoutFacts v) : List (StepKind v) :=
  (List.finRange _).map .command ++ (List.finRange _).map .query ++
    (List.finRange lf.shapes.length).map (fun k => .response (k.cast lf.length_shapes)) ++
    (List.finRange _).map .event ++ .clock :: (List.finRange _).filterMap fun j =>
      if h : (v.machines.get j).timers.isSome = true then some (.timer j h) else none

theorem _root_.Tazuna.Ir.StepKind.mem_all (k : StepKind v) : k ∈ StepKind.all lf := by
  cases k with
  | response k => simp [StepKind.all]; exact ⟨lf.shapeAt k, rfl⟩
  | timer j h => simp [StepKind.all]; exact h
  | _ => simp [StepKind.all]

def _root_.Tazuna.Ir.StepKind.cases (n : Nat) : StepKind v → List (StepCase v n)
  | .response k => (List.finRange n).map fun j => ⟨.response k, j⟩
  | .command i => [⟨.command i, ()⟩]
  | .query i => [⟨.query i, ()⟩]
  | .event i => [⟨.event i, ()⟩]
  | .clock => [⟨.clock, ()⟩]
  | .timer j h => [⟨.timer j h, ()⟩]

theorem StepCase.mem_cases {c : StepCase v n} {k : StepKind v} : c ∈ k.cases n ↔ c.kind = k := by
  obtain ⟨kd, slot⟩ := c
  constructor
  · intro h
    cases k <;> simp only [StepKind.cases, List.mem_map, List.mem_singleton] at h
    case response => obtain ⟨_, -, h⟩ := h; exact (congrArg StepCase.kind h).symm
    all_goals exact congrArg StepCase.kind h
  · rintro rfl
    cases kd <;> simp [StepKind.cases]

/-- The steps prove and the search's last step ask about, their values from the variable `b` on: every case of every kind
that can change the state. -/
def stepInputs (v : ServiceV T) (lf : LayoutFacts v) (n b : Nat) : List (SymInput lf n) :=
  ((StepKind.all lf).filter (·.writes)).flatMap fun k => (k.cases n).map (⟨·, b⟩)

theorem mem_stepInputs {n b : Nat} {inp : SymInput lf n} :
    inp ∈ stepInputs v lf n b ↔ inp.kind.writes = true ∧ inp.base = b := by
  simp only [stepInputs, List.mem_flatMap, List.mem_filter, List.mem_map, StepCase.mem_cases]
  constructor
  · rintro ⟨_, ⟨-, hw⟩, _, rfl, rfl⟩; exact ⟨hw, rfl⟩
  · rintro ⟨hw, rfl⟩; exact ⟨_, ⟨inp.kind.mem_all, hw⟩, _, rfl, rfl⟩

def StepCase.atFirst : StepCase v n → Bool
  | ⟨.response _, j⟩ => j.1 == 0
  | ⟨.command _, _⟩ | ⟨.query _, _⟩ | ⟨.event _, _⟩ | ⟨.clock, _⟩ | ⟨.timer .., _⟩ => true

/-- The steps prove asks about: one per input, a response's at the first pending slot. -/
def proveInputs (v : ServiceV T) (lf : LayoutFacts v) (n b : Nat) : List (SymInput lf n) :=
  (stepInputs v lf n b).filter (·.atFirst)

end

def machineChecks {v : ServiceV T} (name : String) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List InstanceChecks :=
  checks.toSigma.filterMap fun ⟨m, cs⟩ => if m.name = name then some cs else none

def StepOut.invTargets {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind v} (o : StepOut L v lf k) : List FaultTarget :=
  match o.finish? with
  | some fo => invariantTargets fo.invariants fo.checks
  | none => []

section
variable {L : Layout T} {v : ServiceV T}

def OwnKindOut.targets {L : Layout T} {lf : LayoutFacts v} : OwnKindOut L v lf → List FaultTarget
  | .command name o => (ruleNames o.decided.ensures).map (.ensures name) ++ [.ownRequest name]
  | .query name _ => [.ownRequest name]

def SettleOut.targets {L : Layout T} {lf : LayoutFacts v} (o : SettleOut L v lf) : List FaultTarget :=
  o.steps.flatMap (fun st => st.2.kinds.flatMap (·.2.targets)) ++ [.cascade]

def StepOut.topTargets {L : Layout T} {lf : LayoutFacts v} {k : StepKind v} (o : StepOut L v lf k) : List FaultTarget :=
  match o.ensures? with
  | some (c, rules) => (ruleNames rules).map (.ensures c)
  | none => []

def StepOut.targets {L : Layout T} {lf : LayoutFacts v} {k : StepKind v} (o : StepOut L v lf k) : List FaultTarget :=
  o.invTargets ++ o.topTargets ++ match o.finish? with
    | some fo => fo.settle.targets
    | none => []

end

section
open TermTable

theorem boundT_holds {t : TermTable} (side held cond : TmIn t .bool) :
    (boundT side held cond).Keeps fun X b =>
      ∀ M, (X.Holds M b.tm ↔ ¬ X.Holds M side.tm ∨ (X.Holds M held.tm ∧ ¬ X.Holds M cond.tm)) := by
  unfold boundT
  refine Build.Keeps.bind (G.not_holds _) fun h1 ns hns => ?_
  refine Build.Keeps.bind (G.not_holds _) fun h2 nc hnc => ?_
  refine Build.Keeps.bind (G.and_holds _ _) fun h3 a ha => ?_
  refine (G.or_holds _ _).mono fun X hX hb M => ?_
  have x3 := (G.or _ _).le.trans hX
  rw [hb M, TmIn.lift_tm, hns X (by le_chain) M, ha X x3 M, TmIn.lift_tm, hnc X (by le_chain) M, TmIn.lift_tm]

def brokenT (sel : String) (rules : List (String × Tm .bool)) {t : TermTable} (hr : ∀ p ∈ rules, p.2.Valid t) :
    Build t (TmIn · .bool) :=
  (G.mapT TmIn.plain (rules.filter fun r => r.1 = sel) fun hle p hp =>
    G.not ⟨p.2.id, (hr p (List.mem_filter.1 hp).1).le hle⟩).bind fun _ ns =>
  G.anyT ns.val ns.valid

theorem brokenT_keeps (sel : String) (rules : List (String × Tm .bool)) {t : TermTable}
    (hr : ∀ p ∈ rules, p.2.Valid t) :
    (brokenT sel rules hr).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∃ p ∈ rules, p.1 = sel ∧ ¬ X.Holds M p.2) := by
  unfold brokenT
  refine Build.Keeps.bind (G.mapT_keeps (R := fun (p : String × Tm .bool) X n => ∀ M,
      (X.Holds M n ↔ ¬ X.Holds M p.2)) _ _ fun p _ _ _ => (G.not_holds _).mono fun _ _ h M => h M) fun h1 ns hns => ?_
  refine (G.anyT_holds _ _).mono fun X hX hc M => ?_
  rw [hc M, forall2_exists_iff (fun p n h => h M) (hns X ((G.anyT _ _).le.trans hX))]
  simp [List.mem_filter, and_assoc]

def instBrokenT (sel : String) (checks : List InstanceChecks) {t : TermTable}
    (hv : ∀ cs ∈ checks, AllIn InstanceCheck.Valid t cs.slots) : Build t (TmIn · .bool) :=
  have hv' : ∀ pr ∈ checks.flatMap (fun cs => cs.slots.map fun c => (c.occupied, c.rules)),
      pr.1.Valid t ∧ ∀ q ∈ pr.2, q.2.Valid t := fun pr hpr => by
    obtain ⟨cs, hcs, hpr⟩ := List.mem_flatMap.1 hpr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hpr
    exact ⟨(hv cs hcs c hc).occupied, (hv cs hcs c hc).rules⟩
  (G.mapT TmIn.plain (checks.flatMap fun cs => cs.slots.map fun c => (c.occupied, c.rules)) fun hle pr hpr =>
    (brokenT sel pr.2 fun q hq => ((hv' pr hpr).2 q hq).le hle).bind fun h1 b =>
    G.and ⟨pr.1.id, (hv' pr hpr).1.le (by le_chain)⟩ b).bind fun _ cs =>
  G.anyT cs.val cs.valid

theorem instBrokenT_keeps (sel : String) (checks : List InstanceChecks) {t : TermTable}
    (hv : ∀ cs ∈ checks, AllIn InstanceCheck.Valid t cs.slots) :
    (instBrokenT sel checks hv).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔
      ∃ cs ∈ checks, ∃ c ∈ cs.slots, X.Holds M c.occupied ∧ ∃ p ∈ c.rules, p.1 = sel ∧ ¬ X.Holds M p.2) := by
  unfold instBrokenT
  refine Build.Keeps.bind (G.mapT_keeps (R := fun (pr : Tm .bool × List (String × Tm .bool)) X a => ∀ M,
      (X.Holds M a ↔ X.Holds M pr.1 ∧ ∃ p ∈ pr.2, p.1 = sel ∧ ¬ X.Holds M p.2)) _ _ fun pr hpr _ hle => ?_)
    fun h1 cs hcs => ?_
  · refine Build.Keeps.bind (brokenT_keeps _ _ _) fun h1 b hb => ?_
    refine (G.and_holds _ _).mono fun X hX ha M => ?_
    rw [ha M, TmIn.tm_mk, hb X ((G.and _ _).le.trans hX) M]
  refine (G.anyT_holds _ _).mono fun X hX hc M => ?_
  rw [hc M, forall2_exists_iff (fun pr a h => h M) (hcs X ((G.anyT _ _).le.trans hX))]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨cs, hm, c, hc, rfl⟩, h⟩; exact ⟨cs, hm, c, hc, h⟩
  · rintro ⟨cs, hm, c, hc, h⟩; exact ⟨_, ⟨cs, hm, c, hc, rfl⟩, h⟩

def InvariantBroken {v : ServiceV T} (X : TermTable) (M : SolverModel) (rules : List (String × Tm .bool))
    (checks : PerMachine (fun _ => InstanceChecks) v.machines) : Option String → String → Prop
  | none, rule => ∃ p ∈ rules, p.1 = rule ∧ ¬ X.Holds M p.2
  | some m, rule => ∃ cs ∈ machineChecks m checks, ∃ c ∈ cs.slots, X.Holds M c.occupied ∧
      ∃ p ∈ c.rules, p.1 = rule ∧ ¬ X.Holds M p.2

def invariantBrokenT {v : ServiceV T} {t : TermTable} (rules : RulesIn t) (checks : ChecksIn v.machines t) :
    Option String → String → Build t (TmIn · .bool)
  | none, rule => brokenT rule rules.val rules.valid
  | some m, rule => instBrokenT rule (machineChecks m checks.val) fun cs hcs => by
    obtain ⟨⟨m', cs'⟩, hp, he⟩ := List.mem_filterMap.1 hcs
    dsimp only at he
    split at he
    · cases he
      exact checks.valid _ hp
    · cases he

theorem invariantBrokenT_keeps {v : ServiceV T} {t : TermTable} (rules : RulesIn t) (checks : ChecksIn v.machines t)
    (mach : Option String) (rule : String) : (invariantBrokenT rules checks mach rule).Keeps fun X c =>
      ∀ M, (X.Holds M c.tm ↔ InvariantBroken X M rules.val checks.val mach rule) := by
  unfold invariantBrokenT
  cases mach with
  | none => exact brokenT_keeps _ _ _
  | some m => exact instBrokenT_keeps _ _ _

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}

/-- What `OwnKindOut.breaks` builds means: the own request named by the target got past its rules and decision and
broke the ensures rule, or was inadmissible. -/
def OwnKindOut.Breaks (X : TermTable) (M : SolverModel) : OwnKindOut L v lf → FaultTarget → Prop
  | .command name o, .ensures c rule => name = c ∧ (∀ p ∈ o.rules, X.Holds M p.2) ∧ X.Holds M o.decided.ok ∧
      ∃ p ∈ o.decided.ensures, p.1 = rule ∧ ¬ X.Holds M p.2
  | .command name o, .ownRequest c => name = c ∧ (¬ X.Holds M o.callerOk ∨ ¬ ∀ p ∈ o.rules, X.Holds M p.2)
  | .query name o, .ownRequest c => name = c ∧ (¬ X.Holds M o.callerOk ∨ ¬ ∀ p ∈ o.rules, X.Holds M p.2)
  | _, _ => False

def OwnKindOut.breaks {t : TermTable} : (k : OwnKindOut L v lf) → k.Valid t → FaultTarget → Build t (TmIn · .bool)
  | .command name o, hk, .ensures c rule =>
    if name = c then
      (RulesIn.all ⟨o.rules, hk.admit.rules⟩).bind fun h1 al =>
      (brokenT rule o.decided.ensures fun p hp => (hk.decided.ensures p hp).le h1).bind fun h2 br =>
      (G.and ⟨o.decided.ok.id, hk.decided.ok.le (by le_chain)⟩ br).bind fun h3 b =>
      G.and (al.lift (by le_chain)) b
    else G.lit false
  | .command name o, hk, .ownRequest c =>
    if name = c then
      AdmitIn.inadmissible ⟨o.toAdmitOut, hk.admit⟩
    else G.lit false
  | .query name o, hk, .ownRequest c =>
    if name = c then
      AdmitIn.inadmissible ⟨o.toAdmitOut, hk.admit⟩
    else G.lit false
  | _, _, _ => G.lit false

theorem OwnKindOut.breaks_keeps {t : TermTable} (k : OwnKindOut L v lf) (hk : k.Valid t) (g : FaultTarget) :
    (k.breaks hk g).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ k.Breaks X M g) := by
  have lf0 : ∀ {P : TermTable → SolverModel → Prop}, (∀ X M, ¬ P X M) →
      (G.lit (t := t) false).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ P X M) :=
    fun hP => (G.lit_holds false).mono fun X _ h M => by rw [h M]; exact iff_of_false Bool.false_ne_true (hP X M)
  cases k with
  | command name o =>
    cases g with
    | ensures c rule =>
      simp only [OwnKindOut.breaks]
      split
      · rename_i he
        refine Build.Keeps.bind (RulesIn.all_holds _) fun h1 al hal => ?_
        refine Build.Keeps.bind (brokenT_keeps _ _ _) fun h2 br hbr => ?_
        refine Build.Keeps.bind (G.and_holds _ _) fun h3 b hb => ?_
        refine (G.and_holds _ _).mono fun X hX hr M => ?_
        have l3 := (G.and _ _).le.trans hX
        rw [hr M, TmIn.lift_tm, hal X (by le_chain) M, hb X l3 M, TmIn.tm_mk,
          hbr X (by le_chain) M]
        simp [OwnKindOut.Breaks, he]
      · rename_i he
        exact lf0 fun _ _ h => he h.1
    | ownRequest c =>
      simp only [OwnKindOut.breaks]
      split
      · rename_i he
        refine (AdmitIn.inadmissible_keeps _).mono fun X _ hr M => ?_
        rw [(hr M).2]
        simp [OwnKindOut.Breaks, he]
      · rename_i he
        exact lf0 fun _ _ h => he h.1
    | _ => exact lf0 fun _ _ h => by simp [OwnKindOut.Breaks] at h
  | query name o =>
    cases g with
    | ownRequest c =>
      simp only [OwnKindOut.breaks]
      split
      · rename_i he
        refine (AdmitIn.inadmissible_keeps _).mono fun X _ hr M => ?_
        rw [(hr M).2]
        simp [OwnKindOut.Breaks, he]
      · rename_i he
        exact lf0 fun _ _ h => he h.1
    | _ => exact lf0 fun _ _ h => by simp [OwnKindOut.Breaks] at h

/-- What `SettleOut.breaks` builds means: the cascade went over its limit, or some own step taken ran a kind that
breaks the target. -/
def SettleOut.Breaks (X : TermTable) (M : SolverModel) (o : SettleOut L v lf) : FaultTarget → Prop
  | .cascade => X.Holds M o.over
  | g => ∃ s ∈ o.steps, X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g

def SettleOut.breaks {t : TermTable} (o : SettleOut L v lf) (ho : o.Valid t) (g : FaultTarget) :
    Build t (TmIn · .bool) :=
  match g with
  | .cascade => .pure ⟨o.over.id, ho.over⟩
  | _ =>
    (G.mapT TmIn.plain o.steps fun hle s hs =>
      (G.mapT TmIn.plain s.2.kinds fun hle' k hk =>
        (k.2.breaks (((ho.steps s hs).2.1 k hk).2.le (by le_chain)) g).bind fun h1 b =>
        G.and ⟨k.1.id, ((ho.steps s hs).2.1 k hk).1.le (by le_chain)⟩ b).bind fun h2 bs =>
      (G.anyT bs.val bs.valid).bind fun h3 y =>
      G.and ⟨s.1.id, (ho.steps s hs).1.le (by le_chain)⟩ y).bind fun _ as =>
    G.anyT as.val as.valid

theorem SettleOut.breaks_keeps {t : TermTable} (o : SettleOut L v lf) (ho : o.Valid t) (g : FaultTarget) :
    (o.breaks ho g).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.Breaks X M g) := by
  unfold SettleOut.breaks
  split
  · intro X _ M; exact Iff.rfl
  rename_i hne
  have hb : ∀ X M, o.Breaks X M g ↔
      ∃ s ∈ o.steps, X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g := by
    intro X M; cases g <;> first | exact absurd rfl hne | exact Iff.rfl
  refine Build.Keeps.bind (G.mapT_keeps (R := fun (s : Tm .bool × OwnStepOut L v lf) X a => ∀ M,
      (X.Holds M a ↔ X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g)) _ _
    fun s hs _ hle => ?_) fun h1 as has => ?_
  · refine Build.Keeps.bind (G.mapT_keeps (R := fun (k : Tm .bool × OwnKindOut L v lf) X a => ∀ M,
        (X.Holds M a ↔ X.Holds M k.1 ∧ k.2.Breaks X M g)) _ _ fun k hk _ hle' => ?_) fun h2 bs hbs => ?_
    · refine Build.Keeps.bind (OwnKindOut.breaks_keeps _ _ g) fun h1 b hb => ?_
      refine (G.and_holds _ _).mono fun X hX ha M => ?_
      rw [ha M, TmIn.tm_mk, hb X ((G.and _ _).le.trans hX) M]
    refine Build.Keeps.bind (G.anyT_holds _ _) fun h3 y hy => ?_
    refine (G.and_holds _ _).mono fun X hX ha M => ?_
    have l3 := (G.and _ _).le.trans hX
    rw [ha M, TmIn.tm_mk, hy X l3 M, forall2_exists_iff (fun k b h => h M) (hbs X (by le_chain))]
  refine (G.anyT_holds _ _).mono fun X hX hr M => ?_
  rw [hr M, forall2_exists_iff (fun s a h => h M) (has X ((G.anyT _ _).le.trans hX)), hb]

def FinishOut.Broken (X : TermTable) (M : SolverModel) (fo : FinishOut L v lf) : Option String → String → Prop :=
  InvariantBroken X M fo.invariants fo.checks

def FinishIn.broken {t : TermTable} (fo : FinishIn L v lf t) : Option String → String → Build t (TmIn · .bool) :=
  invariantBrokenT ⟨fo.val.invariants, fo.valid.invariants⟩ ⟨fo.val.checks, fo.valid.checks⟩

theorem FinishIn.broken_keeps {t : TermTable} (fo : FinishIn L v lf t) (mach : Option String) (rule : String) :
    (fo.broken mach rule).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ fo.val.Broken X M mach rule) :=
  invariantBrokenT_keeps _ _ _ _

/-- The step decided and broke its own ensures rule the target names. -/
def StepOut.TopBreaks (X : TermTable) (M : SolverModel) {k : StepKind v} (o : StepOut L v lf k) :
    FaultTarget → Prop
  | .ensures c rule => ∃ rules, o.ensures? = some (c, rules) ∧ o.Decided X M ∧
      ∃ p ∈ rules, p.1 = rule ∧ ¬ X.Holds M p.2
  | _ => False

/-- What `ProgressIn.breaks` builds means. -/
def StepOut.Breaks (X : TermTable) (M : SolverModel) {k : StepKind v} (o : StepOut L v lf k) :
    FaultTarget → Prop
  | .invariant mach rule => ∃ fo, o.finish? = some fo ∧ o.Reached X M ∧
      ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧ fo.Broken X M mach rule
  | g => o.TopBreaks X M g ∨ ∃ fo, o.finish? = some fo ∧ o.Reached X M ∧ fo.settle.Breaks X M g

def ProgressIn.topBreaks {k : StepKind v} {t : TermTable} (o : ProgressIn L v lf k t) :
    FaultTarget → Build t GoalsIn
  | .ensures c rule => match h : o.val.ensures? with
    | some (n, rules) =>
      if n = c then
        (brokenT rule rules (StepOut.ensures?_valid o.valid h)).bind fun h1 br =>
        (G.and (o.progress.decided.lift h1) br).bind fun _ x =>
        .pure ⟨[x.tm], fun _ hy => (List.mem_singleton.1 hy) ▸ x.valid⟩
      else .pure ⟨[], fun _ h => nomatch h⟩
    | none => .pure ⟨[], fun _ h => nomatch h⟩
  | _ => .pure ⟨[], fun _ h => nomatch h⟩

theorem ProgressIn.topBreaks_keeps {k : StepKind v} {t : TermTable} (o : ProgressIn L v lf k t)
    (g : FaultTarget) :
    (o.topBreaks g).Keeps fun X l => ∀ M, ((∃ x ∈ l.val, X.Holds M x) ↔ o.val.TopBreaks X M g) := by
  have none0 : ∀ {P : TermTable → SolverModel → Prop}, (∀ X M, ¬ P X M) →
      (Build.pure (F := GoalsIn) (t := t) ⟨[], fun _ h => nomatch h⟩).Keeps fun X l =>
        ∀ M, ((∃ x ∈ l.val, X.Holds M x) ↔ P X M) :=
    fun hP X _ M => iff_of_false (fun ⟨_, h, _⟩ => nomatch h) (hP X M)
  cases g with
  | ensures c rule =>
    unfold ProgressIn.topBreaks
    dsimp only
    split
    · rename_i n rules he
      split
      · rename_i hc
        subst hc
        refine Build.Keeps.bind (brokenT_keeps _ _ _) fun h1 br hbr => ?_
        refine Build.Keeps.bind (G.and_holds _ _) fun h2 x hx X hX M => ?_
        simp only [Build.pure, List.mem_singleton, exists_eq_left, StepOut.TopBreaks, he, Option.some.injEq,
          Prod.mk.injEq, true_and, exists_eq_left']
        rw [hx X hX M, hbr X (h2.trans hX) M, TmIn.lift_tm, o.progress.decided_iff X (h1.trans (h2.trans hX)) M]
      · rename_i hc
        exact none0 fun _ _ ⟨_, h, _⟩ => by rw [he] at h; cases h; exact hc rfl
    · rename_i he
      exact none0 fun _ _ ⟨_, h, _⟩ => by rw [he] at h; cases h
  | _ => exact none0 fun _ _ h => h

def ProgressIn.breaks {k : StepKind v} {t : TermTable} (o : ProgressIn L v lf k t) :
    FaultTarget → Build t (TmIn · .bool)
  | .invariant mach rule => match h : o.val.finish? with
    | some fo =>
      have hfv := StepOut.finish?_valid o.valid h
      (SettleIn.faultT ⟨fo.settle, hfv.settle⟩).bind fun h2 f =>
      (G.not f).bind fun h3 nf =>
      (FinishIn.broken ⟨fo, hfv.le (by le_chain)⟩ mach rule).bind fun h4 b =>
      (G.and (nf.lift h4) b).bind fun h5 a =>
      G.and (o.progress.reached.lift (by le_chain)) a
    | none => G.lit false
  | g =>
    (o.topBreaks g).bind fun {t1} h1 top =>
    match h : o.val.finish? with
    | some fo =>
      have hfv := (StepOut.finish?_valid o.valid h).le h1
      (fo.settle.breaks hfv.settle g).bind fun h3 b =>
      (G.and (o.progress.reached.lift (by le_chain)) b).bind fun h4 a =>
      G.anyT (top.val ++ [a.tm]) fun x hx => (List.mem_append.1 hx).elim
        (fun hx => (top.valid x hx).le (by le_chain))
        fun hx => (List.mem_singleton.1 hx) ▸ a.valid
    | none => G.anyT (top.val ++ []) fun x hx => top.valid x (by simpa using hx)

theorem ProgressIn.breaks_keeps {k : StepKind v} {t : TermTable} (o : ProgressIn L v lf k t)
    (g : FaultTarget) : (o.breaks g).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.val.Breaks X M g) := by
  cases g
  case invariant mach rule =>
    simp only [ProgressIn.breaks]
    split
    · rename_i fo hfo
      refine Build.Keeps.bind (SettleIn.faultT_holds _) fun h2 f hf => ?_
      refine Build.Keeps.bind (G.not_holds _) fun h3 nf hnf => ?_
      refine Build.Keeps.bind (FinishIn.broken_keeps _ _ _) fun h4 b hb => ?_
      refine Build.Keeps.bind (G.and_holds _ _) fun h5 a ha => ?_
      refine (G.and_holds _ _).mono fun X hX hx M => ?_
      have l5 := (G.and _ _).le.trans hX
      rw [hx M, TmIn.lift_tm, ha X l5 M, TmIn.lift_tm, hnf X (by le_chain) M,
        hf X (by le_chain) M, hb X (by le_chain) M,
        o.progress.reached_iff X (by le_chain) M]
      simp only [StepOut.Breaks, hfo, Option.some.injEq, exists_eq_left']
    · rename_i hfo
      intro X hX M
      rw [G.lit_holds false X hX M]
      simp [StepOut.Breaks, hfo]
  all_goals
    simp only [ProgressIn.breaks]
    refine Build.Keeps.bind (ProgressIn.topBreaks_keeps _ _) fun h1 top htop => ?_
    split
    · rename_i fo hfo
      refine Build.Keeps.bind (SettleOut.breaks_keeps _ _ _) fun h3 b hb => ?_
      refine Build.Keeps.bind (G.and_holds _ _) fun h4 a ha => ?_
      refine (G.anyT_holds _ _).mono fun X hX hx M => ?_
      have l4 := (G.anyT _ _).le.trans hX
      rw [hx M]
      simp only [StepOut.Breaks, ← htop X (by le_chain) M, List.mem_append,
        List.mem_singleton, or_and_right, exists_or, exists_eq_left, hfo, Option.some.injEq, exists_eq_left',
        ha X l4 M, TmIn.lift_tm, o.progress.reached_iff X (by le_chain) M, hb X (by le_chain) M]
    · rename_i hfo
      refine (G.anyT_holds _ _).mono fun X hX hx M => ?_
      rw [hx M]
      simp only [StepOut.Breaks, ← htop X ((G.anyT _ _).le.trans hX) M, List.append_nil, hfo, reduceCtorEq,
        false_and, exists_false, or_false]

end

end

/-- A question's assertions as nodes of `t`: its context, then its own. -/
structure AskedRoots (t : TermTable) where
  context : List (Tm .bool)
  asserts : List (Tm .bool)
  valid : ∀ x ∈ context ++ asserts, x.Valid t

/-- A question's assertions with their table. -/
abbrev Asked := Rooted AskedRoots

structure TypedScript where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  asked : Asked

namespace TypedScript
variable (q : TypedScript)

/-- The question's script: its assertions as nodes of its table. -/
def script : Script q.asked.tab :=
  { datatypes := q.datatypes, vars := q.vars, shows := List.range q.tys.length,
    asserts := q.asked.val.context ++ q.asked.val.asserts, valid := q.asked.val.valid }

/-- The question's context alone. -/
def contextScript : Script q.asked.tab :=
  { q.script with asserts := q.asked.val.context, valid := fun x hx => q.asked.val.valid x (List.mem_append_left _ hx) }

def Refuted (M : SolverModel) : Prop :=
  ∃ x ∈ q.asked.val.context ++ q.asked.val.asserts, ¬ q.asked.tab.Holds M x

/-- The question's assertions hold in `M`, a model of its sorts. -/
def Held (M : SolverModel) : Prop :=
  WellSorted q.datatypes q.vars M ∧ ∀ x ∈ q.asked.val.context ++ q.asked.val.asserts, q.asked.tab.Holds M x

/-- Whether the values `vs` of the question's variables are a yes to it. -/
def holdsAt (vs : List (Nat × Val)) : Bool :=
  q.asked.tab.allHold (modelOf vs) (q.asked.val.context ++ q.asked.val.asserts) (fun x hx => (q.asked.val.valid x hx).1) .empty

theorem holdsAt_iff (vs : List (Nat × Val)) :
    q.holdsAt vs = true ↔ ∀ x ∈ q.asked.val.context ++ q.asked.val.asserts, q.asked.tab.Holds (modelOf vs) x :=
  TermTable.allHold_iff _ _ _ _ _

def addVar (ty : Ty) (srt : SmtSort) : TypedScript := { q with tys := q.tys ++ [ty], vars := q.vars ++ [srt] }

end TypedScript

inductive KindRequest where
  | bound
  | target (j : Nat)

structure Question (L : Layout T) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  input : SymInput lf n
  target : Option FaultTarget
  /-- Which of the step's questions it is (`QuestionEnv.script`). -/
  request : KindRequest
  ask : TypedScript
  goalFalse : Bool

def stateTys (v : ServiceV T) : List Ty :=
  StateField.all.map (StateField.ty v) ++ v.machines.map (·.table)

def stateWidth (v : ServiceV T) : Nat := (stateTys v).length

theorem stateWidth_eq (v : ServiceV T) : stateWidth v = StateField.all.length + v.machines.length := by
  simp [stateWidth, stateTys]

structure StateContext (t : TermTable) where
  wf : TmIn t .bool
  below : TmIn t .bool
  names : TmIn t .bool

section
variable {L : Layout T} {v : ServiceV T}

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

theorem namesStateT_isSome (lf : LayoutFacts v) (coded : StateCoded L lf) {t : TermTable} (S : StateIn L v t) :
    (namesStateT L S).isSome := by
  obtain ⟨⟨her, -⟩, hms, -, -, -⟩ := stateTysOk_iff.1 coded.ok
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (atomsT_isSome (W := .names S.fresh) v.data
    (lf.has_state data_mem_stateTys (coded.has _ (by simp [stepTys]))) her fun h => by simp [AtomCheck.names] at h)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (atomsMachinesT_isSome (W := .names S.fresh) v.machines
    (fun m hm => ⟨lf.has_state (table_mem_stateTys hm) (coded.has _ (table_mem_stepTys hm)), (hms m hm).1,
      fun h => by simp [AtomCheck.names] at h⟩))
  simp [namesStateT, hf, hr]

theorem pendingBelowT_isSome {lf : LayoutFacts v} (coded : StateCoded L lf) {t : TermTable}
    (pending : TmIn t (L.sort pendingTable)) (nextId : TmIn t .int) : (pendingBelowT L pending nextId).isSome := by
  obtain ⟨x, hx⟩ := collD_of_has_table (coded.has pendingTable (by simp [stepTys]))
  simp only [pendingBelowT, Option.isSome_map]
  exact Option.isSome_iff_exists.2 ⟨x, collD_coll hx⟩

def stateContext (lf : LayoutFacts v) (coded : StateCoded L lf) {t : TermTable} (S : StateIn L v t) :
    Build t StateContext :=
  ((S.wf L lf).get (wf_isSome lf coded S)).bind fun h1 wf =>
  ((pendingBelowT L (S.pending.lift h1) (S.nextId.lift h1)).get (pendingBelowT_isSome coded _ _)).bind fun h2 below =>
  ((namesStateT L (S.lift (by le_chain))).get (namesStateT_isSome lf coded _)).bind fun h3 names =>
  .pure ⟨wf.lift (by le_chain), below.lift h3, names⟩

/-- The state's context: where the state terms decode to a state whose names stay below its counter, it holds, and
where its checks hold of terms in their sorts, the state decodes. -/
theorem stateContext_keeps (chk : Checked v) {lf : LayoutFacts v} (coded : StateCoded L lf) {t : TermTable}
    (S : StateIn L v t) : (stateContext lf coded S).Keeps fun X c =>
      (∀ M s, S.val.decode X M L lf = some s → Step.StateBelowCounter s →
        X.Holds M c.wf.tm ∧ X.Holds M c.below.tm ∧ X.Holds M c.names.tm) ∧
      ∀ M, Sorted L T v.data (X.den M S.val.data.id) →
        PendingSorted L lf (X.den M S.val.pending.id) → MachinesSorted X M L v.machines S.val.machines →
        (∃ n, X.den M S.val.now.id = .int n) → (∃ n, X.den M S.val.fresh.id = .int n) →
        (∃ n, X.den M S.val.nextId.id = .int n) →
        X.Holds M c.wf.tm → X.Holds M c.below.tm → ∃ s, S.val.decode X M L lf = some s := by
  unfold stateContext
  refine Build.Keeps.bind (StateIn.wf_keeps (Option.some_get _).symm) fun h1 w hw => ?_
  refine Build.Keeps.bind (pendingBelowT_keeps (lf := lf) (Option.some_get _).symm) fun h2 b hb => ?_
  refine Build.Keeps.bind (stateBelowCounter_names (lf := lf) chk.dataComparable chk.machinesComparable
    (Option.some_get _).symm) fun h3 n hn X hX => ⟨fun M s hs hsupp => ?_,
    fun M hd hp hm hnow hfr hnx hW hB => ?_⟩
  · have hR := decode_state hs
    exact ⟨SymState.wf_of_decode (hw X (by le_chain)) hs,
      (hb X (by le_chain) M s.pending s.nextId hR.pending hR.nextId).2 s.pending_lt, hn X hX M s hR hsupp⟩
  · exact Option.isSome_iff_exists.1 ((hw X (by le_chain) M hd hp hm hnow hfr hnx fun ps hps k hk =>
      (hb X (by le_chain) M ps k (decode_pending lf hps) hk).1 hB).1 hW)
end

structure KindRoots (t : TermTable) where
  context : List (Tm .bool)
  side : Tm .bool
  held : Tm .bool
  cond : Tm .bool
  bound : Tm .bool
  goals : List (FaultTarget × Tm .bool)
  /-- What says how far the step got. -/
  progress : List (Tm .bool)
  valid_context : AllIn Tm.Valid t context
  valid_side : side.Valid t
  valid_held : held.Valid t
  valid_cond : cond.Valid t
  valid_bound : bound.Valid t
  valid_goals : AllIn RuleValid t goals
  valid_progress : AllIn Tm.Valid t progress

/-- A step's questions with their table. -/
abbrev KindTable := Rooted KindRoots

namespace KindTable
variable (K : KindTable)

/-- The context with the side conditions, the held invariants and the condition: what holds in the questions about targets. -/
def targetsContext : List (Tm .bool) := K.val.context ++ [K.val.side, K.val.held, K.val.cond]

def falses : List Bool := K.tab.falses (K.val.goals.map (·.2))

theorem valid_targetsContext {x : Tm .bool} (h : x ∈ K.targetsContext) : x.Valid K.tab := by
  simp only [targetsContext, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | rfl | rfl | rfl
  · exact K.val.valid_context _ h
  · exact K.val.valid_side
  · exact K.val.valid_held
  · exact K.val.valid_cond

end KindTable

structure QuestionVars where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort

/-- What a step's questions are built from. -/
structure QuestionEnv extends QuestionVars where
  /-- The step's questions' nodes, in a fork of the service's table. -/
  kind : KindTable

section
variable (L : Layout T) (v : ServiceV T) {lf : LayoutFacts v}
    (senv : ServiceEnv L v lf)

structure StepAsk (v : ServiceV T) (lf : LayoutFacts v) (k : StepKind v) extends QuestionEnv where
  t : EncodedIn L v lf k kind.tab
  progress : t.val.out.Progress kind.tab
  /-- The state the step starts from: the solver variables from 0. -/
  S : StateIn L v kind.tab

def StepAsk.ofNodes {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind v} {t : TermTable} (vars : QuestionVars)
    (E : Build t fun u => StateIn L v u × ((t : EncodedIn L v lf k u) × t.val.out.Progress u) × KindRoots u) : StepAsk L v lf k :=
  ⟨⟨vars, .of E.tab E.val.2.2⟩, E.val.2.1.1, E.val.2.1.2, E.val.1⟩

variable {L v} in
/-- The step's terms with how far it gets, in the questions' table. -/
def StepAsk.step {k : StepKind v} (a : StepAsk L v lf k) : ProgressIn L v lf k a.kind.tab := ⟨a.t.out, a.progress⟩

/-- The targets a step's questions are about, in their order. -/
def stepTargets {lf : LayoutFacts v} {n : Nat} {inp : SymInput lf n} (t : EncodedStep L v lf inp.kind) :
    List FaultTarget :=
  dedupBy (· == ·) t.out.targets

theorem kindContext_valid {X : TermTable} {wf iwf below names case shape : Tm .bool} {asked : List (Tm .bool)}
    (h1 : wf.Valid X) (h2 : iwf.Valid X) (h3 : below.Valid X) (h4 : names.Valid X) (h5 : case.Valid X)
    (h6 : shape.Valid X) (ha : ∀ x ∈ asked, x.Valid X) :
    AllIn Tm.Valid X ([wf, iwf, below, names, case, shape] ++ asked) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact ha x hx

-- Irreducible: a type that names a step's questions (`{p // questions .. = p}`) would otherwise make the elaborator
-- run the whole encoder while it unfolds the type.
@[irreducible] def kindNodes [Runnable v] (chk : Checked v) (coded : StateCoded L lf)
    (inp : SymInput lf senv.nT)
    {t : TermTable} (h0 : senv.tab.Le t) :
    Build t fun u => StateIn L v u × ((t : EncodedIn L v lf inp.kind u) × t.val.out.Progress u) × KindRoots u :=
  have hok := senv.ok
  have hc := chk.callerStructureFree
  (StateIn.vars (L := L) (v := v) (t := t) 0).bind fun {t1} h1 S =>
  (encodeStep L v senv inp (by le_chain) S).bind fun {t2} h2 es =>
  have he := es.valid
  (stateContext lf coded (S.lift h2)).bind fun {t3} h3 ctx =>
  (inp.wfT senv.inputs).bind fun {t4} h4 iwf =>
  (StepOutIn.case ⟨es.val.out, he.out.le (by le_chain)⟩).bind fun {t5} h5 case =>
  (shapesT v.machines senv.machines hok.machines (by le_chain) (S.tables.lift (by le_chain))
    (S.data.lift (by le_chain))).bind fun {t6} h6 shape =>
  (boundsT L (S.data.lift (by le_chain)) (S.tables.lift (by le_chain))).bind fun {t7} h7 bc =>
  (inputT L inp).bind fun {t8} h8 ic =>
  let asked := dropTrue [bc.lift h8, ic]
  have hrc : RulesCode.Ok senv.tab v.invariants senv.code.service.invariants := hok.code.service.invariants
  (RulesCode.applyIn senv.tys.data hrc (by le_chain) (S.data.lift (by le_chain))).bind fun {t10} h10 ri =>
  (encodeInstChecks L v.machines senv.machines hok.machines (by le_chain)
    (S.tables.lift (by le_chain)) (S.data.lift (by le_chain)) (S.now.lift (by le_chain))).bind fun {t11} h11 rc =>
  have hfits : senv.code.service.invariantsFits.Valid t11 :=
    hok.code.service.fits.1.le (by le_chain)
  (G.and (ri.2.lift h11) rc.2).bind fun {t12} h12 a1 =>
  (G.and ⟨senv.code.service.invariantsFits.id, hfits.le h12⟩ a1).bind fun {t13} h13 a2 =>
  (G.and ⟨es.val.sites.id, he.sites.le (by le_chain)⟩ a2).bind fun {t14} h14 a3 =>
  (G.and ⟨es.val.codes.id, he.codes.le (by le_chain)⟩ a3).bind fun {t15} h15 side =>
  (RulesIn.all ⟨ri.1.val, fun p hp => (ri.1.valid p hp).le (by le_chain)⟩).bind fun {t16} h16 hr =>
  (ChecksIn.holdT ⟨rc.1.val, fun p hp c hc =>
    let h := rc.1.valid p hp c hc; ⟨h.occupied.le (by le_chain), h.key.le (by le_chain), fun q hq => (h.rules q hq).le (by le_chain)⟩⟩).bind
    fun {t18} h18 hc2 =>
  (G.and (hr.lift h18) hc2).bind fun {t19} h19 held =>
  (boundT (side.lift (by le_chain)) held ⟨es.val.cond.id, he.cond.le (by le_chain)⟩).bind fun {t20} h20 bound =>
  have hout := he.out.le (by le_chain)
  (StepOutIn.progress ⟨es.val.out, hout⟩).bind fun {tr} hrung ru =>
  let step : ProgressIn L v lf inp.kind tr := ⟨⟨es.val.out, hout.le hrung⟩, ru⟩
  (G.mapT (V := RuleValid) id (stepTargets L v es.val) fun hle g _ =>
    ((step.lift hle).breaks g).bind fun _ x => .pure ⟨(g, x.tm), x.valid⟩).bind
    fun {t21} h21 goals =>
  .pure ⟨S.lift (by le_chain), ⟨es.lift (by le_chain), ru.lift (by le_chain)⟩,
    ⟨[ctx.wf.tm, iwf.tm, ctx.below.tm, ctx.names.tm, case.tm, shape.tm] ++ asked.map (·.tm), side.tm, held.tm,
      es.val.cond, bound.tm, goals.val,
      [ru.reached.tm, ru.accepted.tm],
      kindContext_valid (ctx.wf.lift (by le_chain)).valid (iwf.lift (by le_chain)).valid (ctx.below.lift (by le_chain)).valid
        (ctx.names.lift (by le_chain)).valid (case.lift (by le_chain)).valid
        (shape.valid.le (by le_chain))
        (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact (c.lift (by le_chain)).valid),
      (side.lift (by le_chain)).valid, (held.lift (by le_chain)).valid, he.cond.le (by le_chain),
      (bound.lift (by le_chain)).valid, goals.valid,
      List.forall_mem_cons.2 ⟨(ru.reached.lift (by le_chain)).valid, List.forall_mem_singleton.2 (ru.accepted.lift (by le_chain)).valid⟩⟩⟩

open TermTable in
/-- What a step's question nodes mean in `X` (`kindNodes_keeps`), at the state variables `S`: the step's terms
(`StepMeans`), each context node, the side conditions, the held invariants, the condition, the bound and each
target's goal. -/
structure KindMeans [Runnable v] (chk : Checked v) (X : TermTable) (S : SymState L v)
    (inp : SymInput lf senv.nT) (t : EncodedStep L v lf inp.kind) {u : TermTable} (K : KindRoots u) : Prop where
  vars : S.IsVars X 0
  step : StepMeans X S inp t
  hit : ∀ M, t.out.Hit X M ↔ inp.hits senv.toStepEnv M (X.den M S.pending.id) = true
  condEq : K.cond = t.cond
  contextMeans : ∃ wf iwf below names case shape bc ic asked,
    K.context = [wf, iwf, below, names, case, shape] ++ asked ∧ (∀ c ∈ asked, c = bc ∨ c = ic) ∧
    (∀ M s, S.decode X M L lf = some s → Step.StateBelowCounter s →
      X.Holds M wf ∧ X.Holds M below ∧ X.Holds M names) ∧
    (∀ M, Sorted L T v.data (X.den M S.data.id) → PendingSorted L lf (X.den M S.pending.id) →
      MachinesSorted X M L v.machines S.machines → (∃ n, X.den M S.now.id = .int n) →
      (∃ n, X.den M S.fresh.id = .int n) → (∃ n, X.den M S.nextId.id = .int n) →
      X.Holds M wf → X.Holds M below → ∃ s, S.decode X M L lf = some s) ∧
    (∀ M x, inp.decode M L chk.callerStructureFree = some x → X.Holds M iwf) ∧
    (∀ M, Forall2 (fun t x => Sorted L T t (M.vars x)) inp.tys inp.vars → X.Holds M iwf →
      ∃ x, inp.decode M L chk.callerStructureFree = some x) ∧
    (∀ M, X.Holds M case ↔ t.out.Hit X M) ∧
    (∀ M (dat : v.data.den0 T) (sms : Step.Machines v.machines), (∀ m ∈ v.machines, m.key.orderable T = true) →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M S.data.id) →
      MachinesRel X M L v.machines S.machines sms →
      (∀ sm ∈ sms.toSigma, sm.2.1.map (fun i => Ty.erl sm.1.key i.key) = (sm.1.keysAt dat).map (Ty.erl sm.1.key)) →
      X.Holds M shape) ∧
    (∀ M (r : v.data.den0 T) (sms : Step.Machines v.machines),
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree r) (X.den M S.data.id) →
      MachinesRel X M L v.machines S.machines sms →
      (X.Holds M bc ↔ (L.written.data v.data r && L.written.instances v.machines sms) = true)) ∧
    (∀ M (x : Input v), inp.decode M L chk.callerStructureFree = some x →
      (X.Holds M ic ↔ L.written.input x = true))
  sideMeans : ∃ (rules : List (String × Tm .bool)) (ci : Tm .bool) (checks : PerMachine (fun _ => InstanceChecks) v.machines)
      (ck : Tm .bool),
    ci.Valid X ∧ (∀ p ∈ rules, p.2.Valid X) ∧
    (∀ p ∈ checks.toSigma, AllIn InstanceCheck.Valid X p.2.slots) ∧
    ck.Valid X ∧
    (∀ M, X.Holds M K.side ↔ X.Holds M t.codes ∧ X.Holds M t.sites ∧ RuleV.fits L.count v.invariants ∧
      X.Holds M ci ∧ X.Holds M ck) ∧
    (∀ M, X.Holds M K.held ↔ (∀ p ∈ rules, X.Holds M p.2) ∧ ∀ cs ∈ checks.toList, instBroken X M cs = []) ∧
    (∀ M, RuleV.fits L.count v.invariants → ∀ dat, RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat)
        (X.den M S.data.id) →
      (X.Holds M ci ↔ RuleV.appFits L.count v.invariants dat) ∧
      (X.Holds M ci → brokenIn X M rules = Step.broken (rulesAt v.invariants dat))) ∧
    (∀ M (dat : v.data.den0 T) (tnow : Int) (sms : Step.Machines v.machines),
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M S.data.id) →
      X.den M S.now.id = .int tnow → MachinesRel X M L v.machines S.machines sms →
      (X.Holds M ck ↔ instChecksFit L.count dat tnow sms) ∧
      ((∀ m ∈ v.machines, m.key.comparable T = true) → X.Holds M ck →
        checksBroken X M v.machines checks = instancesBroken dat tnow sms))
  boundMeans : ∀ M, X.Holds M K.bound ↔ ¬ X.Holds M K.side ∨ (X.Holds M K.held ∧ ¬ X.Holds M K.cond)
  goalsMean : Forall2 (fun g p => p.1 = g ∧ ∀ M, X.Holds M p.2 ↔ t.out.Breaks X M g) (stepTargets L v t) K.goals

open TermTable in
theorem kindNodes_keeps [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT)
    {t : TermTable} (h0 : senv.tab.Le t) :
    (kindNodes L v senv chk coded inp h0).Keeps fun X r =>
      KindMeans L v senv chk X r.1.val inp r.2.1.1.val r.2.2 := by
  have hok := senv.ok
  unfold kindNodes
  refine Build.Keeps.bind (StateIn.vars_keeps 0) fun h1 S hS => ?_
  refine Build.Keeps.bind (encodeStep_keeps chk _ _ _ _) fun h2 es hes => ?_
  refine Build.Keeps.bind (stateContext_keeps chk coded _) fun h3 ctx hctx => ?_
  refine Build.Keeps.bind (SymInput.wfT_keeps senv.inputs (hc := chk.callerStructureFree) inp) fun h4 iwf hiwf => ?_
  refine Build.Keeps.bind (StepOutIn.case_keeps _) fun h5 case hcase => ?_
  refine Build.Keeps.bind (shapesT_keeps _ _ _ _ _ _) fun h6 shape hshape => ?_
  refine Build.Keeps.bind (boundsT_keeps _ _) fun h7 bc hbc => ?_
  refine Build.Keeps.bind (inputT_keeps (hc := chk.callerStructureFree) inp) fun h8 ic hic => ?_
  refine Build.Keeps.bind (RulesCode.applyIn_keeps v.data_isStructureFree _ _ _) fun h10 ri hri => ?_
  refine Build.Keeps.bind (encodeInstChecks_keeps _ _ _ _ _ _ _) fun h11 rc hrc => ?_
  refine Build.Keeps.bind (G.and_holds _ _) fun h12 a1 ha1 => ?_
  refine Build.Keeps.bind (G.and_holds _ _) fun h13 a2 ha2 => ?_
  refine Build.Keeps.bind (G.and_holds _ _) fun h14 a3 ha3 => ?_
  refine Build.Keeps.bind (G.and_holds _ _) fun h15 side hside => ?_
  refine Build.Keeps.bind (RulesIn.all_holds _) fun h16 hr hhr => ?_
  refine Build.Keeps.bind (ChecksIn.holdT_holds _) fun h18 hc2 hhc2 => ?_
  refine Build.Keeps.bind (G.and_holds _ _) fun h19 held hheld => ?_
  refine Build.Keeps.bind (boundT_holds _ _ _) fun h20 bound hbound => ?_
  refine Build.Keeps.bind (Q' := fun _ _ => True) (fun _ _ => trivial) fun hrung ru _ => ?_
  refine Build.Keeps.bind (G.mapT_keeps (R := fun g X p => p.1 = g ∧ ∀ M, (X.Holds M p.2 ↔ es.val.out.Breaks X M g))
    _ _ fun g _ _ hle => Build.Keeps.bind (ProgressIn.breaks_keeps _ g) fun _ _ hx X hX => ⟨rfl, hx X hX⟩)
    fun h21 goals hgoals => ?_
  intro X hX
  dsimp only [Build.pure, In.lift_val]
  have e20 := hrung.trans (h21.trans hX)
  have e19 := h20.trans e20
  have e18 := h19.trans e19
  have e16 := h18.trans e18
  have e15 := h16.trans e16
  have e14 := h15.trans e15
  have e13 := h14.trans e14
  have e12 := h13.trans e13
  have e11 := h12.trans e12
  have e10 := h11.trans e11
  have e8 := h10.trans e10
  have e7 := h8.trans e8
  have e6 := h7.trans e7
  have e5 := h6.trans e6
  have e4 := h5.trans e5
  have e3 := h4.trans e4
  have e2 := h3.trans e3
  have e1 := h2.trans e2
  have htX := hes X e2
  have hctxX := hctx X e3
  have hiwfX := hiwf X e4
  have hriX := hri X e10
  have hckX := hrc X e11
  have hsideX : ∀ M, X.Holds M side.tm ↔ X.Holds M es.val.codes ∧ X.Holds M a3.tm := fun M => hside X e15 M
  have hheldX : ∀ M, X.Holds M held.tm ↔ (∀ p ∈ ri.1.val, X.Holds M p.2) ∧ ∀ cs ∈ rc.1.val.toList, instBroken X M cs = [] :=
    fun M => by rw [hheld X e19 M, TmIn.lift_tm, hhr X e16 M, hhc2 X e18 M]
  refine ⟨hS X e1, htX.1, htX.2, rfl, ?_, ?_, hbound X e20, hgoals X hX⟩
  · refine ⟨ctx.wf.tm, iwf.tm, ctx.below.tm, ctx.names.tm, case.tm, shape.tm, bc.tm, ic.tm, _, rfl,
      fun c hc => ?_, hctxX.1, hctxX.2, fun M => (hiwfX M).1, fun M => (hiwfX M).2, hcase X e5, hshape X e6, hbc X e7,
      hic X e8⟩
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
    rcases List.mem_cons.1 (List.mem_filter.1 hc').1 with rfl | h
    · exact .inl rfl
    · exact .inr (congrArg TmIn.tm (List.mem_singleton.1 h))
  · have hfitsX : ∀ M, X.Holds M senv.code.service.invariantsFits ↔ RuleV.fits L.count v.invariants :=
      (hok.code.service.le (by le_chain)).fits.2
    refine ⟨ri.1.val, ri.2.tm, rc.1.val, rc.2.tm, (ri.2.lift e10).valid, fun p hp => (ri.1.valid p hp).le e10,
      fun p hp => (rc.1.valid p hp).le e11,
      (rc.2.lift e11).valid, fun M => ?_, fun M => ?_, hriX, hckX⟩
    · rw [hsideX M, ha3 X e14 M, TmIn.tm_mk, ha2 X e13 M, TmIn.tm_mk, hfitsX M, ha1 X e12 M,
        TmIn.lift_tm]
    · exact hheldX M

/-- The step's questions, its nodes built in a fork of the service's table. -/
def stepAsk [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT) :
    StepAsk L v lf inp.kind :=
  .ofNodes L ⟨senv.datatypes, stateTys v ++ inp.tys, stateSorts lf coded ++ inp.kind.sorts senv.inputs⟩
    (kindNodes L v senv chk coded inp (TermTable.le_fork _))
end

namespace QuestionEnv
variable (q : QuestionEnv)

/-- The question whether the step's side conditions fail, or its invariants hold and its condition does not. -/
def bound : TypedScript :=
  ⟨q.datatypes, q.tys, q.vars,
    .of q.kind.tab ⟨q.kind.val.context, [q.kind.val.bound], fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact q.kind.val.valid_context _ hx
      · exact q.kind.val.valid_bound⟩⟩

/-- The question of the goal `r`, built from the step's table, where the targets' context holds, and `ctx`, built with `r`. -/
def askWith (ctx : List (Tm .bool)) (r : Build q.kind.tab (TmIn · .bool)) (hv : ∀ x ∈ ctx, x.Valid r.tab) :
    TypedScript :=
  ⟨q.datatypes, q.tys, q.vars, .of r.tab ⟨q.kind.targetsContext ++ ctx, [r.val.tm], fun x hx => by
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact (q.kind.valid_targetsContext hx).le r.le
    · exact hv x hx
    · exact r.val.valid⟩⟩

/-- The question of the goal `r`, built from the step's table, where the targets' context holds. -/
def ask (r : Build q.kind.tab (TmIn · .bool)) : TypedScript := q.askWith [] r fun _ h => nomatch h

/-- The question of the `j`th target's goal, where the targets' context holds. -/
def target (j : Nat) : TypedScript :=
  ⟨q.datatypes, q.tys, q.vars,
    .of q.kind.tab ⟨q.kind.targetsContext, (q.kind.val.goals[j]?.map (·.2)).toList, fun x hx => by
      simp only [List.mem_append, Option.mem_toList] at hx
      rcases hx with hx | hx
      · exact q.kind.valid_targetsContext hx
      · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact q.kind.val.valid_goals p (List.mem_of_getElem? hp)⟩⟩

/-- The step's question that `r` names. -/
def script : KindRequest → TypedScript
  | .bound => q.bound
  | .target j => q.target j

/-- What the step's questions share: the facts that each of its two contexts says. -/
structure Shared where
  sorts : Thunk {σ : Sorts // σ = .of q.datatypes q.vars}
  bound : Thunk (Option (Context sorts.get.1 q.kind.tab q.kind.val.context))
  targets : Thunk (Option (Context sorts.get.1 q.kind.tab q.kind.targetsContext))

def shared : q.Shared :=
  let sorts : Thunk {σ : Sorts // σ = .of q.datatypes q.vars} := Thunk.mk fun _ => ⟨_, rfl⟩
  let targets : Thunk (Option (Context sorts.get.1 q.kind.tab q.kind.targetsContext)) := Thunk.mk fun _ =>
    Context.of (.start _ _) _ q.kind.val.progress (fun _ => q.kind.valid_targetsContext) q.kind.val.valid_progress
  -- Starts from what the targets' context read.
  let bound : Thunk (Option (Context sorts.get.1 q.kind.tab q.kind.val.context)) := Thunk.mk fun _ =>
    let S := match targets.get with
      | some C => C.reads
      | none => .start _ _
    Context.of S _ [] q.kind.val.valid_context nofun
  ⟨sorts, bound, targets⟩

end QuestionEnv

/-- A question as data: what is asked, and how. A question that waits holds no more than this: `asks` is made each time it is asked,
from what the step's questions share. -/
structure Request where
  posed : TypedScript
  header : List String
  asks : Unit → Option (Asks posed.Held)

/-- The question as it stands, with strings as z3's own. -/
def Request.text (r : Request) : Keyed := (r.posed.script.written r.header).keyed

/-- The question `s`, which asks `goals` where `context` holds and reads the variables `more` too, as it is asked. -/
def Request.of {dts : List Datatype} {vars : List SmtSort} {σ : {σ : Sorts // σ = .of dts vars}} {t : TermTable} {context : List (Tm .bool)}
    (header : List String) (C : Thunk (Option (Context σ.1 t context))) (s : TypedScript) (more : List SmtSort) (goals : List (Tm .bool))
    (hle : t.Le s.asked.tab)
    (hs : s.datatypes = dts ∧ s.vars = vars ++ more ∧ s.asked.val.context ++ s.asked.val.asserts = context ++ goals) : Request where
  posed := s
  header := header
  asks _ := do
    let Q ← (← C.get).with more hle goals fun x hx => s.asked.val.valid x (hs.2.2 ▸ List.mem_append_right _ hx)
    Q.asks (fun _ h => h.1) fun M hM => by
      refine ⟨(σ.1.and more).lift M, ?_, fun x hx => ?_⟩
      · rw [σ.2, ← Sorts.of_append, ← hs.1, ← hs.2.1]; exact Sorts.of_fits hM.1
      · exact (Sorts.source_lift _ M).symm ▸ hM.2 x (hs.2.2 ▸ hx)

section
variable {m : Type → Type} [Monad m] (ask : Keyed → m Answer)

/-- Asks what tells of a question. Unsat answers the question, since what z3 is told follows from it. Sat counts only where `holds`
agrees. Output that does not read is the answer, so a crash never decides which script answers. -/
def askTold (header : List String) {P : SolverModel → Prop} (q : Told P) (holds : List (Nat × Val) → Bool) : m (Option Answer) := do
  return match ← ask (q.keyed header) with
  | .unsat => some .unsat
  | .failed out => some (.failed out)
  | .sat vs => ((q.values vs).filter holds).map .sat
  | .satNoLeanValue | .solverUnknown _ => none

/-- Asks a question of prove's: in part, then whole, then as it stands. -/
def askStages (r : Request) : m Answer := do
  if let some a := r.asks () then
    if let some a ← askTold ask r.header a.first r.posed.holdsAt then return a
    if let some q := a.whole () then
      if let some a ← askTold ask r.header q r.posed.holdsAt then return a
  ask r.text

end

/-- How a question asked in stages comes out from the cache alone, with how many scripts that counts; none where the
cache lacks the answer of one. -/
def Solver.recallStages (s : Solver) (r : Request) : IO (Option (Answer × Nat)) :=
  ((askStages (m := StateT Nat (OptionT IO)) (fun k => do modify (· + 1); OptionT.mk (s.recall k)) r).run 0).run

namespace QuestionEnv
variable (q : QuestionEnv)

/-- The step's question that `r` names, as it is asked. -/
def request (header : List String) (S : q.Shared) : KindRequest → Request
  | .bound => .of header S.bound q.bound [] _ (.refl _) ⟨rfl, (List.append_nil _).symm, rfl⟩
  | .target j => .of header S.targets (q.target j) [] _ (.refl _) ⟨rfl, (List.append_nil _).symm, rfl⟩

/-- The question of the goal `r`, as it is asked. -/
def goalRequest (header : List String) (S : q.Shared) (r : Build q.kind.tab (TmIn · .bool)) : Request :=
  .of header S.targets (q.ask r) [] [r.val.tm] r.le
    ⟨rfl, (List.append_nil _).symm, by simp [ask, askWith]⟩

theorem request_posed (header : List String) (S : q.Shared) (r : KindRequest) : (q.request header S r).posed = q.script r := by cases r <;> rfl

theorem goalRequest_posed (header : List String) (S : q.Shared) (r : Build q.kind.tab (TmIn · .bool)) :
    (q.goalRequest header S r).posed = q.ask r := rfl

end QuestionEnv

/-- A question of a goal built from the step's table, asked after `context` too, with a variable of its own. -/
structure VarQuestion (q : QuestionEnv) where
  context : List (Tm .bool)
  goal : Build q.kind.tab (TmIn · .bool)
  valid : ∀ x ∈ context, x.Valid goal.tab
  ty : Ty
  sort : SmtSort

namespace VarQuestion
variable {q : QuestionEnv} (g : VarQuestion q)

def script : TypedScript := (q.askWith g.context g.goal g.valid).addVar g.ty g.sort

/-- The question as it is asked, with what the step's questions share. -/
def request (header : List String) (S : q.Shared) : Request :=
  .of header S.targets g.script [g.sort] (g.context ++ [g.goal.val.tm]) g.goal.le
    ⟨rfl, rfl, by simp [script, QuestionEnv.askWith, TypedScript.addVar]⟩

theorem request_posed (header : List String) (S : q.Shared) : (g.request header S).posed = g.script := rfl

end VarQuestion

section
variable (L : Layout T) (v : ServiceV T) {lf : LayoutFacts v}
    (senv : ServiceEnv L v lf)

def questionsOf (inp : SymInput lf senv.nT) (a : StepAsk L v lf inp.kind) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  (a.kind.val.goals.map (·.1), ⟨inp, none, .bound, a.script .bound, false⟩ ::
    (a.kind.val.goals.zip a.kind.falses).mapIdx fun j (g, f) => ⟨inp, some g.1, .target j, a.script (.target j), f⟩)

/-- Each step question of the input `inp`, its nodes built in a fork of the service's table. -/
def questions [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  questionsOf L v senv inp (stepAsk L v senv chk coded inp)

theorem stepAsk_fields [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT) :
    (stepAsk L v senv chk coded inp).datatypes = senv.datatypes ∧
      (stepAsk L v senv chk coded inp).tys = stateTys v ++ inp.tys ∧
      (stepAsk L v senv chk coded inp).vars = stateSorts lf coded ++ inp.kind.sorts senv.inputs :=
  ⟨rfl, rfl, rfl⟩

/-- What the step's questions' nodes mean, in the table they are built in (`KindMeans`). -/
theorem stepAsk_means [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT)
    {X : TermTable} (hX : (stepAsk L v senv chk coded inp).kind.tab.Le X) :
    KindMeans L v senv chk X (stepAsk L v senv chk coded inp).S.val inp
      (stepAsk L v senv chk coded inp).t.val (stepAsk L v senv chk coded inp).kind.val :=
  kindNodes_keeps L v senv chk coded inp (TermTable.le_fork _) X hX

/-- The step's questions' nodes are built in a fork of the service's table. -/
theorem stepAsk_le [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT) :
    senv.tab.Le (stepAsk L v senv chk coded inp).kind.tab :=
  (TermTable.le_fork _).trans (kindNodes L v senv chk coded inp (TermTable.le_fork _)).le

variable {L v senv} in
theorem mem_questions [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) {q : Question L v lf senv.nT} (h : q ∈ qs) :
    q = ⟨inp, none, .bound, (stepAsk L v senv chk coded inp).script .bound, false⟩ ∨
      ∃ j g f, ((stepAsk L v senv chk coded inp).kind.val.goals.zip (stepAsk L v senv chk coded inp).kind.falses)[j]? =
          some (g, f) ∧
        q = ⟨inp, some g.1, .target j, (stepAsk L v senv chk coded inp).script (.target j), f⟩ := by
  simp only [questions, questionsOf, Prod.mk.injEq] at hq
  obtain ⟨-, rfl⟩ := hq
  rcases List.mem_cons.1 h with rfl | h
  · exact .inl rfl
  · obtain ⟨j, hj, he⟩ := List.mem_mapIdx.1 h
    exact .inr ⟨j, _, _, List.getElem?_eq_getElem hj, he.symm⟩

variable {L v senv} in
/-- Each of a step's questions is the one its request names. -/
theorem questions_script [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.ask = (stepAsk L v senv chk coded inp).script q.request := by
  intro q hq'
  rcases mem_questions hq hq' with rfl | ⟨j, g, f, -, rfl⟩ <;> rfl

variable {L v senv} in
theorem questions_ask [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.ask.datatypes = senv.datatypes ∧ q.ask.tys = stateTys v ++ inp.tys ∧
      q.ask.vars = stateSorts lf coded ++ inp.kind.sorts senv.inputs := by
  intro q hq'
  rcases mem_questions hq hq' with rfl | ⟨j, g, f, -, rfl⟩ <;> exact stepAsk_fields L v senv chk coded inp

variable {L v senv} in
theorem questions_dts [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) : ∀ q ∈ qs, L.datatypes? lf.table = some q.ask.datatypes :=
  fun q hq' => (questions_ask hq q hq').1 ▸ senv.hdatatypes

variable {L v senv} in
theorem questions_vars [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) : ∀ q ∈ qs, q.ask.tys.mapM L.sort? = some q.ask.vars := by
  intro q hq'
  obtain ⟨-, ht, hv⟩ := questions_ask hq q hq'
  rw [ht, hv, List.mapM_append, stateSorts_eq, show inp.tys.mapM L.sort? = _ from inp.kind.sorts_eq senv.inputs]
  rfl

variable {L v senv} in
theorem questions_tys [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) : ∀ q ∈ qs, q.ask.tys = stateTys v ++ inp.tys :=
  fun q hq' => (questions_ask hq q hq').2.1

end

end Tazuna.Smt
