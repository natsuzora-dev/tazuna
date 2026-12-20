import Tazuna.Smt.Cube

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

def breakT {L : Layout} (g : FaultTarget) (inp : SymInput L v lf n) (out : StepOut L v lf inp.stepKind) : B (Tm .bool) := do
  B.anyT (← ((out.targets inp.command?).filter (· == g)).mapM (out.breaks inp.command?))

open TermTable in
theorem anyBreaks_made {L : Layout} {k : StepKind} {out : StepOut L v lf k} (cmd : Option String)
    (gs : List FaultTarget) {st : TermTable} (ho : out.Valid st) :
    Made st ((do B.anyT (← gs.mapM (out.breaks cmd)) : B (Tm .bool)) st) fun X c => c.Valid X ∧
      ∀ M, (∃ g ∈ gs, out.Breaks X M cmd g) → X.Holds M c := by
  refine Made.bind' (Made.mapM (R := fun g X x => x.Valid X ∧ ∀ M, (X.Holds M x ↔ out.Breaks X M cmd g)) gs
    fun g _ st' h' => StepOut.breaks_made cmd g (ho.le h')) fun cs st1 h1 hcs => ?_
  have hv : ∀ c ∈ cs, c.Valid st1 := fun c hc => by
    obtain ⟨_, _, h⟩ := forall2_mem_right (hcs _ (Le.refl _)) c hc
    exact h.1
  refine (B.anyT_made hv).mono fun X c hX hc => ⟨hc.1, fun M ⟨g, hg, hb⟩ => ?_⟩
  obtain ⟨c', hc', hm⟩ := forall2_mem_left (hcs X ((B.anyT_made hv).le.trans hX)) g hg
  show (X.den M c.id).toBool = true
  rw [hc.2 M]
  simp only [Val.toBool, List.any_eq_true]
  exact ⟨c', hc', (hm.2 M).2 hb⟩

variable (L : Layout) in
/-- A step's out breaks a target of `g`: from `s` with input `x`, where `x`'s command is the step's, the step faults
with a fault `g` covers. -/
def BreaksBy [Runnable v] (X : TermTable) (g : FaultTarget) (inp : SymInput L v lf n) (out : StepOut L v lf inp.stepKind)
    (c : Tm .bool) : Prop :=
  ∀ M s x f, (∀ i c y, x = .command i c y → inp.command? = some (v.commands.get i).name) →
    out.Rel X M L lf s x (step v s x) → (step v s x).outcome = Outcome.halted (.fault f) → g.covers f = true → X.Holds M c

theorem breakT_made [Runnable v] {L : Layout} (g : FaultTarget) {inp : SymInput L v lf n}
    {out : StepOut L v lf inp.stepKind} {st : TermTable} (ho : out.Valid st) :
    Made st (breakT g inp out st) fun X c => c.Valid X ∧ BreaksBy L X g inp out c :=
  (anyBreaks_made inp.command? _ ho).mono fun X c _ hc => ⟨hc.1, by
    intro M s x f hcmd hrel hf hg
    obtain ⟨g', hg', hm', hb⟩ := rel_faults hcmd hrel hf g (List.contains_iff_mem.1 hg)
    exact hc.2 M ⟨g', List.mem_filter.2 ⟨hg', by simp [hm']⟩, hb⟩⟩

end

def StepGoal.breaks {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (g : FaultTarget) : StepGoal L v lf n :=
  fun inp out _ => breakT g inp out

theorem StepGoal.breaks_spec {L : Layout} {v : ServiceV T} [Runnable v] {lf : LayoutFacts v} {n : Nat}
    (g : FaultTarget) :
    (StepGoal.breaks (L := L) (lf := lf) (n := n) g).Spec fun X inp out _ c => BreaksBy L X g inp out c :=
  fun _ _ _ _ ho _ _ => (breakT_made g ho).mono fun _ _ _ h => h

/-- Whether the step's goal of breaking a target equal to `g` folds to false in the step's fork. -/
def QuestionEnv.breakFolds (q : QuestionEnv) (g : FaultTarget) : Bool :=
  let r := q.anyGoal (q.goalsOf_goals g)
  r.tab.foldsFalse r.val.tm r.val.valid

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} [Runnable v]

/-- Where a step's out breaks one of its targets, the goal of that target holds. -/
theorem stepAsk_goal_of_breaks (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv chk coded inp = a)
    {X : TermTable} (hX : a.kind.tab.Le X) {M : SolverModel} {g : FaultTarget}
    (hg : g ∈ a.t.val.out.targets inp.command?) (hb : a.t.val.out.Breaks X M inp.command? g) :
    ∃ x, (g, x) ∈ a.targets.zip a.kind.val.goals ∧ X.Holds M x := by
  subst ha
  have hK := stepAsk_means L P v senv chk coded inp hX
  have ht : g ∈ (stepAsk L P v senv chk coded inp).targets := by
    rw [stepAsk_targets]
    exact (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  have hl := forall2_length hK.goalsMean
  rw [← stepAsk_targets] at hl
  have hp : ((stepAsk L P v senv chk coded inp).targets[i], (stepAsk L P v senv chk coded inp).kind.val.goals[i]'(hl ▸ hi)) ∈
      (stepAsk L P v senv chk coded inp).targets.zip (stepAsk L P v senv chk coded inp).kind.val.goals :=
    List.mem_iff_getElem.2 ⟨i, by simp [hi, ← hl], by simp⟩
  have hR := forall2_zip hK.goalsMean _ (by rw [← stepAsk_targets]; exact hp)
  exact ⟨_, hp, (hR M).2 hb⟩

/-- The goal of breaking a target equal to `g` holds wherever the step breaks a target of `g`. -/
theorem stepAsk_breaks (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv chk coded inp = a)
    (g : FaultTarget) :
    BreaksBy L (a.anyGoal (a.goalsOf_goals g)).tab g inp a.t.val.out (a.anyGoal (a.goalsOf_goals g)).val.tm := by
  intro M s x f hcmd hrel hf hg
  obtain ⟨g', hg', rfl, hb⟩ := rel_faults hcmd hrel hf g (List.contains_iff_mem.1 hg)
  obtain ⟨c, hc, hh⟩ := stepAsk_goal_of_breaks chk senv ha (a.anyGoal _).le hg' hb
  show ((a.anyGoal (a.goalsOf_goals g')).val.den M).toBool = true
  rw [Grown.val_den, a.anyGoal_den]
  simp only [Val.toBool, List.any_eq_true]
  exact ⟨c, List.mem_map.2 ⟨(g', c), List.mem_filter.2 ⟨hc, by simp⟩, rfl⟩,
    (TermTable.Holds.le (a.anyGoal _).le (a.kind.valid_goal (List.of_mem_zip hc).2).1).1 hh⟩

/-- The goal of breaking any target holds wherever the step breaks one. -/
theorem stepAsk_breaksAny (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv chk coded inp = a) :
    ∀ g, BreaksBy L (a.anyGoal fun _ h => h).tab g inp a.t.val.out (a.anyGoal fun _ h => h).val.tm := by
  intro g M s x f hcmd hrel hf hg
  obtain ⟨g', hg', rfl, hb⟩ := rel_faults hcmd hrel hf g (List.contains_iff_mem.1 hg)
  obtain ⟨c, hc, hh⟩ := stepAsk_goal_of_breaks chk senv ha (a.anyGoal _).le hg' hb
  show ((a.anyGoal fun _ h => h).val.den M).toBool = true
  rw [Grown.val_den, a.anyGoal_den]
  simp only [Val.toBool, List.any_eq_true]
  exact ⟨c, (List.of_mem_zip hc).2,
    (TermTable.Holds.le (a.anyGoal _).le (a.kind.valid_goal (List.of_mem_zip hc).2).1).1 hh⟩

end

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} [Runnable v] (chk : Checked P v)
  (senv : ServiceEnv L P v lf)

/-- The step after `U` that takes `k` and breaks `g`. -/
-- Irreducible so that unifying the runs built on it does not evaluate it.
@[irreducible] def breakAfter {t : TermTable} (h0 : senv.tab.Le t) (U : BaseRoots L v lf senv.nT t) (k : PickKind v)
    (g : FaultTarget) : Grown t (StepPartIn L v lf senv.nT) :=
  unrollOne L P v chk senv (.breaks g) (StepGoal.breaks_spec g) h0 ⟨U.base.last, U.valid.2.1⟩
    (U.base.steps.flatMap (·.shows))
    (PairsValid.flatten fun ys hys => by
      obtain ⟨st', hst, rfl⟩ := List.mem_map.1 hys; exact (U.valid.2.2 st' hst).1)
    U.base.steps.length U.base.tys.length (some k)

theorem breakAfter_keeps {t : TermTable} (h0 : senv.tab.Le t) (U : BaseRoots L v lf senv.nT t) (k : PickKind v)
    (g : FaultTarget) :
    (breakAfter L P v chk senv h0 U k g).Keeps fun X o => OneClaim (P := P) X chk.callerStructureFree senv
      (fun X inp out _ c => BreaksBy L X g inp out c) U.base.last (U.base.steps.flatMap (·.shows)) U.base.steps.length
      U.base.tys.length (some k) o.val := by
  unfold breakAfter
  exact unrollOne_keeps chk senv _ _ _ _ _ _ _ _ _

end

/-- A break cube's goal: the assertions `U` adds to `Bj`, and those of the breaking step, `brk`. -/
def breakGoal {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable} (Bj U : UnrollBase L v lf n)
    (hU : ∀ a ∈ U.asserts, a.Valid t) (brk : List (Tm .bool)) (hb : ∀ a ∈ brk, a.Valid t) : Grown t (TmIn · .bool) :=
  (G.allT (U.asserts.drop Bj.asserts.length) fun a ha => hU a (List.mem_of_mem_drop ha)).bind fun hl all =>
    (G.allT brk fun a ha => (hb a ha).le hl).bind fun hl' b => G.andT (all.lift hl') b

theorem breakGoal_den {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable}
    (Bj U : UnrollBase L v lf n) (hU : ∀ a ∈ U.asserts, a.Valid t) (brk : List (Tm .bool)) (hb : ∀ a ∈ brk, a.Valid t)
    (M : SolverModel) :
    ((breakGoal Bj U hU brk hb).den M).toBool =
      ((U.asserts.drop Bj.asserts.length).all (fun a => (t.den M a.id).toBool) &&
        brk.all fun a => (t.den M a.id).toBool) := by
  rw [breakGoal, Grown.bind_den, Grown.bind_den, G.andT_den, TmIn.den_lift, Grown.val_den, Grown.val_den, G.allT_den,
    G.allT_den, toBool_bool, toBool_bool]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun a => imp_congr_right fun ha => by
    rw [TermTable.den_le (G.allT (U.asserts.drop Bj.asserts.length) fun a ha => hU a (List.mem_of_mem_drop ha)).le M
      (hb a ha).1]

/-- The break cube's run after the base `Bj` extended to `U`: `U`'s steps and the breaking step `brk`, and the goal
of both, none where it folds to false. -/
def breakAt {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable} (Bj U : UnrollBase L v lf n)
    (hU : ∀ a ∈ U.asserts, a.Valid t) (brk : StepPart L v lf n) (hb : ∀ a ∈ brk.asserts, a.Valid t) :
    Grown t (CubeRoots L v lf n) :=
  (breakGoal Bj U hU brk.asserts hb).bind fun _ q => .pure ⟨U.steps ++ [brk.step], q.unlessFalse⟩

/-- A break cube's run has a goal that holds where `U`'s added assertions and the breaking step's do, none only where
it holds in no model. -/
theorem breakAt_means {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable}
    (Bj U : UnrollBase L v lf n) (hU : ∀ a ∈ U.asserts, a.Valid t) (brk : StepPart L v lf n)
    (hb : ∀ a ∈ brk.asserts, a.Valid t) :
    (breakAt Bj U hU brk hb).Sat fun {u} c => ∃ q, (∀ M, (∀ a ∈ U.asserts.drop Bj.asserts.length, u.Holds M a) →
      (∀ a ∈ brk.asserts, u.Holds M a) → u.Holds M q) ∧ (c.goal = none → ∀ M, ¬ u.Holds M q) ∧
        ∀ q', c.goal = some q' → q'.tm = q := by
  unfold breakAt
  have hle := (breakGoal Bj U hU brk.asserts hb).le
  refine ⟨(breakGoal Bj U hU brk.asserts hb).val.tm, fun M hA hB => ?_, fun h => TmIn.unlessFalse_none h,
    fun q' h => congrArg TmIn.tm (TmIn.unlessFalse_some h)⟩
  refine (breakGoal_den Bj U hU brk.asserts hb M).trans ?_
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun a ha => (TermTable.Holds.le hle (hU a (List.mem_of_mem_drop ha)).1).1 (hA a ha),
    fun a ha => (TermTable.Holds.le hle (hb a ha).1).1 (hB a ha)⟩

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}

variable (L P v) in
/-- The break cube of `g` from the base `Bj`: `Bj` extended by the picks `ps`, the step after it that takes `k` and
breaks `g`, and `breakAt`, in a fork of `Bj`'s table. -/
def breakRun [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (g : FaultTarget) (Bj : BaseIn L P v senv)
    (ps : List (PickKind v)) (k : PickKind v) : CubeRun Bj :=
  have hf := TermTable.le_fork Bj.tab
  have hs0 := Bj.le.trans hf
  .weaken hf <| (extendBase L P v chk senv hs0 (Bj.val.lift hf) (ps.map some)).bind fun hl U =>
    (breakAfter L P v chk senv (hs0.trans hl) U k g).bind fun hl' brk =>
      breakAt Bj.val.base U.base (fun a ha => (U.valid.1 a ha).le hl') brk.val brk.valid.2.2

/-- A break cube's run `C`, in its table: the base `Bj` extended by a chain of the picks `ps` to `U`, the claim of
the breaking step `brk` after it, and a goal that holds where both their assertions do, none only where it holds in
no model. -/
theorem breakRun_means [Runnable v] (chk : Checked P v) {senv : ServiceEnv L P v lf} (g : FaultTarget)
    (Bj : BaseIn L P v senv) (ps : List (PickKind v)) (k : PickKind v) {C : CubeRun Bj}
    (hC : breakRun L P v chk senv g Bj ps k = C) :
    ∃ (U : UnrollBase L v lf senv.nT) (brk : StepPart L v lf senv.nT), ∃ r', OneChain (P := P) C.tab chk.callerStructureFree senv Bj.val.base.last (Bj.val.base.steps.flatMap (·.shows))
        Bj.val.base.steps.length Bj.val.base.tys.length (ps.map some) r' ∧
      U = ⟨Bj.val.base.datatypes, Bj.val.base.tys ++ r'.tys, Bj.val.base.vars ++ r'.sorts, Bj.val.base.asserts ++ r'.asserts,
        Bj.val.base.steps ++ r'.steps, r'.last⟩ ∧
      OneClaim (P := P) C.tab chk.callerStructureFree senv (fun X inp out _ c => BreaksBy L X g inp out c) U.last
        (U.steps.flatMap (·.shows)) U.steps.length U.tys.length (some k) brk ∧
      ∃ q, (∀ M, (∀ a ∈ U.asserts.drop Bj.val.base.asserts.length, C.tab.Holds M a) → (∀ a ∈ brk.asserts, C.tab.Holds M a) →
          C.tab.Holds M q) ∧
        (C.val.goal = none → ∀ M, ¬ C.tab.Holds M q) ∧ ∀ q', C.val.goal = some q' → q'.tm = q := by
  subst hC
  have hf := TermTable.le_fork Bj.tab
  have hs0 := Bj.le.trans hf
  let E := extendBase L P v chk senv hs0 (Bj.val.lift hf) (ps.map some)
  let K := breakAfter L P v chk senv (hs0.trans E.le) E.val k g
  have hU' : ∀ a ∈ E.val.base.asserts, a.Valid K.tab := fun a ha => (E.val.valid.1 a ha).le K.le
  have hle := (breakAt Bj.val.base E.val.base hU' K.val.val K.val.valid.2.2).le
  have e : breakRun L P v chk senv g Bj ps k =
      .weaken (hf.trans (E.le.trans K.le)) (breakAt Bj.val.base E.val.base hU' K.val.val K.val.valid.2.2) := by
    unfold breakRun
    rfl
  rw [e]
  obtain ⟨r', hr', hU''⟩ := extendBase_keeps chk senv hs0 (Bj.val.lift hf) (ps.map some) _ (K.le.trans hle)
  exact ⟨_, _, r', hr', hU'', breakAfter_keeps L P v chk senv _ _ k g _ hle,
    breakAt_means Bj.val.base E.val.base hU' K.val.val K.val.valid.2.2⟩

variable (L P v) in
/-- The break cube of `g` from the base `Bj`: none for no picks, else `breakRun` of all but the last pick and the last. -/
def breakCube [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (g : FaultTarget) : CubeFn L P v senv :=
  fun Bj ps => ps.getLast?.map (breakRun L P v chk senv g Bj ps.dropLast)

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}

/-- A step's question of a goal built in a fork of its table is satisfiable where the step is taken and the goal
holds wherever the step's out is the step. -/
theorem stepAsk_goal_unsat [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv chk coded inp = a)
    {M : SolverModel} {s : State v} (hS : a.S.val.decode a.kind.tab M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    (hheld : Step.invariants s = []) {hc : v.caller.isStructureFree T = true} {x : Input v}
    (hx : inp.decode M L hc = some x) (hcase : a.t.val.out.Hit a.kind.tab M) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true) (hb : StepFits L P v s x)
    (hM : ∀ n (h : n < (stateTys v ++ inp.tys).length), VarSorted L lf.table (stateTys v ++ inp.tys)[n] (M.vars n))
    (hsel : LayoutSorted L lf.table (stateTys v ++ inp.tys) M) {r : Grown a.kind.tab (TmIn · .bool)}
    (hu : Unsat L lf.table (a.ask r)) (hhold : a.t.val.out.Rel r.tab M L lf s x (step v s x) → r.tab.Holds M r.val.tm) :
    False := by
  have hrel := stepAsk_rel_at chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb (.inr hb) r.le
  obtain ⟨hside, hheld', hcond, -⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb (.inr hb)
  have hfs := stepAsk_fields L P v senv chk coded inp
  subst ha
  refine stepAsk_goal chk senv rfl hS hsupp hkeys hx hcase hsb hxb hside hheld' hcond
    (hu.refutes_at hfs.2.1 (by
      show L.datatypes? lf.table = some (stepAsk L P v senv chk coded inp).datatypes
      rw [hfs.1]; exact senv.hdatatypes) ?_ M hM hsel) (hhold hrel)
  show (stepAsk L P v senv chk coded inp).tys.mapM L.sort? = some (stepAsk L P v senv chk coded inp).vars
  rw [hfs.2.1, hfs.2.2, List.mapM_append, stateSorts_eq, SymInput.sorts_eq senv.inputs]
  rfl

variable (L) in
/-- No step that takes `k` breaks a target of `g`: for each input kind, its question of breaking `g` or of breaking
any target is unsatisfiable, or its goal of breaking `g` folds to false. -/
def BreakDead [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (coded : StateCoded L lf) (g : FaultTarget)
    (k : PickKind v) : Prop :=
  v.Equivariant ∧ Step.invariants (Step.State.init v) = [] ∧ initFits L lf = true ∧
    ∀ inp ∈ stepInputs v lf senv.nT (stateWidth v), ∃ a, stepAsk L P v senv chk coded inp = a ∧
      (inp.kind = k → Unsat L lf.table (a.script (.breaks g)) ∨ Unsat L lf.table (a.script .breaksAny) ∨
        a.breakFolds g = true)

variable (L) in
abbrev BreakCover [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (coded : StateCoded L lf)
    (g : FaultTarget) (d : Nat) : List (PickKind v) → Prop :=
  Cover v d (CubeClosed L chk (breakCube L P v chk senv g) d) (BreakDead L chk senv coded g)

theorem shownRun_last [Runnable v] {x : Input v} : (ys : List (Input v)) → (seen : List IdV) → (s : State v) →
    Step.ShownRun seen s (ys ++ [x]) →
    Step.ShownRun seen s ys ∧ x.Shown (runSeen v seen s ys) (run v s ys).1
  | [], _, _, h => ⟨trivial, by simpa [runSeen, run] using h.1⟩
  | _ :: ys, _, _, ⟨h1, h2⟩ => by
    have ih := shownRun_last ys _ _ h2
    exact ⟨⟨h1, ih.1⟩, by simpa [runSeen, run] using ih.2⟩

theorem noModel_breaks [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {g : FaultTarget} {d : Nat} (hc : BreakCover L chk senv coded g d [])
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 = d)
    (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (hshown : Step.ShownRun [] (Step.State.init v) (ys ++ [x]))
    (hno : Step.TakenRun (Step.State.init v) ys) {f : Fault}
    (hf : (step v (run v (Step.State.init v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false := by
  have hxl : (ys ++ [x]).length = d := by simp [hlen]
  obtain ⟨hinYs, hinX⟩ := eachStep_last ys _ hin
  obtain ⟨hshYs, hshX⟩ := shownRun_last ys _ _ hshown
  refine Bool.eq_false_iff.2 fun hg => ?_
  suffices h : ∀ ps, BreakCover L chk senv coded g d ps →
      ((ys ++ [x]).drop (d - ps.length)).map (·.kind) = ps → False from
    h [] hc (by simp; omega)
  intro ps hcov
  induction hcov with
  | @leaf ps hp hl =>
    obtain ⟨Bj, Bd, C, hBj, hBd, hC, hq⟩ := hl
    intro hx
    obtain ⟨k, hk, hC⟩ := Option.map_eq_some_iff.1 hC
    have hne : ps ≠ [] := by rintro rfl; cases hk
    have hp1 : 1 ≤ ps.length := List.length_pos_iff.2 hne
    have hsplit : (ys.drop (d - ps.length)).map (·.kind) = ps.dropLast ∧ x.kind = k := by
      rw [List.drop_append_of_le_length (by omega), List.map_append] at hx
      have h1 := congrArg List.dropLast hx
      have h2 := congrArg List.getLast? hx
      simp only [List.map_cons, List.map_nil, List.dropLast_concat] at h1
      simp only [List.map_cons, List.map_nil, List.getLast?_concat, hk, Option.some.injEq] at h2
      exact ⟨h1, h2⟩
    obtain ⟨U, brk, r', hr', hU, hbrk, q0, himp, hnone, hsome⟩ := breakRun_means chk g Bj ps.dropLast k hC
    have hX : Bj.tab.Le C.tab := C.le
    obtain ⟨r, hr, hb⟩ := depthChain_chain chk senv (d - ps.length) C.tab (hBj ▸ hX)
    rw [hBj] at hb
    rw [hb] at hr' hU
    have hrl := hr.length
    simp only [List.length_replicate] at hrl
    rw [hrl] at hr'
    have hfull : OneChain (P := P) C.tab chk.callerStructureFree senv senv.init [] 0 0
        (List.replicate (d - ps.length) none ++ ps.dropLast.map some) (r.append r') := hr.append (by simpa using hr')
    have hflen : (List.replicate (d - ps.length) none ++ ps.dropLast.map some).length = ys.length := by
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_dropLast]; omega
    have hpk : PicksFit (List.replicate (d - ps.length) none ++ ps.dropLast.map some) ys := by
      have e : List.replicate (d - ps.length) none ++ ps.dropLast.map some = cubeFilters ys.length ps.dropLast := by
        simp only [cubeFilters, List.length_dropLast]
        congr 2
        omega
      rw [e]
      refine picksFit_cube rfl ?_
      rw [List.length_dropLast, show ys.length - (ps.length - 1) = d - ps.length by omega]
      exact hsplit.1
    have hsl : (r.append r').steps.length = ys.length := hfull.length.trans hflen
    rw [hU] at hbrk
    simp only at hbrk
    have hbrk' : OneClaim (P := P) C.tab chk.callerStructureFree senv (fun X inp out _ c => BreaksBy L X g inp out c)
        (r.append r').last ((r.append r').steps.flatMap (·.shows)) ys.length (r.append r').tys.length (some k) brk := by
      rw [← hsl]
      simpa [UnrollPart.append] using hbrk
    have hcf := chk.callerStructureFree
    let M := coverModel L lf.table (runVals L v lf chk.callerStructureFree senv.nT 0 0 ys ++
      stepVals L v lf chk.callerStructureFree senv.nT ys.length (r.append r').tys.length x)
    have hv := hfull.vals senv hflen
    have hvl : (runVals L v lf chk.callerStructureFree senv.nT 0 0 ys).length = (r.append r').tys.length :=
      (forall2_length hv.1).symm
    have hfits : RunFits L P v chk.callerStructureFree [] (Step.State.init v) ys :=
      runFits_shown L P v chk.callerStructureFree [] _ ys hinYs hshYs hno
    have hcov := hfull.covers (M := M) chk senv hpk ((senv.ok.init.2 _).le (Bj.le.trans hX) senv.ok.init.1)
      Step.init_inv (fun _ => rfl) IdsExact.nil hfits fun q h => by
        rw [Nat.zero_add]
        exact coverModel_vars (by rw [List.getElem?_append_left h]; exact List.getElem?_eq_getElem h)
    obtain ⟨hA, -, hRend, hsEnd⟩ := hcov
    rw [List.nil_append] at hsEnd
    have hc1 := hbrk'.covers chk senv hRend (run_inv chk.sites chk.reach _ Step.init_inv ys)
      (fun h => by rw [List.length_eq_zero_iff.1 h]; rfl) hsEnd hinX.1 hinX.2.1 hinX.2.2 hshX
      (fun _ => by rw [hf]; intro h; cases h)
      (fun _ _ _ hdec _ _ _ hG hrel => hG M _ x f (command?_of_decode hdec) hrel hf hg)
      (by simp [hsplit.2]) fun q h => coverModel_vars (by
        rw [List.getElem?_append_right (by omega), show (r.append r').tys.length + q -
          (runVals L v lf chk.callerStructureFree senv.nT 0 0 ys).length = q by omega]
        exact List.getElem?_eq_getElem h)
    have hq0 : C.tab.Holds M q0 := by
      refine himp M (fun c hc => ?_) hc1.1
      rw [hU, hb] at hc
      simp only [List.drop_left] at hc
      exact hA c (List.mem_append_right _ hc)
    rcases ho : C.val.goal with _ | q
    · exact hnone ho M hq0
    rcases hq with hq | ⟨q', hq', hu⟩
    · cases ho.symm.trans hq
    obtain rfl : q = q' := Option.some.inj (ho.symm.trans hq')
    have hq0' : C.tab.Holds M q.tm := (hsome q ho) ▸ hq0
    obtain ⟨rd, hrd, hbd⟩ := depthChain_chain chk senv d Bd.tab (hBd ▸ TermTable.Le.refl _)
    rw [hBd] at hbd
    have htys : Bd.val.base.tys = (r.append r').tys ++ brk.tys := by
      rw [hbd]
      have e : List.replicate d (none : Option (PickKind v)) = List.replicate (d - 1) none ++ [none] := by
        rw [← List.replicate_succ']
        congr 1
        omega
      rw [e] at hrd
      have hb2 : OneClaim (P := P) C.tab chk.callerStructureFree senv (fun X inp out _ c => BreaksBy L X g inp out c)
          (r.append r').last ((r.append r').steps.flatMap (·.shows))
          (0 + (List.replicate (d - ps.length) none ++ ps.dropLast.map some).length) (0 + (r.append r').tys.length)
          (some k) brk := by
        rw [Nat.zero_add, Nat.zero_add, hflen]
        exact hbrk'
      exact hrd.tys_snoc hfull (by simp; omega) hb2
    have hd : L.datatypes? lf.table = some Bd.val.base.datatypes := hBd ▸ depthChain_dts chk senv d
    have hvars : Bd.val.base.tys.mapM L.sort? = some Bd.val.base.vars := hBd ▸ depthChain_vars chk senv d
    have hvb := hbrk'.vals senv x
    have hsrt : ∀ t ∈ Bd.val.base.tys, (L.sort? t).isSome = true := (mapM_isSome_iff _ _).1 (by rw [hvars]; rfl)
    obtain ⟨hM, hS⟩ := coverModel_sorted hd (tys := Bd.val.base.tys) (htys ▸ forall2_append hv.1 hvb.1)
      (fun t ht => by
        rw [htys] at ht
        exact (List.mem_append.1 ht).elim (hv.2 t) (hvb.2 t))
      (fun t ht => by
        rw [htys] at ht
        exact (List.mem_append.1 ht).elim
          (hfull.tys_all (Q := fun t => t.within T.size = true) rfl (fun _ _ hp c => unrollKinds_within hp c) t)
          (hbrk'.tys_all (Q := fun t => t.within T.size = true) rfl (fun _ _ hp c => unrollKinds_within hp c) t)) hsrt
    obtain ⟨a, ha, hna⟩ := cubeAsk_noModel hu hd hvars M hM hS
    rcases List.mem_append.1 ha with ha | ha
    · rw [hb] at ha
      exact hna (hA a (List.mem_append_left _ ha))
    · rw [List.mem_singleton.1 ha] at hna
      exact hna hq0'
  | @dead ps k hk hd =>
    obtain ⟨he, hinit, h0, hasks⟩ := hd
    intro hx
    have hxk : x.kind = k := by
      have h1 := congrArg List.getLast? hx
      rw [List.getLast?_map, hk, List.getLast?_drop, List.getLast?_concat] at h1
      split at h1
      · simp at h1
      · simpa using h1
    have hW := within_runIn chk he senv (coded := coded) hinit h0 ys hshYs.valid hinYs
    have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
    have hsupp := Step.run_supp he chk.sites chk.reach _ Step.init_inv (Step.init_supp he) ys hshYs.valid
    have hkeys := run_keys _ (Step.init_keys hord chk.idle) ys
    obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 (inputVals_isSome hinX.1)
    rcases covered chk senv (coded := coded) hkeys hW x hivs with ⟨inp, hmem, hc, M, hM, hsel, hS, hxd, hcase, -⟩ | h
    · simp only [List.append_nil] at hM hsel
      have hpk : inp.kind = k := (SymInput.kind_of_decode hxd).trans hxk
      obtain ⟨a, ha, hun⟩ := hasks inp hmem
      rw [ha] at hS hcase
      have hinvs := run_inv chk.sites chk.reach _ Step.init_inv ys
      have hheld := Tazuna.Ir.run_invariants _ ys hinit
      have hM' : ∀ n (h : n < (stateTys v ++ inp.tys).length),
          VarSorted L lf.table (stateTys v ++ inp.tys)[n] (M.vars n) := fun n h => varSorted_of_sorted (hM n h)
      have hb := stepAsk_breaks chk senv ha g
      have hba := stepAsk_breaksAny chk senv ha
      rcases hun hpk with hu | hu | hf0
      · exact stepAsk_goal_unsat chk senv ha hS hinvs hsupp hkeys hheld hxd hcase hW.2 hinX.2.1 hinX.2.2 hM' hsel
          (r := a.anyGoal (a.goalsOf_goals g)) hu fun hrel => hb M _ x f (command?_of_decode hxd) hrel hf hg
      · exact stepAsk_goal_unsat chk senv ha hS hinvs hsupp hkeys hheld hxd hcase hW.2 hinX.2.1 hinX.2.2 hM' hsel
          (r := a.anyGoal fun _ h => h) hu fun hrel => hba g M _ x f (command?_of_decode hxd) hrel hf hg
      · have hrel := stepAsk_rel_at chk senv ha hS hinvs hsupp hkeys hheld hxd hcase hW.2 hinX.2.1 (.inr hinX.2.2)
          (a.anyGoal (a.goalsOf_goals g)).le
        exact TermTable.not_holds_of_folds (TermTable.foldsFalse_eq _ _ (a.anyGoal _).val.valid ▸ hf0) M
          (hb M _ x f (command?_of_decode hxd) hrel hf hg)
    · exact h.1 f hf
  | @split ps hp _ ih =>
    intro hx
    have hj : 0 < d - ps.length := by omega
    refine ih ((ys ++ [x])[d - ps.length - 1]'(by omega)).kind ?_
    rw [List.length_cons, show d - (ps.length + 1) = d - ps.length - 1 by omega,
      List.drop_eq_getElem_cons (by omega), List.map_cons, show d - ps.length - 1 + 1 = d - ps.length by omega, hx]

theorem noModel_breaks_upto [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {g : FaultTarget} {k : Nat} (hc : ∀ d, 1 ≤ d → d ≤ k → BreakCover L chk senv coded g d [])
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 ≤ k)
    (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (hshown : Step.ShownRun [] (Step.State.init v) (ys ++ [x]))
    (hno : Step.TakenRun (Step.State.init v) ys) {f : Fault}
    (hf : (step v (run v (Step.State.init v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false :=
  noModel_breaks chk senv (hc (ys.length + 1) (by omega) hlen) rfl hin hshown hno hf

end

end Tazuna.Smt
