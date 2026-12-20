import Tazuna.Smt.Dead
import Tazuna.Smt.Unroll
import Tazuna.Smt.StepLike

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- A cube's goal: the assertions `U` adds to `Bj`, and `goal`. -/
def cubeGoal {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable} (Bj U : UnrollBase L v lf n)
    (hU : ∀ a ∈ U.asserts, a.Valid t) (goal : TmIn t .bool) : Grown t (TmIn · .bool) :=
  (G.allT (U.asserts.drop Bj.asserts.length) fun a ha => hU a (List.mem_of_mem_drop ha)).bind fun hl all =>
    G.andT all (goal.lift hl)

theorem cubeGoal_den {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable}
    (Bj U : UnrollBase L v lf n) (hU : ∀ a ∈ U.asserts, a.Valid t) (goal : TmIn t .bool) (M : SolverModel) :
    ((cubeGoal Bj U hU goal).den M).toBool =
      ((U.asserts.drop Bj.asserts.length).all (fun a => (t.den M a.id).toBool) && (goal.den M).toBool) := by
  rw [cubeGoal, Grown.bind_den, G.andT_den, Grown.val_den, G.allT_den, TmIn.den_lift, toBool_bool]

/-- A cube's run in the table `u`: its steps, and its goal, none where it folds to false. -/
structure CubeRoots (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) (u : TermTable) where
  steps : List (UnrollStep L v lf n)
  goal : Option (TmIn u .bool)

/-- A cube's run from the base `Bj`, in a table that keeps `Bj`'s. -/
abbrev CubeRun {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}
    (Bj : BaseIn L P v senv) :=
  Grown Bj.tab (CubeRoots L v lf senv.nT)

/-- The question of the goal `q` of the cube run `C` from the base `Bj`: `Bj`'s assertions and `q`, with the
declarations of `Bd`. -/
def cubeAsk {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}
    (Bj : BaseIn L P v senv) (Bd : UnrollBase L v lf senv.nT) (C : CubeRun Bj) (q : TmIn C.tab .bool) : TypedScript :=
  ⟨Bd.datatypes, Bd.tys, Bd.vars, .of C.tab ⟨Bj.val.base.asserts, [q.tm], fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact (Bj.val.valid.1 x hx).le C.le
    · rw [List.mem_singleton.1 hx]
      exact q.valid⟩⟩

/-- An unsatisfiable cube question has, in each model whose constants are in their sorts, an assertion of `Bj` or the
goal that does not hold. -/
theorem cubeAsk_noModel {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}
    {senv : ServiceEnv L P v lf} {Bj : BaseIn L P v senv} {Bd : UnrollBase L v lf senv.nT} {C : CubeRun Bj}
    {q : TmIn C.tab .bool} (hu : Unsat L lf.table (cubeAsk Bj Bd C q)) (hd : L.datatypes? lf.table = some Bd.datatypes)
    (hv : Bd.tys.mapM L.sort? = some Bd.vars) (M : SolverModel)
    (hM : ∀ n (h : n < Bd.tys.length), VarSorted L lf.table Bd.tys[n] (M.vars n))
    (hS : LayoutSorted L lf.table Bd.tys M) : ∃ x ∈ Bj.val.base.asserts ++ [q.tm], ¬ C.tab.Holds M x :=
  hu.refutes_at rfl hd hv M hM hS

def cubeFilters {v : ServiceV T} (d : Nat) (ps : List (PickKind v)) : List (Option (PickKind v)) :=
  List.replicate (d - ps.length) none ++ ps.map some

abbrev CubeFn (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) :=
  (Bj : BaseIn L P v senv) → List (PickKind v) → Option (CubeRun Bj)

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}

variable (L) in
/-- `q` holds where the assertions `U` adds to `Bj` hold and the last of `U`'s steps hits `g`. -/
def CubeGoal [Runnable v] {n : Nat} (X : TermTable) (hc : v.caller.isStructureFree T = true) (g : BehaviorTarget)
    (Bj U : UnrollBase L v lf n) (q : Tm .bool) : Prop :=
  ∃ sg, HitsGoal X hc g U.steps sg ∧
    ∀ M, (∀ a ∈ U.asserts.drop Bj.asserts.length, X.Holds M a) → X.Holds M sg → X.Holds M q

/-- The last of `U`'s steps takes no kind that may show `g`. -/
def NoShowLast {n : Nat} (P : List (AnySite T)) (g : BehaviorTarget) (U : UnrollBase L v lf n) : Prop :=
  (U.steps.getLast?.any fun st => st.kinds.all fun k => !mayShow P g k.inp) = true

/-- A cube's goal of a goal `sg` that hits `g` at `U`'s last step means `CubeGoal`. -/
theorem cubeGoal_hits [Runnable v] (hc : v.caller.isStructureFree T = true) (g : BehaviorTarget) {n : Nat}
    {t : TermTable} (Bj U : UnrollBase L v lf n) (hU : ∀ a ∈ U.asserts, a.Valid t)
    (sg : Claimed (fun X q => q.Valid X ∧ HitsGoal X hc g U.steps q) t) :
    CubeGoal L (cubeGoal Bj U hU ⟨sg.val.id, (sg.holds _ (.refl _)).1⟩).tab hc g Bj U
      (cubeGoal Bj U hU ⟨sg.val.id, (sg.holds _ (.refl _)).1⟩).val.tm := by
  have hle := (cubeGoal Bj U hU ⟨sg.val.id, (sg.holds _ (.refl _)).1⟩).le
  refine ⟨sg.val, (sg.holds _ hle).2, fun M hA hS => ?_⟩
  refine (cubeGoal_den Bj U hU ⟨sg.val.id, (sg.holds _ (.refl _)).1⟩ M).trans ?_
  rw [Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun a ha => (TermTable.Holds.le hle (hU a (List.mem_of_mem_drop ha)).1).1 (hA a ha),
    (TermTable.Holds.le hle (sg.holds _ (.refl _)).1.1).1 hS⟩

variable (L P) in
/-- The reach cube's run after the base `Bj` extended to `U`: `U`'s steps, and the goal that `U`'s added assertions
hold and its last step hits `g`; none where that step shows nothing of `g` or the goal folds to false. -/
def reachGoal [Runnable v] (hc : v.caller.isStructureFree T = true) (g : BehaviorTarget) {n : Nat} {t : TermTable}
    (Bj U : UnrollBase L v lf n) (hU : U.Valid t) : Grown t (CubeRoots L v lf n) :=
  if U.steps.getLast?.any fun st => st.kinds.all fun k => !mayShow P g k.inp then .pure ⟨U.steps, none⟩
  else
    (B.grown (searchGoal L g U.steps) (searchGoal_made g hc hU.2.2)).bind fun hl sg =>
      (cubeGoal Bj U (fun a ha => (hU.1 a ha).le hl) ⟨sg.val.id, (sg.holds _ (.refl _)).1⟩).bind fun _ q =>
        .pure ⟨U.steps, q.unlessFalse⟩

/-- A reach cube's run has a goal that means `CubeGoal` in its table, none only where the last step
shows nothing of `g` or the goal holds in no model. -/
theorem reachGoal_means [Runnable v] (hc : v.caller.isStructureFree T = true) (g : BehaviorTarget) {n : Nat}
    {t : TermTable} (Bj U : UnrollBase L v lf n) (hU : U.Valid t) :
    (reachGoal L P hc g Bj U hU).Sat fun {u} c => (∀ q, c.goal = some q → CubeGoal L u hc g Bj U q.tm) ∧
      (c.goal = none → NoShowLast P g U ∨ ∃ q, CubeGoal L u hc g Bj U q ∧ ∀ M, ¬ u.Holds M q) := by
  unfold reachGoal
  split
  · rename_i h
    exact ⟨fun _ h => (by cases h), fun _ => Or.inl h⟩
  · let S := B.grown (searchGoal L g U.steps) (searchGoal_made g hc hU.2.2)
    have h := cubeGoal_hits hc g Bj U (fun a ha => (hU.1 a ha).le S.le) S.val
    simp only [Grown.Sat, Grown.pure]
    refine ⟨fun q hq => ?_, fun hq => .inr ⟨_, h, TmIn.unlessFalse_none hq⟩⟩
    obtain rfl := TmIn.unlessFalse_some hq
    exact h

variable (L P v) in
/-- The reach cube of `g` from the base `Bj`: `Bj` extended by the picks `ps`, and `reachGoal`, in a fork of `Bj`'s
table. -/
def reachRun [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (g : BehaviorTarget) (Bj : BaseIn L P v senv)
    (ps : List (PickKind v)) : CubeRun Bj :=
  have hf := TermTable.le_fork Bj.tab
  .weaken hf <|
    (B.grown (extendBase L P v senv Bj.val.base (ps.map some))
      (extendBase_made chk senv (ps.map some) (Bj.le.trans hf) (Bj.val.valid.le hf))).bind fun _ U =>
      reachGoal L P chk.callerStructureFree g Bj.val.base U.val (U.holds _ (.refl _)).1

/-- A reach cube's run `C`, in its table: the base `Bj` extended by a chain of the picks `ps` to `U`, and a goal that means `CubeGoal`, none only where the last step shows nothing of `g` or the goal holds in no
model. -/
theorem reachRun_means [Runnable v] (chk : Checked P v) {senv : ServiceEnv L P v lf} (g : BehaviorTarget)
    (Bj : BaseIn L P v senv) (ps : List (PickKind v)) {C : CubeRun Bj} (hC : reachRun L P v chk senv g Bj ps = C) :
    ∃ U r', OneChain (P := P) C.tab chk.callerStructureFree senv Bj.val.base.last (Bj.val.base.steps.flatMap (·.shows))
        Bj.val.base.steps.length Bj.val.base.tys.length (ps.map some) r' ∧
      U = ⟨Bj.val.base.datatypes, Bj.val.base.tys ++ r'.tys, Bj.val.base.vars ++ r'.sorts, Bj.val.base.asserts ++ r'.asserts,
        Bj.val.base.steps ++ r'.steps, r'.last⟩ ∧
      (∀ q, C.val.goal = some q → CubeGoal L C.tab chk.callerStructureFree g Bj.val.base U q.tm) ∧
      (C.val.goal = none → NoShowLast P g U ∨
        ∃ q, CubeGoal L C.tab chk.callerStructureFree g Bj.val.base U q ∧ ∀ M, ¬ C.tab.Holds M q) := by
  subst hC
  have hf := TermTable.le_fork Bj.tab
  let E := B.grown (extendBase L P v senv Bj.val.base (ps.map some))
    (extendBase_made chk senv (ps.map some) (Bj.le.trans hf) (Bj.val.valid.le hf))
  have hU := (E.val.holds _ (.refl _)).1
  have e : reachRun L P v chk senv g Bj ps =
      .weaken (hf.trans E.le) (reachGoal L P chk.callerStructureFree g Bj.val.base E.val.val hU) := by
    unfold reachRun
    rfl
  rw [e]
  obtain ⟨-, r', hr', hU'⟩ := E.val.holds _ (reachGoal L P chk.callerStructureFree g Bj.val.base E.val.val hU).le
  exact ⟨_, r', hr', hU', reachGoal_means chk.callerStructureFree g Bj.val.base E.val.val hU⟩

variable (L P v) in
/-- The reach cube of `g`: `reachRun` for every cube. -/
def reachCube [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (g : BehaviorTarget) : CubeFn L P v senv :=
  fun Bj ps => some (reachRun L P v chk senv g Bj ps)

end

section
variable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {P : List (AnySite T)}

theorem eachStep_last [Runnable v] {p : State v → Input v → Prop} {x : Input v} : (ys : List (Input v)) → (s : State v) →
    Step.EachStep p s (ys ++ [x]) → Step.EachStep p s ys ∧ p (run v s ys).1 x
  | [], _, h => ⟨trivial, by simpa [run] using h.1⟩
  | _ :: ys, _, ⟨h1, h2⟩ => by
    have ih := eachStep_last ys _ h2
    exact ⟨⟨h1, ih.1⟩, by simpa [run] using ih.2⟩

theorem inputVals_isSome {hc : v.caller.isStructureFree T = true} {x : Input v} (h : (unrollVals L hc x).isSome) :
    (inputVals L hc x).isSome := by
  cases x <;> first | rfl | exact h

theorem within_fits [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {s : State v} (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hheld : Step.invariants s = [])
    (hkeys : Step.KeysOk s) (hW : Within L lf s) {x : Input v} (hx : (inputVals L chk.callerStructureFree x).isSome)
    (hxb : L.written.input x = true) (hfit : StepFits L P v s x) : Within L lf (step v s x).state := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  rcases covered chk senv hkeys hW x hivs with ⟨inp, hmem, hc, M, hM, hsel, hS, hxd, hcase, -⟩ | h
  · simp only [List.append_nil] at hM hsel
    exact within_stepRel chk.embeddable (stepAsk_step chk senv (coded := coded) rfl hS hinv hsupp hkeys hheld hxd hcase hW.2 hxb
      (.inr hfit)).2.2.2
      hW
  · rw [h.2.2.1]; exact hW

theorem within_runIn [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf}
    (hinit : Step.invariants (Step.State.init v) = []) (h0 : initFits L lf = true) (ys : List (Input v))
    (hvalid : Step.ValidRun (Step.State.init v) ys) (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) ys) :
    Within L lf (run v (Step.State.init v) ys).1 := by
  have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
  suffices h : ∀ (xs : List (Input v)) (s : State v), Step.PendingInv P s → Step.StateBelowCounter s →
      Step.invariants s = [] → Step.KeysOk s → Step.ValidRun s xs → RunIn L P v chk.callerStructureFree s xs →
      Within L lf s → Within L lf (run v s xs).1 from
    h ys _ Step.init_inv (Step.init_supp he) hinit (Step.init_keys hord chk.idle) hvalid hin (within_init h0)
  intro xs
  induction xs with
  | nil => intro s _ _ _ _ _ _ hW; exact hW
  | cons x xs ih =>
    intro s hinv hsupp hheld hkeys ⟨hx, hxs⟩ ⟨⟨hvals, hfit⟩, hins⟩ hW
    exact ih _ (step_inv chk.sites chk.reach s hinv x) (Step.step_supp he hsupp x hx) (step_invariants s x hheld)
      (step_keys s hkeys x) hxs hins
      (within_fits chk senv (coded := coded) hinv hsupp hheld hkeys hW (inputVals_isSome hvals) hfit.1 hfit.2)

theorem SymInput.kind_of_decode {n : Nat} {M : SolverModel}
    {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {x : Input v} (h : inp.decode M L hc = some x) :
    inp.kind = x.kind := by
  cases inp with
  | command => obtain ⟨_, _, rfl, -, -⟩ := decode_command h; rfl
  | query => obtain ⟨_, _, rfl, -, -⟩ := decode_query h; rfl
  | response => obtain ⟨_, _, _, rfl, -, -⟩ := decode_response h; rfl
  | event => obtain ⟨_, rfl, -⟩ := decode_event h; rfl
  | clock => obtain ⟨_, rfl, -⟩ := decode_clock h; rfl
  | timer j k => obtain ⟨t, rfl, hj, -⟩ := decode_timer h; subst hj; rfl

inductive Cover (v : ServiceV T) (d : Nat) (Leaf : List (PickKind v) → Prop) (Dead : PickKind v → Prop) :
    List (PickKind v) → Prop
  | leaf {ps : List (PickKind v)} : ps.length ≤ d → Leaf ps → Cover v d Leaf Dead ps
  | dead {ps : List (PickKind v)} {k : PickKind v} : ps.getLast? = some k → Dead k → Cover v d Leaf Dead ps
  | split {ps : List (PickKind v)} : ps.length < d → (∀ k, Cover v d Leaf Dead (k :: ps)) → Cover v d Leaf Dead ps

variable (L) in
/-- A leaf of a cover at depth `d`: the cube `cube` of the picks `ps` from search's base of `d - ps.length` steps has
no goal, or its question, with the declarations of the base of `d` steps, is unsatisfiable. -/
def CubeClosed [Runnable v] (chk : Checked P v) {senv : ServiceEnv L P v lf} (cube : CubeFn L P v senv) (d : Nat)
    (ps : List (PickKind v)) : Prop :=
  ∃ Bj Bd C, depthChain L P v chk senv (d - ps.length) = Bj ∧ depthChain L P v chk senv d = Bd ∧
    cube Bj ps = some C ∧
    (C.val.goal = none ∨ ∃ q, C.val.goal = some q ∧ Unsat L lf.table (cubeAsk Bj Bd.val.base C q))

variable (L) in
abbrev CubesCover [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (g : BehaviorTarget) (d : Nat) :
    List (PickKind v) → Prop :=
  Cover v d (CubeClosed L chk (reachCube L P v chk senv g) d) (fun _ => False)

theorem picksFit_none : (ys : List (Input v)) → PicksFit (List.replicate ys.length none) ys
  | [] => trivial
  | _ :: ys => ⟨by simp, picksFit_none ys⟩

theorem picksFit_some : (ys : List (Input v)) → PicksFit ((ys.map (·.kind)).map some) ys
  | [] => trivial
  | _ :: ys => ⟨by simp, picksFit_some ys⟩

theorem picksFit_cube {d : Nat} {ps : List (PickKind v)} {xs : List (Input v)} (hlen : xs.length = d)
    (hx : (xs.drop (d - ps.length)).map (·.kind) = ps) : PicksFit (cubeFilters d ps) xs := by
  have hl : (xs.take (d - ps.length)).length = d - ps.length := by rw [List.length_take, hlen]; omega
  have e := List.take_append_drop (d - ps.length) xs
  generalize xs.take (d - ps.length) = pre at e hl
  generalize xs.drop (d - ps.length) = post at e hx
  subst hx e
  rw [cubeFilters, ← hl]
  exact forall2_append (picksFit_none _) (picksFit_some _)

/-- A run of `d` steps whose cube cover at `d` holds does not hit `g` at its last step. -/
theorem noModel_cubes [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf)
    {g : BehaviorTarget} {d : Nat} (hc : CubesCover L chk senv g d [])
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 = d)
    (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) (ys ++ [x])) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
  have hxl : (ys ++ [x]).length = d := by simp [hlen]
  suffices h : ∀ ps, CubesCover L chk senv g d ps →
      ((ys ++ [x]).drop (d - ps.length)).map (·.kind) = ps →
      ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) from
    h [] hc (by simp; omega)
  intro ps hcov
  induction hcov with
  | @leaf ps hp hl =>
    obtain ⟨Bj, Bd, C, hBj, hBd, hC, hq⟩ := hl
    intro hx
    simp only [reachCube, Option.some.injEq] at hC
    obtain ⟨U, r', hr', hU, hsome, hnone⟩ := reachRun_means chk g Bj ps hC
    have hX : Bj.tab.Le C.tab := C.le
    obtain ⟨r, hr, hb⟩ := depthChain_chain chk senv (d - ps.length) C.tab (hBj ▸ hX)
    rw [hBj] at hb
    rw [hb] at hr' hU
    have hrl := hr.length
    simp only [List.length_replicate] at hrl
    rw [hrl] at hr'
    have hfull : OneChain (P := P) C.tab chk.callerStructureFree senv senv.init [] 0 0 (cubeFilters d ps)
        (r.append r') := hr.append (by simpa using hr')
    have hpk := picksFit_cube hxl hx
    obtain ⟨rd, hrd, hbd⟩ := depthChain_chain chk senv d Bd.tab (hBd ▸ TermTable.Le.refl _)
    rw [hBd] at hbd
    have htys : Bd.val.base.tys = (r.append r').tys := by
      rw [hbd]
      exact hrd.tys_eq hfull (by simp [cubeFilters]; omega)
    have hsteps : U.steps = (r.append r').steps := by rw [hU]; rfl
    have hS0 : senv.tab.Le C.tab := Bj.le.trans hX
    have key : ∀ q, CubeGoal L C.tab chk.callerStructureFree g Bj.val.base U q →
        (∀ M : SolverModel, (∀ n (h : n < Bd.val.base.tys.length), VarSorted L lf.table Bd.val.base.tys[n] (M.vars n)) →
          LayoutSorted L lf.table Bd.val.base.tys M → ∃ a ∈ Bj.val.base.asserts ++ [q], ¬ C.tab.Holds M a) →
        ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
      rintro q ⟨sg, hsg, himp⟩ hno
      refine searchGoal_unreached chk senv hS0 hfull (q := sg) (hsteps ▸ hsg) (fun M hM hsel => ?_) hpk hin has
      rw [← htys] at hM hsel
      obtain ⟨a, ha, hna⟩ := hno M hM hsel
      refine Classical.byContradiction fun hne => hna ?_
      have hA : ∀ a ∈ (r.append r').asserts ++ [sg], C.tab.Holds M a :=
        fun a ha => Classical.byContradiction fun h => hne ⟨a, ha, h⟩
      rcases List.mem_append.1 ha with ha | ha
      · rw [hb] at ha
        exact hA a (List.mem_append_left _ (List.mem_append_left _ ha))
      · rw [List.mem_singleton.1 ha]
        refine himp M (fun c hc => ?_) (hA sg (by simp))
        rw [hU, hb] at hc
        simp only [List.drop_left] at hc
        exact hA c (List.mem_append_left _ (List.mem_append_right _ hc))
    rcases ho : C.val.goal with _ | q
    · rcases hnone ho with hrule | ⟨q, hG, hf⟩
      · intro hhit
        obtain ⟨M, -, -, hrun, -⟩ := runs_covered chk senv hS0 hfull hpk (runFits_of _ _ _ _ _ _ hin has)
        obtain ⟨st, hlast, ⟨k, hk, hdec, -⟩, -, -⟩ := unrollRun_last x ys _ _ hrun
        rw [← hsteps] at hlast
        unfold NoShowLast at hrule
        rw [hlast] at hrule
        simp only [Option.any_some, List.all_eq_true, Bool.not_eq_true'] at hrule
        exact mayShow_sound (hrule k (List.mem_of_find?_eq_some hk)) hdec
          (run_inv chk.sites chk.reach _ Step.init_inv ys) hhit
      · exact key q hG fun M _ _ => ⟨q, by simp, hf M⟩
    · rcases hq with hq | ⟨q', hq', hu⟩
      · cases ho.symm.trans hq
      · obtain rfl : q = q' := Option.some.inj (ho.symm.trans hq')
        have hd : L.datatypes? lf.table = some Bd.val.base.datatypes := hBd ▸ depthChain_dts chk senv d
        have hv : Bd.val.base.tys.mapM L.sort? = some Bd.val.base.vars := hBd ▸ depthChain_vars chk senv d
        exact key q.tm (hsome q ho) fun M hM hsel => cubeAsk_noModel hu hd hv M hM hsel
  | dead _ hd => exact hd.elim
  | @split ps hp _ ih =>
    intro hx
    have hj : 0 < d - ps.length := by omega
    refine ih ((ys ++ [x])[d - ps.length - 1]'(by omega)).kind ?_
    rw [List.length_cons, show d - (ps.length + 1) = d - ps.length - 1 by omega,
      List.drop_eq_getElem_cons (by omega), List.map_cons, show d - ps.length - 1 + 1 = d - ps.length by omega, hx]

theorem eachStep_prefix [Runnable v] {p : State v → Input v → Prop} : (ys zs : List (Input v)) → (s : State v) →
    Step.EachStep p s (ys ++ zs) → Step.EachStep p s ys
  | [], _, _, _ => trivial
  | _ :: ys, zs, _, ⟨h1, h2⟩ => ⟨h1, eachStep_prefix ys zs _ h2⟩

theorem shownRun_prefix [Runnable v] : (ys zs : List (Input v)) → (seen : List IdV) → (s : State v) →
    Step.ShownRun seen s (ys ++ zs) → Step.ShownRun seen s ys
  | [], _, _, _, _ => trivial
  | _ :: ys, zs, _, _, ⟨h1, h2⟩ => ⟨h1, shownRun_prefix ys zs _ _ h2⟩

theorem noModel_upto [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf)
    {g : BehaviorTarget} {k : Nat}
    (hc : ∀ d, 1 ≤ d → d ≤ k → CubesCover L chk senv g d [])
    {xs : List (Input v)} (hlen : xs.length ≤ k) (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) xs)
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) xs)
    {ys zs : List (Input v)} {x : Input v} (he : xs = ys ++ x :: zs) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
  subst he
  have e : ys ++ x :: zs = (ys ++ [x]) ++ zs := by simp
  rw [e] at hin has hlen
  rw [List.length_append, List.length_append] at hlen
  refine noModel_cubes chk senv (hc (ys.length + 1) (by omega) (by simp at hlen; omega)) rfl
    (eachStep_prefix _ zs _ hin) fun a ha => ?_
  have h := has a ha
  simp only [Step.Assumption.ofRuns, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact shownRun_prefix _ zs _ _ h
  · exact eachStep_prefix _ zs _ h

end

end Tazuna.Smt
