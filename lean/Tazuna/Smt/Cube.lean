import Tazuna.Smt.Dead

/-! search's split of a depth into cubes (cube and conquer, Heule, Kullmann, Wieringa and Biere 2011). A cube fixes
the input kinds of the last steps of a depth-`d` run (`cubeFilters`); its steps encode only those kinds
(`unrollOne`'s pick), so its script is smaller and easier than the whole depth's. A cube the solver leaves undecided
splits on the step before it, one cube per pick (`PickKind.all`), until the first step. A cube is asked as the run of
its unfixed steps, shared by every cube and target on that many steps, then its fixed steps and the goal as one
assertion (`cubeGoal`, `extendBase`). Every input's pick is one the split lists, so cubes that cover the depth and
have no model leave no run of `d` inputs that reaches the target (`noModel_cubes`, `reachCert_sound` at depth `d`). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- A term no model satisfies by its shape alone: false, a conjunction with such a part, or a choice whose branches
both are. A cube whose goal is one is settled without the solver (a step whose fixed pick has no kind, or a goal no
kind of the last step can meet). -/
def TTerm.falsy : TTerm .bool → Bool
  | .bool false => true
  | .and a b => a.falsy || b.falsy
  | .ite _ a b => a.falsy && b.falsy
  | _ => false

theorem TTerm.not_holds_of_falsy {M : Model} : (t : TTerm .bool) → t.falsy = true → (t.raw.denote M).toBool ≠ true
  | .bool false, _ => by simp [TTerm.raw, Term.denote, Val.toBool]
  | .and a b, h => by
    simp only [TTerm.falsy, Bool.or_eq_true] at h
    intro hab
    simp only [TTerm.raw, Term.denote] at hab
    change ((Term.denote M a.raw).toBool && (Term.denote M b.raw).toBool) = true at hab
    rw [Bool.and_eq_true] at hab
    rcases h with h | h
    · exact TTerm.not_holds_of_falsy a h hab.1
    · exact TTerm.not_holds_of_falsy b h hab.2
  | .ite c a b, h => by
    simp only [TTerm.falsy, Bool.and_eq_true] at h
    simp only [TTerm.raw, Term.denote]
    split
    · exact TTerm.not_holds_of_falsy a h.1
    · exact TTerm.not_holds_of_falsy b h.2
  | .var _, h | .bool true, h | .not _, h | .or _ _, h | .eq _ _, h | .lt _ _, h | .le _ _, h | .slt _ _, h | .is _ _ _, h
  | .sel _ _ _ _, h | .shared _ _, h => by simp [TTerm.falsy] at h

/-- What a cube asks after the run of its unfixed steps `Bj`: the assertions of its fixed steps, which `B` adds to
`Bj` (`extendBase`), and the goal. -/
def cubeGoal {L : Layout} {v : ServiceV} {n : Nat} (Bj B : UnrollBase L v n) (goal : TTerm .bool) : TTerm .bool :=
  andT (allT (B.asserts.drop Bj.asserts.length)) goal

/-- What every cube and target on the run of the unfixed steps `Bj` shares: the depth's declarations (`Bd`, the whole
depth's run, whose constants are the cube's) and that run as the context, written once (`Script.sentPrefix`). -/
def cubePrefix {L : Layout} {v : ServiceV} {n : Nat} (Bj Bd : UnrollBase L v n) : TypedScript :=
  ⟨Bd.datatypes, Bd.tys, Bd.vars, Bj.asserts, []⟩

/-- A cube's question: its prefix (`cubePrefix`), then the cube's goal `q` (`cubeGoal`). search sends it as the
prefix's text and then the goal's (`TypedScript.exact_text`). -/
def cubeAsk {L : Layout} {v : ServiceV} {n : Nat} (Bj Bd : UnrollBase L v n) (q : TTerm .bool) : TypedScript :=
  { cubePrefix Bj Bd with asserts := [q] }

/-- The steps of a depth-`d` run whose last `ps.length` steps take the kinds `ps` picks, in step order. -/
def cubeFilters {v : ServiceV} (d : Nat) (ps : List (PickKind v)) : List (Option (PickKind v)) :=
  List.replicate (d - ps.length) none ++ ps.map some

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}

theorem unrollSteps_length (S : SymState L v (shapes v)) (shown : List (TTerm .bool × TTerm (L.sort .id))) (i b : Nat) :
    (fs : List (Option (PickKind v))) → (unrollSteps L T P v senv S shown i b fs).steps.length = fs.length
  | [] => rfl
  | f :: fs => by simp only [unrollSteps, List.length_cons, unrollSteps_length]

/-- An unrolled step's constants are its kinds', whatever its goal, state, shown ids and fixed pick. -/
theorem unrollOne_tys (goal goal' : StepGoal L v senv.nT) (S S' : SymState L v (shapes v)) (shown shown' : List (TTerm .bool × TTerm (L.sort .id)))
    (i b : Nat) (f f' : Option (PickKind v)) :
    (unrollOne L T P v senv goal S shown i b f).tys = (unrollOne L T P v senv goal' S' shown' i b f').tys ∧
      (unrollOne L T P v senv goal S shown i b f).next = (unrollOne L T P v senv goal' S' shown' i b f').next :=
  ⟨rfl, rfl⟩

/-- An unrolled run's constants depend only on its number of steps. -/
theorem unrollSteps_tys : (fs fs' : List (Option (PickKind v))) → fs.length = fs'.length → (S S' : SymState L v (shapes v)) →
    (shown shown' : List (TTerm .bool × TTerm (L.sort .id))) → (i b : Nat) →
    (unrollSteps L T P v senv S shown i b fs).tys = (unrollSteps L T P v senv S' shown' i b fs').tys
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _, _ => by simp at h
  | f :: fs, f' :: fs', h, S, S', shown, shown', i, b => by
    have ht := unrollOne_tys (T := T) (P := P) (senv := senv) .taken .taken S S' shown shown' i b f f'
    simp only [unrollSteps]
    rw [ht.1, ht.2]
    congr 1
    exact unrollSteps_tys fs fs' (by simpa using h) _ _ _ _ _ _

/-- Some steps of an unrolled run, then more from the state they leave: the steps of both. -/
def _root_.Tazuna.Smt.UnrollPart.append {v : ServiceV} {n : Nat} (r r' : UnrollPart L v n) : UnrollPart L v n :=
  ⟨r.tys ++ r'.tys, r.asserts ++ r'.asserts, r.steps ++ r'.steps, r.gaps ++ r'.gaps, r'.last⟩

/-- An unrolled run on `fs1 ++ fs2` is the run on `fs1` and then, from the state its last step leaves and after the
ids its steps show, the run on `fs2`. -/
theorem unrollSteps_append : (fs1 fs2 : List (Option (PickKind v))) → (S : SymState L v (shapes v)) → (shown : List (TTerm .bool × TTerm (L.sort .id))) →
    (i b : Nat) → unrollSteps L T P v senv S shown i b (fs1 ++ fs2) =
      (unrollSteps L T P v senv S shown i b fs1).append
        (unrollSteps L T P v senv (unrollSteps L T P v senv S shown i b fs1).last
          (shown ++ (unrollSteps L T P v senv S shown i b fs1).steps.flatMap (·.shows)) (i + fs1.length)
          (b + (unrollSteps L T P v senv S shown i b fs1).tys.length) fs2)
  | [], fs2, S, shown, i, b => by simp [unrollSteps, UnrollPart.append]
  | f :: fs1, fs2, S, shown, i, b => by
    have hn := unrollOne_next (T := T) (P := P) senv S shown i b f
    rcases h1 : unrollOne L T P v senv .taken S shown i b f with ⟨tys, asserts, st, gaps, b'⟩
    rw [h1] at hn
    simp only at hn
    subst hn
    have ih := unrollSteps_append fs1 fs2 st.after (shown ++ st.shows) (i + 1) (b + tys.length)
    simp only [List.cons_append, unrollSteps, h1, ih, UnrollPart.append, List.flatMap_cons, List.append_assoc,
      List.length_cons, List.length_append, Nat.add_assoc, Nat.add_comm 1]

/-- Runs on as many steps have the same constants. -/
theorem unrollBase_tys {fs fs' : List (Option (PickKind v))} {B B' : UnrollBase L v senv.nT}
    (hB : unrollBase L T P v senv fs = .ok B) (hB' : unrollBase L T P v senv fs' = .ok B')
    (hl : fs.length = fs'.length) : B.tys = B'.tys := by
  simp only [unrollBase] at hB hB'
  obtain ⟨B0, h0, hB⟩ := bind_ok.1 hB
  obtain ⟨B0', h0', hB'⟩ := bind_ok.1 hB'
  rw [h0] at h0'
  cases h0'
  simp only [extendBase] at hB hB'
  obtain ⟨_, -, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  obtain ⟨_, -, hB'⟩ := bind_ok.1 hB'
  cases pure_ok.1 hB'
  rw [unrollSteps_tys fs fs' hl B0.last B0.last _ _ _ _]

/-- `extendBase` is the run on the base's picks then `fs`. -/
theorem extendBase_ok {fs1 fs2 : List (Option (PickKind v))} {B B' : UnrollBase L v senv.nT}
    (hB : unrollBase L T P v senv fs1 = .ok B) (hB' : extendBase L T P v senv B fs2 = .ok B') :
    unrollBase L T P v senv (fs1 ++ fs2) = .ok B' := by
  simp only [unrollBase] at hB ⊢
  obtain ⟨B0, h0, hB⟩ := bind_ok.1 hB
  refine bind_ok.2 ⟨B0, h0, ?_⟩
  obtain ⟨-, -, ht, hv, ha, hs, hr⟩ := initBase_ok L v senv h0
  simp only [extendBase, ht, hv, ha, hs, hr, List.flatMap_nil, List.length_nil, List.nil_append] at hB hB' ⊢
  obtain ⟨vars, hvars, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  obtain ⟨vars', hvars', hB'⟩ := bind_ok.1 hB'
  cases pure_ok.1 hB'
  rw [unrollSteps_append, UnrollPart.append, List.mapM_append, hvars]
  simp only [Nat.zero_add, List.nil_append, unrollSteps_length] at hvars' ⊢
  rw [hvars']
  rfl

end

section
variable {L : Layout} {T : List TypeDecl} {v : ServiceV} {P : List AnySite}

theorem eachStep_last {p : State v → Input v → Prop} {x : Input v} : (ys : List (Input v)) → (s : State v) →
    Step.EachStep T p s (ys ++ [x]) → Step.EachStep T p s ys ∧ p (run T v s ys).1 x
  | [], _, h => ⟨trivial, by simpa [run] using h.1⟩
  | _ :: ys, _, ⟨h1, h2⟩ => by
    have ih := eachStep_last ys _ h2
    exact ⟨⟨h1, ih.1⟩, by simpa [run] using ih.2⟩

theorem inputVals_isSome {hc : v.caller.isData = true} {x : Input v} (h : (unrollVals L hc x).isSome) :
    (inputVals L hc x).isSome := by
  cases x <;> first | rfl | exact h

/-- A step that fits the slots from a state within them leaves a state within them, where every input kind's step
question is built (`stepAsk`): the question's terms say what the step is. -/
theorem within_fits (chk : Checked P T v) (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v}
    (hasks : ∀ inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L T P v senv coded inp = .ok a)
    {s : State v} (hinv : Step.PendingInv P s) (hsupp : Step.StateSupp s) (hheld : Step.invariants s = [])
    (hkeys : Step.KeysOk T s) (hW : Within L (shapes v) s) {x : Input v} (hx : (inputVals L chk.callerData x).isSome)
    (hxb : L.written.input x = true) (hfit : StepFits L T P v s x) : Within L (shapes v) (step T v s x).state := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  rcases covered chk senv hkeys hW x hivs with ⟨inp, hmem, hc, M, hM, hsel, hS, hxd, hcase, -⟩ | h
  · simp only [List.append_nil] at hM hsel
    obtain ⟨a, ha⟩ := hasks inp hmem
    exact within_stepRel chk.embeddable (stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hxd hcase hW.2 hxb
      (.inr hfit)).2.2.2
      hW
  · rw [h.2.2.1]; exact hW

/-- Every state a run within the bounds on valid inputs reaches from the initial state is within the bounds, where the
initial state is and every input kind's step question is built. -/
theorem within_runIn (chk : Checked P T v) (he : v.Equivariant) (senv : ServiceEnv L v (shapes v))
    {coded : StateCoded L v}
    (hasks : ∀ inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L T P v senv coded inp = .ok a)
    (hinit : Step.invariants (Step.State.init v) = []) (h0 : initFits L v = true) (ys : List (Input v))
    (hvalid : Step.ValidRun T (Step.State.init v) ys) (hin : RunIn L T P v chk.callerData (Step.State.init v) ys) :
    Within L (shapes v) (run T v (Step.State.init v) ys).1 := by
  have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
  suffices h : ∀ (xs : List (Input v)) (s : State v), Step.PendingInv P s → Step.StateSupp s →
      Step.invariants s = [] → Step.KeysOk T s → Step.ValidRun T s xs → RunIn L T P v chk.callerData s xs →
      Within L (shapes v) s → Within L (shapes v) (run T v s xs).1 from
    h ys _ Step.init_inv (Step.init_supp he) hinit (Step.init_keys T hord chk.idle) hvalid hin (within_init h0)
  intro xs
  induction xs with
  | nil => intro s _ _ _ _ _ _ hW; exact hW
  | cons x xs ih =>
    intro s hinv hsupp hheld hkeys ⟨hx, hxs⟩ ⟨⟨hvals, hfit⟩, hins⟩ hW
    exact ih _ (step_inv T chk.sites chk.reach s hinv x) (Step.step_supp T he hsupp x hx) (step_invariants T s x hheld)
      (step_keys T s hkeys x) hxs hins
      (within_fits chk senv hasks hinv hsupp hheld hkeys hW (inputVals_isSome hvals) hfit.1 hfit.2)

theorem SymInput.kind_of_decode {shs : List (PendingShape v.event)} {n : Nat} {M : Model}
    {hc : v.caller.isData = true} {inp : SymInput L v shs n} {x : Input v} (h : inp.decode M L hc = some x) :
    inp.kind = x.kind := by
  cases inp with
  | command => obtain ⟨_, _, rfl, -, -⟩ := decode_command h; rfl
  | query => obtain ⟨_, _, rfl, -, -⟩ := decode_query h; rfl
  | answer => obtain ⟨_, _, _, rfl, -, -⟩ := decode_answer h; rfl
  | unmatched => obtain ⟨_, _, _, rfl, -, -⟩ := decode_answer h; rfl
  | event => obtain ⟨_, rfl, -⟩ := decode_event h; rfl
  | clock st tm =>
    obtain ⟨_, t, rfl, -, htm⟩ := decode_clock h
    match tm, t, htm with
    | none, none, _ => rfl
    | some ⟨j, k⟩, some t, ⟨hj, _⟩ => subst hj; rfl

/-- A depth-`d` split into cubes (cube and conquer), each fixing the picks `ps` of its last steps: a cube is a leaf
(`Leaf ps`, a fact about its own question), or its last pick `k` is dead (`Dead k`, a fact about every step of that
pick from a state a run reaches), or it splits on the step before its fixed ones, into one cube per pick. search's two
searches are its instances: a run to a target (`CubesCover`) and a run that breaks one (`BreakCover`). -/
inductive Cover (v : ServiceV) (d : Nat) (Leaf : List (PickKind v) → Prop) (Dead : PickKind v → Prop) :
    List (PickKind v) → Prop
  | leaf {ps : List (PickKind v)} : ps.length ≤ d → Leaf ps → Cover v d Leaf Dead ps
  | dead {ps : List (PickKind v)} {k : PickKind v} : ps.getLast? = some k → Dead k → Cover v d Leaf Dead ps
  | split {ps : List (PickKind v)} : ps.length < d → (∀ k, Cover v d Leaf Dead (k :: ps)) → Cover v d Leaf Dead ps

/-- A leaf of the search for a run to the target: the cube has no model, as an unsat answer to its question
(`cubeAsk`) or a goal false by its shape says, and has no encoding gap; or the code rules out that any kind its last
step takes shows the target (`mayShow`). -/
def ReachLeaf (senv : ServiceEnv L v (shapes v)) (g : BehaviorTarget) (d : Nat) (ps : List (PickKind v)) : Prop :=
  (∃ Bj Bd B, unrollBase L T P v senv (List.replicate (d - ps.length) none) = .ok Bj ∧
    unrollBase L T P v senv (List.replicate d none) = .ok Bd ∧
    extendBase L T P v senv Bj (ps.map some) = .ok B ∧ B.gaps = [] ∧
    (Unsat L (cubeAsk Bj Bd (cubeGoal Bj B (searchGoal L T g B.steps))) ∨
      (cubeGoal Bj B (searchGoal L T g B.steps)).falsy = true)) ∨
  ∃ Bj B, unrollBase L T P v senv (List.replicate (d - ps.length) none) = .ok Bj ∧
    extendBase L T P v senv Bj (ps.map some) = .ok B ∧ B.gaps = [] ∧
    ∀ st, B.steps.getLast? = some st → ∀ k ∈ st.kinds, mayShow P T g k.1 = false

/-- What search shows of a depth for a run to the target. search marks no pick of it dead. -/
abbrev CubesCover (senv : ServiceEnv L v (shapes v)) (g : BehaviorTarget) (d : Nat) : List (PickKind v) → Prop :=
  Cover v d (ReachLeaf (T := T) (P := P) senv g d) (fun _ => False)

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

/-- `reachCert_sound` at depth `d`: where search's cubes cover the depth (`CubesCover` from no fixed step) with no model, no run from
the initial state of `d` inputs that fit the slots and are valid, whose steps stay within the bounds and fault
nowhere, answers at its last step in a class the target aims at. search's "unreached within k steps" is this at
every depth up to k (`noModel_upto`). -/
theorem noModel_cubes (chk : Checked P T v) (senv : ServiceEnv L v (shapes v)) (hL : SortedLayout L)
    {g : BehaviorTarget} {d : Nat} (hc : CubesCover (T := T) (P := P) senv g d [])
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 = d)
    (hin : RunIn L T P v chk.callerData (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds T (Step.State.init v) (ys ++ [x])) :
    ¬ Hits T v g x (step T v (run T v (Step.State.init v) ys).1 x) := by
  have hxl : (ys ++ [x]).length = d := by simp [hlen]
  suffices h : ∀ ps, CubesCover (T := T) (P := P) senv g d ps →
      ((ys ++ [x]).drop (d - ps.length)).map (·.kind) = ps →
      ¬ Hits T v g x (step T v (run T v (Step.State.init v) ys).1 x) from
    h [] hc (by simp; omega)
  intro ps hcov
  induction hcov with
  | @leaf ps hp hl =>
    rcases hl with ⟨Bj, Bd, B, hBj, hBd, hB, hnr, hno⟩ | ⟨Bj, B, hBj, hB, hnr, hrule⟩
    case inr =>
      intro hx hhit
      have hBc : unrollBase L T P v senv (cubeFilters d ps) = .ok B := extendBase_ok hBj hB
      obtain ⟨M, -, -, hrun, -⟩ := runs_covered chk senv hL hBc hnr (picksFit_cube hxl hx)
        (runFits_of _ _ _ _ _ _ _ hin has)
      obtain ⟨st, hlast, ⟨k, hk, hdec, -⟩, -, -⟩ := unrollRun_last x ys _ _ hrun
      have hmem : k ∈ st.kinds := List.mem_of_find?_eq_some hk
      exact mayShow_sound T (hrule st hlast k hmem) hdec (run_inv T chk.sites chk.reach _ Step.init_inv ys) hhit
    intro hx
    have hBc : unrollBase L T P v senv (cubeFilters d ps) = .ok B := extendBase_ok hBj hB
    refine searchGoal_unreached chk senv hL hBc hnr (fun M hM hS => ?_) (picksFit_cube hxl hx) hin has
    have htys : Bd.tys = B.tys := unrollBase_tys hBd hBc (by simp [cubeFilters, hp])
    have hBa : B.asserts = Bj.asserts ++ B.asserts.drop Bj.asserts.length := by
      simp only [extendBase] at hB
      obtain ⟨_, -, hB⟩ := bind_ok.1 hB
      cases pure_ok.1 hB
      simp
    have hall : ¬ ∀ a ∈ Bj.asserts ++ [cubeGoal Bj B (searchGoal L T g B.steps)], Holds M a := by
      rcases hno with hun | hf
      · intro hh
        obtain ⟨a, ha, hna⟩ := hun.noModel_at (tys := B.tys) (by simp [cubeAsk, cubePrefix, htys])
          (unrollBase_dts L T P v senv hBd) (unrollBase_vars L T P v senv hBd) M hM hS
        exact hna (hh a (by simpa [cubeAsk, cubePrefix, TypedScript.script] using ha))
      · intro hh
        exact TTerm.not_holds_of_falsy _ hf (hh _ (by simp))
    refine Classical.byContradiction fun hne => hall fun a ha => ?_
    have hA : ∀ a ∈ (B.withGoal (searchGoal L T g B.steps)).script.asserts, Holds M a :=
      fun a ha => Classical.byContradiction fun hna => hne ⟨a, ha, hna⟩
    rw [UnrollBase.holds_withGoal] at hA
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl
    · exact hA.1 a (hBa ▸ List.mem_append_left _ ha)
    · rw [cubeGoal, holds_andT, holds_allT]
      exact ⟨fun c hc => hA.1 c (hBa ▸ List.mem_append_right _ hc), hA.2⟩
  | dead _ hd => exact hd.elim
  | @split ps hp _ ih =>
    intro hx
    have hj : 0 < d - ps.length := by omega
    refine ih ((ys ++ [x])[d - ps.length - 1]'(by omega)).kind ?_
    rw [List.length_cons, show d - (ps.length + 1) = d - ps.length - 1 by omega,
      List.drop_eq_getElem_cons (by omega), List.map_cons, show d - ps.length - 1 + 1 = d - ps.length by omega, hx]


theorem eachStep_prefix {p : State v → Input v → Prop} : (ys zs : List (Input v)) → (s : State v) →
    Step.EachStep T p s (ys ++ zs) → Step.EachStep T p s ys
  | [], _, _, _ => trivial
  | _ :: ys, zs, _, ⟨h1, h2⟩ => ⟨h1, eachStep_prefix ys zs _ h2⟩

theorem shownRun_prefix : (ys zs : List (Input v)) → (seen : List IdV) → (s : State v) →
    Step.ShownRun T seen s (ys ++ zs) → Step.ShownRun T seen s ys
  | [], _, _, _, _ => trivial
  | _ :: ys, zs, _, _, ⟨h1, h2⟩ => ⟨h1, shownRun_prefix ys zs _ _ h2⟩

/-- search's "unreached within k steps" (Search.unreached): where its cubes cover every depth from 1 to `k` with no
model, no run from the initial state of at most `k` inputs within the bounds, on which the line's `assumes` hold, shows
the target's class at any step. A step of such a run is the last of a run of its prefix's length, on which the
assumptions still hold, so `noModel_cubes` at that depth rules it out. -/
theorem noModel_upto (chk : Checked P T v) (senv : ServiceEnv L v (shapes v)) (hL : SortedLayout L)
    {g : BehaviorTarget} {k : Nat}
    (hc : ∀ d, 1 ≤ d → d ≤ k → CubesCover (T := T) (P := P) senv g d [])
    {xs : List (Input v)} (hlen : xs.length ≤ k) (hin : RunIn L T P v chk.callerData (Step.State.init v) xs)
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds T (Step.State.init v) xs)
    {ys zs : List (Input v)} {x : Input v} (he : xs = ys ++ x :: zs) :
    ¬ Hits T v g x (step T v (run T v (Step.State.init v) ys).1 x) := by
  subst he
  have e : ys ++ x :: zs = (ys ++ [x]) ++ zs := by simp
  rw [e] at hin has hlen
  rw [List.length_append, List.length_append] at hlen
  refine noModel_cubes chk senv hL (hc (ys.length + 1) (by omega) (by simp at hlen; omega)) rfl
    (eachStep_prefix _ zs _ hin) fun a ha => ?_
  have h := has a ha
  simp only [Step.Assumption.ofRuns, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact shownRun_prefix _ zs _ _ h
  · exact eachStep_prefix _ zs _ h

end

end Tazuna.Smt
