import Tazuna.Smt.Dead
import Tazuna.Smt.UnrollLike

namespace Tazuna.Smt

open Tazuna.Ir

def cubeGoal {L : Layout} {v : ServiceV} {n : Nat} (Bj B : UnrollBase L v n) (goal : Term .bool) : Term .bool :=
  andT (allT (B.asserts.drop Bj.asserts.length)) goal

def cubePrefix {L : Layout} {v : ServiceV} {n : Nat} (Bj Bd : UnrollBase L v n) : TypedScript :=
  ⟨Bd.datatypes, Bd.tys, Bd.vars, Bj.asserts, []⟩

def cubeAsk {L : Layout} {v : ServiceV} {n : Nat} (Bj Bd : UnrollBase L v n) (q : Term .bool) : TypedScript :=
  { cubePrefix Bj Bd with asserts := [q] }

def cubeFilters {v : ServiceV} (d : Nat) (ps : List (PickKind v)) : List (Option (PickKind v)) :=
  List.replicate (d - ps.length) none ++ ps.map some

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L P v (shapes v)}

theorem unrollSteps_length (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat) :
    (fs : List (Option (PickKind v))) → (unrollSteps L P v senv S shown i b fs).steps.length = fs.length
  | [] => rfl
  | f :: fs => by simp only [unrollSteps, List.length_cons, unrollSteps_length]

theorem unrollOne_tys (goal goal' : StepGoal L v senv.nT) (S S' : SymState L v (shapes v)) (shown shown' : List (Term .bool × Term (L.sort .id)))
    (i b : Nat) (f f' : Option (PickKind v)) :
    (unrollOne L P v senv goal S shown i b f).tys = (unrollOne L P v senv goal' S' shown' i b f').tys ∧
      (unrollOne L P v senv goal S shown i b f).next = (unrollOne L P v senv goal' S' shown' i b f').next :=
  ⟨rfl, rfl⟩

theorem unrollSteps_tys : (fs fs' : List (Option (PickKind v))) → fs.length = fs'.length → (S S' : SymState L v (shapes v)) →
    (shown shown' : List (Term .bool × Term (L.sort .id))) → (i b : Nat) →
    (unrollSteps L P v senv S shown i b fs).tys = (unrollSteps L P v senv S' shown' i b fs').tys
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _, _ => by simp at h
  | f :: fs, f' :: fs', h, S, S', shown, shown', i, b => by
    have ht := unrollOne_tys (P := P) (senv := senv) .taken .taken S S' shown shown' i b f f'
    simp only [unrollSteps]
    rw [ht.1, ht.2]
    congr 1
    exact unrollSteps_tys fs fs' (by simpa using h) _ _ _ _ _ _

def _root_.Tazuna.Smt.UnrollPart.append {v : ServiceV} {n : Nat} (r r' : UnrollPart L v n) : UnrollPart L v n :=
  ⟨r.tys ++ r'.tys, r.asserts ++ r'.asserts, r.steps ++ r'.steps, r.gaps ++ r'.gaps, r'.last⟩

theorem unrollSteps_append : (fs1 fs2 : List (Option (PickKind v))) → (S : SymState L v (shapes v)) → (shown : List (Term .bool × Term (L.sort .id))) →
    (i b : Nat) → unrollSteps L P v senv S shown i b (fs1 ++ fs2) =
      (unrollSteps L P v senv S shown i b fs1).append
        (unrollSteps L P v senv (unrollSteps L P v senv S shown i b fs1).last
          (shown ++ (unrollSteps L P v senv S shown i b fs1).steps.flatMap (·.shows)) (i + fs1.length)
          (b + (unrollSteps L P v senv S shown i b fs1).tys.length) fs2)
  | [], fs2, S, shown, i, b => by simp [unrollSteps, UnrollPart.append]
  | f :: fs1, fs2, S, shown, i, b => by
    have hn := unrollOne_next (P := P) senv S shown i b f
    rcases h1 : unrollOne L P v senv .taken S shown i b f with ⟨tys, asserts, st, gaps, b'⟩
    rw [h1] at hn
    simp only at hn
    subst hn
    have ih := unrollSteps_append fs1 fs2 st.after (shown ++ st.shows) (i + 1) (b + tys.length)
    simp only [List.cons_append, unrollSteps, h1, ih, UnrollPart.append, List.flatMap_cons, List.append_assoc,
      List.length_cons, List.length_append, Nat.add_assoc, Nat.add_comm 1]

theorem unrollBase_tys {fs fs' : List (Option (PickKind v))} {B B' : UnrollBase L v senv.nT}
    (hB : unrollBase L P v senv fs = .ok B) (hB' : unrollBase L P v senv fs' = .ok B')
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

theorem extendBase_ok {fs1 fs2 : List (Option (PickKind v))} {B B' : UnrollBase L v senv.nT}
    (hB : unrollBase L P v senv fs1 = .ok B) (hB' : extendBase L P v senv B fs2 = .ok B') :
    unrollBase L P v senv (fs1 ++ fs2) = .ok B' := by
  simp only [unrollBase] at hB ⊢
  obtain ⟨B0, h0, hB⟩ := bind_ok.1 hB
  refine bind_ok.2 ⟨B0, h0, ?_⟩
  obtain ⟨-, -, ht, hv, ha, hs, hr⟩ := initBase_ok L P v senv h0
  simp only [extendBase, ht, hv, ha, hs, hr, List.flatMap_nil, List.length_nil, List.nil_append] at hB hB' ⊢
  obtain ⟨vars, hvars, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  obtain ⟨vars', hvars', hB'⟩ := bind_ok.1 hB'
  cases pure_ok.1 hB'
  rw [unrollSteps_append, UnrollPart.append, List.mapM_append, hvars]
  simp only [Nat.zero_add, List.nil_append, unrollSteps_length] at hvars' ⊢
  rw [hvars']
  rfl

/-- A run of `j` steps extends by any picks wherever the all-kinds run of as many steps more encodes: the constants'
types depend on neither the state nor the picks (`unrollSteps_tys`). -/
theorem extendBase_encodes {j : Nat} {fs : List (Option (PickKind v))} {Bj Bd : UnrollBase L v senv.nT}
    (hj : unrollBase L P v senv (List.replicate j none) = .ok Bj)
    (hd : unrollBase L P v senv (List.replicate (j + fs.length) none) = .ok Bd) :
    ∃ B, extendBase L P v senv Bj fs = .ok B := by
  simp only [unrollBase] at hj hd
  obtain ⟨B0, h0, hj⟩ := bind_ok.1 hj
  obtain ⟨B0', h0', hd⟩ := bind_ok.1 hd
  rw [h0] at h0'
  cases h0'
  obtain ⟨-, -, ht, hv, ha, hs, hr⟩ := initBase_ok L P v senv h0
  simp only [extendBase, ht, hv, ha, hs, hr, List.flatMap_nil, List.length_nil, List.nil_append] at hj hd
  obtain ⟨vars, -, hj⟩ := bind_ok.1 hj
  cases pure_ok.1 hj
  obtain ⟨varsd, hvarsd, -⟩ := bind_ok.1 hd
  rw [← List.replicate_append_replicate, unrollSteps_append, UnrollPart.append, List.mapM_append] at hvarsd
  obtain ⟨_, -, h2⟩ := bind_ok.1 hvarsd
  obtain ⟨vs, hvs, -⟩ := bind_ok.1 h2
  simp only [extendBase, List.nil_append, unrollSteps_length, List.length_replicate, Nat.zero_add] at hvs ⊢
  rw [unrollSteps_tys fs (List.replicate fs.length none) (by simp) _ _ _ _ _ _, hvs]
  exact ⟨_, rfl⟩

/-- A run of `j` steps extended by any picks has no gaps wherever the all-kinds run of as many steps more has none,
and its last state's records are alike to that run's (`unrollSteps_like`). -/
theorem extendBase_gaps {j : Nat} {fs : List (Option (PickKind v))} {Bj Bd B : UnrollBase L v senv.nT}
    (hj : unrollBase L P v senv (List.replicate j none) = .ok Bj)
    (hd : unrollBase L P v senv (List.replicate (j + fs.length) none) = .ok Bd) (hg : Bd.gaps = [])
    (hB : extendBase L P v senv Bj fs = .ok B) : B.gaps = [] ∧ TermLike Bd.last.records B.last.records := by
  simp only [unrollBase] at hj hd
  obtain ⟨B0, h0, hj⟩ := bind_ok.1 hj
  obtain ⟨B0', h0', hd⟩ := bind_ok.1 hd
  rw [h0] at h0'
  cases h0'
  obtain ⟨-, -, ht, hv, ha, hs, hr⟩ := initBase_ok L P v senv h0
  simp only [extendBase, ht, hv, ha, hs, hr, List.flatMap_nil, List.length_nil, List.nil_append] at hj hd hB
  obtain ⟨vars, -, hj⟩ := bind_ok.1 hj
  cases pure_ok.1 hj
  obtain ⟨varsd, -, hd⟩ := bind_ok.1 hd
  cases pure_ok.1 hd
  obtain ⟨varsB, -, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  simp only [← List.replicate_append_replicate, unrollSteps_append, UnrollPart.append, List.append_eq_nil_iff,
    List.nil_append, unrollSteps_length, List.length_replicate, Nat.zero_add] at hg ⊢
  obtain ⟨h1, h2⟩ := unrollSteps_like fs _ _ (termLike_refl _) _
    ((unrollSteps L P v senv B0.last [] 0 0 (List.replicate j none)).steps.flatMap (·.shows)) _ _ hg.2
  exact ⟨⟨hg.1, h1⟩, h2⟩

theorem unrollBase_steps_length {fs : List (Option (PickKind v))} {B : UnrollBase L v senv.nT}
    (hB : unrollBase L P v senv fs = .ok B) : B.steps.length = fs.length := by
  simp only [unrollBase] at hB
  obtain ⟨B0, h0, hB⟩ := bind_ok.1 hB
  obtain ⟨-, -, -, -, -, hs, -⟩ := initBase_ok L P v senv h0
  simp only [extendBase] at hB
  obtain ⟨_, -, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  simp [hs, unrollSteps_length]

/-- The all-kinds run one step longer than `fs` has no gap only where the run of `fs` has none and neither has the
step it takes after. -/
theorem unrollBase_snoc {fs : List (Option (PickKind v))} {Bd : UnrollBase L v senv.nT}
    (hd : unrollBase L P v senv (fs ++ [none]) = .ok Bd) (hg : Bd.gaps = []) :
    ∃ Bm, unrollBase L P v senv fs = .ok Bm ∧ Bm.gaps = [] ∧
      (unrollOne L P v senv .taken Bm.last (Bm.steps.flatMap (·.shows)) Bm.steps.length Bm.tys.length none).gaps = [] := by
  simp only [unrollBase] at hd ⊢
  obtain ⟨B0, h0, hd⟩ := bind_ok.1 hd
  rw [h0]
  simp only [bind, Except.bind]
  obtain ⟨-, -, ht, hv, ha, hs, hr⟩ := initBase_ok L P v senv h0
  simp only [extendBase, ht, hv, ha, hs, hr, List.flatMap_nil, List.length_nil, List.nil_append] at hd ⊢
  obtain ⟨vars, hvars, hd⟩ := bind_ok.1 hd
  cases pure_ok.1 hd
  rw [unrollSteps_append, UnrollPart.append, List.mapM_append] at hvars
  simp only [unrollSteps_append, UnrollPart.append, List.append_eq_nil_iff] at hg
  generalize e : (unrollSteps L P v senv B0.last [] 0 0 fs).tys.mapM (fun ty => need (lacks ty) (L.sort? ty)) = r at hvars
  cases r with
  | error _ => cases hvars
  | ok vs =>
    refine ⟨_, rfl, hg.1, ?_⟩
    have h2 := hg.2
    simp only [unrollSteps, List.append_eq_nil_iff, List.nil_append, Nat.zero_add] at h2
    simpa [unrollSteps_length] using h2.1

end

section
variable {L : Layout} {T : List TypeDecl} {v : ServiceV} {P : List AnySite}

theorem eachStep_last [Runnable v] {p : State v → Input v → Prop} {x : Input v} : (ys : List (Input v)) → (s : State v) →
    Step.EachStep p s (ys ++ [x]) → Step.EachStep p s ys ∧ p (run v s ys).1 x
  | [], _, h => ⟨trivial, by simpa [run] using h.1⟩
  | _ :: ys, _, ⟨h1, h2⟩ => by
    have ih := eachStep_last ys _ h2
    exact ⟨⟨h1, ih.1⟩, by simpa [run] using ih.2⟩

theorem inputVals_isSome {hc : v.caller.isData = true} {x : Input v} (h : (unrollVals L hc x).isSome) :
    (inputVals L hc x).isSome := by
  cases x <;> first | rfl | exact h

theorem within_fits [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v)) {coded : StateCoded L v}
    (hasks : ∀ inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L P v senv coded inp = .ok a)
    {s : State v} (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hheld : Step.invariants s = [])
    (hkeys : Step.KeysOk s) (hW : Within L (shapes v) s) {x : Input v} (hx : (inputVals L chk.callerData x).isSome)
    (hxb : L.written.input x = true) (hfit : StepFits L P v s x) : Within L (shapes v) (step v s x).state := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  rcases covered chk senv hkeys hW x hivs with ⟨inp, hmem, hc, M, hM, hsel, hS, hxd, hcase, -⟩ | h
  · simp only [List.append_nil] at hM hsel
    obtain ⟨a, ha⟩ := hasks inp hmem
    exact within_stepRel chk.embeddable (stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hxd hcase hW.2 hxb
      (.inr hfit)).2.2.2
      hW
  · rw [h.2.2.1]; exact hW

theorem within_runIn [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v (shapes v))
    {coded : StateCoded L v}
    (hasks : ∀ inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L P v senv coded inp = .ok a)
    (hinit : Step.invariants (Step.State.init v) = []) (h0 : initFits L v = true) (ys : List (Input v))
    (hvalid : Step.ValidRun (Step.State.init v) ys) (hin : RunIn L P v chk.callerData (Step.State.init v) ys) :
    Within L (shapes v) (run v (Step.State.init v) ys).1 := by
  have hord : ∀ m ∈ v.machines, m.key.ordered = true := fun m hm => (chk.keys m hm).2
  suffices h : ∀ (xs : List (Input v)) (s : State v), Step.PendingInv P s → Step.StateBelowCounter s →
      Step.invariants s = [] → Step.KeysOk s → Step.ValidRun s xs → RunIn L P v chk.callerData s xs →
      Within L (shapes v) s → Within L (shapes v) (run v s xs).1 from
    h ys _ Step.init_inv (Step.init_supp he) hinit (Step.init_keys hord chk.idle) hvalid hin (within_init h0)
  intro xs
  induction xs with
  | nil => intro s _ _ _ _ _ _ hW; exact hW
  | cons x xs ih =>
    intro s hinv hsupp hheld hkeys ⟨hx, hxs⟩ ⟨⟨hvals, hfit⟩, hins⟩ hW
    exact ih _ (step_inv chk.sites chk.reach s hinv x) (Step.step_supp he hsupp x hx) (step_invariants s x hheld)
      (step_keys s hkeys x) hxs hins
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

inductive Cover (v : ServiceV) (d : Nat) (Leaf : List (PickKind v) → Prop) (Dead : PickKind v → Prop) :
    List (PickKind v) → Prop
  | leaf {ps : List (PickKind v)} : ps.length ≤ d → Leaf ps → Cover v d Leaf Dead ps
  | dead {ps : List (PickKind v)} {k : PickKind v} : ps.getLast? = some k → Dead k → Cover v d Leaf Dead ps
  | split {ps : List (PickKind v)} : ps.length < d → (∀ k, Cover v d Leaf Dead (k :: ps)) → Cover v d Leaf Dead ps

def ReachLeaf (senv : ServiceEnv L P v (shapes v)) (g : BehaviorTarget) (d : Nat) (ps : List (PickKind v)) : Prop :=
  (∃ Bj Bd B, unrollBase L P v senv (List.replicate (d - ps.length) none) = .ok Bj ∧
    unrollBase L P v senv (List.replicate d none) = .ok Bd ∧
    extendBase L P v senv Bj (ps.map some) = .ok B ∧ B.gaps = [] ∧
    (Unsat L (cubeAsk Bj Bd (cubeGoal Bj B (searchGoal L g B.steps))) ∨
      (cubeGoal Bj B (searchGoal L g B.steps)).isFalse = true)) ∨
  ∃ Bj B, unrollBase L P v senv (List.replicate (d - ps.length) none) = .ok Bj ∧
    extendBase L P v senv Bj (ps.map some) = .ok B ∧ B.gaps = [] ∧
    ∀ st, B.steps.getLast? = some st → ∀ k ∈ st.kinds, mayShow P g k.1 = false

abbrev CubesCover (senv : ServiceEnv L P v (shapes v)) (g : BehaviorTarget) (d : Nat) : List (PickKind v) → Prop :=
  Cover v d (ReachLeaf (P := P) senv g d) (fun _ => False)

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

theorem noModel_cubes [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v)) (hL : SortedLayout L)
    {g : BehaviorTarget} {d : Nat} (hc : CubesCover (P := P) senv g d [])
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 = d)
    (hin : RunIn L P v chk.callerData (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) (ys ++ [x])) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
  have hxl : (ys ++ [x]).length = d := by simp [hlen]
  suffices h : ∀ ps, CubesCover (P := P) senv g d ps →
      ((ys ++ [x]).drop (d - ps.length)).map (·.kind) = ps →
      ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) from
    h [] hc (by simp; omega)
  intro ps hcov
  induction hcov with
  | @leaf ps hp hl =>
    rcases hl with ⟨Bj, Bd, B, hBj, hBd, hB, hnr, hno⟩ | ⟨Bj, B, hBj, hB, hnr, hrule⟩
    case inr =>
      intro hx hhit
      have hBc : unrollBase L P v senv (cubeFilters d ps) = .ok B := extendBase_ok hBj hB
      obtain ⟨M, -, -, hrun, -⟩ := runs_covered chk senv hL hBc hnr (picksFit_cube hxl hx)
        (runFits_of _ _ _ _ _ _ hin has)
      obtain ⟨st, hlast, ⟨k, hk, hdec, -⟩, -, -⟩ := unrollRun_last x ys _ _ hrun
      have hmem : k ∈ st.kinds := List.mem_of_find?_eq_some hk
      exact mayShow_sound (hrule st hlast k hmem) hdec (run_inv chk.sites chk.reach _ Step.init_inv ys) hhit
    intro hx
    have hBc : unrollBase L P v senv (cubeFilters d ps) = .ok B := extendBase_ok hBj hB
    refine searchGoal_unreached chk senv hL hBc hnr (fun M hM hS => ?_) (picksFit_cube hxl hx) hin has
    have htys : Bd.tys = B.tys := unrollBase_tys hBd hBc (by simp [cubeFilters, hp])
    have hBa : B.asserts = Bj.asserts ++ B.asserts.drop Bj.asserts.length := by
      simp only [extendBase] at hB
      obtain ⟨_, -, hB⟩ := bind_ok.1 hB
      cases pure_ok.1 hB
      simp
    have hall : ¬ ∀ a ∈ Bj.asserts ++ [cubeGoal Bj B (searchGoal L g B.steps)], Holds M a := by
      rcases hno with hun | hf
      · intro hh
        obtain ⟨a, ha, hna⟩ := hun.noModel_at (tys := B.tys) (by simp [cubeAsk, cubePrefix, htys])
          (unrollBase_dts L P v senv hBd) (unrollBase_vars L P v senv hBd) M hM hS
        exact hna (hh a (by simpa [cubeAsk, cubePrefix, TypedScript.script] using ha))
      · intro hh
        exact Term.not_holds_of_isFalse _ hf (hh _ (by simp))
    refine Classical.byContradiction fun hne => hall fun a ha => ?_
    have hA : ∀ a ∈ (B.withGoal (searchGoal L g B.steps)).script.asserts, Holds M a :=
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


theorem eachStep_prefix [Runnable v] {p : State v → Input v → Prop} : (ys zs : List (Input v)) → (s : State v) →
    Step.EachStep p s (ys ++ zs) → Step.EachStep p s ys
  | [], _, _, _ => trivial
  | _ :: ys, zs, _, ⟨h1, h2⟩ => ⟨h1, eachStep_prefix ys zs _ h2⟩

theorem shownRun_prefix [Runnable v] : (ys zs : List (Input v)) → (seen : List IdV) → (s : State v) →
    Step.ShownRun seen s (ys ++ zs) → Step.ShownRun seen s ys
  | [], _, _, _, _ => trivial
  | _ :: ys, zs, _, _, ⟨h1, h2⟩ => ⟨h1, shownRun_prefix ys zs _ _ h2⟩

theorem noModel_upto [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v)) (hL : SortedLayout L)
    {g : BehaviorTarget} {k : Nat}
    (hc : ∀ d, 1 ≤ d → d ≤ k → CubesCover (P := P) senv g d [])
    {xs : List (Input v)} (hlen : xs.length ≤ k) (hin : RunIn L P v chk.callerData (Step.State.init v) xs)
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) xs)
    {ys zs : List (Input v)} {x : Input v} (he : xs = ys ++ x :: zs) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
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
