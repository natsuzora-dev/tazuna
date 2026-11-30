import Tazuna.Smt.Cube

/-! search's search for a run that breaks one of prove's targets that a fault falls under (an invariant, an `ensures`
rule, an own effect's acceptance, the cascade bound): steps from the initial state that fault nowhere, then one step
that faults by a fault the target covers. Its depths are cubes as `noModel_cubes` splits them, but the last step of a
cube is a break step (`breakAfter`): an unrolled step whose assertion says the step breaks the target
(`StepGoal.breaks`) in place of saying it does not fault. Where the cubes cover a depth with no model, no such run of
that many inputs exists (`noModel_breaks`). A cube needs no question where the step question (`stepAsk`) whether a step
breaks the target is unsat for every kind of its last step's pick (`BreakDead`): no state a run reaches has a step of
that kind that breaks the target. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

/-- Whether a step of the kind faults by a fault that falls under `g`, by its terms: it breaks one of its targets that
meets `g` (`StepOut.breaks`, the terms prove's questions ask about). -/
def breakT (g : FaultTarget) (inp : SymInput v shs n) (out : StepOut v inp.stepKind) : Term :=
  anyT (((out.targets inp.command?).filter (·.meets g)).map (out.breaks inp.command?))

/-- Where a step's terms say what its result is and the result faults by a fault `g` covers, the step's break term
holds. -/
theorem breakT_holds {M : Model} {L : Layout} {T : List TypeDecl} {s : State v}
    {inp : SymInput v shs n} {out : StepOut v inp.stepKind} {x : Input v} {f : Fault} {g : FaultTarget}
    (hcmd : ∀ i c y, x = .command i c y → inp.command? = some (v.commands.get i).name)
    (hrel : out.Rel M L T shs s x (step T v s x)) (ho : (step T v s x).outcome = .fault f) (hg : g.covers f = true) :
    Holds M (breakT g inp out) := by
  obtain ⟨a, ha, hm⟩ := List.any_eq_true.1 hg
  obtain ⟨g', hg', hm', hb⟩ := rel_faults hcmd hrel ho a ha
  exact (holds_anyT _).2 ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hg', FaultTarget.meets_of_atom ha hm hm'⟩), hb⟩

/-- Whether a step of the kind faults by a fault that falls under any target a fault breaks, by its terms. One question
with this goal per input kind rules the kind out for every such target at once where it is unsat. -/
def breakAnyT (inp : SymInput v shs n) (out : StepOut v inp.stepKind) : Term :=
  anyT ((out.targets inp.command?).map (out.breaks inp.command?))

theorem breakAnyT_holds {M : Model} {g : FaultTarget} {inp : SymInput v shs n} {out : StepOut v inp.stepKind}
    (h : Holds M (breakT g inp out)) : Holds M (breakAnyT inp out) := by
  obtain ⟨t, ht, hh⟩ := (holds_anyT _).1 h
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 ht
  exact (holds_anyT _).2 ⟨_, List.mem_map_of_mem (List.mem_filter.1 hg').1, hh⟩

end

/-- A break step breaks `g` (`breakT`) in place of not faulting. -/
def StepGoal.breaks {v : ServiceV} {n : Nat} (g : FaultTarget) : StepGoal v n := fun _ inp out => breakT g inp out

section
variable (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))

-- With no step in `B`, the break step starts at the initial state `S0`.
set_option linter.tazuna.silentDefault false in
/-- The break step after the run `B`, from the state its last step leaves (`S0`, the initial state, where it has none),
with its pick fixed to `k`: an unrolled step whose kinds assert that the step breaks `g` (`StepGoal.breaks`). The state
after it is never read: no step follows. -/
def breakAfter (S0 : SymState v) (B : UnrollBase v senv.nT) (k : Nat) (g : FaultTarget) :
    List Ty × List Term × UnrollStep v senv.nT × List (SymInput v (shapes v) senv.nT × Refusal) × Nat :=
  unrollOne L T P v senv (.breaks g) ((B.steps.getLast?.map (·.after)).getD S0) (B.steps.flatMap (·.shows))
    B.steps.length B.tys.length (some k)

end

/-- What a break cube asks after the run of its unfixed steps `Bj`: the assertions of its fixed steps before the last,
which `B` adds to `Bj`, and the break step's (`breakAfter`). -/
def breakGoal {v : ServiceV} {n : Nat} (Bj B : UnrollBase v n) (brk : List Term) : Term :=
  andT (allT (B.asserts.drop Bj.asserts.length)) (allT brk)

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {E : List AnyEffectSite}

/-- A leaf of the search for a run that breaks `g`: the break cube `ps` (its picks in step order, the break step's
last) has no model, as an unsat answer to its question (`cubeAsk` with `breakGoal`) or a goal false by its shape says,
and refuses no input kind. -/
def BreakLeaf (senv : ServiceEnv L v (shapes v)) (g : FaultTarget) (d : Nat) (ps : List Nat) : Prop :=
  ∃ k Bj Bd B S0, ps.getLast? = some k ∧ unrollBase L T P v senv (List.replicate (d - ps.length) none) = .ok Bj ∧
    unrollBase L T P v senv (List.replicate d none) = .ok Bd ∧ initState L v = some S0 ∧
    extendBase L T P v senv S0 Bj (ps.dropLast.map some) = .ok B ∧ B.refused = [] ∧
    (breakAfter L T P v senv S0 B k g).2.2.2.1 = [] ∧
    (Unsat L (cubeAsk Bj Bd (breakGoal Bj B (breakAfter L T P v senv S0 B k g).2.1)) ∨
      (breakGoal Bj B (breakAfter L T P v senv S0 B k g).2.1).falsy = true)

/-- A dead pick of the search for a run that breaks `g`: for every kind of the pick, the step question (`stepAsk`)
whether its step breaks `g` (`breakT`), or any target a fault breaks (`breakAnyT`), is unsat, or `breakT` is false by
its terms. -/
def BreakDead (senv : ServiceEnv L v (shapes v)) (g : FaultTarget) (k : Nat) : Prop :=
  v.Equivariant ∧ Step.invariants (Step.State.init v) = [] ∧ initFits L v = true ∧
    ∀ inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L T P v senv inp = .ok a ∧
      (inp.pick = k → Unsat L (a.ask (breakT g inp a.t.out)) ∨ Unsat L (a.ask (breakAnyT inp a.t.out)) ∨
        (breakT g inp a.t.out).const?.map Val.toBool = some false)

/-- What search shows of a depth for a run that breaks `g`. -/
abbrev BreakCover (senv : ServiceEnv L v (shapes v)) (g : FaultTarget) (d : Nat) : List Nat → Prop :=
  Cover v d (BreakLeaf (T := T) (P := P) senv g d) (BreakDead (T := T) (P := P) senv g)

theorem shownRun_last {x : Input v} : (ys : List (Input v)) → (seen : List IdV) → (s : State v) →
    Step.ShownRun T seen s (ys ++ [x]) →
    Step.ShownRun T seen s ys ∧ x.Shown T (runSeen T v seen s ys) (run T v s ys).1
  | [], _, _, h => ⟨trivial, by simpa [runSeen, run] using h.1⟩
  | _ :: ys, _, _, ⟨h1, h2⟩ => by
    have ih := shownRun_last ys _ _ h2
    exact ⟨⟨h1, ih.1⟩, by simpa [runSeen, run] using ih.2⟩

/-- A run of `n + 1` steps has the constants of a run of `n` steps and then one unrolled step's. -/
theorem unrollBase_tys_succ (senv : ServiceEnv L v (shapes v)) {fs : List (Option Nat)} {B Bd : UnrollBase v senv.nT}
    (hB : unrollBase L T P v senv fs = .ok B) (hBd : unrollBase L T P v senv (List.replicate (fs.length + 1) none) = .ok Bd)
    (goal : StepGoal v senv.nT) (S : SymState v) (shown : List (Term × Term)) (p : Option Nat) :
    Bd.tys = B.tys ++ (unrollOne L T P v senv goal S shown fs.length B.tys.length p).1 := by
  simp only [unrollBase] at hB hBd
  obtain ⟨S0, hS0, hB⟩ := bind_ok.1 hB
  obtain ⟨_, -, hB⟩ := bind_ok.1 hB
  obtain ⟨_, -, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  obtain ⟨S0', hS0', hBd⟩ := bind_ok.1 hBd
  obtain ⟨_, -, hBd⟩ := bind_ok.1 hBd
  obtain ⟨_, -, hBd⟩ := bind_ok.1 hBd
  cases pure_ok.1 hBd
  dsimp only
  rw [unrollSteps_tys (List.replicate (fs.length + 1) none) (fs ++ [none]) (by simp) S0' S0 [] [] 0 0,
    unrollSteps_append]
  simp only [Nat.zero_add, unrollSteps, List.append_nil]
  exact congrArg _ (unrollOne_tys (T := T) (P := P) (senv := senv) .taken goal _ S _ shown fs.length _ none p).1

-- With no step before the break step, it starts at the initial state `S0`.
set_option linter.tazuna.silentDefault false in
/-- T6b for a break target at depth `d`: where search's break cubes cover the depth (`BreakCover` from no fixed step),
no run from the initial state of `d` inputs that fit the slots and are valid, whose steps stay within the slots and
whose steps before the last fault nowhere, faults at its last step by a fault `g` covers. search's "unsettled within
k steps" is this at every depth up to k (`noModel_breaks_upto`). -/
theorem noModel_breaks (chk : Checked P E T v) (senv : ServiceEnv L v (shapes v)) (hL : SortedLayout L)
    {g : FaultTarget} {d : Nat} (hc : BreakCover (T := T) (P := P) senv g d [])
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 = d)
    (hin : RunIn L T P v chk.callerData (Step.State.init v) (ys ++ [x]))
    (hshown : Step.ShownRun T [] (Step.State.init v) (ys ++ [x]))
    (hno : Step.TakenRun T (Step.State.init v) ys) {f : Fault}
    (hf : (step T v (run T v (Step.State.init v) ys).1 x).outcome = .fault f) : g.covers f = false := by
  have hxl : (ys ++ [x]).length = d := by simp [hlen]
  obtain ⟨hinYs, hinX⟩ := eachStep_last ys _ hin
  obtain ⟨hshYs, hshX⟩ := shownRun_last ys _ _ hshown
  refine Bool.eq_false_iff.2 fun hg => ?_
  suffices h : ∀ ps, BreakCover (T := T) (P := P) senv g d ps →
      ((ys ++ [x]).drop (d - ps.length)).map (·.pick) = ps → False from
    h [] hc (by simp; omega)
  intro ps hcov
  induction hcov with
  | @leaf ps hp hl =>
    obtain ⟨k, Bj, Bd, B, S0, hk, hBj, hBd, hS0, hB, hnr, hnr', hun⟩ := hl
    intro hx
    have hne : ps ≠ [] := by rintro rfl; cases hk
    have hp1 : 1 ≤ ps.length := List.length_pos_iff.2 hne
    -- The picks of the run before the break step are the cube's before its last, and the break step's is its last.
    have hsplit : (ys.drop (d - ps.length)).map (·.pick) = ps.dropLast ∧ x.pick = k := by
      rw [List.drop_append_of_le_length (by omega), List.map_append] at hx
      have h1 := congrArg List.dropLast hx
      have h2 := congrArg List.getLast? hx
      simp only [List.map_cons, List.map_nil, List.dropLast_concat] at h1
      simp only [List.map_cons, List.map_nil, List.getLast?_concat, hk, Option.some.injEq] at h2
      exact ⟨h1, h2⟩
    have hfs : List.replicate (d - ps.length) none ++ ps.dropLast.map some = cubeFilters ys.length ps.dropLast := by
      simp only [cubeFilters, List.length_dropLast]
      congr 2
      omega
    have hBc : unrollBase L T P v senv (List.replicate (d - ps.length) none ++ ps.dropLast.map some) = .ok B :=
      extendBase_ok hBj hS0 hB
    have hpk : PicksFit (List.replicate (d - ps.length) none ++ ps.dropLast.map some) ys := by
      rw [hfs]
      refine picksFit_cube rfl ?_
      rw [List.length_dropLast, show ys.length - (ps.length - 1) = d - ps.length by omega]
      exact hsplit.1
    have hflen : (List.replicate (d - ps.length) none ++ ps.dropLast.map some).length = ys.length := by
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_dropLast]; omega
    have htys := unrollBase_tys_succ senv hBc (by rw [hflen, hlen]; exact hBd) (.breaks g)
      ((B.steps.getLast?.map (·.after)).getD S0) (B.steps.flatMap (·.shows)) (some k)
    -- The model: the run's values, then the break step's.
    simp only [unrollBase] at hBc
    obtain ⟨S0', hS0', hBc⟩ := bind_ok.1 hBc
    have e0 : S0' = S0 := by rw [need_ok.1 hS0'] at hS0; exact Option.some.inj hS0
    subst e0
    obtain ⟨dts, hdts, hBc⟩ := bind_ok.1 hBc
    rcases hr : unrollSteps L T P v senv S0' [] 0 0 (List.replicate (d - ps.length) none ++ ps.dropLast.map some) with
      ⟨tys, asserts, steps, refused⟩
    rw [hr] at hBc
    obtain ⟨vars, hvars, hBc⟩ := bind_ok.1 hBc
    cases pure_ok.1 hBc
    simp only [breakAfter] at hnr' hun
    dsimp only at htys hnr hnr' hun
    have hc := chk.callerData
    let M := coverModel L (runVals L v hc senv.nT 0 0 ys ++
      stepVals L v hc senv.nT ys.length tys.length x)
    have hv := unrollSteps_vals chk senv ys _ hflen S0' [] 0 0
    rw [hr] at hv
    dsimp only at hv
    have hvl : (runVals L v hc senv.nT 0 0 ys).length = tys.length := (forall2_length hv.1).symm
    have hsl : steps.length = ys.length := by
      have := unrollSteps_length (L := L) (T := T) (P := P) (senv := senv) S0' [] 0 0
        (List.replicate (d - ps.length) none ++ ps.dropLast.map some)
      rw [hr] at this; simp at this; omega
    rw [hflen] at htys
    have hsrtBd : ∀ t ∈ Bd.tys, (L.srt? t).isSome = true :=
      mapM_some_mem (by rw [unrollBase_vars L T P v senv hBd]; rfl)
    have hsrt : ∀ t ∈ tys, (L.srt? t).isSome = true := fun t ht => hsrtBd t (by rw [htys]; exact List.mem_append_left _ ht)
    have hfits : RunFits L T P v hc [] (Step.State.init v) ys := runFits_shown L T P v hc [] _ ys hinYs hshYs hno
    have hcov := unrollSteps_covers (M := M) chk senv hL ys _ hpk S0' [] 0 0 (init_rel (need_ok.1 hS0'))
      Step.init_inv (fun _ => rfl) IdsExact.nil (by rw [hr]; exact hsrt) (by rw [hr]; exact hnr) hfits fun q h => by
        rw [Nat.zero_add]
        exact coverModel_vars (by rw [List.getElem?_append_left h]; exact List.getElem?_eq_getElem h)
    rw [hr] at hcov
    dsimp only at hcov
    obtain ⟨hA, -, hRend, hsEnd⟩ := hcov
    rw [List.nil_append] at hsEnd
    rw [hsl] at hnr' hun
    have hsrtB : ∀ t ∈ (unrollOne L T P v senv (.breaks g) ((steps.getLast?.map (·.after)).getD S0')
        (steps.flatMap (·.shows)) ys.length tys.length (some k)).1, (L.srt? t).isSome = true := by
      intro t ht
      exact hsrtBd t (by rw [htys]; exact List.mem_append_right _ ht)
    have hbrk := unrollOne_covers chk senv hL (.breaks g) ((steps.getLast?.map (·.after)).getD S0')
      (steps.flatMap (·.shows)) ys.length tys.length (some k) hRend (run_inv T chk.reach _ Step.init_inv ys)
      (fun h => by rw [List.length_eq_zero_iff.1 h]; rfl) hsEnd (by exact hsrtB) (by exact hnr') hinX.1 hinX.2 hshX
      (fun _ => by rw [hf]; intro h; cases h) (fun _ _ hdec _ hrel => breakT_holds (command?_of_decode hdec) hrel hf hg)
      (by simp [hsplit.2]) fun q h => coverModel_vars (by
        rw [List.getElem?_append_right (by omega), show tys.length + q - (runVals L v hc senv.nT 0 0 ys).length = q
          by omega]
        exact List.getElem?_eq_getElem h)
    -- Every variable of the cube's question holds a value of its sort.
    have hvb := (unrollOne_vals chk senv (.breaks g) ((steps.getLast?.map (·.after)).getD S0')
      (steps.flatMap (·.shows)) ys.length tys.length (some k) x)
    have hall : Forall2 (SortedIf L) Bd.tys (runVals L v hc senv.nT 0 0 ys ++ stepVals L v hc senv.nT ys.length tys.length x) := by
      rw [htys]; exact forall2_append hv.1 hvb.1
    have hdata : ∀ t ∈ Bd.tys, t.isData = true := fun t ht => by
      rw [htys] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hv.2 t ht
      · exact hvb.2 t ht
    have hsorted := forall2_sorted_of hall fun t ht => sorted_exists (unrollBase_dts L T P v senv hBd) t (hsrtBd t ht)
      (hdata t ht)
    have hM : ∀ n (h : n < Bd.tys.length), VarSorted L Bd.tys[n] (M.vars n) :=
      fun n h => varSorted_of_sorted (forall2_sorted_vars (forall2_imp (fun _ _ h => h.1) hsorted) n h)
    have hS : LayoutSorted L Bd.tys M := layoutSorted_coverModel (forall2_imp (fun _ _ h => h.2) hsorted) hdata
    have hgoal : Holds M (breakGoal Bj ⟨dts, tys, vars, asserts, steps, refused⟩
        (unrollOne L T P v senv (.breaks g) ((steps.getLast?.map (·.after)).getD S0') (steps.flatMap (·.shows))
          ys.length tys.length (some k)).2.1) := by
      rw [breakGoal, holds_andT, holds_allT, holds_allT]
      exact ⟨fun c hc' => hA c (List.mem_of_mem_drop hc'), hbrk.1⟩
    have hBa : asserts = Bj.asserts ++ asserts.drop Bj.asserts.length := by
      simp only [extendBase] at hB
      obtain ⟨_, -, hB⟩ := bind_ok.1 hB
      have := congrArg UnrollBase.asserts (pure_ok.1 hB)
      simp only at this
      rw [← this]; simp
    rcases hun with hun | hfal
    · obtain ⟨a, ha, hna⟩ := hun.noModel_at (tys := Bd.tys) (by simp [cubeAsk, cubePrefix])
        (unrollBase_dts L T P v senv hBd) (unrollBase_vars L T P v senv hBd) M hM hS
      refine hna ((?_ : ∀ a ∈ Bj.asserts ++ [breakGoal Bj ⟨dts, tys, vars, asserts, steps, refused⟩
        (unrollOne L T P v senv (.breaks g) ((steps.getLast?.map (·.after)).getD S0') (steps.flatMap (·.shows))
          ys.length tys.length (some k)).2.1], Holds M a) a (by simpa [cubeAsk, cubePrefix, TypedScript.script] using ha))
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact hA a (hBa ▸ List.mem_append_left _ ha)
      · exact hgoal
    · exact Term.not_holds_of_falsy _ hfal hgoal
  | @dead ps k hk hd =>
    obtain ⟨he, hinit, h0, hasks⟩ := hd
    intro hx
    have hne : ps ≠ [] := by rintro rfl; cases hk
    have hxk : x.pick = k := by
      have h1 := congrArg List.getLast? hx
      rw [List.getLast?_map, hk, List.getLast?_drop, List.getLast?_concat] at h1
      split at h1
      · simp at h1
      · simpa using h1
    have hW := within_runIn chk he senv (fun inp hm => (hasks inp hm).imp fun _ h => h.1) hinit h0 ys hshYs.valid hinYs
    have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
    have hsupp := Step.run_supp T he chk.reach _ Step.init_inv (Step.init_supp he) ys hshYs.valid
    have hkeys := run_keys T _ (Step.init_keys T hord chk.idle) ys
    obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 (inputVals_isSome hinX.1)
    rcases covered chk senv hkeys hW x hivs with ⟨inp, hmem, hc, M, hM, hsel, hS, hxd, hcase⟩ | h
    · have hpk : inp.pick = k := (SymInput.pick_of_decode hxd).trans hxk
      obtain ⟨a, ha, hun⟩ := hasks inp hmem
      have hinvs := run_inv T chk.reach _ Step.init_inv ys
      obtain ⟨hside, hheld, hcond, hrel⟩ := stepAsk_step chk senv ha hS hinvs hsupp hkeys
        (Tazuna.Ir.run_invariants T _ ys hinit) hxd hcase (.inr hinX.2)
      have hbrk := breakT_holds (command?_of_decode hxd) hrel hf hg
      have hnone : ∀ goal, Unsat L (a.ask goal) → ¬ Holds M goal := fun goal hu =>
        stepAsk_goal chk senv ha hS hinvs hsupp hkeys hxd hcase hside hheld hcond
          (hu.noModel_at (stepAsk_tys L T P v senv ha _) (stepAsk_dts L T P v senv ha _)
            (stepAsk_vars L T P v senv ha _) M (fun n h => varSorted_of_sorted (hM n h)) hsel)
      rcases hun hpk with hu | hu | hf0
      · exact hnone _ hu hbrk
      · exact hnone _ hu (breakAnyT_holds hbrk)
      · cases hk : (breakT g inp a.t.out).const? with
        | none => rw [hk] at hf0; cases hf0
        | some w =>
          rw [hk] at hf0
          simp only [Option.map_some, Option.some.injEq] at hf0
          simp only [Holds, Term.const?_denote M _ hk, hf0] at hbrk
          cases hbrk
    · exact h.1 f hf
  | @split ps hp _ ih =>
    intro hx
    have hj : 0 < d - ps.length := by omega
    have hk : ((ys ++ [x])[d - ps.length - 1]'(by omega)).pick < pickCount v := Input.pick_lt _
    refine ih _ hk ?_
    rw [List.length_cons, show d - (ps.length + 1) = d - ps.length - 1 by omega,
      List.drop_eq_getElem_cons (by omega), List.map_cons, show d - ps.length - 1 + 1 = d - ps.length by omega, hx]


/-- search's "unsettled within k steps" (Search.unsettled): where its break cubes cover every depth from 1 to `k` with
no model, no run from the initial state of at most `k` inputs within the slots, on valid inputs, whose steps before
the last fault nowhere, faults at its last step by a fault the target covers: `noModel_breaks` at the run's length. -/
theorem noModel_breaks_upto (chk : Checked P E T v) (senv : ServiceEnv L v (shapes v)) (hL : SortedLayout L)
    {g : FaultTarget} {k : Nat} (hc : ∀ d, 1 ≤ d → d ≤ k → BreakCover (T := T) (P := P) senv g d [])
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 ≤ k)
    (hin : RunIn L T P v chk.callerData (Step.State.init v) (ys ++ [x]))
    (hshown : Step.ShownRun T [] (Step.State.init v) (ys ++ [x]))
    (hno : Step.TakenRun T (Step.State.init v) ys) {f : Fault}
    (hf : (step T v (run T v (Step.State.init v) ys).1 x).outcome = .fault f) : g.covers f = false :=
  noModel_breaks chk senv hL (hc (ys.length + 1) (by omega) hlen) rfl hin hshown hno hf

end

end Tazuna.Smt
