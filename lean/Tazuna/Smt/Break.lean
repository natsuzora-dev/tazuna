import Tazuna.Smt.Cube

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

def breakT {L : Layout} (g : FaultTarget) (inp : SymInput L v lf n) (out : StepOut L v lf inp.stepKind) : Term .bool :=
  anyT (((out.targets inp.command?).filter (· == g)).map (out.breaks inp.command?))

theorem breakT_holds [Runnable v] {M : SolverModel} {L : Layout} {s : State v}
    {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {x : Input v} {f : Fault} {g : FaultTarget}
    (hcmd : ∀ i c y, x = .command i c y → inp.command? = some (v.commands.get i).name)
    (hrel : out.Rel M L lf s x (step v s x)) (ho : (step v s x).outcome = .halted (.fault f))
    (hg : g.covers f = true) :
    Holds M (breakT g inp out) := by
  obtain ⟨g', hg', hm', hb⟩ := rel_faults hcmd hrel ho g (List.contains_iff_mem.1 hg)
  exact (holds_anyT _).2 ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hg', by simp [hm']⟩), hb⟩

def breakAnyT {L : Layout} (inp : SymInput L v lf n) (out : StepOut L v lf inp.stepKind) : Term .bool :=
  anyT ((out.targets inp.command?).map (out.breaks inp.command?))

theorem breakAnyT_holds {L : Layout} {M : SolverModel} {g : FaultTarget} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    (h : Holds M (breakT g inp out)) : Holds M (breakAnyT inp out) := by
  obtain ⟨t, ht, hh⟩ := (holds_anyT _).1 h
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 ht
  exact (holds_anyT _).2 ⟨_, List.mem_map_of_mem (List.mem_filter.1 hg').1, hh⟩

end

def StepGoal.breaks {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (g : FaultTarget) : StepGoal L v lf n := fun _ inp out => breakT g inp out

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)

def breakAfter (B : UnrollBase L v lf senv.nT) (k : PickKind v) (g : FaultTarget) : StepPart L v lf senv.nT :=
  unrollOne L P v senv (.breaks g) B.last (B.steps.flatMap (·.shows)) B.steps.length B.tys.length (some k)

end

def breakGoal {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (Bj B : UnrollBase L v lf n) (brk : List (Term .bool)) : Term .bool :=
  andT (allT (B.asserts.drop Bj.asserts.length)) (allT brk)

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

def BreakLeaf {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) (g : FaultTarget) (d : Nat) (ps : List (PickKind v)) : Prop :=
  ∃ k Bj Bd B, ps.getLast? = some k ∧ unrollBase L P v senv (List.replicate (d - ps.length) none) = .ok Bj ∧
    unrollBase L P v senv (List.replicate d none) = .ok Bd ∧
    extendBase L P v senv Bj (ps.dropLast.map some) = .ok B ∧ B.gaps = [] ∧
    (breakAfter L P v senv B k g).gaps = [] ∧
    (Unsat L (layoutTable v) (cubeAsk Bj Bd (breakGoal Bj B (breakAfter L P v senv B k g).asserts)) ∨
      (breakGoal Bj B (breakAfter L P v senv B k g).asserts).isFalse = true)

def BreakDead {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) (coded : StateCoded L v) (g : FaultTarget) (k : PickKind v) : Prop :=
  v.Equivariant ∧ Step.invariants (Step.State.init v) = [] ∧ initFits L v = true ∧
    ∀ inp ∈ stepInputs v lf senv.nT (stateWidth v), ∃ a, stepAsk L P v senv coded inp = .ok a ∧
      (inp.kind = k → Unsat L (layoutTable v) (a.ask (breakT g inp a.t.out)) ∨ Unsat L (layoutTable v) (a.ask (breakAnyT inp a.t.out)) ∨
        (breakT g inp a.t.out).isFalse = true)

abbrev BreakCover {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) (coded : StateCoded L v) (g : FaultTarget) (d : Nat) : List
    (PickKind v) → Prop :=
  Cover v d (BreakLeaf (P := P) senv g d) (BreakDead (P := P) senv coded g)

theorem shownRun_last [Runnable v] {x : Input v} : (ys : List (Input v)) → (seen : List IdV) → (s : State v) →
    Step.ShownRun seen s (ys ++ [x]) →
    Step.ShownRun seen s ys ∧ x.Shown (runSeen v seen s ys) (run v s ys).1
  | [], _, _, h => ⟨trivial, by simpa [runSeen, run] using h.1⟩
  | _ :: ys, _, _, ⟨h1, h2⟩ => by
    have ih := shownRun_last ys _ _ h2
    exact ⟨⟨h1, ih.1⟩, by simpa [runSeen, run] using ih.2⟩

theorem unrollBase_tys_succ {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) {fs : List (Option (PickKind v))} {B Bd : UnrollBase L v lf senv.nT}
    (hB : unrollBase L P v senv fs = .ok B) (hBd : unrollBase L P v senv (List.replicate (fs.length + 1) none) = .ok Bd)
    (goal : StepGoal L v lf senv.nT) (S : SymState L v) (shown : List (Term .bool × Term (L.sort .id))) (p : Option (PickKind v)) :
    Bd.tys = B.tys ++ (unrollOne L P v senv goal S shown fs.length B.tys.length p).tys := by
  simp only [unrollBase] at hB hBd
  obtain ⟨B0, h0, hB⟩ := bind_ok.1 hB
  obtain ⟨B0', h0', hBd⟩ := bind_ok.1 hBd
  rw [h0] at h0'
  cases h0'
  obtain ⟨-, -, ht0, -, -, hs0, -⟩ := initBase_ok L P v senv h0
  simp only [extendBase, ht0, hs0, List.flatMap_nil, List.length_nil, List.nil_append] at hB hBd
  obtain ⟨_, -, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  obtain ⟨_, -, hBd⟩ := bind_ok.1 hBd
  cases pure_ok.1 hBd
  dsimp only
  rw [unrollSteps_tys (List.replicate (fs.length + 1) none) (fs ++ [none]) (by simp) B0.last B0.last [] [] 0 0,
    unrollSteps_append]
  simp only [UnrollPart.append, Nat.zero_add, unrollSteps, List.append_nil]
  exact congrArg _ (unrollOne_tys (P := P) (senv := senv) .taken goal _ S _ shown fs.length _ none p).1

theorem noModel_breaks {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L v}
    (hL : SortedLayout L (layoutTable v))
    {g : FaultTarget} {d : Nat} (hc : BreakCover (P := P) senv coded g d [])
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 = d)
    (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (hshown : Step.ShownRun [] (Step.State.init v) (ys ++ [x]))
    (hno : Step.TakenRun (Step.State.init v) ys) {f : Fault}
    (hf : (step v (run v (Step.State.init v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false := by
  have hxl : (ys ++ [x]).length = d := by simp [hlen]
  obtain ⟨hinYs, hinX⟩ := eachStep_last ys _ hin
  obtain ⟨hshYs, hshX⟩ := shownRun_last ys _ _ hshown
  refine Bool.eq_false_iff.2 fun hg => ?_
  suffices h : ∀ ps, BreakCover (P := P) senv coded g d ps →
      ((ys ++ [x]).drop (d - ps.length)).map (·.kind) = ps → False from
    h [] hc (by simp; omega)
  intro ps hcov
  induction hcov with
  | @leaf ps hp hl =>
    obtain ⟨k, Bj, Bd, B, hk, hBj, hBd, hB, hnr, hnr', hun⟩ := hl
    intro hx
    have hne : ps ≠ [] := by rintro rfl; cases hk
    have hp1 : 1 ≤ ps.length := List.length_pos_iff.2 hne
    have hsplit : (ys.drop (d - ps.length)).map (·.kind) = ps.dropLast ∧ x.kind = k := by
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
    have hBc : unrollBase L P v senv (List.replicate (d - ps.length) none ++ ps.dropLast.map some) = .ok B :=
      extendBase_ok hBj hB
    have hpk : PicksFit (List.replicate (d - ps.length) none ++ ps.dropLast.map some) ys := by
      rw [hfs]
      refine picksFit_cube rfl ?_
      rw [List.length_dropLast, show ys.length - (ps.length - 1) = d - ps.length by omega]
      exact hsplit.1
    have hflen : (List.replicate (d - ps.length) none ++ ps.dropLast.map some).length = ys.length := by
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_dropLast]; omega
    have htys := unrollBase_tys_succ senv hBc (by rw [hflen, hlen]; exact hBd) (.breaks g)
      B.last (B.steps.flatMap (·.shows)) (some k)
    simp only [unrollBase] at hBc
    obtain ⟨B0, h0, hBc⟩ := bind_ok.1 hBc
    obtain ⟨hS0, -, ht0, hv0, ha0, hs0, hr0⟩ := initBase_ok L P v senv h0
    simp only [extendBase, ht0, hv0, ha0, hs0, hr0, List.flatMap_nil, List.length_nil, List.nil_append] at hBc
    rcases hr : unrollSteps L P v senv B0.last [] 0 0 (List.replicate (d - ps.length) none ++ ps.dropLast.map some) with
      ⟨tys, asserts, steps, gaps, last⟩
    rw [hr] at hBc
    obtain ⟨vars, hvars, hBc⟩ := bind_ok.1 hBc
    cases pure_ok.1 hBc
    simp only [breakAfter] at hnr' hun
    dsimp only at htys hnr hnr' hun
    have hc := chk.callerStructureFree
    let M := coverModel L (layoutTable v) (runVals L v lf hc senv.nT 0 0 ys ++
      stepVals L v lf hc senv.nT ys.length tys.length x)
    have hv := unrollSteps_vals chk senv ys _ hflen B0.last [] 0 0
    rw [hr] at hv
    dsimp only at hv
    have hvl : (runVals L v lf hc senv.nT 0 0 ys).length = tys.length := (forall2_length hv.1).symm
    have hsl : steps.length = ys.length := by
      have := unrollSteps_length (L := L) (P := P) (senv := senv) B0.last [] 0 0
        (List.replicate (d - ps.length) none ++ ps.dropLast.map some)
      rw [hr] at this; simp at this; omega
    rw [hflen] at htys
    have hsrtBd : ∀ t ∈ Bd.tys, (L.sort? t).isSome = true :=
      (mapM_isSome_iff _ _).1 (by rw [unrollBase_vars L P v senv hBd]; rfl)
    have hsrt : ∀ t ∈ tys, (L.sort? t).isSome = true := fun t ht => hsrtBd t (by rw [htys]; exact List.mem_append_left _ ht)
    have hfits : RunFits L P v hc [] (Step.State.init v) ys := runFits_shown L P v hc [] _ ys hinYs hshYs hno
    have hcov := unrollSteps_covers (M := M) chk senv hL ys _ hpk B0.last [] 0 0 (init_rel hS0)
      Step.init_inv (fun _ => rfl) IdsExact.nil (by rw [hr]; exact hsrt) (by rw [hr]; exact hnr) hfits fun q h => by
        rw [Nat.zero_add]
        exact coverModel_vars (by rw [List.getElem?_append_left h]; exact List.getElem?_eq_getElem h)
    rw [hr] at hcov
    dsimp only at hcov
    obtain ⟨hA, -, hRend, hsEnd⟩ := hcov
    rw [List.nil_append] at hsEnd
    rw [hsl] at hnr' hun
    have hsrtB : ∀ t ∈ (unrollOne L P v senv (.breaks g) last
        (steps.flatMap (·.shows)) ys.length tys.length (some k)).tys, (L.sort? t).isSome = true := by
      intro t ht
      exact hsrtBd t (by rw [htys]; exact List.mem_append_right _ ht)
    have hbrk := unrollOne_covers chk senv hL (.breaks g) last
      (steps.flatMap (·.shows)) ys.length tys.length (some k) hRend (run_inv chk.sites chk.reach _ Step.init_inv ys)
      (fun h => by rw [List.length_eq_zero_iff.1 h]; rfl) hsEnd (by exact hsrtB) (by exact hnr') hinX.1 hinX.2.1 hinX.2.2 hshX
      (fun _ => by rw [hf]; intro h; cases h) (fun _ _ hdec _ hrel => breakT_holds (command?_of_decode hdec) hrel hf hg)
      (by simp [hsplit.2]) fun q h => coverModel_vars (by
        rw [List.getElem?_append_right (by omega), show tys.length + q - (runVals L v lf hc senv.nT 0 0 ys).length = q
          by omega]
        exact List.getElem?_eq_getElem h)
    have hvb := (unrollOne_vals chk senv (.breaks g) last
      (steps.flatMap (·.shows)) ys.length tys.length (some k) x)
    have hall : Forall2 (SortedIf L T) Bd.tys (runVals L v lf hc senv.nT 0 0 ys ++ stepVals L v lf hc senv.nT ys.length tys.length x) := by
      rw [htys]; exact forall2_append hv.1 hvb.1
    have hStructureFree : ∀ t ∈ Bd.tys, t.isStructureFree T = true := fun t ht => by
      rw [htys] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hv.2 t ht
      · exact hvb.2 t ht
    have hwi := unrollBase_within hBd
    have hsorted := forall2_sorted_of hall fun t ht => by
      obtain ⟨w, hw⟩ := sorted_exists (unrollBase_dts L P v senv hBd) t (hsrtBd t ht)
        (Ty.isStructureFree_push _ t (hwi t ht) (hStructureFree t ht))
      exact ⟨w, (Sorted_push (pendingDecl v) t (hwi t ht) w).1 hw⟩
    have hM : ∀ n (h : n < Bd.tys.length), VarSorted L (layoutTable v) Bd.tys[n] (M.vars n) :=
      fun n h => varSorted_of_sorted ((Sorted_push (pendingDecl v) _ (hwi _ (List.getElem_mem h)) _).2
        (forall2_sorted_vars (forall2_imp (fun _ _ h => h.1) hsorted) n h))
    have hS : LayoutSorted L (layoutTable v) Bd.tys M :=
      layoutSorted_coverModel (forall2_imp_mem (fun t ht w _ h => inTypeSort_push (pendingDecl v) (hwi t ht) h.2) hsorted)
        (fun t ht => Ty.isStructureFree_push _ t (hwi t ht) (hStructureFree t ht))
    have hgoal : Holds M (breakGoal Bj ⟨B0.datatypes, tys, vars, asserts, steps, gaps, last⟩
        (unrollOne L P v senv (.breaks g) last (steps.flatMap (·.shows))
          ys.length tys.length (some k)).asserts) := by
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
        (unrollBase_dts L P v senv hBd) (unrollBase_vars L P v senv hBd) M hM hS
      refine hna ((?_ : ∀ a ∈ Bj.asserts ++ [breakGoal Bj ⟨B0.datatypes, tys, vars, asserts, steps, gaps, last⟩
        (unrollOne L P v senv (.breaks g) last (steps.flatMap (·.shows))
          ys.length tys.length (some k)).asserts], Holds M a) a (by simpa [cubeAsk, cubePrefix, TypedScript.script] using ha))
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact hA a (hBa ▸ List.mem_append_left _ ha)
      · exact hgoal
    · exact Term.not_holds_of_isFalse M hfal hgoal
  | @dead ps k hk hd =>
    obtain ⟨he, hinit, h0, hasks⟩ := hd
    intro hx
    have hne : ps ≠ [] := by rintro rfl; cases hk
    have hxk : x.kind = k := by
      have h1 := congrArg List.getLast? hx
      rw [List.getLast?_map, hk, List.getLast?_drop, List.getLast?_concat] at h1
      split at h1
      · simp at h1
      · simpa using h1
    have hW := within_runIn chk he senv (fun inp hm => (hasks inp hm).imp fun _ h => h.1) hinit h0 ys hshYs.valid hinYs
    have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
    have hsupp := Step.run_supp he chk.sites chk.reach _ Step.init_inv (Step.init_supp he) ys hshYs.valid
    have hkeys := run_keys _ (Step.init_keys hord chk.idle) ys
    obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 (inputVals_isSome hinX.1)
    rcases covered chk senv hkeys hW x hivs with ⟨inp, hmem, hc, M, hM, hsel, hS, hxd, hcase, -⟩ | h
    · simp only [List.append_nil] at hM hsel
      have hpk : inp.kind = k := (SymInput.kind_of_decode hxd).trans hxk
      obtain ⟨a, ha, hun⟩ := hasks inp hmem
      have hinvs := run_inv chk.sites chk.reach _ Step.init_inv ys
      obtain ⟨hside, hheld, hcond, hrel⟩ := stepAsk_step chk senv ha hS hinvs hsupp hkeys
        (Tazuna.Ir.run_invariants _ ys hinit) hxd hcase hW.2 hinX.2.1 (.inr hinX.2.2)
      have hbrk := breakT_holds (command?_of_decode hxd) hrel hf hg
      have hnone : ∀ goal, Unsat L (layoutTable v) (a.ask goal) → ¬ Holds M goal := fun goal hu =>
        stepAsk_goal chk senv ha hS hsupp hkeys hxd hcase hW.2 hinX.2.1 hside hheld hcond
          (hu.noModel_at ((stepAsk_ok ha).tys) ((stepAsk_ok ha).dts)
            ((stepAsk_ok ha).vars) M (fun n h => varSorted_of_sorted (hM n h)) hsel)
      rcases hun hpk with hu | hu | hf0
      · exact hnone _ hu hbrk
      · exact hnone _ hu (breakAnyT_holds hbrk)
      · exact Term.not_holds_of_isFalse M hf0 hbrk
    · exact h.1 f hf
  | @split ps hp _ ih =>
    intro hx
    have hj : 0 < d - ps.length := by omega
    refine ih ((ys ++ [x])[d - ps.length - 1]'(by omega)).kind ?_
    rw [List.length_cons, show d - (ps.length + 1) = d - ps.length - 1 by omega,
      List.drop_eq_getElem_cons (by omega), List.map_cons, show d - ps.length - 1 + 1 = d - ps.length by omega, hx]


theorem noModel_breaks_upto {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L v}
    (hL : SortedLayout L (layoutTable v))
    {g : FaultTarget} {k : Nat} (hc : ∀ d, 1 ≤ d → d ≤ k → BreakCover (P := P) senv coded g d [])
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 ≤ k)
    (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (hshown : Step.ShownRun [] (Step.State.init v) (ys ++ [x]))
    (hno : Step.TakenRun (Step.State.init v) ys) {f : Fault}
    (hf : (step v (run v (Step.State.init v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false :=
  noModel_breaks chk senv hL (hc (ys.length + 1) (by omega) hlen) rfl hin hshown hno hf

end

end Tazuna.Smt
