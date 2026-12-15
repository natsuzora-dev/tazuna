import Tazuna.Smt.Boundary
import Tazuna.Smt.DeadlineStepThm
import Tazuna.Smt.Cube

namespace Tazuna.Smt

open Tazuna.Ir

/-- Where an encoding that prove or search builds has no terms: an input kind's step, a deadline's questions at an
input kind, or search's run of the scope's steps (at an input kind, or from the
initial state). -/
inductive GapAt (L : Layout) (v : ServiceV) (n : Nat) where
  | step (inp : SymInput L v (shapes v) n)
  | deadline (deadline : String) (inp : SymInput L v (shapes v) n)
  | run (inp : Option (SymInput L v (shapes v) n))

section
variable (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L P v (shapes v)) (coded : StateCoded L v)
  (steps : Nat)

/-- Every encoding of the service that prove and search build has terms: each input kind's step (prove's questions,
and search's dead kinds), each deadline's questions at each kind prove asks, and search's run of `steps` steps, which holds every shorter run (`Encodes.runAt`) and every cube of
one (`extendBase_gaps`, `breakAfter_gaps`). -/
structure Encodes : Prop where
  asks : ∀ inp ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L P v senv coded inp = .ok a
  deadlines : ∀ deadline ∈ v.deadlines, ∀ inp ∈ proveInputs (L := L) v (shapes v) senv.nT (stateWidth v), ∀ a,
    stepAsk L P v senv coded inp = .ok a → ∃ p, deadlineQuestions L senv deadline inp a = .ok p
  run : ∃ B, unrollBase L P v senv (List.replicate steps none) = .ok B ∧ B.gaps = []

def kindGaps (inp : SymInput L v (shapes v) senv.nT) : List (GapAt L v senv.nT × EncodeGap) :=
  match stepAsk L P v senv coded inp with
  | .error r => [(.step inp, r)]
  | .ok a =>
    if inp.atFirst then
      v.deadlines.filterMap fun deadline => match deadlineQuestions L senv deadline inp a with
        | .error r => some (.deadline deadline.name inp, r)
        | .ok _ => none
    else []

def runGaps : List (GapAt L v senv.nT × EncodeGap) :=
  match unrollBase L P v senv (List.replicate steps none) with
  | .error r => [(.run none, r)]
  | .ok B => B.gaps.map fun (inp, r) => (.run (some inp), r)

/-- The encodings of `Encodes` that have no terms, each with where it is: none exactly where `Encodes` holds
(`encodes_of_gaps`). -/
def gaps : List (GapAt L v senv.nT × EncodeGap) :=
  (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded) ++
    runGaps L P v senv steps

/-- Whether search's run of the service has no gaps, given that no input kind's step has one (`runGaps_nil`): a run's
step encodes an input kind's step as that kind's question does, from another state with its terms at other constants,
which leaves its gaps as they are (`encodeStep_like`), so it adds only the initial state, the selector's sort, each
kind's input checks and sorts, and the steps of queries, which ask no question. -/
def runFree : Bool :=
  (initState L v).isSome && (L.sort? .int).isSome && (PickKind.all v).all fun k =>
    (k.inputs (L := L) (shapes v) senv.nT true).all fun f =>
      ((f 0).validT L (.int 0)).isOk && ((f 0).wf L).isSome && (f 0).tys.all (L.sort? · |>.isSome) &&
        (k.writes || (encodeStep L P v senv (SymState.vars 0) (f 0)).isOk)

/-- `gaps`, without unrolling search's run where `runFree` shows it has no gaps (`gapsFast_eq`). -/
def gapsFast : List (GapAt L v senv.nT × EncodeGap) :=
  let ks := (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded)
  ks ++ if ks.isEmpty && runFree L P v senv then [] else runGaps L P v senv steps

theorem encodes_of_gaps (h : gaps L P v senv coded steps = []) : Encodes L P v senv coded steps := by
  simp only [gaps, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨hk, hr⟩ := h
  refine ⟨fun inp hinp => ?_, fun deadline hdeadline inp hinp a ha => ?_, ?_⟩
  · have := hk inp hinp
    unfold kindGaps at this
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · have := hk inp (proveInputs_sub hinp)
    unfold kindGaps at this
    rw [ha] at this
    simp only [(List.mem_filter.1 hinp).2, ite_true, List.filterMap_eq_nil_iff] at this
    have := this deadline hdeadline
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · unfold runGaps at hr
    split at hr
    · cases hr
    · exact ⟨_, by assumption, List.map_eq_nil_iff.1 hr⟩

end

def okOf {ε α : Type} (x : Except ε α) (h : ∃ a, x = .ok a) : {a // x = .ok a} :=
  match x, h with
  | .ok a, _ => ⟨a, rfl⟩
  | .error _, h => absurd h (by rintro ⟨_, ⟨⟩⟩)

section
variable {L : Layout} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L P v (shapes v)} {coded : StateCoded L v}
  {steps : Nat}

theorem unrollBase_prefix {fs1 fs2 : List (Option (PickKind v))} {B : UnrollBase L v senv.nT}
    (h : unrollBase L P v senv (fs1 ++ fs2) = .ok B) (hg : B.gaps = []) :
    ∃ B1, unrollBase L P v senv fs1 = .ok B1 ∧ B1.gaps = [] := by
  simp only [unrollBase] at h ⊢
  obtain ⟨B0, h0, h⟩ := bind_ok.1 h
  rw [h0]
  simp only [bind, Except.bind]
  simp only [extendBase] at h ⊢
  obtain ⟨vars, hvars, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [unrollSteps_append, UnrollPart.append, List.mapM_append] at hvars
  simp only [List.append_eq_nil_iff] at hg
  rw [unrollSteps_append] at hg
  simp only [UnrollPart.append, List.append_eq_nil_iff] at hg
  generalize e : (unrollSteps L P v senv B0.last (B0.steps.flatMap (·.shows)) B0.steps.length B0.tys.length fs1).tys.mapM
    (fun ty => need (lacks ty) (L.sort? ty)) = r at hvars
  cases r with
  | error _ => cases hvars
  | ok vs =>
    refine ⟨_, rfl, ?_⟩
    simp only [hg.1, hg.2.1, List.append_nil]

theorem Encodes.runAt (h : Encodes L P v senv coded steps) {d : Nat} (hd : d ≤ steps) :
    ∃ B, unrollBase L P v senv (List.replicate d none) = .ok B ∧ B.gaps = [] := by
  obtain ⟨B, hB, hg⟩ := h.run
  rw [show steps = d + (steps - d) by omega, ← List.replicate_append_replicate] at hB
  exact unrollBase_prefix hB hg

theorem Encodes.gaps_at (h : Encodes L P v senv coded steps) {d : Nat} (hd : d ≤ steps) {B : UnrollBase L v senv.nT}
    (hB : unrollBase L P v senv (List.replicate d none) = .ok B) : B.gaps = [] := by
  obtain ⟨B', hB', hg⟩ := h.runAt hd
  rw [hB] at hB'
  cases hB'
  exact hg

end

section
variable {L : Layout} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L P v (shapes v)} {coded : StateCoded L v}
  {steps : Nat}

theorem mapM_need_ok {α : Type} {w : Ty → EncodeGap} {f : Ty → Option α} :
    (tys : List Ty) → (∀ t ∈ tys, (f t).isSome) → ∃ xs, tys.mapM (fun t => need (w t) (f t)) = .ok xs
  | [], _ => ⟨[], rfl⟩
  | t :: tys, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h t List.mem_cons_self)
    obtain ⟨xs, hxs⟩ := mapM_need_ok (w := w) tys fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨x :: xs, ?_⟩
    rw [List.mapM_cons, hxs, hx]
    rfl

/-- Every input kind's step of a run, from any state with its terms at any constants, has terms. -/
private abbrev KindsOk (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L P v (shapes v)) : Prop :=
  ∀ k ∈ PickKind.all v, ∀ f ∈ k.inputs (L := L) (shapes v) senv.nT true, ∀ b S, ∀ goal shown sel,
    (∃ y, unrollKind L P v senv goal S shown sel (f b) = .ok y) ∧ ∀ t ∈ (f b).tys, (L.sort? t).isSome

theorem unrollOne_free (hk : KindsOk L P v senv) (hi : (L.sort? .int).isSome) {goal : StepGoal L v senv.nT}
    (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat) (p : Option (PickKind v)) :
    (unrollOne L P v senv goal S shown i b p).gaps = [] ∧
      ∀ t ∈ (unrollOne L P v senv goal S shown i b p).tys, (L.sort? t).isSome := by
  have mem : ∀ inp ∈ (placeKinds (unrollKinds (L := L) v (shapes v) senv.nT (i != 0)) (b + 1)).1,
      ∃ k ∈ PickKind.all v, ∃ f ∈ k.inputs (L := L) (shapes v) senv.nT true, ∃ b', inp = f b' := by
    intro inp hinp
    obtain ⟨q, hq, b', rfl⟩ := mem_placeKinds _ _ inp hinp
    obtain ⟨k, hk, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
    exact ⟨k, hk, f, PickKind.inputs_mono hf, b', rfl⟩
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [unrollOne]
    rw [List.filterMap_eq_nil_iff]
    intro r hr
    obtain ⟨inp, hinp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨k, hkm, f, hf, b', rfl⟩ := mem inp (List.mem_filter.1 hinp).1
    obtain ⟨y, hy⟩ := (hk k hkm f hf b' S goal shown (.var b)).1
    rw [hy]
  · simp only [unrollOne, List.mem_append, List.mem_singleton, List.mem_flatMap] at ht
    rcases ht with rfl | ⟨inp, hinp, ht⟩
    · exact hi
    · obtain ⟨k, hkm, f, hf, b', rfl⟩ := mem inp hinp
      exact (hk k hkm f hf b' S .taken [] (.var 0)).2 t ht

theorem unrollSteps_free (hk : KindsOk L P v senv) (hi : (L.sort? .int).isSome) :
    (fs : List (Option (PickKind v))) → (S : SymState L v (shapes v)) → (shown : List (Term .bool × Term (L.sort .id))) →
    (i b : Nat) → (unrollSteps L P v senv S shown i b fs).gaps = [] ∧
      ∀ t ∈ (unrollSteps L P v senv S shown i b fs).tys, (L.sort? t).isSome
  | [], _, _, _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | p :: fs, S, shown, i, b => by
    have h1 := unrollOne_free hk hi (goal := .taken) S shown i b p
    have h2 := unrollSteps_free hk hi fs (unrollOne L P v senv .taken S shown i b p).step.after
      (shown ++ (unrollOne L P v senv .taken S shown i b p).step.shows) (i + 1)
      (unrollOne L P v senv .taken S shown i b p).next
    simp only [unrollSteps, List.append_eq_nil_iff, List.mem_append]
    exact ⟨⟨h1.1, h2.1⟩, fun t ht => ht.elim (h1.2 t) (h2.2 t)⟩

theorem runGaps_nil (hk : (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded) = [])
    (hr : runFree L P v senv = true) : runGaps L P v senv steps = [] := by
  simp only [runFree, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨⟨hinit, hi⟩, hr⟩ := hr
  have hks : KindsOk L P v senv := by
    intro k hkm f hf b S goal shown sel
    obtain ⟨⟨⟨hv, hw⟩, htys⟩, he⟩ := hr k hkm f hf
    have hs := PickKind.inputs_same hf 0 b
    have hstep : ∃ t, encodeStep L P v senv S (f b) = .ok t := by
      rcases hwr : k.writes with _ | _
      · rw [hwr, Bool.false_or] at he
        obtain ⟨t, ht⟩ : ∃ t, encodeStep L P v senv (SymState.vars 0) (f 0) = .ok t := by
          revert he; cases encodeStep L P v senv (SymState.vars 0) (f 0) <;> simp [Except.isOk, Except.toBool]
        obtain ⟨t', ht', -⟩ := fwd_ok_of (encodeStep_like P senv (S' := S) hs) ht
        exact ⟨t', ht'⟩
      · have hin : f (stateWidth v) ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v) :=
          List.mem_flatMap.2 ⟨k, List.mem_filter.2 ⟨hkm, hwr⟩, List.mem_map.2 ⟨f, hf, rfl⟩⟩
        have hg := List.flatMap_eq_nil_iff.1 hk _ hin
        unfold kindGaps at hg
        split at hg
        · cases hg
        · rename_i a ha
          obtain ⟨t, ht, -⟩ := bind_ok.1 ha
          obtain ⟨t', ht', -⟩ := fwd_ok_of (encodeStep_like P senv (S' := S) (PickKind.inputs_same hf _ b)) ht
          exact ⟨t', ht'⟩
    obtain ⟨t, ht⟩ := hstep
    obtain ⟨c, hc⟩ : ∃ c, (f 0).validT L (.int 0) = .ok c := by
      revert hv; cases (f 0).validT L (.int 0) <;> simp [Except.isOk, Except.toBool]
    obtain ⟨c', hc'⟩ := validT_like hs _ S.fresh hc
    obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.1 (wf_like hs hw)
    refine ⟨?_, fun t' ht' => ?_⟩
    · unfold unrollKind
      rw [ht, hc']
      simp only [need, hw']
      exact ⟨_, rfl⟩
    · rw [← SymInput.tys_same hs] at ht'
      exact htys t' ht'
  obtain ⟨S0, hS0⟩ := Option.isSome_iff_exists.1 hinit
  have hf := unrollSteps_free hks hi (List.replicate steps none) S0 [] 0 0
  obtain ⟨vars, hvars⟩ := mapM_need_ok (w := lacks) _ hf.2
  have h0 : initBase L P v senv = .ok ⟨senv.datatypes, [], [], [], [], [], S0⟩ := by
    simp only [initBase, hS0]; rfl
  unfold runGaps unrollBase
  rw [h0]
  simp only [bind, Except.bind, extendBase, List.flatMap_nil, List.length_nil]
  rw [hvars]
  simp [hf.1, pure, Except.pure]

theorem gapsFast_eq : gapsFast L P v senv coded steps = gaps L P v senv coded steps := by
  unfold gapsFast gaps
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    rw [runGaps_nil h.1 h.2]
  · rfl

end

end Tazuna.Smt
