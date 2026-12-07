import Tazuna.Smt.Boundary
import Tazuna.Smt.RespStepThm
import Tazuna.Smt.Cube

namespace Tazuna.Smt

open Tazuna.Ir

/-- Where an encoding that prove or search builds has no terms: an input kind's step, a response's questions at an
input kind, a commute place's questions, or search's run of the scope's steps (at an input kind, or from the
initial state). -/
inductive GapAt (L : Layout) (v : ServiceV) (n : Nat) where
  | step (inp : SymInput L v (shapes v) n)
  | response (resp : String) (inp : SymInput L v (shapes v) n)
  | commute (k1 k2 : OwnPlace L v.event)
  | run (inp : Option (SymInput L v (shapes v) n))

section
variable (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v)) (coded : StateCoded L v)
  (steps : Nat)

/-- Every encoding of the service that prove and search build has terms: each input kind's step (prove's questions,
and search's dead kinds), each response's questions at each kind prove asks, each commute place's questions that prove
asks, and search's run of `steps` steps, which holds every shorter run (`Encodes.runAt`). -/
structure Encodes : Prop where
  asks : ∀ inp ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L P v senv coded inp = .ok a
  resps : ∀ resp ∈ v.responses, ∀ inp ∈ proveInputs (L := L) v (shapes v) senv.nT (stateWidth v), ∀ a,
    stepAsk L P v senv coded inp = .ok a → ∃ p, respQuestions L senv resp inp a = .ok p
  commutes : ∀ k ∈ L.commutePlaces v.event, L.commuteAsk P v senv k.1 k.2 ≠ .none →
    ∃ p, commuteQuestions L P v senv coded k.1 k.2 = .ok p
  run : ∃ B, unrollBase L P v senv (List.replicate steps none) = .ok B ∧ B.gaps = []

def kindGaps (inp : SymInput L v (shapes v) senv.nT) : List (GapAt L v senv.nT × EncodeGap) :=
  match stepAsk L P v senv coded inp with
  | .error r => [(.step inp, r)]
  | .ok a =>
    if inp.atFirst then
      v.responses.filterMap fun resp => match respQuestions L senv resp inp a with
        | .error r => some (.response resp.name inp, r)
        | .ok _ => none
    else []

def pairGap (k : OwnPlace L v.event × OwnPlace L v.event) : Option (GapAt L v senv.nT × EncodeGap) :=
  if L.commuteAsk P v senv k.1 k.2 = .none then none
  else match commuteQuestions L P v senv coded k.1 k.2 with
    | .error r => some (.commute k.1 k.2, r)
    | .ok _ => none

def runGaps : List (GapAt L v senv.nT × EncodeGap) :=
  match unrollBase L P v senv (List.replicate steps none) with
  | .error r => [(.run none, r)]
  | .ok B => B.gaps.map fun (inp, r) => (.run (some inp), r)

/-- The encodings of `Encodes` that have no terms, each with where it is: none exactly where `Encodes` holds
(`encodes_of_gaps`). -/
def gaps : List (GapAt L v senv.nT × EncodeGap) :=
  (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded) ++
    (L.commutePlaces v.event).filterMap (pairGap L P v senv coded) ++ runGaps L P v senv steps

theorem encodes_of_gaps (h : gaps L P v senv coded steps = []) : Encodes L P v senv coded steps := by
  simp only [gaps, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at h
  obtain ⟨⟨hk, hp⟩, hr⟩ := h
  refine ⟨fun inp hinp => ?_, fun resp hresp inp hinp a ha => ?_, fun k hk' hn => ?_, ?_⟩
  · have := hk inp hinp
    unfold kindGaps at this
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · have := hk inp (proveInputs_sub hinp)
    unfold kindGaps at this
    rw [ha] at this
    simp only [(List.mem_filter.1 hinp).2, ite_true, List.filterMap_eq_nil_iff] at this
    have := this resp hresp
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · have := hp k hk'
    unfold pairGap at this
    simp only [hn, ↓reduceIte] at this
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · unfold runGaps at hr
    split at hr
    · cases hr
    · exact ⟨_, by assumption, List.map_eq_nil_iff.1 hr⟩

end

/-- The value of an encoding that `Encodes` shows has one. -/
def okOf {ε α : Type} (x : Except ε α) (h : ∃ a, x = .ok a) : {a // x = .ok a} :=
  match x, h with
  | .ok a, _ => ⟨a, rfl⟩
  | .error _, h => absurd h (by rintro ⟨_, ⟨⟩⟩)

section
variable {L : Layout} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)} {coded : StateCoded L v}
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

/-- Search's run of every length up to the scope's steps encodes with no gap where its longest does. -/
theorem Encodes.runAt (h : Encodes L P v senv coded steps) {d : Nat} (hd : d ≤ steps) :
    ∃ B, unrollBase L P v senv (List.replicate d none) = .ok B ∧ B.gaps = [] := by
  obtain ⟨B, hB, hg⟩ := h.run
  rw [show steps = d + (steps - d) by omega, ← List.replicate_append_replicate] at hB
  exact unrollBase_prefix hB hg

end

end Tazuna.Smt
