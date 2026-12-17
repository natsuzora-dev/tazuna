import Tazuna.Smt.Unroll
import Tazuna.Smt.StepLike

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}

theorem SymInput.tys_same {n : Nat} {inp inp' : SymInput L v lf n}
    (hs : inp.Same inp') : inp.tys = inp'.tys := by
  cases inp <;> cases inp' <;> simp only [SymInput.Same] at hs
  case response.response => obtain ⟨rfl, rfl⟩ := hs; rfl
  case clock.clock => rfl
  all_goals subst hs; rfl

theorem PickKind.inputs_same {n : Nat} {r : Bool} {k : PickKind v}
    {f : Nat → SymInput L v lf n} (hf : f ∈ k.inputs lf n r) (b b' : Nat) : (f b).Same (f b') := by
  cases k <;> simp only [PickKind.inputs, List.mem_singleton] at hf
  case response =>
    split at hf
    · obtain ⟨_, -, hf⟩ := List.mem_flatMap.1 hf
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨rfl, rfl⟩
    · cases hf
  case timer =>
    split at hf
    · rw [List.mem_singleton] at hf; subst hf; exact rfl
    · cases hf
  all_goals subst hf; first | exact rfl | trivial

theorem PickKind.inputs_mono {n : Nat} {r : Bool} {k : PickKind v}
    {f : Nat → SymInput L v lf n} (hf : f ∈ k.inputs lf n r) : f ∈ k.inputs lf n true := by
  cases k <;> simp only [PickKind.inputs] at hf ⊢
  case response =>
    split at hf
    · simpa using hf
    · cases hf
  all_goals exact hf

theorem unrollKind_like {goal goal' : StepGoal L v lf senv.nT} {S S' : SymState L v}
    {shown shown' : List (Term .bool × Term (L.sort .id))} {sel sel' : Term .int}
    {inp : SymInput L v lf senv.nT} {x : KindPart L v lf senv.nT}
    (h : unrollKind L P v senv goal S shown sel inp = .ok x) :
    ∃ y, unrollKind L P v senv goal' S' shown' sel' inp = .ok y := by
  unfold unrollKind at h ⊢
  rcases ht : encodeStep L P v senv S inp with _ | t <;> rw [ht] at h
  · simp at h
  obtain ⟨t', ht', -⟩ := fwd_ok_of (encodeStep_like P senv (SymInput.same_refl inp)) ht
  rw [ht']
  exact ⟨_, rfl⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}

theorem unrollOne_gaps {goal goal' : StepGoal L v lf senv.nT} {S S' : SymState L v}
    {shown shown' : List (Term .bool × Term (L.sort .id))} {i b : Nat}
    {p : Option (PickKind v)} (h : (unrollOne L P v senv goal S shown i b none).gaps = []) :
    (unrollOne L P v senv goal' S' shown' i b p).gaps = [] := by
  simp only [unrollOne] at h ⊢
  rw [List.filterMap_eq_nil_iff] at h ⊢
  intro r hr
  obtain ⟨inp, hinp, rfl⟩ := List.mem_map.1 hr
  have hl := h _ (List.mem_map_of_mem (List.mem_filter.2 ⟨(List.mem_filter.1 hinp).1, rfl⟩))
  rcases hx : unrollKind L P v senv goal S shown (Term.var b) inp with x | x <;> rw [hx] at hl
  · cases hl
  obtain ⟨y, hy⟩ := unrollKind_like (goal' := goal') (shown' := shown') (sel' := Term.var b) hx
  rw [hy]

theorem unrollSteps_like : (fs : List (Option (PickKind v))) → (S S' : SymState L v) →
    (shown shown' : List (Term .bool × Term (L.sort .id))) → (i b : Nat) →
    (unrollSteps L P v senv S shown i b (List.replicate fs.length none)).gaps = [] →
    (unrollSteps L P v senv S' shown' i b fs).gaps = []
  | [], _, _, _, _, _, _, _ => rfl
  | p :: fs, S, S', shown, shown', i, b, h => by
    simp only [List.length_cons, List.replicate_succ, unrollSteps, List.append_eq_nil_iff] at h ⊢
    exact ⟨unrollOne_gaps (goal' := .taken) (shown' := shown') (p := p) h.1,
      unrollSteps_like fs _ _ _ (shown' ++ (unrollOne L P v senv .taken S' shown' i b p).step.shows) (i + 1) _ h.2⟩

end

end Tazuna.Smt
