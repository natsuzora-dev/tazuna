import Tazuna.Smt.Reached

/-! What prove shows of a kind of step, said of steps alone: from every state a run can be in, within the scope, on
every input of the kind within it, the step does what is claimed. The questions' theorems prove such facts, and a
verdict reads nothing else of a question. -/

namespace Tazuna.Smt

open Tazuna.Ir

variable {T : Program} {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}

/-- A step prove speaks of: its state is one a run can be in, within the scope, and so is its input. -/
structure InScope (S : Ty → Nat) (w : Written) (s : State v) (x : Input v) : Prop where
  kept : Step.Kept s
  within : Within S w s
  written : w.input x = true
  fits : x.Fits S

/-- Every step of the kind in the scope that is as `A` says does what `C` says. -/
def _root_.Tazuna.Ir.StepKind.Safe (S : Ty → Nat) (w : Written) (k : StepKind v) (A C : State v → Input v → Prop) : Prop :=
  ∀ s x, InScope S w s x → k.Of (s.front x) x → A s x → C s x

theorem _root_.Tazuna.Ir.StepKind.Safe.only {S : Ty → Nat} {w : Written} {k : StepKind v} {A A' C : State v → Input v → Prop}
    (h : k.Safe S w A C) (hA : ∀ s x, A' s x → A s x) : k.Safe S w A' C :=
  fun s x hs hof ha => h s x hs hof (hA s x ha)

section
variable [Runnable v]

def StaysWithin (S : Ty → Nat) (w : Written) (s : State v) (x : Input v) : Prop := Within S w (step v s x).state

def NoFault (g : FaultTarget) (s : State v) (x : Input v) : Prop :=
  ∀ f, g.covers f = true → (step v s x).outcome ≠ .halted (.fault f)

variable {chk : Checked v} {senv : ServiceEnv L v lf} {coded : StateCoded L lf}

theorem step_covered (chk : Checked v) (senv : ServiceEnv L v lf) (coded : StateCoded L lf) {s : State v} {x : Input v}
    (h : InScope L.count L.written s x) :
    (∃ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Of (s.front x) x) ∨
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) ∧ (step v s x).state = s ∧
        ((∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩) := by
  rcases inputVals_of_fits chk coded h.kept h.fits with hv | hu
  case inr => exact .inr ⟨by rw [hu]; exact nofun, by rw [hu], .inr ⟨_, hu⟩⟩
  obtain ⟨_, hivs⟩ := Option.isSome_iff_exists.1 hv
  rcases covered_front chk senv (coded := coded) h.kept h.within x hivs with ⟨inp, hm, hof, -⟩ | ⟨h1, -, h2, h3⟩
  · exact .inl ⟨inp, hm, hof⟩
  · exact .inr ⟨h1, h2, h3⟩

theorem noFault_of_kinds (chk : Checked v) (senv : ServiceEnv L v lf) (coded : StateCoded L lf) {g : FaultTarget} {A : State v → Input v → Prop} {s : State v}
    {x : Input v} (hq : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Of (s.front x) x →
      inp.kind.Safe L.count L.written A (NoFault g))
    (h : InScope L.count L.written s x) (hA : A s x) : NoFault g s x := by
  rcases step_covered chk senv coded h with ⟨inp, hm, hof⟩ | ⟨hno, -⟩
  · exact hq inp hm hof s x h hof hA
  · exact fun f _ => hno f

theorem stays_of_kinds (chk : Checked v) (senv : ServiceEnv L v lf) (coded : StateCoded L lf)
    (hq : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Safe L.count L.written (fun _ _ => True) (StaysWithin L.count L.written))
    {s : State v} {x : Input v} (h : InScope L.count L.written s x) : StaysWithin L.count L.written s x := by
  rcases step_covered chk senv coded h with ⟨inp, hm, hof⟩ | ⟨-, hs, -⟩
  · exact hq inp hm s x h hof trivial
  · unfold StaysWithin; rw [hs]; exact h.within

/-- An input within the written bounds is in the scope where every input of its type fits, or answers no request. -/
theorem inScope_or (chk : Checked v) (coded : StateCoded L lf) (hin : inputsFit L lf = true) {s : State v} (hk : Step.Kept s) (hW : Within L.count L.written s)
    {x : Input v} (hxb : L.written.input x = true) :
    InScope L.count L.written s x ∨ step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ :=
  (inputs_fit chk coded hin hk x hxb).imp_left fun h => ⟨hk, hW, hxb, h⟩

theorem run_within (chk : Checked v) (he : v.Equivariant) (senv : ServiceEnv L v lf) (coded : StateCoded L lf) (hin : inputsFit L lf = true)
    (hb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind.Safe L.count L.written (fun _ _ => True) (StaysWithin L.count L.written)) :
    (xs : List (Input v)) → {s : State v} → Step.Kept s → Within L.count L.written s → Step.ValidRun s xs →
    (∀ y ∈ xs, L.written.input y = true) → Within L.count L.written (run v s xs).1
  | [], _, _, hW, _, _ => hW
  | x :: xs, _, hk, hW, ⟨hx, hxs⟩, hib =>
    run_within chk he senv coded hin hb xs (hk.step he hx)
      ((inScope_or chk coded hin hk hW (hib x List.mem_cons_self)).elim (stays_of_kinds chk senv coded hb) fun hu => by rw [hu]; exact hW)
      hxs fun y hy => hib y (List.mem_cons_of_mem _ hy)

/-- What the kind's bound question, where unsatisfiable, shows. -/
theorem stays_of_bound {inp : SymInput lf senv.nT} (hm : inp ∈ proveInputs v lf senv.nT (stateWidth v))
    (hb : BoundObligation L v chk senv coded False inp) :
    inp.kind.Safe L.count L.written (fun _ _ => True) (StaysWithin L.count L.written) := by
  intro s x h hof _
  rcases inputVals_of_fits chk coded h.kept h.fits with hv | hu
  case inr => unfold StaysWithin; rw [hu]; exact h.within
  obtain ⟨_, hivs⟩ := Option.isSome_iff_exists.1 hv
  rcases reached_kind chk senv (coded := coded) h.kept h.within x hivs h.written with ⟨inp', hm', hof', M, r⟩ | ⟨-, -, hs, -⟩
  · cases proveInputs_unique hm hm' (hof.unique hof')
    have ha : stepAsk L v senv chk coded inp = _ := rfl
    obtain ⟨-, -, -, hrel⟩ := stepAsk_step chk senv ha r.state r.kept.below r.kept.keys r.kept.held r.input r.case r.bounded
      r.inBounds (.inl (r.ask ha (hb.resolve_right id)))
    have hW' := within_stepRel coded hrel (within_front h.within x)
    unfold StaysWithin
    rcases (Step.step_front s x).2.2.2 with he | ⟨-, he⟩
    · rw [← he]; exact hW'
    · rw [he]; exact h.within
  · unfold StaysWithin; rw [hs]; exact h.within

/-- What the kind's questions about the target, where unsatisfiable, show of the steps `A` that fit the bounds. -/
theorem noFault_of_questions {inp : SymInput lf senv.nT} (hm : inp ∈ proveInputs v lf senv.nT (stateWidth v)) {g : FaultTarget}
    {A : State v → Input v → Prop} (hq : ∀ s x, A s x → FaultObligation L v chk senv coded g (StepFits L v s x) inp) :
    inp.kind.Safe L.count L.written A (NoFault g) := by
  intro s x h hof hA f hf
  rcases inputVals_of_fits chk coded h.kept h.fits with hv | hu
  case inr => rw [hu]; exact nofun
  obtain ⟨_, hivs⟩ := Option.isSome_iff_exists.1 hv
  rcases covered_front chk senv (coded := coded) h.kept h.within x hivs with ⟨inp', hm', hof', hcov⟩ | ⟨hno, -⟩
  · cases proveInputs_unique hm hm' (hof.unique hof')
    exact kind_fault chk senv g f hf h.kept h.within.written x h.written inp (hq s x hA) hcov
  · exact hno f

end

end Tazuna.Smt
