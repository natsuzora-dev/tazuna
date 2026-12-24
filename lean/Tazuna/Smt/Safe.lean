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

/-- What prove shows of the step it asks about holds of every step of the kind: a response needs a request pending, so where
the layout holds none, where prove asks about none, no response is in the scope. -/
theorem safe_of_inputs (senv : ServiceEnv L v lf) {A C : State v → Input v → Prop} {k : StepKind v} (hk : k.writes = true)
    (h : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.kind = k → inp.kind.Safe L.count L.written A C) :
    k.Safe L.count L.written A C := by
  intro s x hs hof
  have ask (slot : k.Slot senv.nT) (ha : StepCase.atFirst ⟨k, slot⟩ = true) : A s x → C s x :=
    h ⟨⟨k, slot⟩, stateWidth v⟩ (mem_proveInputs.2 ⟨⟨hk, rfl⟩, ha⟩) rfl s x hs hof
  cases k with
  | response k =>
    obtain ⟨to, a, fx, rfl, hf⟩ := hof
    have hp : 0 < s.pending.length := by
      cases hf' : s.pending.find? (·.id == to) with
      | none => rw [Step.front_none hf', hf'] at hf; cases hf
      | some p => exact List.length_pos_of_mem (List.mem_of_find?_eq_some hf')
    exact ask ⟨0, collD_count senv.hT ▸ Nat.lt_of_lt_of_le hp hs.within.slots⟩ rfl
  | query => cases hk
  | command | event | clock | timer => exact ask () rfl

section
variable [Runnable v]

def StaysWithin (S : Ty → Nat) (w : Written) (s : State v) (x : Input v) : Prop := Within S w (step v s x).state

def NoFault (g : FaultTarget) (s : State v) (x : Input v) : Prop :=
  ∀ f, g.covers f = true → (step v s x).outcome ≠ .halted (.fault f)

variable {S : Ty → Nat} {w : Written} {chk : Checked v} {senv : ServiceEnv L v lf} {coded : StateCoded L lf}

/-- A step is of a kind that can change the state, or it changes nothing. -/
theorem step_covered {s : State v} (hk : Step.Kept s) (x : Input v) :
    (∃ k : StepKind v, k.writes = true ∧ k.Of (s.front x) x) ∨
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) ∧ (step v s x).state = s ∧
        ((∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩) := by
  have idle {w} (h : step v s x = ⟨s, .halted (.notEnabled w), [], []⟩) :
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) ∧ (step v s x).state = s ∧
        ((∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩) :=
    ⟨by rw [h]; exact nofun, by rw [h], .inr ⟨w, h⟩⟩
  cases x with
  | command i c y => exact .inl ⟨.command i, rfl, c, y, rfl⟩
  | query i c y =>
    refine .inr ⟨query_no_fault s i c y, ?_, .inl ⟨i, c, y, rfl⟩⟩
    obtain ⟨_, -, h⟩ := Step.query_done s i c y
    rw [h]
  | response to a =>
    cases hf : s.pending.find? (·.id == to) with
    | none => exact .inr (idle (Step.step_unmatched fun p h => by rw [hf] at h; cases h))
    | some p =>
      obtain ⟨y, hy⟩ := hk.pending p (List.mem_of_find?_eq_some hf)
      obtain ⟨sh, hsh, fx, h⟩ := pendingOf_mem (shapes v) p.id y
      obtain ⟨k, rfl⟩ := List.get_of_mem hsh
      have hid : p.id = to := by simpa using List.find?_some hf
      exact .inl ⟨.response k, rfl, to, a, fx, rfl, by rw [(Step.front_find hf).1, ← hy, h, hid]⟩
  | event i y => exact .inl ⟨.event i, rfl, y, rfl⟩
  | clock d => exact .inl ⟨.clock, rfl, d, rfl⟩
  | timer t =>
    by_cases ht : (v.machines.get t.machine).timers.isSome = true
    · exact .inl ⟨.timer t.machine ht, rfl, t, rfl, rfl⟩
    · exact .inr (idle (Step.step_untimed s t (by simpa using ht)))

theorem noFault_of_kinds {g : FaultTarget} {A : State v → Input v → Prop} {s : State v}
    {x : Input v} (hq : ∀ k : StepKind v, k.writes = true → k.Of (s.front x) x → k.Safe S w A (NoFault g))
    (h : InScope S w s x) (hA : A s x) : NoFault g s x := by
  rcases step_covered h.kept x with ⟨k, hk, hof⟩ | ⟨hno, -⟩
  · exact hq k hk hof s x h hof hA
  · exact fun f _ => hno f

theorem stays_of_kinds (hq : ∀ k : StepKind v, k.writes = true → k.Safe S w (fun _ _ => True) (StaysWithin S w))
    {s : State v} {x : Input v} (h : InScope S w s x) : StaysWithin S w s x := by
  rcases step_covered h.kept x with ⟨k, hk, hof⟩ | ⟨-, hs, -⟩
  · exact hq k hk s x h hof trivial
  · unfold StaysWithin; rw [hs]; exact h.within

/-- An input within the written bounds is in the scope where every input of its type fits, or answers no request. -/
theorem inScope_or (chk : Checked v) (coded : StateCoded L lf) (hin : inputsFit L lf = true) {s : State v} (hk : Step.Kept s) (hW : Within L.count L.written s)
    {x : Input v} (hxb : L.written.input x = true) :
    InScope L.count L.written s x ∨ step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ :=
  (inputs_fit chk coded hin hk x hxb).imp_left fun h => ⟨hk, hW, hxb, h⟩

theorem run_within (chk : Checked v) (he : v.Equivariant) (coded : StateCoded L lf) (hin : inputsFit L lf = true)
    (hb : ∀ k : StepKind v, k.writes = true → k.Safe L.count L.written (fun _ _ => True) (StaysWithin L.count L.written)) :
    (xs : List (Input v)) → {s : State v} → Step.Kept s → Within L.count L.written s → Step.ValidRun s xs →
    (∀ y ∈ xs, L.written.input y = true) → Within L.count L.written (run v s xs).1
  | [], _, _, hW, _, _ => hW
  | x :: xs, _, hk, hW, ⟨hx, hxs⟩, hib =>
    run_within chk he coded hin hb xs (hk.step he hx)
      ((inScope_or chk coded hin hk hW (hib x List.mem_cons_self)).elim (stays_of_kinds hb) fun hu => by rw [hu]; exact hW)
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
