import Tazuna.Semantics.Sites

namespace Tazuna.Ir.Step

variable (T : List TypeDecl) {v : ServiceV}

/-- What a step's events and internal steps leave before the invariant check, or none when the step ends before
it: Invalid, rejected, a fault, a query, a refused clock line, a timer not due. -/
def settled (s : State v) (x : Input v) : Option (Acc v) :=
  (begins s x).bind fun a => (settle v.cascadeNat a).toOption

theorem step_of_begins {s : State v} {x : Input v} {a : Acc v} (h : begins s x = some a) :
    ∃ s0, step v s x = finish s0 (.ok a) := by
  simp only [begins] at h
  cases hb : begin s x with
  | done _ => simp [hb, Begun.acc] at h
  | cascade e =>
    cases e with
    | error f => simp [hb, Begun.acc, Except.toOption] at h
    | ok a' =>
      simp only [hb, Begun.acc, Except.toOption, Option.some.injEq] at h
      subst h
      exact ⟨haltState s x, by simp only [step, hb, Begun.finish_cascade]⟩

end Step

theorem step_settled {v : ServiceV} (s : State v) (x : Input v) {a : Step.Acc v}
    (h : Step.settled s x = some a) :
    step v s x = match Step.invariants a.state with
      | b :: bs => ⟨(step v s x).state, .halted (.fault (.invariant (b :: bs))), [], []⟩
      | [] => ⟨a.state, .accepted, a.events, a.out⟩ := by
  obtain ⟨a0, hb, hs⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s0, hstep⟩ := Step.step_of_begins hb
  cases hs' : Step.settle v.cascadeNat a0 with
  | error => simp [hs', Except.toOption] at hs
  | ok b =>
    simp only [hs', Except.toOption, Option.some.injEq] at hs
    subst hs
    rw [hstep]
    unfold Step.finish Step.ended
    simp only [bind, Except.bind, hs']
    cases Step.invariants b.state <;> rfl

theorem step_invariants {v : ServiceV} (s : State v) (x : Input v) (h : Step.invariants s = []) :
    Step.invariants (step v s x).state = [] := by
  refine Step.step_keeps (fun s => Step.invariants s = []) h h fun s0 r h0 _ => ?_
  unfold Step.finish Step.ended
  split
  · exact h0
  · split
    · exact h0
    · assumption

theorem run_invariants {v : ServiceV} : (s : State v) → (is : List (Input v)) →
    Step.invariants s = [] → Step.invariants (run v s is).1 = []
  | _, [], h => h
  | s, x :: is, h => run_invariants (step v s x).state is (step_invariants s x h)

end Tazuna.Ir

namespace Tazuna.Ir.Step

variable {v : ServiceV}

/-- Only the invariant check after a step's internal steps breaks with `.invariant`; a fault before it never does. -/
def _root_.Tazuna.Ir.Fault.isInvariant : Fault → Bool
  | .invariant _ => true
  | _ => false

theorem foldlM_error {α β : Type} {g : α → β → Except Fault α}
    (hg : ∀ a b f, g a b = .error f → f.isInvariant = false) :
    (l : List β) → (a : α) → {f : Fault} → l.foldlM g a = .error f → f.isInvariant = false
  | [], _, _, h => by cases h
  | b :: l, a, f, h => by
    simp only [List.foldlM, bind, Except.bind] at h
    split at h
    · cases h; exact hg _ _ _ ‹_›
    · exact foldlM_error hg l _ h

theorem start_error {a : Acc v} {effs : List (Requester × EffectV v.event)} {f : Fault}
    (h : start a effs = .error f) : f.isInvariant = false :=
  foldlM_error (fun _ e _ h => by
    obtain ⟨_, eff⟩ := e
    cases eff with
    | request r => simp only at h; split at h <;> cases h; rfl
    | own => cases h) effs a h

theorem applyEvents_error {a : Acc v} {events : List v.event.den0} {f : Fault}
    (h : applyEvents a events = .error f) : f.isInvariant = false :=
  foldlM_error (fun _ _ _ h => start_error h) events a h

theorem execCommand_error {a : Acc v} {x : CommandV v.records v.event v.caller} {caller : (Ty.origin v.caller).den0}
    {input : x.input.den0} {f : Fault} (h : execCommand a x caller input = .error f) : f.isInvariant = false := by
  unfold execCommand at h
  split at h
  · cases h
  · revert h
    dsimp only
    split
    · simp only [bind, Except.bind]
      split
      · intro h; cases h; exact applyEvents_error ‹_›
      · split <;> intro h <;> cases h; rfl
    · intro h; cases h

theorem runCommand_error {a : Acc v} {x : CommandV v.records v.event v.caller} {caller : (Ty.origin v.caller).den0}
    {input : x.input.den0} {onAnswer} {f : Fault} (h : runCommand a x caller input onAnswer = .error f) :
    f.isInvariant = false := by
  simp only [runCommand, bind, Except.bind] at h
  split at h
  · cases h; exact execCommand_error ‹_›
  · split at h
    · cases h; rfl
    · exact applyEvents_error h
    · exact applyEvents_error h

theorem runQuery_error {a : Acc v} {x : QueryV v.records v.caller} {caller : (Ty.origin v.caller).den0}
    {input : x.input.den0} {onAnswer} {f : Fault} (h : runQuery a x caller input onAnswer = .error f) :
    f.isInvariant = false := by
  simp only [runQuery] at h
  split at h
  · cases h; rfl
  · exact applyEvents_error h

theorem runOwn_error {a : Acc v} {eff : OwnEffectV v.event} {f : Fault} (h : runOwn a eff = .error f) :
    f.isInvariant = false := by
  cases eff with
  | command name c i j value onAnswer =>
    revert h
    unfold runOwn
    dsimp only
    generalize Ty.same c v.caller = oc
    generalize ownCommand (v := v) name i j = ox
    rcases oc with _ | ⟨⟨hc⟩⟩
    · intro h; cases h; rfl
    rcases ox with _ | ⟨x, hmem, hi, hj⟩
    · intro h; cases h; rfl
    subst hc hi hj
    exact runCommand_error
  | query name c i o value onAnswer =>
    revert h
    unfold runOwn
    dsimp only
    generalize Ty.same c v.caller = oc
    generalize ownQuery (v := v) name i o = ox
    rcases oc with _ | ⟨⟨hc⟩⟩
    · intro h; cases h; rfl
    rcases ox with _ | ⟨x, hmem, hi, ho⟩
    · intro h; cases h; rfl
    subst hc hi ho
    exact runQuery_error

theorem settle_error : (fuel : Nat) → (a : Acc v) → {f : Fault} → settle fuel a = .error f → f.isInvariant = false
  | fuel, a, f, h => by
    unfold settle at h
    split at h
    · cases h
    · cases h; rfl
    · simp only [bind, Except.bind] at h
      split at h
      · cases h; exact runOwn_error ‹_›
      · exact settle_error _ _ h

theorem begin_error {s : State v} {x : Input v} {f : Fault}
    (h : begin s x = .done (.fault f) ∨ begin s x = .cascade (.error f)) : f.isInvariant = false := by
  rcases h with h | h
  · have hi := done_inv h
    cases x with
    | command => rcases hi with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, he⟩ <;> cases h; exact execCommand_error he
    | query => rcases hi with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
    | answer _ w =>
      obtain ⟨_, _⟩ := w
      rcases hi with ⟨h, _⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    | event => exact hi.elim
    | clock => rcases hi with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · have hi := cascade_inv h
    cases x with
    | command => obtain ⟨_, h, _⟩ := hi; cases h
    | query => exact hi.elim
    | answer _ w =>
      obtain ⟨_, _⟩ := w
      obtain ⟨_, _, _, _, he⟩ := hi
      exact applyEvents_error he
    | event => exact applyEvents_error hi
    | clock => obtain ⟨_, _, _, _, he⟩ := hi; exact start_error he

end Step

/-- The converse of `step_settled`: a step whose outcome says it reached a state before its invariant check reached
one. -/
theorem settled_of_settles {v : ServiceV} (s : State v) (x : Input v) (h : (step v s x).outcome.settles = true) :
    (Step.settled s x).isSome = true := by
  revert h
  refine Step.step_cases (motive := fun r => r.outcome.settles = true → (Step.settled s x).isSome = true) ?_ ?_
  · intro hh hb h
    match hh, hb, h with
    | .fault (.invariant _), hb, _ => cases Step.begin_error (.inl hb)
  · intro a hb h
    unfold Step.finish Step.ended at h
    simp only [Step.settled, Step.begins, hb, Step.Begun.acc]
    cases a with
    | error f =>
      cases f with
      | invariant => cases Step.begin_error (.inr hb)
      | _ => simp [bind, Except.bind, Outcome.settles] at h
    | ok a =>
      cases hs : Step.settle v.cascadeNat a with
      | ok => simp [Except.toOption, hs]
      | error f =>
        simp only [bind, Except.bind, hs] at h
        cases f with
        | invariant => cases Step.settle_error _ _ hs
        | _ => simp [Outcome.settles] at h

end Tazuna.Ir
