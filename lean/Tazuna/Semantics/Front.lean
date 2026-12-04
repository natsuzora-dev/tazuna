import Tazuna.Semantics.Run

/-! The pending requests are a multiset, so an answer's step does not depend on where the request it answers waits:
the step reads the pending list only through the request with the answer's wire id and the list without it. Moving
that request to the front (`State.front`) gives the same outcome, events, out lines and accepted state; a step that
ends otherwise leaves the moved state where it left the original. This is what lets one question per pending shape,
about its first slot, speak for an answer to a request at any slot. -/

namespace Tazuna.Ir

namespace Step

variable (T : List TypeDecl) {v : ServiceV}

/-- The pending requests with the one an answer names first, the others in their order. Any other input leaves them
as they are. -/
def _root_.Tazuna.Ir.State.frontPending (s : State v) : Input v → List (Pending v.event)
  | .answer to _ => match s.pending.find? (·.id == to) with
    | some p => p :: s.pending.filter (·.id != to)
    | none => s.pending
  | _ => s.pending

/-- The moved requests are the original's. -/
theorem frontPending_mem {s : State v} {x : Input v} {q : Pending v.event} (h : q ∈ s.frontPending x) :
    q ∈ s.pending := by
  unfold State.frontPending at h
  split at h
  · split at h
    · rename_i p hp
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_of_find?_eq_some hp
      · exact (List.mem_filter.1 h).1
    · exact h
  · exact h

theorem frontPending_nodup (s : State v) (x : Input v) : ((s.frontPending x).map (·.id)).Nodup := by
  unfold State.frontPending
  split
  · split
    · rename_i to _ _ p hf
      have hpid : p.id = to := by simpa using List.find?_some hf
      simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter, not_exists, not_and, hpid]
      refine ⟨fun q ⟨_, hq⟩ hqt => by simp [hqt] at hq, ?_⟩
      exact (s.pending_nodup.sublist (List.Sublist.map _ List.filter_sublist))
    · exact s.pending_nodup
  · exact s.pending_nodup

/-- The state with the request an answer names first among the pending requests (`State.frontPending`). -/
def _root_.Tazuna.Ir.State.front (s : State v) (x : Input v) : State v :=
  { s with pending := s.frontPending x, pending_lt := fun q hq => s.pending_lt q (frontPending_mem hq),
           pending_nodup := frontPending_nodup s x }

variable {T}

theorem front_fields (s : State v) (x : Input v) : (s.front x).records = s.records ∧ (s.front x).machines = s.machines ∧
    (s.front x).now = s.now ∧ (s.front x).fresh = s.fresh ∧ (s.front x).nextId = s.nextId :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem front_mem {s : State v} {x : Input v} {q : Pending v.event} (h : q ∈ (s.front x).pending) : q ∈ s.pending :=
  frontPending_mem h

theorem front_find {s : State v} {to : Nat} {a} {p : Pending v.event} (hf : s.pending.find? (·.id == to) = some p) :
    (s.front (.answer to a)).pending.find? (·.id == to) = some p ∧
      (s.front (.answer to a)).pending.filter (·.id != to) = s.pending.filter (·.id != to) := by
  have hpid : p.id = to := by simpa using List.find?_some hf
  simp only [State.front, State.frontPending, hf, List.find?_cons, hpid, beq_self_eq_true, List.filter_cons, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, List.filter_filter, Bool.and_self, true_and]

theorem front_none {s : State v} {to : Nat} {a} (hf : s.pending.find? (·.id == to) = none) :
    s.front (.answer to a) = s := by
  simp [State.front, State.frontPending, hf]

theorem front_front (s : State v) (x : Input v) : (s.front x).front x = s.front x := by
  cases x with
  | answer to a =>
    cases hf : s.pending.find? (·.id == to) with
    | none => rw [front_none hf, front_none hf]
    | some p =>
      have hpid : p.id = to := by simpa using List.find?_some hf
      simp [State.front, State.frontPending, hf, hpid, List.filter_filter]
  | _ => rfl

/-- A refused step leaves the state as it was and says nothing. -/
theorem step_refused {s : State v} {x : Input v} {w : NotEnabled} (h : (step T v s x).outcome = .halted (.refused w)) :
    step T v s x = ⟨s, .halted (.refused w), [], []⟩ := by
  revert h
  refine step_cases T (fun hl hb h => ?_) (fun a _ h => ?_)
  · simp only at h
    cases x with
    | command => obtain ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ := done_inv T hb <;> cases h
    | event => exact (done_inv T hb).elim
    | _ => rw [h]; rfl
  · rcases finish_outcome T _ a with h' | ⟨f, h'⟩ <;> rw [h'] at h <;> cases h

/-- An answer's step from the moved state: the same outcome, events and out lines, and the same state where the
step leaves another state than the one it began with; else each leaves its own. -/
theorem step_front (s : State v) (x : Input v) :
    (step T v (s.front x) x).outcome = (step T v s x).outcome ∧ (step T v (s.front x) x).events = (step T v s x).events ∧
      (step T v (s.front x) x).out = (step T v s x).out ∧
      ((step T v (s.front x) x).state = (step T v s x).state ∨
        (step T v (s.front x) x).state = s.front x ∧ (step T v s x).state = s) := by
  cases x with
  | answer to a =>
    obtain ⟨t, value⟩ := a
    cases hf : s.pending.find? (·.id == to) with
    | none => rw [front_none hf]; simp
    | some p =>
      obtain ⟨hf', hfl⟩ := front_find (a := ⟨t, value⟩) hf
      have hs : (s.front (.answer to ⟨t, value⟩)).filterPending (·.id != to) = s.filterPending (·.id != to) := by
        obtain ⟨hr, hm, hn, hfr, hni⟩ := front_fields s (.answer to ⟨t, value⟩)
        simp only [State.filterPending, hfl, hr, hm, hn, hfr, hni]
      simp only [step, Step.begin, hf, hf', hs]
      split
      · simp [base]
      · split
        · simp [base]
        · simp only [Begun.finish_cascade]; unfold finish ended
          split
          · simp [base, *]
          · split <;> simp [base, *]
  | _ => exact ⟨rfl, rfl, rfl, .inl rfl⟩

/-- The step from the moved state ends with the records and the time of the step from the state. -/
theorem step_front_state (s : State v) (x : Input v) :
    (step T v (s.front x) x).state.records = (step T v s x).state.records ∧
      (step T v (s.front x) x).state.now = (step T v s x).state.now := by
  obtain ⟨hr, -, hn, -, -⟩ := front_fields s x
  rcases (step_front (T := T) s x).2.2.2 with h | ⟨h1, h2⟩
  · rw [h]; exact ⟨rfl, rfl⟩
  · rw [h1, h2]; exact ⟨hr, hn⟩

theorem begins_front {s : State v} {x : Input v} : begins T (s.front x) x = begins T s x := by
  cases x with
  | answer to w =>
    obtain ⟨t, value⟩ := w
    cases hf : s.pending.find? (·.id == to) with
    | none => rw [front_none hf]
    | some p =>
      obtain ⟨hf', hfl⟩ := front_find (a := ⟨t, value⟩) hf
      have hs : (s.front (.answer to ⟨t, value⟩)).filterPending (·.id != to) = s.filterPending (·.id != to) := by
        obtain ⟨hr, hm, hn, hfr, hni⟩ := front_fields s (.answer to ⟨t, value⟩)
        simp only [State.filterPending, hfl, hr, hm, hn, hfr, hni]
      simp only [begins, begin, hf, hf', hs]
  | _ => rfl

theorem front_inv {P : List AnySite} {s : State v} (h : PendingInv P s) (x : Input v) : PendingInv P (s.front x) := by
  exact ⟨fun q hq => h.reach q (front_mem hq), fun q hq => h.shaped q (front_mem hq)⟩

theorem front_supp {s : State v} (h : StateBelowCounter s) (x : Input v) : StateBelowCounter (s.front x) := by
  obtain ⟨h1, h2, -, h4, -⟩ := front_fields s x
  exact h.sub h1 h2 (fun _ hq => front_mem hq) (by rw [h4]; exact Nat.le_refl _)

theorem front_invariants (s : State v) (x : Input v) : invariants (s.front x) = invariants s := by
  obtain ⟨h1, h2, h3, -, -⟩ := front_fields s x
  simp only [invariants, h1, h2, h3]

end Step

end Tazuna.Ir
