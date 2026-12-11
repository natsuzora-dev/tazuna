import Tazuna.Semantics.Run

namespace Tazuna.Ir

namespace Step

variable (T : List TypeDecl) {v : ServiceV}

/-- The pending requests with the one a response names first, the others in their order. Any other input leaves them
as they are. -/
def _root_.Tazuna.Ir.State.frontPending (s : State v) : Input v → List (Pending v.event)
  | .response to _ => match s.pending.find? (·.id == to) with
    | some p => p :: s.pending.filter (·.id != to)
    | none => s.pending
  | _ => s.pending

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
    (s.front (.response to a)).pending.find? (·.id == to) = some p ∧
      (s.front (.response to a)).pending.filter (·.id != to) = s.pending.filter (·.id != to) := by
  have hpid : p.id = to := by simpa using List.find?_some hf
  simp only [State.front, State.frontPending, hf, List.find?_cons, hpid, beq_self_eq_true, List.filter_cons, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, List.filter_filter, Bool.and_self, true_and]

theorem front_none {s : State v} {to : Nat} {a} (hf : s.pending.find? (·.id == to) = none) :
    s.front (.response to a) = s := by
  simp [State.front, State.frontPending, hf]

theorem front_front (s : State v) (x : Input v) : (s.front x).front x = s.front x := by
  cases x with
  | response to a =>
    cases hf : s.pending.find? (·.id == to) with
    | none => rw [front_none hf, front_none hf]
    | some p =>
      have hpid : p.id = to := by simpa using List.find?_some hf
      simp [State.front, State.frontPending, hf, hpid, List.filter_filter]
  | _ => rfl

theorem step_notEnabled [Runnable v] {s : State v} {x : Input v} {w : NotEnabled} (h : (step v s x).outcome = .halted (.notEnabled w)) :
    step v s x = ⟨s, .halted (.notEnabled w), [], []⟩ := by
  revert h
  refine step_cases (fun hl hb h => ?_) (fun a _ h => ?_)
  · simp only at h
    cases x with
    | command => obtain ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ := done_inv hb <;> cases h
    | event => exact (done_inv hb).elim
    | _ => rw [h]; rfl
  · rcases finish_outcome _ a with h' | ⟨f, h'⟩ <;> rw [h'] at h <;> cases h

theorem step_front [Runnable v] (s : State v) (x : Input v) :
    (step v (s.front x) x).outcome = (step v s x).outcome ∧ (step v (s.front x) x).events = (step v s x).events ∧
      (step v (s.front x) x).out = (step v s x).out ∧
      ((step v (s.front x) x).state = (step v s x).state ∨
        (step v (s.front x) x).state = s.front x ∧ (step v s x).state = s) := by
  cases x with
  | response to a =>
    obtain ⟨t, value⟩ := a
    cases hf : s.pending.find? (·.id == to) with
    | none => rw [front_none hf]; simp
    | some p =>
      obtain ⟨hf', hfl⟩ := front_find (a := ⟨t, value⟩) hf
      have hs : (s.front (.response to ⟨t, value⟩)).filterPending (·.id != to) = s.filterPending (·.id != to) := by
        obtain ⟨hr, hm, hn, hfr, hni⟩ := front_fields s (.response to ⟨t, value⟩)
        simp only [State.filterPending, hfl, hr, hm, hn, hfr, hni]
      simp only [step, Step.begin, hf, hf', hs]
      split
      · simp [haltState]
      · split
        · simp only [Begun.finish_cascade]; unfold finish ended
          split
          · simp [haltState, *]
          · split <;> simp [haltState, *]
        · simp [haltState]
  | _ => exact ⟨rfl, rfl, rfl, .inl rfl⟩

theorem step_front_state [Runnable v] (s : State v) (x : Input v) :
    (step v (s.front x) x).state.records = (step v s x).state.records ∧
      (step v (s.front x) x).state.now = (step v s x).state.now := by
  obtain ⟨hr, -, hn, -, -⟩ := front_fields s x
  rcases (step_front s x).2.2.2 with h | ⟨h1, h2⟩
  · rw [h]; exact ⟨rfl, rfl⟩
  · rw [h1, h2]; exact ⟨hr, hn⟩

theorem begins_front [Runnable v] {s : State v} {x : Input v} : begins (s.front x) x = begins s x := by
  cases x with
  | response to w =>
    obtain ⟨t, value⟩ := w
    cases hf : s.pending.find? (·.id == to) with
    | none => rw [front_none hf]
    | some p =>
      obtain ⟨hf', hfl⟩ := front_find (a := ⟨t, value⟩) hf
      have hs : (s.front (.response to ⟨t, value⟩)).filterPending (·.id != to) = s.filterPending (·.id != to) := by
        obtain ⟨hr, hm, hn, hfr, hni⟩ := front_fields s (.response to ⟨t, value⟩)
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
