import Tazuna.Semantics.Start

namespace Tazuna.Ir

variable {T : List TypeDecl}

namespace Step

variable {v : ServiceV T}

def reactAll (s : State v) : List (v.event.den0 T) → State v × List (Requester T × RequestV T v.event)
  | [] => (s, [])
  | ev :: evs => ((reactAll (react s ev).1 evs).1, (react s ev).2 ++ (reactAll (react s ev).1 evs).2)

theorem react_with (s : State v) (ps : Bag (Pending T v.event)) (n : Nat) (h : ∀ p ∈ ps, p.id < n)
    (hnd : (ps.map (·.id)).Nodup) (ev : v.event.den0 T) :
    react { s with pending := ps, nextId := n, pending_lt := h, pending_nodup := hnd } ev =
      ({ (react s ev).1 with pending := ps, nextId := n, pending_lt := h, pending_nodup := hnd }, (react s ev).2) := rfl

theorem reactAll_with (s : State v) (ps : Bag (Pending T v.event)) (n : Nat) (h : ∀ p ∈ ps, p.id < n)
    (hnd : (ps.map (·.id)).Nodup) : (evs : List (v.event.den0 T)) →
    reactAll { s with pending := ps, nextId := n, pending_lt := h, pending_nodup := hnd } evs =
      ({ (reactAll s evs).1 with pending := ps, nextId := n, pending_lt := h, pending_nodup := hnd }, (reactAll s evs).2)
  | [] => rfl
  | ev :: evs => by
    simp only [reactAll]
    rw [react_with, reactAll_with _ _ _ _ _ evs]

theorem reactAll_keeps (s : State v) : (evs : List (v.event.den0 T)) →
    (reactAll s evs).1 = { s with data := (reactAll s evs).1.data, machines := (reactAll s evs).1.machines }
  | [] => rfl
  | ev :: evs => by
    simp only [reactAll]
    rw [reactAll_keeps (react s ev).1 evs]
    rfl

theorem reactAll_pending (s : State v) (evs : List (v.event.den0 T)) : (reactAll s evs).1.pending = s.pending := by
  rw [reactAll_keeps]

theorem reactAll_now (s : State v) (evs : List (v.event.den0 T)) : (reactAll s evs).1.now = s.now := by
  rw [reactAll_keeps]

theorem reactAll_fresh (s : State v) (evs : List (v.event.den0 T)) : (reactAll s evs).1.fresh = s.fresh := by
  rw [reactAll_keeps]

theorem reactAll_nextId (s : State v) (evs : List (v.event.den0 T)) : (reactAll s evs).1.nextId = s.nextId := by
  rw [reactAll_keeps]

theorem reactAll_ok [Runnable v] : (s : State v) → (evs : List (v.event.den0 T)) → ∀ x ∈ (reactAll s evs).2, ReqOk v x.2
  | _, [] => fun _ h => nomatch h
  | s, ev :: evs => fun x hx => (List.mem_append.1 hx).elim (Runnable.react s ev x) (reactAll_ok _ evs x)

/-- The step in progress after every event's reaction in turn, with the events applied, before their requests start. -/
def Acc.reacted (a : Acc v) (evs : List (v.event.den0 T)) : Acc v :=
  { a with state := (reactAll a.state evs).1, events := a.events ++ evs,
           out_lt := fun o ho => (reactAll_nextId a.state evs).symm ▸ a.out_lt o ho }

theorem applyEvents_requests [Runnable v] : (evs : List (v.event.den0 T)) → (a : Acc v) → (ps : List (Pending T v.event)) →
    (hps : Tazuna.Ir.Forall2 (Writes v.declared) ((externalRequests (reactAll a.state evs).2).zipIdx a.state.nextId) ps) →
    applyEvents a evs = ((a.reacted evs).wrote ps (a.state.nextId + (externalRequests (reactAll a.state evs).2).length)
      (Nat.le_trans (Nat.le_of_eq (reactAll_nextId a.state evs)) (Nat.le_add_right _ _)) (writes_lt hps)
      (fun p hp => (reactAll_nextId a.state evs).symm ▸ writes_ge hps p hp) (writes_nodup hps)).queued
      (queuedOk (reactAll a.state evs).2 (reactAll_ok _ _))
  | [], a, [], _ => by
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp [reactAll, Acc.reacted, Acc.wrote, Acc.queued, queuedOk]
  | ev :: evs, a, ps, hps => by
    have hps' := hps
    simp only [reactAll, externalRequests, List.filter_append, List.zipIdx_append] at hps'
    obtain ⟨ps1, ps2, rfl, h1, h2⟩ := Tazuna.Ir.forall2_split _ _ hps'
    rw [applyEvents_cons, start_requests (a.applied ev) _ _ ps1 h1]
    rw [applyEvents_requests evs _ ps2 (by simp only [Acc.wrote, Acc.queued, Acc.applied, reactAll_with]; exact h2)]
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp only [Acc.applied, Acc.reacted, Acc.wrote, Acc.queued, reactAll_with, reactAll, reactAll_pending, reactAll_now,
      reactAll_fresh, externalRequests, queuedOk_append, List.filter_append, List.map_append, List.append_assoc,
      List.length_append, List.singleton_append, Acc.mk.injEq, State.mk.injEq]
    simp [Nat.add_assoc]
    rfl
  | [], _, _ :: _, h => h.elim

end Step

end Tazuna.Ir
