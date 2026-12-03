import Tazuna.Semantics.Start

/-! Every event's reaction in turn from a state (`reactAll`), and the parts of the state the reactions leave as they were. -/
namespace Tazuna.Ir

namespace Step

variable {v : ServiceV} (T : List TypeDecl)

/-- Every event's reaction in turn, from `s`: the state after them and the effects they start, in the step's order. -/
def reactAll (s : State v) : List v.event.den0 → State v × List (Requester × EffectV v.event)
  | [] => (s, [])
  | ev :: evs => ((reactAll (react T s ev).1 evs).1, (react T s ev).2 ++ (reactAll (react T s ev).1 evs).2)

theorem react_with (s : State v) (ps : Bag (Pending v.event)) (n : Nat) (h : ∀ p ∈ ps, p.id < n)
    (hnd : (ps.map (·.id)).Nodup) (ev : v.event.den0) :
    react T { s with pending := ps, nextId := n, pending_lt := h, pending_nodup := hnd } ev =
      ({ (react T s ev).1 with pending := ps, nextId := n, pending_lt := h, pending_nodup := hnd }, (react T s ev).2) := rfl

/-- The reactions read neither the pending requests nor the next id. -/
theorem reactAll_with (s : State v) (ps : Bag (Pending v.event)) (n : Nat) (h : ∀ p ∈ ps, p.id < n)
    (hnd : (ps.map (·.id)).Nodup) : (evs : List v.event.den0) →
    reactAll T { s with pending := ps, nextId := n, pending_lt := h, pending_nodup := hnd } evs =
      ({ (reactAll T s evs).1 with pending := ps, nextId := n, pending_lt := h, pending_nodup := hnd }, (reactAll T s evs).2)
  | [] => rfl
  | ev :: evs => by
    simp only [reactAll]
    rw [react_with, reactAll_with _ _ _ _ _ evs]

/-- The reactions change only the records and the machines. -/
theorem reactAll_keeps (s : State v) : (evs : List v.event.den0) →
    (reactAll T s evs).1 = { s with records := (reactAll T s evs).1.records, machines := (reactAll T s evs).1.machines }
  | [] => rfl
  | ev :: evs => by
    simp only [reactAll]
    rw [reactAll_keeps (react T s ev).1 evs]
    rfl

theorem reactAll_pending (s : State v) (evs : List v.event.den0) : (reactAll T s evs).1.pending = s.pending := by
  rw [reactAll_keeps]

theorem reactAll_now (s : State v) (evs : List v.event.den0) : (reactAll T s evs).1.now = s.now := by
  rw [reactAll_keeps]

theorem reactAll_fresh (s : State v) (evs : List v.event.den0) : (reactAll T s evs).1.fresh = s.fresh := by
  rw [reactAll_keeps]

theorem reactAll_nextId (s : State v) (evs : List v.event.den0) : (reactAll T s evs).1.nextId = s.nextId := by
  rw [reactAll_keeps]

/-- The step in progress after every event's reaction in turn, with the events applied, before their effects start. -/
def Acc.reacted (a : Acc v) (evs : List v.event.den0) : Acc v :=
  { a with state := (reactAll T a.state evs).1, events := a.events ++ evs,
           out_lt := fun o ho => (reactAll_nextId T a.state evs).symm ▸ a.out_lt o ho }

/-- Events whose machines and reactions start requests that externals list: the records and machines react to each in
turn, the requests are written at the next ids and sent, and the own commands and queries are queued. -/
theorem applyEvents_requests : (evs : List v.event.den0) → (a : Acc v) → (ps : List (Pending v.event)) →
    (hps : Tazuna.Ir.Forall2 (Writes v.declared) ((reqsOf (reactAll T a.state evs).2).zipIdx a.state.nextId) ps) →
    applyEvents T a evs = .ok (((a.reacted T evs).wrote ps (a.state.nextId + (reqsOf (reactAll T a.state evs).2).length)
      (Nat.le_trans (Nat.le_of_eq (reactAll_nextId T a.state evs)) (Nat.le_add_right _ _)) (writes_lt hps)
      (fun p hp => (reactAll_nextId T a.state evs).symm ▸ writes_ge hps p hp) (writes_nodup hps)).queued
      (queuedOf (reactAll T a.state evs).2))
  | [], a, [], _ => by
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp [applyEvents, reactAll, Acc.reacted, Acc.wrote, Acc.queued, pure, Except.pure]
  | ev :: evs, a, ps, hps => by
    have hps' := hps
    simp only [reactAll, reqsOf, List.filter_append, List.zipIdx_append] at hps'
    obtain ⟨ps1, ps2, rfl, h1, h2⟩ := Tazuna.Ir.forall2_split _ _ hps'
    have hs : applyEvents T a (ev :: evs) =
        (start { a with state := (react T a.state ev).1, events := a.events ++ [ev] } (react T a.state ev).2) >>=
          fun a' => applyEvents T a' evs := rfl
    rw [hs, start_requests { a with state := (react T a.state ev).1, events := a.events ++ [ev] } _ ps1 h1]
    simp only [bind, Except.bind]
    rw [applyEvents_requests evs _ ps2 (by simp only [Acc.wrote, Acc.queued, reactAll_with]; exact h2)]
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp only [Acc.reacted, Acc.wrote, Acc.queued, reactAll_with, reactAll, reactAll_pending, reactAll_now,
      reactAll_fresh, reqsOf, queuedOf, List.filter_append, List.filterMap_append, List.map_append, List.append_assoc,
      List.length_append, List.singleton_append, Except.ok.injEq, Acc.mk.injEq, State.mk.injEq]
    simp [Nat.add_assoc]
    rfl
  | [], _, _ :: _, h => h.elim

end Step

end Tazuna.Ir
