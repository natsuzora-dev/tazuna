import Tazuna.Semantics.Instances
import Tazuna.Semantics.PendingInv

namespace Tazuna.Ir

section
variable (T : List TypeDecl) {r e : Ty}

theorem instancesOk_iff_keys (m : MachineV r e) (insts : List (Step.Instance m)) :
    InstancesOk m insts ↔ (insts.map (·.key)).Pairwise (fun a b => (Ty.cmp m.key a b).isLE = true) := by
  unfold InstancesOk keyLE
  simp only [List.pairwise_map]

theorem instancesOk_keys (m : MachineV r e) {l l' : List (Step.Instance m)} (h : l'.map (·.key) = l.map (·.key))
    (hl : InstancesOk m l) : InstancesOk m l' := by
  rw [instancesOk_iff_keys] at hl ⊢; rw [h]; exact hl

theorem instancesOk_of_lt (m : MachineV r e) {insts : List (Step.Instance m)}
    (h : (insts.map (·.key)).Pairwise fun a b => Ty.cmp m.key a b = .lt) : InstancesOk m insts := by
  rw [instancesOk_iff_keys]
  exact h.imp fun h => by simp [h]

def MachineV.keysAt (m : MachineV r e) (records : r.den0) : List m.key.den0 :=
  Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (records, ())))

theorem erls_of_keys (m : MachineV r e) {l l' : List (Step.Instance m)} (h : l'.map (·.key) = l.map (·.key)) :
    l'.map (fun i => Ty.erl m.key i.key) = l.map (fun i => Ty.erl m.key i.key) := by
  have := congrArg (List.map (Ty.erl m.key)) h
  simpa [List.map_map, Function.comp_def] using this

theorem machineStep_ok (records : r.den0) (now : Int) (ev : e.den0) (m : MachineV r e) (ho : m.key.ordered = true)
    (insts : Step.Instances m) : InstancesOk m (Step.machineStep records now ev m insts).1.1 := by
  apply instancesOk_of_lt m
  simp only [Step.machineStep, List.map_map]
  rw [List.pairwise_map]
  refine (sortBy_dedup_lt ho (m.instances.fn (records, ()))).imp fun {a b} hab => ?_
  simp only [Function.comp_def, Ty.cmp] at hab ⊢
  rw [Step.reactKey_fst_key, Step.reactKey_fst_key]; exact hab

theorem machineStep_erls (records : r.den0) (now : Int) (ev : e.den0) (m : MachineV r e)
    (insts : Step.Instances m) :
    (Step.machineStep records now ev m insts).1.1.map (fun i => Ty.erl m.key i.key) =
      (m.keysAt records).map (Ty.erl m.key) := by
  simp [Step.machineStep, MachineV.keysAt, Function.comp_def]

end

namespace Step

variable (T : List TypeDecl) {v : ServiceV}

def KeysOk (s : State v) : Prop := ∀ sm ∈ s.machines.toSigma, sm.1.key.ordered = true ∧ InstancesOk sm.1 sm.2.1 ∧
  sm.2.1.map (fun i => Ty.erl sm.1.key i.key) = (sm.1.keysAt s.records).map (Ty.erl sm.1.key)

theorem KeysOk.congr {s s' : State v} (h : KeysOk s) (hm : s'.machines = s.machines) (hr : s'.records = s.records) :
    KeysOk s' :=
  fun sm hsm => hr ▸ h sm (hm ▸ hsm)

theorem init_keys (hord : ∀ m ∈ v.machines, m.key.ordered = true)
    (hidle : ∀ m ∈ v.machines, m.instances.fn (v.initial, ()) = []) : KeysOk (State.init v) := by
  intro sm h
  simp only [State.init, PerMachine.toSigma_ofFn, List.mem_map] at h
  obtain ⟨m, hm, rfl⟩ := h
  refine ⟨hord m hm, .nil, ?_⟩
  simp [State.init, MachineV.keysAt, hidle m hm, dedupBy, Ty.sortBy]

theorem start_keeps (a : Acc v) (effs : List (Requester × EffectV v.event)) {a' : Acc v} (h : start a effs = .ok a') :
    a'.state.records = a.state.records ∧ a'.state.machines = a.state.machines := by
  induction effs generalizing a with
  | nil => simp only [start, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; rw [h]; exact ⟨rfl, rfl⟩
  | cons x effs ih =>
    obtain ⟨snd, eff⟩ := x
    simp only [start, List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i a1 h1
      rw [(ih a1 h).1, (ih a1 h).2]
      revert h1
      cases eff with
      | request r =>
        simp only
        split
        · intro h1; cases h1
        · intro h1; cases h1; exact ⟨rfl, rfl⟩
      | own => intro h1; cases h1; exact ⟨rfl, rfl⟩

theorem start_records (a : Acc v) (effs : List (Requester × EffectV v.event)) {a' : Acc v} (h : start a effs = .ok a') :
    a'.state.records = a.state.records := (start_keeps a effs h).1

theorem start_machines (a : Acc v) (effs : List (Requester × EffectV v.event)) {a' : Acc v} (h : start a effs = .ok a') :
    a'.state.machines = a.state.machines := (start_keeps a effs h).2

theorem react_keys (s : State v) (ev : v.event.den0) (hs : KeysOk s) : KeysOk (react s ev).1 := by
  intro sm' hsm'
  simp only [react, (reactMachines_toSigma _ s.now ev s.machines).1, List.mem_map] at hsm'
  obtain ⟨sm, hsm, rfl⟩ := hsm'
  exact ⟨(hs sm hsm).1, machineStep_ok _ s.now ev sm.1 (hs sm hsm).1 sm.2,
    machineStep_erls _ s.now ev sm.1 sm.2⟩

theorem applyEvents_keys (events : List v.event.den0) :
    (a : Acc v) → KeysOk a.state → {a' : Acc v} → applyEvents a events = .ok a' → KeysOk a'.state := by
  induction events with
  | nil => intro a ha a' h; simp only [applyEvents, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; exact h ▸ ha
  | cons ev events ih =>
    intro a ha a' h
    simp only [applyEvents, List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i a1 h1
      exact ih a1 ((react_keys a.state ev ha).congr (start_machines _ _ h1) (start_records _ _ h1)) h

theorem execCommand_keys (a : Acc v) (ha : KeysOk a.state) (x : CommandV v.records v.event v.caller)
    (caller : (Ty.origin v.caller).den0) (input : x.input.den0) {r : Ran v x.rejection} (h : execCommand a x caller input = .ok r)
    (a' : Acc v) (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) : KeysOk a'.state := by
  rcases execCommand_acc a x caller input h a' ha' with rfl | ⟨_, he⟩
  · exact ha
  · exact applyEvents_keys _ { a with state := { a.state with fresh := a.state.fresh + 1 } } ha he

theorem runOwn_keys (a : Acc v) (ha : KeysOk a.state) (eff : OwnEffectV v.event) {a' : Acc v}
    (h : runOwn a eff = .ok a') : KeysOk a'.state := by
  have hcmd : ∀ (x : CommandV v.records v.event v.caller) caller input onAnswer {a' : Acc v},
      runCommand a x caller input onAnswer = .ok a' → KeysOk a'.state := by
    intro x caller input onAnswer a' h
    simp only [runCommand, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      have hk := execCommand_keys a ha x caller input hr
      split at h
      · cases h
      · exact applyEvents_keys _ _ (hk _ (.inl rfl)) h
      · exact applyEvents_keys _ _ (hk _ (.inr ⟨_, rfl⟩)) h
  have hqry : ∀ (x : QueryV v.records v.caller) caller input onAnswer {a' : Acc v},
      runQuery a x caller input onAnswer = .ok a' → KeysOk a'.state := by
    intro x caller input onAnswer a' h
    simp only [runQuery] at h
    split at h
    · cases h
    · exact applyEvents_keys _ { a with state := { a.state with fresh := a.state.fresh + 1 } } ha h
  replace h := runOwn_cases h
  rcases h with ⟨x, hmem, _, _, onAnswer, rfl, h⟩ | ⟨x, hmem, _, _, onAnswer, rfl, h⟩
  · exact hcmd x _ _ _ h
  · exact hqry x _ _ _ h

theorem finish_keys (s0 : State v) (hs : KeysOk s0) (x : Except Fault (Acc v))
    (hx : ∀ a, x = .ok a → KeysOk a.state) : KeysOk (finish s0 x).state := by
  unfold finish ended
  split
  · exact hs
  · rename_i a ha
    split
    · exact hs
    · cases x with
      | error e => cases ha
      | ok a0 =>
        exact settle_keeps (fun a => KeysOk a.state)
          (fun a eff rest _ ha b h => runOwn_keys { a with own := rest } ha eff h) _ a0 (hx a0 rfl) _ ha

theorem fire_keys (s : State v) (hs : KeysOk s) (t : Option (TimerRef v)) {r : State v × List (Requester × EffectV v.event)} :
    fire s t = some r → KeysOk r.1 := by
  intro h
  match t, h with
  | none, h => cases h; exact hs
  | some t, h =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    intro sm' hsm'
    obtain ⟨sm, hsm, he | ⟨k, y, hy, rfl⟩⟩ := (fireAt_some s.records s.now _ _ s.machines hx).1 sm' hsm'
    · exact he ▸ hs sm hsm
    · have hk := (fireKey_some (fireIn_some hy)).1
      exact ⟨(hs sm hsm).1, instancesOk_keys sm.1 hk (hs sm hsm).2.1, (erls_of_keys sm.1 hk).trans (hs sm hsm).2.2⟩

end Step

open Step

theorem Step.begins_keys {v : ServiceV} {s : State v} (hs : KeysOk s) {x : Input v} {a : Acc v}
    (h : begins s x = some a) : KeysOk a.state := by
  have hi := begins_inv h
  cases x with
  | query => exact hi.elim
  | command i caller input => obtain ⟨_, ⟨⟩, hi⟩ := hi; exact execCommand_keys _ hs _ _ _ hi a (.inl rfl)
  | answer to w =>
    obtain ⟨_, value⟩ := w
    obtain ⟨p, _, -, -, happ⟩ := hi
    exact applyEvents_keys _ _ hs happ
  | event i value => exact applyEvents_keys _ _ hs hi
  | clock time t =>
    obtain ⟨s', effs, -, hf, h⟩ := hi
    exact (fire_keys { s with now := time } hs t hf).congr (start_machines { state := s' } effs h)
      (start_records { state := s' } effs h)

theorem step_keys {v : ServiceV} (s : State v) (hs : KeysOk s) (i : Input v) :
    KeysOk (step v s i).state :=
  step_keeps (KeysOk) hs hs fun s0 e h0 hb =>
    finish_keys s0 h0 e (fun _ ha => Step.begins_keys hs (begins_of_cascade (ha ▸ hb)))

theorem run_keys {v : ServiceV} :
    (s : State v) → KeysOk s → (is : List (Input v)) → KeysOk (run v s is).1
  | _, hs, [] => hs
  | s, hs, i :: is => run_keys _ (step_keys s hs i) is

end Tazuna.Ir
