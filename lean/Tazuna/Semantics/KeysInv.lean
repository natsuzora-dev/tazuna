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

theorem start_keeps : (a : Acc v) → (reqs : List (Requester × RequestV v.event)) → (hok : ∀ x ∈ reqs, ReqOk v x.2) →
    (start a reqs hok).state.records = a.state.records ∧ (start a reqs hok).state.machines = a.state.machines
  | _, [], _ => ⟨rfl, rfl⟩
  | a, (_, .external _) :: reqs, _ => start_keeps (a.request _ _ _) reqs _
  | _, (_, .own _) :: reqs, _ => start_keeps _ reqs _

theorem start_records (a : Acc v) (reqs : List (Requester × RequestV v.event)) (hok : ∀ x ∈ reqs, ReqOk v x.2) :
    (start a reqs hok).state.records = a.state.records := (start_keeps a reqs hok).1

theorem start_machines (a : Acc v) (reqs : List (Requester × RequestV v.event)) (hok : ∀ x ∈ reqs, ReqOk v x.2) :
    (start a reqs hok).state.machines = a.state.machines := (start_keeps a reqs hok).2

theorem react_keys (s : State v) (ev : v.event.den0) (hs : KeysOk s) : KeysOk (react s ev).1 := by
  intro sm' hsm'
  simp only [react, (reactMachines_toSigma _ s.now ev s.machines).1, List.mem_map] at hsm'
  obtain ⟨sm, hsm, rfl⟩ := hsm'
  exact ⟨(hs sm hsm).1, machineStep_ok _ s.now ev sm.1 (hs sm hsm).1 sm.2,
    machineStep_erls _ s.now ev sm.1 sm.2⟩

theorem applyEvents_keys [Runnable v] : (events : List v.event.den0) →
    (a : Acc v) → KeysOk a.state → KeysOk (applyEvents a events).state
  | [], _, ha => ha
  | ev :: events, a, ha => by
    rw [applyEvents_cons]
    exact applyEvents_keys events _ ((react_keys a.state ev ha).congr (start_machines _ _ _) (start_records _ _ _))

theorem execCommand_keys [Runnable v] (a : Acc v) (ha : KeysOk a.state) (x : CommandV v.records v.event v.caller)
    (caller : (Ty.origin v.caller).den0) (payload : x.payload.den0) {r : Ran v x.rejection} (h : execCommand a x caller payload = .ok r)
    (a' : Acc v) (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) : KeysOk a'.state := by
  rcases execCommand_acc a x caller payload h a' ha' with rfl | ⟨_, rfl⟩
  · exact ha
  · exact applyEvents_keys _ { a with state := { a.state with fresh := a.state.fresh + 1 } } ha

theorem runOwn_keys [Runnable v] (a : Acc v) (ha : KeysOk a.state) (req : OwnSend v) {a' : Acc v}
    (h : runOwn a req = .ok a') : KeysOk a'.state := by
  have hcmd : ∀ (x : CommandV v.records v.event v.caller) payload onResponse {a' : Acc v},
      runCommand a x payload onResponse = .ok a' → KeysOk a'.state := by
    intro x payload onResponse a' h
    simp only [runCommand, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i r hr
      have hk := execCommand_keys a ha x own payload hr
      split at h
      · cases h; exact applyEvents_keys _ _ (hk _ (.inl rfl))
      · cases h; exact applyEvents_keys _ _ (hk _ (.inr ⟨_, rfl⟩))
  have hqry : ∀ (x : QueryV v.records v.caller) payload onResponse {a' : Acc v},
      runQuery a x payload onResponse = .ok a' → KeysOk a'.state := by
    intro x payload onResponse a' h
    simp only [runQuery] at h
    split at h
    · cases h
    · cases h; exact applyEvents_keys _ { a with state := { a.state with fresh := a.state.fresh + 1 } } ha
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, hmem, -, _, _, onResponse, rfl, h⟩ | ⟨x, hmem, _, _, onResponse, rfl, h⟩
  · exact hcmd x _ _ h
  · exact hqry x _ _ h

theorem finish_keys [Runnable v] (s0 : State v) (hs : KeysOk s0) (a0 : Acc v) (ha0 : KeysOk a0.state) :
    KeysOk (finish s0 a0).state := by
  unfold finish ended
  split
  · exact hs
  · rename_i a ha
    split
    · exact hs
    · exact settle_keeps (fun a => KeysOk a.state)
        (fun a req rest _ ha b h => runOwn_keys { a with own := rest } ha req h) _ a0 ha0 _ ha

theorem fire_keys (s : State v) (hs : KeysOk s) (t : Option (TimerRef v)) {r : State v × List (Requester × RequestV v.event)} :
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

theorem Step.begins_keys {v : ServiceV} [Runnable v] {s : State v} (hs : KeysOk s) {x : Input v} {a : Acc v}
    (h : begins s x = some a) : KeysOk a.state := by
  have hi := begins_inv h
  cases x with
  | query => exact hi.elim
  | command i caller payload => exact execCommand_keys _ hs _ _ _ hi.2 a (.inl rfl)
  | response to w =>
    obtain ⟨_, value⟩ := w
    obtain ⟨p, _, -, -, rfl⟩ := hi
    exact applyEvents_keys _ _ hs
  | event i value => rw [← hi]; exact applyEvents_keys _ _ hs
  | clock advance =>
    obtain ⟨s', reqs, -, hf, rfl⟩ := hi
    exact (fire_keys { s with now := s.now + advance } hs none hf).congr (start_machines { state := s' } reqs _)
      (start_records { state := s' } reqs _)
  | timer t =>
    obtain ⟨s', reqs, -, hf, rfl⟩ := hi
    exact (fire_keys s hs (some t) hf).congr (start_machines { state := s' } reqs _)
      (start_records { state := s' } reqs _)

theorem step_keys {v : ServiceV} [Runnable v] (s : State v) (hs : KeysOk s) (i : Input v) :
    KeysOk (step v s i).state :=
  step_keeps (KeysOk) hs hs fun s0 e h0 hb =>
    finish_keys s0 h0 e (Step.begins_keys hs (begins_of_cascade hb))

theorem run_keys {v : ServiceV} [Runnable v] :
    (s : State v) → KeysOk s → (is : List (Input v)) → KeysOk (run v s is).1
  | _, hs, [] => hs
  | s, hs, i :: is => run_keys _ (step_keys s hs i) is

end Tazuna.Ir
