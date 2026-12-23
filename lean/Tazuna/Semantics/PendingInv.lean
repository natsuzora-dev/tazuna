import Tazuna.Semantics.Reach
import Tazuna.Semantics.Fire

namespace Tazuna.Ir

variable {T : Program}

def FromRequester (v : ServiceV T) (x : Requester T × RequestV T v.event) : Prop :=
  ∃ r S, (r, S) ∈ requesterShapes v ∧ (∃ kv, x.1 = r.requester kv) ∧ x.2.Reach S

/-- The kind of an external request and the request's place in it. -/
theorem ExternalRequestV.of_kind {e : Ty} {S : List (AnySite T)} (r : ExternalRequestV T e) (hr : (RequestV.external r).Reach S) :
    ∃ (k : ExternalKind T e) (y : (Ty.tuple k.fields).den0 T), k.request y = r ∧ k.InSites S := by
  obtain ⟨hA, hE⟩ := hr
  obtain ⟨name, payload, result, rej, value, ens, onA, hin⟩ := r
  let s : SiteOf T _ := ⟨onA.Γ, onA.toStructureFreeSite⟩
  cases ens with
  | command => exact ⟨⟨name, payload, result, _, .command, s, hin⟩, (value, (), onA.env, ()), rfl, hA, nofun⟩
  | query f =>
    exact ⟨⟨name, payload, result, none, .query ⟨f.Γ, f.toStructureFreeSite⟩, s, hin⟩, (value, f.env, onA.env, ()), rfl, hA,
      fun _ h => by cases h; exact hE f rfl⟩

theorem atShapes_start {v : ServiceV T} {snd : Requester T} {r : ExternalRequestV T v.event} (hs : FromRequester v (snd, .external r))
    {x : String} (hx : r.ownerIn v.declared = some x) (id : Nat) :
    AtShapes (shapes v) ⟨id, snd, x, r⟩ := by
  obtain ⟨q, S, hq, ⟨kv, rfl⟩, hr⟩ := hs
  obtain ⟨k, y, rfl, hin⟩ := r.of_kind hr
  let sh : PendingShape T v.declared v.event := ⟨⟨k, x, hx⟩, q⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ((mem_shapes (sh := sh)).2 ⟨S, hq, hin⟩)
  refine ⟨pendingInj _ j hj (Ty.up (.tuple sh.fields) sh.fields_isStructureFree (kv, y)), (pendingOf_inj id _ j hj _).trans ?_⟩
  simp only [PendingShape.pending]; erw [Ty.down_up]

namespace Step

variable {v : ServiceV T}

/-- Every pending request is of one of the service's shapes. A step keeps it. -/
def PendingInv (s : State v) : Prop := ∀ p ∈ s.pending, AtShapes (shapes v) p

theorem PendingInv.congr {s s' : State v} (h : PendingInv s) (hp : s'.pending = s.pending) : PendingInv s' :=
  fun p hm => h p (hp ▸ hm)

theorem init_inv : PendingInv (State.init v) :=
  by simp [PendingInv, State.init]

def RequestsReach (P : List (AnySite T)) {e : Ty} (reqs : List (Requester T × RequestV T e)) : Prop := ∀ x ∈ reqs, x.2.Reach P

def RequestsFrom (v : ServiceV T) (reqs : List (Requester T × RequestV T v.event)) : Prop := ∀ x ∈ reqs, FromRequester v x

theorem machine_from {m : MachineV T v.data v.event} (hm : m ∈ v.machines) (k : m.key.den0 T)
    {req : RequestV T v.event} (he : req.Reach (m.entry.row (T.code.reached sitesC))) : FromRequester v
        (.machine m.name ⟨m.key, k⟩, req) := by
  refine ⟨.machine m.name m.key m.key_isStructureFree, _, ?_, ⟨(k, ()), rfl⟩, he⟩
  simp only [requesterShapes, List.mem_append, List.mem_map]
  exact .inl ⟨m, hm, rfl⟩

theorem reaction_from {x : ReactionV T v.data v.event} (hx : x ∈ v.reactions) {req : RequestV T v.event}
    (he : req.Reach (x.react.row (T.code.reached sitesC))) : FromRequester v (.reaction x.name, req) := by
  refine ⟨.reaction x.name, _, ?_, ⟨(), rfl⟩, he⟩
  simp only [requesterShapes, List.mem_append, List.mem_map]
  exact .inr ⟨x, hx, rfl⟩

theorem start_inv (a : Acc v) (reqs : List (Requester T × RequestV T v.event))
    (hok : ∀ x ∈ reqs, ReqOk v x.2) (ha : PendingInv a.state) (hf : RequestsFrom v reqs) :
    PendingInv (start a reqs hok).state := by
  induction reqs generalizing a with
  | nil => exact ha
  | cons x reqs ih =>
    obtain ⟨snd, req⟩ := x
    have hsnd : FromRequester v (snd, req) := hf (snd, req) (by simp)
    have hf' : RequestsFrom v reqs := fun y hy => hf y (by simp [hy])
    cases req with
    | external r =>
      simp only [start]
      refine ih _ _ (fun p hp => ?_) hf'
      rcases List.mem_append.1 hp with hp | hp
      · exact ha p hp
      · simp only [List.mem_singleton] at hp; subst hp
        exact atShapes_start hsnd (Option.eq_some_of_isSome _) _
    | own => exact ih _ _ ha hf'

theorem reactMachines_toSigma {d e : Ty} (data : d.den0 T) (now : Int) (ev : e.den0 T) :
    {ms : List (MachineV T d e)} → (xs : Machines ms) →
    (reactMachines data now ev xs).1.toSigma =
        xs.toSigma.map (fun sm => ⟨sm.1, (machineStep data now ev sm.1 sm.2).1⟩) ∧
      (reactMachines data now ev xs).2 = xs.toSigma.flatMap fun sm => (machineStep data now ev sm.1 sm.2).2
  | _, .nil => ⟨rfl, rfl⟩
  | _, .cons insts rest => by
    obtain ⟨h1, h2⟩ := reactMachines_toSigma data now ev rest
    simp [reactMachines, h1, h2]

theorem mem_reactMachines_effs {d e : Ty} (data : d.den0 T) (now : Int) (ev : e.den0 T)
    {ms : List (MachineV T d e)} (xs : Machines ms) : ∀ x ∈ (reactMachines data now ev xs).2,
    ∃ sm ∈ xs.toSigma, x ∈ (machineStep data now ev sm.1 sm.2).2 := by
  simp [(reactMachines_toSigma data now ev xs).2]

theorem enter_from {m : MachineV T v.data v.event} (hm : m ∈ v.machines) (data : v.data.den0 T)
    (now : Int) (key : m.key.den0 T) (st : m.state.den0 T) : RequestsFrom v (enter m data now key st).2 := by
  intro x hx
  simp only [enter, List.mem_map] at hx
  obtain ⟨req, heff, rfl⟩ := hx
  exact machine_from hm key (MachineV.reach_entryAt _ m (fun _ h => h) key st data now req heff)

theorem machineStep_from (data : v.data.den0 T) (now : Int) (ev : v.event.den0 T)
    (m : MachineV T v.data v.event) (insts : Instances m) (hm : m ∈ v.machines) :
    RequestsFrom v (machineStep data now ev m insts).2 := by
  intro x hx
  simp only [machineStep, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, ⟨k, -, rfl⟩, hx⟩ := hx
  revert hx
  unfold reactKey
  split
  · split
    · exact enter_from hm _ _ _ _ x
    · intro hx; cases hx
  · exact enter_from hm _ _ _ _ x

theorem react_from (s : State v) (ev : v.event.den0 T) : RequestsFrom v (react s ev).2 := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨sm, hsm, h⟩ := mem_reactMachines_effs _ s.now ev s.machines x h
    exact machineStep_from _ s.now ev sm.1 sm.2 (PerMachine.fst_mem hsm) x h
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, req, heff, rfl⟩ := h
    exact reaction_from hy (ReactionV.reach_requestsAt _ y (fun _ h => h) ev _ s.now req heff)

theorem applyEvents_inv [Runnable v] (events : List (v.event.den0 T)) :
    (a : Acc v) → PendingInv a.state → PendingInv (applyEvents a events).state := by
  induction events with
  | nil => intro a ha; exact ha
  | cons ev events ih =>
    intro a ha
    exact ih _ (start_inv _ _ _ (ha.congr rfl) (react_from _ _))

theorem execCommand_acc [Runnable v] (a : Acc v) {side : Side} (x : CommandEntry T v.data v.event side)
    (cx : (side.commandContext v.data x.payload).den0 T) {r : Ran v x.rejection} (h : execCommand a x cx = .ok r)
    (a' : Acc v) (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) :
    a' = { a with state := { a.state with fresh := a.state.fresh + 1 } } ∨
      ∃ evs, applyEvents { a with state := { a.state with fresh := a.state.fresh + 1 } } evs = a' := by
  simp only [execCommand] at h
  split at h
  · split at h
    · cases h
    · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact .inr ⟨_, rfl⟩
  · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact .inl rfl

theorem execCommand_inv [Runnable v] (a : Acc v) (ha : PendingInv a.state)
    {side : Side} (x : CommandEntry T v.data v.event side) (cx : (side.commandContext v.data x.payload).den0 T) {r : Ran v x.rejection}
    (h : execCommand a x cx = .ok r) (a' : Acc v) (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) :
    PendingInv a'.state := by
  rcases execCommand_acc a x cx h a' ha' with rfl | ⟨_, rfl⟩
  · exact PendingInv.congr ha rfl
  · exact applyEvents_inv _ { a with state := { a.state with fresh := a.state.fresh + 1 } } (PendingInv.congr ha rfl)

theorem runCommand_inv [Runnable v] (a : Acc v) (ha : PendingInv a.state)
    (x : OwnCommandV T v.data v.event) (payload : x.payload.den0 T)
    (onResponse : Fun T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) {a' : Acc v}
    (h : runCommand a x payload onResponse = .ok a') : PendingInv a'.state := by
  simp only [runCommand, bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i r hr
    have hi := execCommand_inv a ha x _ hr
    split at h
    · cases h; exact applyEvents_inv _ _ (hi _ (.inl rfl))
    · cases h; exact applyEvents_inv _ _ (hi _ (.inr ⟨_, rfl⟩))

theorem runQuery_inv [Runnable v] (a : Acc v) (ha : PendingInv a.state)
    (x : OwnQueryV T v.data) (payload : x.payload.den0 T)
    (onResponse : Fun T (Ty.fn [x.result] (.list v.event))) {a' : Acc v}
    (h : runQuery a x payload onResponse = .ok a') : PendingInv a'.state := by
  simp only [runQuery] at h
  split at h
  · cases h
  · cases h; exact applyEvents_inv _ a ha

theorem runOwn_inv [Runnable v] (a : Acc v) (ha : PendingInv a.state)
    (req : OwnSend v) {a' : Acc v} (h : runOwn a req = .ok a') : PendingInv a'.state := by
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, _, _, _, _, ⟨_, rfl⟩, h⟩ | ⟨x, _, _, _, _, ⟨_, rfl⟩, h⟩
  · exact runCommand_inv a ha x _ _ h
  · exact runQuery_inv a ha x _ _ h

theorem finish_inv [Runnable v] (s0 : State v) (hs : PendingInv s0) (a0 : Acc v)
    (ha0 : PendingInv a0.state) : PendingInv (finish s0 a0).state := by
  unfold finish ended
  split
  · exact hs
  · rename_i a ha
    split
    · exact hs
    · exact settle_keeps (fun a => PendingInv a.state)
        (fun a req rest _ ha b h => runOwn_inv { a with own := rest } ha req h) _ a0 ha0 _ ha

def QueueOk (P : List (AnySite T)) (a : Acc v) : Prop := ∀ x ∈ a.own, x.1.Reach P

theorem start_queue {P : List (AnySite T)} (a : Acc v) (reqs : List (Requester T × RequestV T v.event)) (hok : ∀ x ∈ reqs, ReqOk v x.2)
    (ha : QueueOk P a) (he : RequestsReach P reqs) : QueueOk P (start a reqs hok) := by
  induction reqs generalizing a with
  | nil => exact ha
  | cons x reqs ih =>
    obtain ⟨snd, req⟩ := x
    have hx : req.Reach P := he (snd, req) (by simp)
    have he' : RequestsReach P reqs := fun y hy => he y (by simp [hy])
    cases req with
    | external r => exact ih _ _ ha he'
    | own =>
      refine ih _ _ (fun y hy => ?_) he'
      rcases List.mem_append.1 hy with hy | hy
      · exact ha y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hx

theorem fire_from {s : State v} {t : Option (TimerRef v)} {r : State v × List (Requester T × RequestV T v.event)}
    (h : fire s t = some r) : RequestsFrom v r.2 := fun y hy => by
  obtain ⟨ms, hms, k, st, hy⟩ := mem_fire_eff h y hy
  exact enter_from (PerMachine.fst_mem hms) _ _ _ _ y hy

theorem fire_inv {s : State v} (hs : PendingInv s) {t : Option (TimerRef v)}
    {r : State v × List (Requester T × RequestV T v.event)} (h : fire s t = some r) : PendingInv r.1 := by
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 (fire_eq s t ▸ h)
  exact hs.congr rfl

end Step

open Step

theorem Step.begins_stepInv {v : ServiceV T} [Runnable v]
    {s : State v} (hs : PendingInv s) {x : Input v} {a : Acc v}
    (h : begins s x = some a) :
    PendingInv a.state := by
  have hi := begins_inv h
  have tick_inv : ∀ time t, TickStarts s time t a → PendingInv a.state := fun time t hi => by
    obtain ⟨s', reqs, -, hf, h⟩ := hi
    rw [← h]
    exact start_inv { state := s' } reqs _ (fire_inv (s := { s with now := time }) (hs.congr rfl) hf) (fire_from hf)
  cases x with
  | query => exact hi.elim
  | command i caller payload => exact execCommand_inv _ hs _ _ hi.2 a (.inl rfl)
  | response to w =>
    obtain ⟨_, value⟩ := w
    obtain ⟨p, _, -, -, happ⟩ := hi
    rw [← happ]
    refine applyEvents_inv _ _ ?_
    exact fun p hp => hs p (List.mem_filter.1 hp).1
  | event i value => rw [← hi]; exact applyEvents_inv _ _ hs
  | clock advance => exact tick_inv _ _ hi
  | timer t => exact tick_inv _ _ hi

theorem step_inv {v : ServiceV T} [Runnable v] (s : State v) (hs : PendingInv s) (i : Input v) : PendingInv (step v s i).state :=
  step_keeps PendingInv hs (PendingInv.congr hs rfl) fun s0 e h0 hb =>
    finish_inv s0 h0 e (Step.begins_stepInv hs (begins_of_cascade hb))

theorem run_inv {v : ServiceV T} [Runnable v] : (s : State v) → PendingInv s → (is : List (Input v)) → PendingInv (run v s is).1
  | _, hs, [] => hs
  | s, hs, i :: is => run_inv _ (step_inv s hs i) is

end Tazuna.Ir
