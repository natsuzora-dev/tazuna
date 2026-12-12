import Tazuna.Semantics.FaultCover
import Tazuna.Semantics.Sends
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Fire

namespace Tazuna.Ir

open Step

section
variable {v : ServiceV}

theorem ownCommand_isSome {n : HandleName} {i j : Ty}
    (h : ∃ x ∈ v.commands, x.handle = n ∧ x.payload = i ∧ x.rejection = j) :
    (Step.ownCommand (v := v) n i j).isSome = true := by
  obtain ⟨x, hx, rfl, rfl, rfl⟩ := h
  unfold Step.ownCommand
  rw [List.findSome?_isSome_iff]
  refine ⟨⟨x, hx⟩, List.mem_attach _ _, ?_⟩
  obtain ⟨⟨hi'⟩, e1⟩ := Option.isSome_iff_exists.1 (Ty_same_self x.payload)
  obtain ⟨⟨hj'⟩, e2⟩ := Option.isSome_iff_exists.1 (Ty_same_self x.rejection)
  simp only [beq_self_eq_true, ite_true, e1, e2, Option.isSome_some]

theorem ownQuery_isSome {n : HandleName} {i o : Ty}
    (h : ∃ x ∈ v.queries, x.handle = n ∧ x.payload = i ∧ x.result = o) :
    (Step.ownQuery (v := v) n i o).isSome = true := by
  obtain ⟨x, hx, rfl, rfl, rfl⟩ := h
  unfold Step.ownQuery
  rw [List.findSome?_isSome_iff]
  refine ⟨⟨x, hx⟩, List.mem_attach _ _, ?_⟩
  obtain ⟨⟨hi'⟩, e1⟩ := Option.isSome_iff_exists.1 (Ty_same_self x.payload)
  obtain ⟨⟨ho'⟩, e2⟩ := Option.isSome_iff_exists.1 (Ty_same_self x.result)
  simp only [beq_self_eq_true, ite_true, e1, e2, Option.isSome_some]

/-- The own request targets a fault breaks are the service's. -/
def ReqAtomsIn (v : ServiceV) (f : Fault) : Prop :=
  ∀ n, FaultTarget.ownRequest n ∈ f.atoms → FaultTarget.ownRequest n ∈ faultTargetsOf v

/-- A part of a step that ends, when it faults, with a fault breaking only own request targets the service has. -/
def ErrsIn (v : ServiceV) {α : Type} (e : Except Fault α) : Prop := ∀ f, e = .error f → ReqAtomsIn v f

theorem reqAtoms_ensures (c : String) (rs : List String) : ReqAtomsIn v (.ensures c rs) := by
  intro n hn
  simp [Fault.atoms] at hn

theorem reqAtoms_invariant (bs : List InvariantRule) : ReqAtomsIn v (.invariant bs) := by
  intro n hn
  simp [Fault.atoms] at hn

theorem reqAtoms_cascade : ReqAtomsIn v .cascadeLimit := by
  intro n hn
  simp [Fault.atoms] at hn

theorem reqAtoms_ownRequest {n : String} {rs : List String} (h : FaultTarget.ownRequest n ∈ faultTargetsOf v) :
    ReqAtomsIn v (.invalidOwnRequest n rs) := by
  intro m hm
  simp only [Fault.atoms, List.mem_singleton, FaultTarget.ownRequest.injEq] at hm
  exact hm ▸ h

theorem ownRequest_command {x : CommandV v.records v.event v.caller} (hx : x ∈ v.commands) (ho : ownIn x.callers = true) :
    FaultTarget.ownRequest x.name ∈ faultTargetsOf v :=
  (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (by
    simp only [List.mem_append, List.mem_filterMap]
    exact .inl (.inr ⟨x, hx, by simp [ho]⟩))

theorem ownRequest_query {x : QueryV v.records v.caller} (hx : x ∈ v.queries) (ho : ownIn x.callers = true) :
    FaultTarget.ownRequest x.name ∈ faultTargetsOf v :=
  (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (by
    simp only [List.mem_append, List.mem_filterMap]
    exact .inr ⟨x, hx, by simp [ho]⟩)

theorem errsIn_bind {α β : Type} {x : Except Fault α} {k : α → Except Fault β} (hx : ErrsIn v x)
    (hk : ∀ a, ErrsIn v (k a)) : ErrsIn v (x >>= k) := by
  cases hxe : x with
  | error e => intro f hf; cases hf; exact hx _ hxe
  | ok a => exact hk a

variable [Runnable v]

theorem execCommand_runs (a : Acc v) (x : CommandV v.records v.event v.caller) (caller : (Ty.origin v.caller).den0)
    (payload : x.payload.den0) : ErrsIn v (execCommand a x caller payload) := by
  intro f hf
  unfold execCommand at hf
  dsimp only at hf
  split at hf
  · split at hf
    · cases hf; exact reqAtoms_ensures _ _
    · cases hf
  · cases hf

theorem runCommand_runs (a : Acc v) {x : CommandV v.records v.event v.caller} (hx : x ∈ v.commands)
    (ho : ownIn x.callers = true) (payload : x.payload.den0)
    (onResponse : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) :
    ErrsIn v (runCommand a x payload onResponse) := by
  unfold runCommand
  split
  · intro f hf; cases hf; exact reqAtoms_ownRequest (ownRequest_command hx ho)
  refine errsIn_bind (execCommand_runs a x own payload) fun r => ?_
  cases r with
  | accepted => intro f hf; cases hf
  | rejected => intro f hf; cases hf

theorem runQuery_runs (a : Acc v) {x : QueryV v.records v.caller} (hx : x ∈ v.queries)
    (ho : ownIn x.callers = true) (payload : x.payload.den0)
    (onResponse : Fun (Ty.fn [x.result] (.list v.event))) : ErrsIn v (runQuery a x payload onResponse) := by
  unfold runQuery
  split
  · intro f hf; cases hf; exact reqAtoms_ownRequest (ownRequest_query hx ho)
  · intro f hf; cases hf

theorem runOwn_runs (a : Acc v) (req : OwnSend v) : ErrsIn v (runOwn a req) := by
  obtain ⟨req, he⟩ := req
  cases req with
  | command name c i j value onResponse =>
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 he.2.1
    have hn := ownCommand_name ey
    have hy := Option.get_of_eq_some he.2.1 ey
    have hown := he.2.2
    dsimp only [runOwn]
    rw [hy]
    obtain ⟨x, hmem, hi, hj⟩ := y
    subst hi hj
    exact runCommand_runs a hmem (hown x hmem hn) _ _
  | query name c i o value onResponse =>
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 he.2.1
    have hn := ownQuery_name ey
    have hy := Option.get_of_eq_some he.2.1 ey
    have hown := he.2.2
    dsimp only [runOwn]
    rw [hy]
    obtain ⟨x, hmem, hi, ho⟩ := y
    subst hi ho
    exact runQuery_runs a hmem (hown x hmem hn) _ _

theorem settle_runs : (fuel : Nat) → (a : Acc v) → ErrsIn v (settle fuel a)
  | fuel, a => by
    rw [settle.eq_def]
    split
    · intro f hf; cases hf
    · intro f hf; cases hf; exact reqAtoms_cascade
    · exact errsIn_bind (runOwn_runs _ _) fun b => settle_runs _ b

theorem finish_runs (s0 : State v) (a : Acc v) :
    ∀ f, (finish s0 a).outcome = .halted (.fault f) → ReqAtomsIn v f := by
  intro f hf
  unfold finish ended at hf
  cases hse : settle v.cascadeLimitNat a with
  | error e =>
    rw [hse] at hf
    obtain rfl : e = f := by simpa using hf
    exact settle_runs v.cascadeLimitNat a e hse
  | ok a =>
    rw [hse] at hf
    simp only at hf
    split at hf
    · cases hf; exact reqAtoms_invariant _
    · cases hf

/-- Every own request target a step's fault breaks is the service's. -/
theorem step_effAtoms (s : State v) (x : Input v) :
    ∀ f, (step v s x).outcome = .halted (.fault f) → ReqAtomsIn v f := by
  refine Step.step_cases (fun r hb f hf => ?_) (fun a _ => finish_runs _ a)
  have h := Step.done_inv hb
  cases x with
  | command i caller payload =>
    obtain ⟨w, rfl, -⟩ | ⟨b, j, rfl, -⟩ | ⟨f', rfl, -, he⟩ := h <;> cases hf
    exact execCommand_runs _ _ _ _ f he
  | query => obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := h <;> cases hf
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨rfl, -⟩ | ⟨p, e, rs, -, -, -, rfl⟩ := h <;> cases hf
  | event => exact h.elim
  | clock | timer => obtain ⟨-, rfl⟩ | ⟨-, -, rfl⟩ := h <;> cases hf

/-- Every target a step's fault breaks is one of `faultTargetsOf`: the requests the service's reactions, machines and
timers start are ones it starts (`Runnable`). -/
theorem faultTargets_cover_runnable (s : State v) (x : Input v) (f : Fault)
    (hf : (step v s x).outcome = .halted (.fault f)) : ∀ a ∈ f.atoms, a ∈ faultTargetsOf v := by
  intro a ha
  rcases faultTargets_cover s x f hf a ha with h | ⟨n, rfl⟩
  · exact h
  · exact step_effAtoms s x f hf n ha

end

section
variable {v : ServiceV}
  (hm : ∀ m ∈ v.machines, ∀ key st records now, ∀ req ∈ m.entryAt key st records now, ReqOk v req)
  (hr : ∀ x ∈ v.reactions, ∀ ev records now, ∀ req ∈ x.requestsAt ev records now, ReqOk v req)

include hm in
theorem enter_effOk {m : MachineV v.records v.event} (hmv : m ∈ v.machines) (records : v.records.den0) (now : Int)
    (key : m.key.den0) (st : m.state.den0) : ∀ x ∈ (enter m records now key st).2, ReqOk v x.2 := by
  intro x hx
  simp only [enter, List.mem_map] at hx
  obtain ⟨req, heff, rfl⟩ := hx
  exact hm m hmv key st records now req heff

include hm hr in
/-- A service whose machines' and reactions' request functions give only requests it starts is `Runnable`. -/
theorem Runnable.of_requests : Runnable v := by
  refine ⟨fun st ev => ?_, fun st t r h x hx => ?_⟩
  · let records := v.apply.fn (.inl (st.records, st.now, ()), ev, ())
    have hms := mem_reactMachines_effs records st.now ev st.machines
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨sm, hsm, h⟩ := hms x h
      simp only [machineStep, List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, ⟨k, -, rfl⟩, h⟩ := h
      revert h
      unfold reactKey
      split
      · split
        · exact enter_effOk hm (PerMachine.fst_mem hsm) _ _ _ _ x
        · intro h; cases h
      · exact enter_effOk hm (PerMachine.fst_mem hsm) _ _ _ _ x
    · simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨y, hy, req, heff, rfl⟩ := h
      exact hr y hy ev records st.now req heff
  · obtain ⟨ms, hms, k, s', hx⟩ := mem_fire_eff h x hx
    exact enter_effOk hm (PerMachine.fst_mem hms) _ _ _ _ x hx

end

section
variable {s : SpecV} {P : List AnySite} {v : ServiceV} (chk : Checked P v) (hv : v ∈ s.services)
  (hnamed : ∀ r ∈ rootFuns v, ∀ h ∈ r.2.uses handlesC, h.Named s)

include chk hv in
/-- A request whose handles are named handles of the spec and whose own requests send handles the service sends is one
the service starts: check lists what it sends, a `OwnAllowed` one admits the service (`CommandV.own`), and check
declares what it requests. -/
theorem reqOk_of_sent {H : List HandleSite} (hH : ∀ h ∈ H, h.Named s) (req : RequestV v.event)
    (h : Sent H v.sentHandles (.dsl .request [v.event]) req) : ReqOk v req := by
  cases req with
  | external r =>
    have hd := hH _ h
    have hext : r.site.kind.isExternal = true := by
      cases hr : r.rejection <;> simp [ExternalRequestV.site, hr, HandleSite.kind, DeclKind.isExternal]
    simp only [HandleSite.Named, hext] at hd
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hd
    obtain ⟨xd, hxd, hb⟩ := List.any_eq_true.1 (hd v hv)
    simp only [ReqOk, ExternalRequestV.ownerIn, requestOwner, Option.isSome_map, List.find?_isSome]
    refine ⟨xd, hxd, ?_⟩
    obtain ⟨_, d⟩ := xd
    cases hr : r.rejection <;>
      simp_all [ExternalRequestV.site, HandleSite.handle, HandleSite.declaredBy, HandleSite.kind, HandleSite.types,
        requestDeclaredBy]
  | own o =>
    cases o with
    | command n c i j value onResponse =>
      obtain ⟨rr, hm⟩ := h
      have hl := chk.sends _ hm
      simp only [ServiceV.lists, Bool.and_eq_true, List.any_eq_true] at hl
      obtain ⟨hc, x, hx, hnm⟩ := hl
      obtain ⟨rfl, rfl, rfl, hk⟩ := HandleSite.names_command.1 hnm
      refine ⟨hc, ownCommand_isSome ⟨x, hx, rfl, rfl, rfl⟩, fun y hy hyn => ?_⟩
      obtain rfl : y = x := nodup_map_inj (List.nodup_append.1 chk.requests).1 hy hx (congrArg (·.name) hyn)
      exact y.own hk
    | query n c i o value onResponse =>
      obtain ⟨rr, hm⟩ := h
      have hl := chk.sends _ hm
      simp only [ServiceV.lists, Bool.and_eq_true, List.any_eq_true] at hl
      obtain ⟨hc, x, hx, hnm⟩ := hl
      obtain ⟨rfl, rfl, rfl, hk⟩ := HandleSite.names_query.1 hnm
      refine ⟨hc, ownQuery_isSome ⟨x, hx, rfl, rfl, rfl⟩, fun y hy hyn => ?_⟩
      obtain rfl : y = x := nodup_map_inj (List.nodup_append.1 chk.requests).2.1 hy hx (congrArg (·.name) hyn)
      exact y.own hk

/-- A root function's value holds only the handles it uses and sends only what the service sends. -/
theorem root_sent {r : AnyClosure} (hr : r ∈ rootFuns v) : Sent (r.2.uses handlesC) v.sentHandles r.1 r.2.eval :=
  Closure.sent r.2 (fun _ hx => hx)
    (fun w hw _ hx => List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, List.mem_append_left _ hw, hx⟩⟩)

include chk hv hnamed

theorem machine_effOk {m : MachineV v.records v.event} (hm : m ∈ v.machines) (key : m.key.den0) (st : m.state.den0)
    (records : v.records.den0) (now : Int) : ∀ req ∈ m.entryAt key st records now, ReqOk v req := by
  intro req heff
  have hr : m.entry.any ∈ rootFuns v :=
    List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inr
      (List.mem_flatMap.2 ⟨m, hm, by simp⟩))))))))
  have hs := root_sent hr (Ty.up _ m.entry.hps (.inl (records, key, st, now, ()), ()))
    (sents_isStructureFree _ (by simpa [Ty.isStructureFree] using m.entry.hps) _)
  exact reqOk_of_sent chk hv (fun h hh => hnamed _ hr h hh) req (hs req heff)

theorem reaction_effOk {x : ReactionV v.records v.event} (hx : x ∈ v.reactions) (ev : v.event.den0)
    (records : v.records.den0) (now : Int) : ∀ req ∈ x.requestsAt ev records now, ReqOk v req := by
  intro req heff
  have hr : x.react.any ∈ rootFuns v :=
    List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2 ⟨x, hx, rfl⟩))))))
  have hs := root_sent hr (Ty.up _ x.react.hps (.inl (records, now, ()), ev, ()))
    (sents_isStructureFree _ (by simpa [Ty.isStructureFree] using x.react.hps) _)
  exact reqOk_of_sent chk hv (fun h hh => hnamed _ hr h hh) req (hs req heff)

/-- Check proves a service it passes `Runnable`: a request's handle is one its functions write (`Sent`), which check
lists or declares. -/
theorem runnable_of_checked : Runnable v :=
  Runnable.of_requests (fun _ hm => machine_effOk chk hv hnamed hm) (fun _ hx => reaction_effOk chk hv hnamed hx)

end

end Tazuna.Ir
