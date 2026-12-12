import Tazuna.Semantics.Reach
import Tazuna.Semantics.Fire

namespace Tazuna.Ir

def FromRequester (v : ServiceV) (x : Requester × RequestV v.event) : Prop :=
  ∃ ks sd S, ⟨ks, sd, S⟩ ∈ requesterShapes v ∧ (Ty.tuple ks).isStructureFree = true ∧ (∃ kv, x.1 = sd.requester kv) ∧ x.2.Reach S

theorem ownerIn_mem {e : Ty} {r : ExternalRequestV e} {ds : List (String × ExternalDeclaredV)} {x : String} (h : r.ownerIn ds = some x) :
    ∃ d, (x, d) ∈ ds ∧ r.declaredBy (x, d) = true := by
  simp only [ExternalRequestV.ownerIn, Step.requestOwner, Option.map_eq_some_iff] at h
  obtain ⟨⟨x', d⟩, hf, rfl⟩ := h
  exact ⟨d, List.mem_of_find?_eq_some hf, List.find?_some hf⟩

theorem atShapes_of {v : ServiceV} {P0 : List AnySite} (hP : SitesUnique P0) (hv : v.Reach P0) {P : List AnySite}
    {ks : List Ty} {sd : RequesterShape ks}
    (hsd : ⟨ks, sd, P⟩ ∈ requesterShapes v) (hks : (Ty.tuple ks).isStructureFree = true) {rq : ExternalShape v.event}
    (hrq : rq ∈ externalShapes v P) (id : Nat) (fx : Ty.dens (PendingShape.fields { rq with ks, requester := sd, hks })) :
    AtShapes (shapes v) (PendingShape.pending { rq with ks, requester := sd, hks } id fx) := by
  have hsh : ({ rq with ks, requester := sd, hks } : PendingShape v.event) ∈ shapes v := by
    refine mem_shapes hP hv ?_
    simp only [allShapes, List.mem_flatMap]
    exact ⟨⟨ks, sd, P⟩, hsd, by simp only [hks, dite_true]; exact List.mem_map.2 ⟨rq, hrq, rfl⟩⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hsh
  refine ⟨pendingInj _ j hj fx, ?_⟩
  rw [pendingOf_inj]
  rfl

theorem atShapes_start {v : ServiceV} {P0 : List AnySite} (hP : SitesUnique P0) (hv : v.Reach P0) {snd : Requester} {r : ExternalRequestV v.event} (hs : FromRequester v (snd, .external r))
    {x : String} (hx : r.ownerIn v.declared = some x) (id : Nat) :
    AtShapes (shapes v) ⟨id, snd, x, r⟩ := by
  obtain ⟨ks, sd, P, hsd, hks, ⟨kv, rfl⟩, hr⟩ := hs
  obtain ⟨d, hd, hpred⟩ := ownerIn_mem hx
  obtain ⟨hA, hE, hin⟩ := hr
  obtain ⟨name, payload, result, rej, value, ens, onA⟩ := r
  simp only [ExternalRequestV.declaredBy, Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key] at hpred
  dsimp only at hA hE hin hpred
  cases d with
  | externalCommand n i o j _ =>
    cases rej with
    | none => simp [DeclaredV.kind] at hpred
    | some j' =>
      simp only [DeclaredV.types, Option.toList_some, List.cons_append, List.nil_append,
        List.cons.injEq, and_true] at hpred
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hpred
      cases ens with
      | command =>
        have hf : (Ty.tuple [i, .tuple [], .tuple onA.Γ]).isStructureFree = true := by
          have h1 := onA.source.hΓ; simp only [Ty.isStructureFree, Ty.isStructureFrees] at h1 ⊢; simp [hin, h1]
        let rq : ExternalShape v.event := ⟨x, n, i, o, some j, .command, onA.Γ, onA.toStructureFreeSite, hf⟩
        have hrq : rq ∈ externalShapes v P := by
          simp only [externalShapes, externalShapesAt, List.mem_flatMap]
          refine ⟨(x, .externalCommand n i o j _), hd, ?_⟩
          simp only [List.mem_filterMap]
          exact ⟨⟨onA.Γ, onA.toStructureFreeSite⟩, mem_sitesOf_self hA, by split <;> first | rfl | contradiction⟩
        have h := atShapes_of hP hv hsd hks hrq id (Ty.up _ (PendingShape.hStructureFree _) (kv, value, (), onA.env, ()))
        have e : PendingShape.pending { rq with ks, requester := sd, hks } id
            (Ty.up _ (PendingShape.hStructureFree _) (kv, value, (), onA.env, ())) =
            ⟨id, sd.requester kv, x, ⟨n, i, o, some j, value, .command, onA⟩⟩ := by
          simp only [PendingShape.pending]; erw [Ty.down_up]; rfl
        exact e ▸ h
  | externalQuery n i o _ _ =>
    cases rej with
    | some _ => simp [DeclaredV.kind] at hpred
    | none =>
      simp only [DeclaredV.types, Option.toList_none, List.append_nil, List.cons.injEq,
        and_true] at hpred
      obtain ⟨-, rfl, rfl, rfl⟩ := hpred
      cases ens with
      | query f =>
        have hf : (Ty.tuple [i, .tuple f.Γ, .tuple onA.Γ]).isStructureFree = true := by
          have h1 := onA.source.hΓ; have h2 := f.source.hΓ
          simp only [Ty.isStructureFree, Ty.isStructureFrees] at h1 h2 ⊢; simp [hin, h1, h2]
        let rq : ExternalShape v.event := ⟨x, n, i, o, none, .query ⟨f.Γ, f.toStructureFreeSite⟩, onA.Γ, onA.toStructureFreeSite, hf⟩
        have hrq : rq ∈ externalShapes v P := by
          simp only [externalShapes, externalShapesAt, List.mem_flatMap]
          refine ⟨(x, .externalQuery n i o _ _), hd, ?_⟩
          refine List.mem_flatMap.2 ⟨⟨f.Γ, f.toStructureFreeSite⟩, mem_sitesOf_self (hE f rfl), ?_⟩
          simp only [List.mem_filterMap]
          exact ⟨⟨onA.Γ, onA.toStructureFreeSite⟩, mem_sitesOf_self hA, by split <;> first | rfl | contradiction⟩
        have h := atShapes_of hP hv hsd hks hrq id (Ty.up _ (PendingShape.hStructureFree _) (kv, value, f.env, onA.env, ()))
        have e : PendingShape.pending { rq with ks, requester := sd, hks } id
            (Ty.up _ (PendingShape.hStructureFree _) (kv, value, f.env, onA.env, ())) =
            ⟨id, sd.requester kv, x, ⟨n, i, o, none, value, .query f, onA⟩⟩ := by
          simp only [PendingShape.pending]; erw [Ty.down_up]; rfl
        exact e ▸ h
  | _ => cases rej <;> simp [DeclaredV.kind] at hpred

namespace Step

variable (P : List AnySite) {v : ServiceV}

structure PendingInv (s : State v) : Prop where
  reach : ∀ p ∈ s.pending, (RequestV.external p.request).Reach P
  shaped : ∀ p ∈ s.pending, AtShapes (shapes v) p

variable {P}

theorem PendingInv.congr {s s' : State v} (h : PendingInv P s) (hp : s'.pending = s.pending) : PendingInv P s' :=
  ⟨hp ▸ h.reach, hp ▸ h.shaped⟩

theorem init_inv : PendingInv P (State.init v) :=
  ⟨by simp [State.init], by simp [State.init]⟩

def RequestsReach (P : List AnySite) {e : Ty} (reqs : List (Requester × RequestV e)) : Prop := ∀ x ∈ reqs, x.2.Reach P

def RequestsFrom (v : ServiceV) (reqs : List (Requester × RequestV v.event)) : Prop := ∀ x ∈ reqs, FromRequester v x

theorem machine_from {m : MachineV v.records v.event} (hm : m ∈ v.machines) (k : m.key.den0)
    {req : RequestV v.event} (he : req.Reach (m.entry.uses sitesC)) : FromRequester v (.machine m.name ⟨m.key, k⟩, req) := by
  have hk : m.key.isStructureFree = true := by
    have h := m.on.ht
    simp only [Ty.machineContext, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h
    exact h.1.1.1.2.1
  refine ⟨[m.key], .machine m.name m.key, _, ?_, by simp [Ty.isStructureFree, Ty.isStructureFrees, hk], ⟨(k, ()), rfl⟩, he⟩
  simp only [requesterShapes, List.mem_append, List.mem_map]
  exact .inl ⟨m, hm, rfl⟩

theorem reaction_from {x : ReactionV v.records v.event} (hx : x ∈ v.reactions) {req : RequestV v.event}
    (he : req.Reach (x.react.uses sitesC)) : FromRequester v (.reaction x.name, req) := by
  refine ⟨[], .reaction x.name, _, ?_, rfl, ⟨(), rfl⟩, he⟩
  simp only [requesterShapes, List.mem_append, List.mem_map]
  exact .inr ⟨x, hx, rfl⟩

theorem start_inv (hP : SitesUnique P) (hv : v.Reach P) (a : Acc v) (reqs : List (Requester × RequestV v.event))
    (hok : ∀ x ∈ reqs, ReqOk v x.2) (ha : PendingInv P a.state) (he : RequestsReach P reqs) (hf : RequestsFrom v reqs) :
    PendingInv P (start a reqs hok).state := by
  induction reqs generalizing a with
  | nil => exact ha
  | cons x reqs ih =>
    obtain ⟨snd, req⟩ := x
    have hx : req.Reach P := he (snd, req) (by simp)
    have hsnd : FromRequester v (snd, req) := hf (snd, req) (by simp)
    have he' : RequestsReach P reqs := fun y hy => he y (by simp [hy])
    have hf' : RequestsFrom v reqs := fun y hy => hf y (by simp [hy])
    cases req with
    | external r =>
      simp only [start]
      refine ih _ _ ⟨fun p hp => ?_, fun p hp => ?_⟩ he' hf'
      · rcases List.mem_append.1 hp with hp | hp
        · exact ha.reach p hp
        · simp only [List.mem_singleton] at hp; subst hp; exact hx
      · rcases List.mem_append.1 hp with hp | hp
        · exact ha.shaped p hp
        · simp only [List.mem_singleton] at hp; subst hp
          exact atShapes_start hP hv hsnd (Option.eq_some_of_isSome _) _
    | own => exact ih _ _ ha he' hf'

theorem enter_reach {r e : Ty} (m : MachineV r e) (hm : m.Reach P) (records : r.den0) (now : Int)
    (key : m.key.den0) (st : m.state.den0) : RequestsReach P (enter m records now key st).2 := by
  intro x hx
  simp only [enter, List.mem_map] at hx
  obtain ⟨req, heff, rfl⟩ := hx
  exact MachineV.reach_entryAt P m hm.entry.used key st records now req heff

theorem reactKey_reach {r e : Ty} (m : MachineV r e) (hm : m.Reach P) (insts : List (Instance m))
    (records : r.den0) (now : Int) (ev : e.den0) (k : m.key.den0) : RequestsReach P (reactKey m insts records now ev k).2 := by
  unfold reactKey
  split
  · split
    · exact enter_reach m hm _ _ _ _
    · intro x hx; cases hx
  · exact enter_reach m hm _ _ _ _

theorem machineStep_reach {r e : Ty} (records : r.den0) (now : Int) (ev : e.den0)
    (m : MachineV r e) (insts : Instances m) (hm : m.Reach P) : RequestsReach P (machineStep records now ev m insts).2 := by
  intro x hx
  simp only [machineStep, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, ⟨k, -, rfl⟩, hx⟩ := hx
  exact reactKey_reach m hm insts.1 records now ev k x hx

theorem reactMachines_toSigma {r e : Ty} (records : r.den0) (now : Int) (ev : e.den0) :
    {ms : List (MachineV r e)} → (xs : Machines ms) →
    (reactMachines records now ev xs).1.toSigma =
        xs.toSigma.map (fun sm => ⟨sm.1, (machineStep records now ev sm.1 sm.2).1⟩) ∧
      (reactMachines records now ev xs).2 = xs.toSigma.flatMap fun sm => (machineStep records now ev sm.1 sm.2).2
  | _, .nil => ⟨rfl, rfl⟩
  | _, .cons insts rest => by
    obtain ⟨h1, h2⟩ := reactMachines_toSigma records now ev rest
    simp [reactMachines, h1, h2]

theorem mem_reactMachines_effs {r e : Ty} (records : r.den0) (now : Int) (ev : e.den0)
    {ms : List (MachineV r e)} (xs : Machines ms) : ∀ x ∈ (reactMachines records now ev xs).2,
    ∃ sm ∈ xs.toSigma, x ∈ (machineStep records now ev sm.1 sm.2).2 := by
  simp [(reactMachines_toSigma records now ev xs).2]

theorem enter_from {m : MachineV v.records v.event} (hm : m ∈ v.machines) (records : v.records.den0)
    (now : Int) (key : m.key.den0) (st : m.state.den0) : RequestsFrom v (enter m records now key st).2 := by
  intro x hx
  simp only [enter, List.mem_map] at hx
  obtain ⟨req, heff, rfl⟩ := hx
  exact machine_from hm key (MachineV.reach_entryAt _ m (fun _ h => h) key st records now req heff)

theorem machineStep_from (records : v.records.den0) (now : Int) (ev : v.event.den0)
    (m : MachineV v.records v.event) (insts : Instances m) (hm : m ∈ v.machines) :
    RequestsFrom v (machineStep records now ev m insts).2 := by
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

theorem react_inv (hv : v.Reach P) (s : State v) (ev : v.event.den0) (hs : PendingInv P s) :
    PendingInv P (react s ev).1 ∧ RequestsReach P (react s ev).2 ∧ RequestsFrom v (react s ev).2 := by
  let records := v.apply.fn (.inl (s.records, s.now, ()), ev, ())
  have hm := mem_reactMachines_effs records s.now ev s.machines
  refine ⟨⟨hs.reach, hs.shaped⟩, fun x hx => ?_, fun x hx => ?_⟩ <;>
    rcases List.mem_append.1 hx with h | h
  · obtain ⟨sm, hsm, h⟩ := hm x h
    exact machineStep_reach records s.now ev sm.1 sm.2 (hv.machines _ (PerMachine.fst_mem hsm)) x h
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, req, heff, rfl⟩ := h
    exact ReactionV.reach_requestsAt P y (hv.reactions y hy).used ev records s.now req heff
  · obtain ⟨sm, hsm, h⟩ := hm x h
    exact machineStep_from records s.now ev sm.1 sm.2 (PerMachine.fst_mem hsm) x h
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, req, heff, rfl⟩ := h
    exact reaction_from hy (ReactionV.reach_requestsAt _ y (fun _ h => h) ev records s.now
      req heff)

theorem applyEvents_inv [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) (events : List v.event.den0) :
    (a : Acc v) → PendingInv P a.state → PendingInv P (applyEvents a events).state := by
  induction events with
  | nil => intro a ha; exact ha
  | cons ev events ih =>
    intro a ha
    obtain ⟨hs, he, hf⟩ := react_inv hv a.state ev ha
    exact ih _ (start_inv hP hv _ _ _ hs he hf)

theorem execCommand_acc [Runnable v] (a : Acc v) (x : CommandV v.records v.event v.caller)
    (caller : (Ty.origin v.caller).den0) (payload : x.payload.den0) {r : Ran v x.rejection} (h : execCommand a x caller payload = .ok r)
    (a' : Acc v) (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) :
    a' = { a with state := { a.state with fresh := a.state.fresh + 1 } } ∨
      ∃ evs, applyEvents { a with state := { a.state with fresh := a.state.fresh + 1 } } evs = a' := by
  simp only [execCommand] at h
  split at h
  · split at h
    · cases h
    · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact .inr ⟨_, rfl⟩
  · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact .inl rfl

theorem execCommand_inv [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) (a : Acc v) (ha : PendingInv P a.state)
    (x : CommandV v.records v.event v.caller) (caller : (Ty.origin v.caller).den0) (payload : x.payload.den0) {r : Ran v x.rejection}
    (h : execCommand a x caller payload = .ok r) (a' : Acc v) (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) :
    PendingInv P a'.state := by
  rcases execCommand_acc a x caller payload h a' ha' with rfl | ⟨_, rfl⟩
  · exact PendingInv.congr ha rfl
  · exact applyEvents_inv hP hv _ { a with state := { a.state with fresh := a.state.fresh + 1 } } (PendingInv.congr ha rfl)

theorem runCommand_inv [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) (a : Acc v) (ha : PendingInv P a.state)
    (x : CommandV v.records v.event v.caller) (payload : x.payload.den0)
    (onResponse : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) {a' : Acc v}
    (h : runCommand a x payload onResponse = .ok a') : PendingInv P a'.state := by
  simp only [runCommand, bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i r hr
    have hi := execCommand_inv hP hv a ha x own payload hr
    split at h
    · cases h; exact applyEvents_inv hP hv _ _ (hi _ (.inl rfl))
    · cases h; exact applyEvents_inv hP hv _ _ (hi _ (.inr ⟨_, rfl⟩))

theorem runQuery_inv [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) (a : Acc v) (ha : PendingInv P a.state)
    (x : QueryV v.records v.caller) (payload : x.payload.den0)
    (onResponse : Fun (Ty.fn [x.result] (.list v.event))) {a' : Acc v}
    (h : runQuery a x payload onResponse = .ok a') : PendingInv P a'.state := by
  simp only [runQuery] at h
  split at h
  · cases h
  · cases h; exact applyEvents_inv hP hv _ { a with state := { a.state with fresh := a.state.fresh + 1 } } ⟨ha.1, ha.2⟩

theorem runOwn_inv [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) (a : Acc v) (ha : PendingInv P a.state)
    (req : OwnSend v) {a' : Acc v} (h : runOwn a req = .ok a') : PendingInv P a'.state := by
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, _, -, _, _, _, rfl, h⟩ | ⟨x, _, _, _, _, rfl, h⟩
  · exact runCommand_inv hP hv a ha x _ _ h
  · exact runQuery_inv hP hv a ha x _ _ h

theorem finish_inv [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) (s0 : State v) (hs : PendingInv P s0) (a0 : Acc v)
    (ha0 : PendingInv P a0.state) : PendingInv P (finish s0 a0).state := by
  unfold finish ended
  split
  · exact hs
  · rename_i a ha
    split
    · exact hs
    · exact settle_keeps (fun a => PendingInv P a.state)
        (fun a req rest _ ha b h => runOwn_inv hP hv { a with own := rest } ha req h) _ a0 ha0 _ ha

def QueueOk (P : List AnySite) (a : Acc v) : Prop := ∀ x ∈ a.own, x.1.Reach P

theorem start_queue (a : Acc v) (reqs : List (Requester × RequestV v.event)) (hok : ∀ x ∈ reqs, ReqOk v x.2)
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

theorem applyEvents_queue [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) (events : List v.event.den0) :
    (a : Acc v) → PendingInv P a.state → QueueOk P a → QueueOk P (applyEvents a events) := by
  induction events with
  | nil => intro a _ hq; exact hq
  | cons ev events ih =>
    intro a ha hq
    obtain ⟨hs, he, hf⟩ := react_inv hv a.state ev ha
    exact ih _ (start_inv hP hv _ _ _ hs he hf) (start_queue _ _ _ hq he)

theorem runOwn_queue [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) (a : Acc v) (ha : PendingInv P a.state)
    (hq : QueueOk P a) (req : OwnSend v) {a' : Acc v} (h : runOwn a req = .ok a') : QueueOk P a' := by
  have hcmd : ∀ (x : CommandV v.records v.event v.caller) payload onResponse,
      runCommand a x payload onResponse = .ok a' → QueueOk P a' := by
    intro x payload onResponse h
    simp only [runCommand, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i r hr
      have hq1 : ∀ a1, (r = .accepted a1 ∨ ∃ j, r = .rejected a1 j) → PendingInv P a1.state ∧ QueueOk P a1 := by
        intro a1 ha1
        refine ⟨execCommand_inv hP hv a ha x own payload hr a1 ha1, ?_⟩
        rcases execCommand_acc a x own payload hr a1 ha1 with rfl | ⟨_, rfl⟩
        · exact hq
        · exact applyEvents_queue hP hv _ { a with state := { a.state with fresh := a.state.fresh + 1 } }
            (PendingInv.congr ha rfl) hq
      split at h
      · cases h; obtain ⟨h1, h2⟩ := hq1 _ (.inl rfl); exact applyEvents_queue hP hv _ _ h1 h2
      · cases h; obtain ⟨h1, h2⟩ := hq1 _ (.inr ⟨_, rfl⟩); exact applyEvents_queue hP hv _ _ h1 h2
  have hqry : ∀ (x : QueryV v.records v.caller) payload onResponse,
      runQuery a x payload onResponse = .ok a' → QueueOk P a' := by
    intro x payload onResponse h
    simp only [runQuery] at h
    split at h
    · cases h
    · cases h; exact applyEvents_queue hP hv _ { a with state := { a.state with fresh := a.state.fresh + 1 } } ⟨ha.1, ha.2⟩ hq
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, _, -, _, _, _, rfl, h⟩ | ⟨x, _, _, _, _, rfl, h⟩
  · exact hcmd _ _ _ h
  · exact hqry _ _ _ h

theorem fire_inv (hm : ∀ m ∈ v.machines, m.Reach P) (s : State v) (hs : PendingInv P s) (t : Option (TimerRef v))
    {r : State v × List (Requester × RequestV v.event)} :
    fire s t = some r → PendingInv P r.1 ∧ RequestsReach P r.2 ∧ RequestsFrom v r.2 := by
  intro h
  have hfx := mem_fire_eff h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (fire_eq s t ▸ h)
  refine ⟨⟨hs.reach, hs.shaped⟩, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨ms, hms, k, st, hy⟩ := hfx y hy
    exact enter_reach ms.1 (hm _ (PerMachine.fst_mem hms)) _ _ _ _ y hy
  · obtain ⟨ms, hms, k, st, hy⟩ := hfx y hy
    exact enter_from (PerMachine.fst_mem hms) _ _ _ _ y hy

end Step

open Step

theorem Step.begins_stepInv {P : List AnySite} {v : ServiceV} [Runnable v]
    (hP : SitesUnique P) (hv : v.Reach P) {s : State v} (hs : PendingInv P s) {x : Input v} {a : Acc v} (h : begins s x = some a) :
    PendingInv P a.state := by
  have hi := begins_inv h
  have tick_inv : ∀ time t, TickStarts s time t a → PendingInv P a.state := fun time t hi => by
    obtain ⟨s', reqs, -, hf, h⟩ := hi
    have hf' := fire_inv hv.1 { s with now := time } (PendingInv.congr hs rfl) t hf
    rw [← h]
    exact start_inv hP hv { state := s' } reqs _ hf'.1 hf'.2.1 hf'.2.2
  cases x with
  | query => exact hi.elim
  | command i caller payload => exact execCommand_inv hP hv _ hs _ _ _ hi.2 a (.inl rfl)
  | response to w =>
    obtain ⟨_, value⟩ := w
    obtain ⟨p, _, -, -, happ⟩ := hi
    rw [← happ]
    refine applyEvents_inv hP hv _ _ ?_
    exact ⟨fun p hp => hs.reach p (List.mem_filter.1 hp).1, fun p hp => hs.shaped p (List.mem_filter.1 hp).1⟩
  | event i value => rw [← hi]; exact applyEvents_inv hP hv _ _ hs
  | clock advance => exact tick_inv _ _ hi
  | timer t => exact tick_inv _ _ hi

theorem step_inv {P : List AnySite} {v : ServiceV} [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) (s : State v)
    (hs : PendingInv P s) (i : Input v) : PendingInv P (step v s i).state :=
  step_keeps (PendingInv P) hs (PendingInv.congr hs rfl) fun s0 e h0 hb =>
    finish_inv hP hv s0 h0 e (Step.begins_stepInv hP hv hs (begins_of_cascade hb))

theorem run_inv {P : List AnySite} {v : ServiceV} [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) :
    (s : State v) → PendingInv P s → (is : List (Input v)) → PendingInv P (run v s is).1
  | _, hs, [] => hs
  | s, hs, i :: is => run_inv hP hv _ (step_inv hP hv s hs i) is

theorem Step.PendingInv.filterPending {P : List AnySite} {v : ServiceV} {s : State v} (h : Step.PendingInv P s) (q : Step.Pending v.event → Bool) :
    Step.PendingInv P (s.filterPending q) :=
  ⟨fun p hp => h.reach p ((List.mem_filter.1 hp).1),
    fun p hp => h.shaped p ((List.mem_filter.1 hp).1)⟩

end Tazuna.Ir
