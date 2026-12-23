import Tazuna.Semantics.Support
import Tazuna.Semantics.PendingInv

namespace Tazuna.Ir

variable {T : Program}

namespace Step

variable {v : ServiceV T}

def State.Self (P : ValRen) (s : State v) : Prop :=
  Ty.rel0 P v.data s.data s.data ∧ Machines.Rel P s.machines s.machines ∧
    ∀ p ∈ s.pending, Pending.Rel ⟨P, PartialBijection.refl⟩ p p

abbrev StateBelowCounter (s : State v) : Prop := Below State.Self s.fresh s

theorem State.Self.acc {P : PartialBijection} {s : State v} (h : State.Self P s) : Acc.Self P ({ state := s } : Acc v) :=
  ⟨⟨⟨h.1, h.2.1, Multi.of_forall2 (forall2_refl_of h.2.2), PartialBijection.point_of_eq rfl⟩, Multi.nil, Multi.nil, Multi.nil⟩,
    h.2.2, nofun⟩

theorem Acc.Self.state {P : ValRen} {a : Acc v} (h : Acc.Self P a) : State.Self P a.state :=
  ⟨h.rel.1.1, h.rel.1.2.1, h.pending⟩

theorem StateBelowCounter.sub {s s' : State v} (h : StateBelowCounter s) (hr : s'.data = s.data)
    (hm : s'.machines = s.machines) (hp : ∀ p ∈ s'.pending, p ∈ s.pending) (hf : s.fresh ≤ s'.fresh) :
    StateBelowCounter s' := fun P hP => by
  obtain ⟨h1, h2, h3⟩ := h P (hP.mono hf)
  exact ⟨hr ▸ h1, hm ▸ h2, fun p hp' => h3 p (hp p hp')⟩

def _root_.Tazuna.Ir.Input.Valid (s : State v) : Input v → Prop
  | .command i caller payload => ∀ P : PartialBijection, P.Fixes s.fresh →
      Ty.rel0 P v.caller caller caller ∧ Ty.rel0 P (v.commands.get i).payload payload payload
  | .query .. => True
  | .response _ ⟨t, value⟩ => ∀ P : PartialBijection, P.Fixes s.fresh → Ty.rel0 P t value value
  | .event i value => ∀ P : PartialBijection, P.Fixes s.fresh → Ty.rel0 P (v.subscriptions.get i).event value value
  | .clock _ | .timer _ => True

theorem ExternalRequestV.Rel.onResponse_self {R : ValRen} {e : Ty} {x : ExternalRequestV T e} (h : ExternalRequestV.Rel R x x) :
    Fun.Rel R x.onResponse x.onResponse := by
  obtain ⟨name, payload, result, rejection, value, holds, onResponse, _⟩ := x
  cases h; assumption

theorem command_begin [Runnable v] (hv : v.Equivariant) {s : State v} (hs : StateBelowCounter s)
    {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) {c : v.caller.den0 T} {i : x.payload.den0 T}
    (hc : ∀ P : PartialBijection, P.Fixes s.fresh → Ty.rel0 P v.caller c c) (hi : ∀ P : PartialBijection, P.Fixes s.fresh → Ty.rel0 P x.payload i i)
    {a : Acc v} (h : execCommand { state := s } x (ctx s s.data c i) = .ok (.accepted a)) : BelowCounter a := by
  have ha0 : Below Acc.Self s.fresh ({ state := s } : Acc v) := fun P hP => (hs P hP).acc
  have hdec : ∀ P : PartialBijection, P.Fixes (s.fresh + 1) →
      Ty.rel0 P (Ty.result (.list v.event) x.rejection) (x.decide.fn (ctx s s.data c i, ()))
        (x.decide.fn (ctx s s.data c i, ())) := fun P hP => by
    have hA := ha0 P (hP.mono (Nat.le_succ _))
    exact ((CommandEntry.rel_self P).1 (hv.command P hx)).2.2.1.app (.refl T) _ _
      ⟨Ty.relWith_prelude.2 ⟨hA.1.1.1, hc P (hP.mono (Nat.le_succ _)), hi P (hP.mono (Nat.le_succ _)),
        Ty.relWith_point.2 (PartialBijection.point_of_eq rfl), Ty.relWith_dsl.2 (hP _ (Nat.lt_succ_self _)), trivial⟩,
        trivial⟩
  have ha1 : Below Acc.Self (s.fresh + 1) ({ state := { s with fresh := s.fresh + 1 } } : Acc v) :=
    below_fresh (ha0.mono (Nat.le_succ _))
  unfold execCommand at h
  dsimp only at h
  split at h
  · rename_i evs hd
    split at h
    · cases h
    · cases h
      have hevs : ∀ ev ∈ (show List (v.event.den0 T) from evs), ∀ P : PartialBijection, P.Fixes (s.fresh + 1) →
          Ty.rel0 P v.event ev ev :=
        fun ev hev P hP => forall2_self (by have := hdec P hP; rw [hd] at this; exact Ty.relWith_list.1 (Ty.relWith_prelude.1 this).1) ev hev
      have hfr : (applyEvents ({ state := { s with fresh := s.fresh + 1 } } : Acc v) evs).state.fresh = s.fresh + 1 :=
        applyEvents_fresh _ _
      rw [BelowCounter, hfr]; exact applyEvents_self hv _ evs _ ha1 hevs
  · cases h

theorem response_begin [Runnable v] (hv : v.Equivariant) {s : State v} (hs : StateBelowCounter s)
    {p : Pending T v.event} (hp : p ∈ s.pending) (to : Nat) {t : Ty} {value : t.den0 T}
    (hval : ∀ P : PartialBijection, P.Fixes s.fresh → Ty.rel0 P t value value)
    (h : t = responseTy p.request.result p.request.rejection) {a : Acc v}
    (happ : applyEvents { state := s.filterPending (·.id != to) }
      (p.request.onResponse.fn (h ▸ value, ())) = a) : BelowCounter a := by
  subst h happ
  let s' : State v := s.filterPending (·.id != to)
  have hs' : StateBelowCounter s' := hs.sub rfl rfl (fun q hq => (List.mem_filter.1 hq).1) (Nat.le_refl _)
  have ha0 : Below Acc.Self s.fresh ({ state := s' } : Acc v) := fun P hP =>
    (hs' P hP).acc
  have hevs : ∀ ev ∈ (show List (v.event.den0 T) from p.request.onResponse.fn (value, ())), ∀ P : PartialBijection, P.Fixes s.fresh →
      Ty.rel0 P v.event ev ev := fun ev hev P hP =>
    forall2_self (Ty.relWith_list.1
      ((ExternalRequestV.Rel.onResponse_self ((hs P hP).2.2 p hp).2.2.2).app (.refl T) (value, ()) (value, ()) ⟨hval P hP, trivial⟩))
      ev hev
  erw [BelowCounter, applyEvents_fresh]; exact applyEvents_self hv _ _ _ ha0 hevs

theorem event_begin [Runnable v] (hv : v.Equivariant) {s : State v} (hs : StateBelowCounter s)
    (i : Fin v.subscriptions.length) {value : (v.subscriptions.get i).event.den0 T}
    (hval : ∀ P : PartialBijection, P.Fixes s.fresh → Ty.rel0 P (v.subscriptions.get i).event value value) {a : Acc v}
    (happ : applyEvents { state := s } [(v.subscriptions.get i).wrap.fn (value, ())] = a) :
    BelowCounter a := by
  subst happ
  have ha0 : Below Acc.Self s.fresh ({ state := s } : Acc v) := fun P hP => (hs P hP).acc
  have hevs : ∀ ev ∈ [(v.subscriptions.get i).wrap.fn (value, ())], ∀ P : PartialBijection, P.Fixes s.fresh →
      Ty.rel0 P v.event ev ev := fun ev hev P hP => by
    rw [List.mem_singleton] at hev; subst hev
    exact ((SubscriptionDecl.rel_self P).1 (forall2_self (hv.self P).subscriptions _ (List.get_mem _ _))).app
        (.refl T) (value, ()) (value, ()) ⟨hval P hP, trivial⟩
  erw [BelowCounter, applyEvents_fresh]; exact applyEvents_self hv _ _ _ ha0 hevs

section Fire
variable {d e : Ty} {n : Nat}

theorem insts_self {m : MachineV T d e} (hk : m.key.comparable T = true) (hst : m.state.comparable T = true)
    {l : Instances m} (hl : ∀ P : PartialBijection, P.Fixes n → Instances.Rel P l l) :
    ∀ i ∈ l.1, ∀ P : PartialBijection, P.Fixes n → Instance.Rel P i i := by
  intro i hi P hP
  obtain ⟨j, -, hk', hs'⟩ := (hl _ (PartialBijection.below_fixes n)).mem_left hi
  exact ⟨Ty.self_of_below hP _ hk hk', Ty.self_of_below hP _ hst hs'⟩

theorem insts_rel {m : MachineV T d e} {l : Instances m}
    (h : ∀ i ∈ l.1, ∀ P : PartialBijection, P.Fixes n → Instance.Rel P i i) :
    ∀ P : PartialBijection, P.Fixes n → Instances.Rel P l l :=
  fun P hP => Multi.of_forall2 (forall2_refl_of fun i hi => h i hi P hP)

theorem fired_self {m : MachineV T d e} (hm : m.Equivariant) {data : d.den0 T}
    (hdata : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P d data data) (now : Int) {i : Instance m}
    (hi : ∀ P : PartialBijection, P.Fixes n → Instance.Rel P i i) :
    (∀ P : PartialBijection, P.Fixes n → Instance.Rel P (fired m data now i).1 (fired m data now i).1) ∧
      ∀ x ∈ (fired m data now i).2, ∀ P : PartialBijection, P.Fixes n → Started.Rel P x x := by
  unfold fired
  split
  · next due target ht =>
    have htg : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P m.state target target := fun P hP => by
      have h := timerAt_rel (.refl T) (hm.self P) (hdata P hP) (hi P hP).1 (hi P hP).2
      simp only [timerOf] at ht
      rw [ht] at h
      exact (Option.rel_some_some.1 h).2
    exact ⟨fun P hP => (enter_rel (.refl T) (hm.self P) (hdata P hP) (PartialBijection.point_of_eq (rfl : now = now))
        (hi P hP).1 (htg P hP)).1,
      fun x hx P hP => forall2_self (enter_rel (.refl T) (hm.self P) (hdata P hP)
          (PartialBijection.point_of_eq (rfl : now = now)) (hi P hP).1 (htg P hP)).2 x hx⟩
  · exact ⟨hi, fun _ hx => nomatch hx⟩

theorem fireKey_self {m : MachineV T d e} (hm : m.Equivariant) {data : d.den0 T}
    (hdata : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P d data data) (now : Int) (k : m.key.den0 T) :
    (l : List (Instance m)) → (∀ i ∈ l, ∀ P : PartialBijection, P.Fixes n → Instance.Rel P i i) →
    ∀ {x}, fireKey m data now k l = some x →
    (∀ i ∈ x.1, ∀ P : PartialBijection, P.Fixes n → Instance.Rel P i i) ∧
      (∀ y ∈ x.2, ∀ P : PartialBijection, P.Fixes n → Started.Rel P y y) ∧ x.1.map (·.key) = l.map (·.key)
  | [], _, _, h => nomatch h
  | i :: is, hl, x, h => by
    have hi := hl i List.mem_cons_self
    have his : ∀ j ∈ is, ∀ P : PartialBijection, P.Fixes n → Instance.Rel P j j := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    unfold fireKey at h
    split at h
    · split at h
      · next due tg ht =>
        split at h
        · cases h
          have hfe : fired m data now i = enter m data now i.key tg := by unfold fired; rw [ht]
          have hf := fired_self hm hdata now hi
          rw [hfe] at hf
          refine ⟨fun j hj => ?_, hf.2, by simp [enter]⟩
          rcases List.mem_cons.1 hj with rfl | hj
          · exact hf.1
          · exact his j hj
        · cases h
      · cases h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      have ih := fireKey_self hm hdata now k is his hy
      refine ⟨fun j hj => ?_, ih.2.1, by simp [ih.2.2]⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hi
      · exact ih.1 j hj

theorem fireAt_self {data : d.den0 T} (hdata : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P d data data)
    (now : Int) : {ms : List (MachineV T d e)} → (∀ m ∈ ms, m.Equivariant ∧ m.state.comparable T = true) → (j : Fin ms.length) →
    (k : (ms.get j).key.den0 T) → (l : Machines ms) → (∀ P : PartialBijection, P.Fixes n → Machines.Rel P l l) →
    ∀ {x}, fireAt data now j k l = some x →
    (∀ P : PartialBijection, P.Fixes n → Machines.Rel P x.1 x.1) ∧ ∀ y ∈ x.2, ∀ P : PartialBijection, P.Fixes n → Started.Rel P y y
  | [], _, j, _, _, _, _, _ => j.elim0
  | m :: _, hms, ⟨0, _⟩, k, .cons insts rest, hl, x, h => by
    simp only [fireAt, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨hm, hst⟩ := hms m List.mem_cons_self
    have hi := insts_self hm.key hst (fun P hP => (hl P hP).1)
    have hf := fireKey_self hm hdata now k insts.1 hi (fireIn_some ha)
    exact ⟨fun P hP => ⟨insts_rel (l := a.1) hf.1 P hP,
      (hl P hP).2⟩, hf.2.1⟩
  | _ :: _, hms, ⟨j + 1, h⟩, k, .cons insts rest, hl, x, hx => by
    simp only [fireAt, Option.map_eq_some_iff] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    have ih := fireAt_self hdata now (fun m h => hms m (List.mem_cons_of_mem _ h)) ⟨j, Nat.lt_of_succ_lt_succ h⟩ k rest
      (fun P hP => (hl P hP).2) hb
    exact ⟨fun P hP => ⟨(hl P hP).1, ih.1 P hP⟩, ih.2⟩

theorem fire_self {v : ServiceV T} (hms : ∀ m ∈ v.machines, m.Equivariant ∧ m.state.comparable T = true) (t : Option (TimerRef v))
    (s : State v) (hdata : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P v.data s.data s.data)
    (hl : ∀ P : PartialBijection, P.Fixes n → Machines.Rel P s.machines s.machines) {s' : State v}
    {reqs : List (Requester T × RequestV T v.event)} (h : fire s t = some (s', reqs)) :
    (∀ P : PartialBijection, P.Fixes n → Machines.Rel P s'.machines s'.machines) ∧
      (∀ x ∈ reqs, ∀ P : PartialBijection, P.Fixes n → Started.Rel P x x) ∧ s'.data = s.data ∧ s'.pending = s.pending ∧
      s'.fresh = s.fresh ∧ s'.nextId = s.nextId := by
  cases t with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
    exact ⟨hl, (fun _ h => nomatch h), rfl, rfl, rfl, rfl⟩
  | some t =>
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    have hf := fireAt_self hdata s.now hms _ _ s.machines hl hx
    exact ⟨hf.1, hf.2, rfl, rfl, rfl, rfl⟩

end Fire

theorem clock_begin (hv : v.Equivariant) {s : State v}
    (hs : StateBelowCounter s) (time : Int) {t : Option (TimerRef v)} {s' : State v}
    {reqs : List (Requester T × RequestV T v.event)} (hf : fire { s with now := time } t = some (s', reqs))
    (hok : ∀ x ∈ reqs, ReqOk v x.2) : BelowCounter (start { state := s' } reqs hok) := by
  obtain ⟨hm', he, hr, hp, hfr, hn⟩ := fire_self (n := s.fresh) (fun m hm => ⟨hv.machines m hm, hv.states m hm⟩) t
    { s with now := time } (fun P hP => (hs P hP).1) (fun P hP => (hs P hP).2.1) hf
  rw [BelowCounter, start_fresh]
  intro P hP
  rw [hfr] at hP
  refine start_self (State.Self.acc ⟨by rw [hr]; exact (hs P hP).1, hm' P (hfr ▸ hP), fun p hp' => (hs P hP).2.2 p
    (by rw [hp] at hp'; exact hp')⟩)
    (fun x hx => he x hx P hP) hok

theorem finish_supp [Runnable v] (hv : v.Equivariant) {s0 : State v} (hs0 : StateBelowCounter s0) (a : Acc v)
    (ha : BelowCounter a) : StateBelowCounter (finish s0 a).state := by
  unfold finish ended
  split
  · exact hs0
  · rename_i b hb
    split
    · exact hs0
    · exact fun P hP => (settle_keeps BelowCounter (fun _ _ _ hown ha _ h1 => runOwn_below hv hown ha h1)
        _ a ha b hb P hP).state

theorem step_untimely [Runnable v] {s : State v} {x : Input v} (h : timelyAt s x = false) :
    ∃ why, step v s x = ⟨s, .halted (.notEnabled why), [], []⟩ := by
  cases x with
  | clock advance => exact ⟨_, step_timerLate h⟩
  | _ => simp [timelyAt] at h

theorem machines_empty (P : ValRen) : (ms : List (MachineV T v.data v.event)) →
    Machines.Rel P (PerMachine.ofFn (fun _ => (⟨[], .nil⟩ : Instances _)) ms : Machines ms)
      (PerMachine.ofFn (fun _ => ⟨[], .nil⟩) ms)
  | [] => trivial
  | _ :: ms => ⟨Multi.nil, machines_empty P ms⟩

theorem init_supp (hv : v.Equivariant) : StateBelowCounter (State.init v) :=
  fun P _ => ⟨(hv.self P).initial, machines_empty P v.machines, fun _ h => nomatch h⟩

theorem begins_supp [Runnable v] (hv : v.Equivariant) {s : State v}
    (hs : StateBelowCounter s) {x : Input v} (hx : x.Valid s) {a : Acc v}
    (h : begins s x = some a) : BelowCounter a := by
  have hi := begins_inv h
  cases x with
  | command i caller payload =>
    exact command_begin hv hs (List.get_mem _ _) (fun P hP => (hx P hP).1) (fun P hP => (hx P hP).2) hi.2
  | query => exact hi.elim
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨p, e, hp, -, happ⟩ := hi
    exact response_begin hv hs (List.mem_of_find?_eq_some hp) to hx e happ
  | event i value => exact event_begin hv hs i hx hi
  | clock advance => obtain ⟨s', reqs, -, hf, rfl⟩ := hi; exact clock_begin hv hs _ hf _
  | timer t => obtain ⟨s', reqs, -, hf, rfl⟩ := hi; exact clock_begin hv hs _ hf _


theorem step_supp [Runnable v] (hv : v.Equivariant) {s : State v}
    (hs : StateBelowCounter s) (x : Input v) (hx : x.Valid s) :
    StateBelowCounter (step v s x).state :=
  step_keeps StateBelowCounter hs (hs.sub rfl rfl (fun _ h => h) (Nat.le_succ _)) fun _ a h0 hbg =>
    finish_supp hv h0 a (begins_supp hv hs hx (begins_of_cascade hbg))
end Step

end Tazuna.Ir
