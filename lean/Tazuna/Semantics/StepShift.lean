import Tazuna.Semantics.StepReorder
import Tazuna.Semantics.ShiftOrder

namespace Tazuna.Ir

variable {T : Program}

theorem PartialBijection.rel_beq {W : PartialBijection} {a b c d : Nat} (h : W.rel a b) (h' : W.rel c d) : (a == c) = (b == d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => by subst e; exact W.func h h', fun e => by subst e; exact W.inj h h'⟩

theorem from_succ {W : PartialBijection} {a b : Nat} (h : ∀ k, W.rel (a + k) (b + k)) : ∀ k, W.rel (a + 1 + k) (b + 1 + k) :=
  fun k => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (1 + k)

theorem from_zero {W : PartialBijection} {a b : Nat} (h : ∀ k, W.rel (a + k) (b + k)) : W.rel a b := h 0

theorem ValRen.point_ms_iff {R : ValRen} {a a' b b' : Int} (ha : R.point .ms a a') (hb : R.point .ms b b') :
    (a = b ↔ a' = b') ∧ (a ≤ b ↔ a' ≤ b') ∧ (a < b ↔ a' < b') := by
  rw [ValRen.point_ms_eq ha, ValRen.point_ms_eq hb]; omega

theorem forall2_of_map_eq {α γ : Type} {f : α → γ} : {xs ys : List α} → xs.map f = ys.map f →
    Forall2 (fun a b => f a = f b) xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1, forall2_of_map_eq h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem forall2_flatMap2 {α β γ δ : Type} {r : α → β → Prop} {r' : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    (hfg : ∀ a b, r a b → Forall2 r' (f a) (g b)) : {xs : List α} → {ys : List β} → Forall2 r xs ys →
    Forall2 r' (xs.flatMap f) (ys.flatMap g)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => by
    simp only [List.flatMap_cons]; exact forall2_append (hfg _ _ h) (forall2_flatMap2 hfg hs)

theorem Ty.sortBy_ren {R : ValRen} (hmo : R.Mono) {t : Ty} (hc : t.comparable T = true)
    (ho : t.comparable T = true) {xs ys : List (t.den0 T)} (h : Multi (Ty.rel0 R t) xs ys) :
    Forall2 (Ty.rel0 R t) (Ty.sortBy t xs) (Ty.sortBy t ys) := by
  obtain ⟨zs, hz, hp⟩ := h
  have h1 : Forall2 (Ty.rel0 R t) (Ty.sortBy t xs) (Ty.sortBy t zs) :=
    forall2_mergeSort hz fun a b a' b' ha hb => by
      show (ErlangTerm.cmp _ _).isLE = (ErlangTerm.cmp _ _).isLE
      rw [Ty.cmp_shift hmo t ho ha hb]
  have hsort : ∀ l : List (t.den0 T), (Ty.sortBy t l).map (Ty.erl t) = ErlangTerm.sort (l.map (Ty.erl t)) := fun l => by
    unfold Ty.sortBy ErlangTerm.sort
    exact List.map_mergeSort (fun _ _ _ _ => rfl)
  have h2 : (Ty.sortBy t zs).map (Ty.erl t) = (Ty.sortBy t ys).map (Ty.erl t) := by
    rw [hsort, hsort]; exact (ErlangTerm.sort_eq_iff _ _).2 (hp.map _)
  exact forall2_imp (fun _ _ ⟨_, h, e⟩ => Ty.rel0_deq_right hc h ((Ty.erl_iff t ho _ _).2 e))
    (forall2_comp h1 (forall2_of_map_eq h2))

namespace Step

section Machine
variable {d e : Ty} {R : ValRen}

abbrev Instances.Renaming (R : ValRen) {m : MachineV T d e} : List (Instance m) → List (Instance m) → Prop :=
  Forall2 (Instance.Rel R)

def Machines.Renaming (R : ValRen) : {ms : List (MachineV T d e)} → Machines ms → Machines ms → Prop
  | _, .nil, .nil => True
  | _, .cons l rest, .cons l' rest' => Instances.Renaming R l.1 l'.1 ∧ Machines.Renaming R rest rest'

theorem reactKey_ren {m : MachineV T d e} (hm : m.Equivariant) {insts insts' : List (Instance m)}
    (hl : Instances.Renaming R insts insts') {data data' : d.den0 T} (hdata : Ty.rel0 R d data data')
    {now now' : Int} (hnow : R.point .ms now now') {ev ev' : e.den0 T}
    (hev : Ty.rel0 R e ev ev') {k k' : m.key.den0 T} (hk : Ty.rel0 R m.key k k') :
    Reacted.Rel R (reactKey m insts data now ev k) (reactKey m insts' data' now' ev' k') :=
  reactKey_of_find hm hdata hnow hev hk (forall2_find? (fun _ _ hab => Ty.rel0_deq m.key hm.key hk hab.1) hl)

theorem machineStep_ren (hmo : R.Mono) {m : MachineV T d e} (hm : m.Equivariant) (ho : m.key.comparable T = true)
    {data data' : d.den0 T} (hdata : Ty.rel0 R d data data') {now now' : Int}
    (hnow : R.point .ms now now') {ev ev' : e.den0 T} (hev : Ty.rel0 R e ev ev')
    {insts insts' : Instances m} (hl : Instances.Renaming R insts.1 insts'.1) :
    Instances.Renaming R (machineStep data now ev m insts).1.1 (machineStep data' now' ev' m insts').1.1 ∧
      Forall2 (Started.Rel R) (machineStep data now ev m insts).2
        (machineStep data' now' ev' m insts').2 := by
  have hd := instanceKeys_rel hm hdata
  simp only [Ty.deq0, ← Ty.eqWith_eq] at hd
  have hr := forall2_map2 (r' := Reacted.Rel R) (fun _ _ hk => reactKey_ren hm hl hdata hnow hev hk)
    (Ty.sortBy_ren hmo hm.key ho hd)
  exact ⟨forall2_map2 (fun _ _ h => h.1) hr, forall2_flatMap2 (fun _ _ h => h.2) hr⟩

theorem reactMachines_ren (hmo : R.Mono) {data data' : d.den0 T}
    (hdata : Ty.rel0 R d data data') {now now' : Int} (hnow : R.point .ms now now')
    {ev ev' : e.den0 T} (hev : Ty.rel0 R e ev ev') : {ms : List (MachineV T d e)} →
    (∀ m ∈ ms, m.Equivariant ∧ m.key.comparable T = true) → {l l' : Machines ms} → Machines.Renaming R l l' →
    Machines.Renaming R (reactMachines data now ev l).1 (reactMachines data' now' ev' l').1 ∧
      Forall2 (Started.Rel R) (reactMachines data now ev l).2
        (reactMachines data' now' ev' l').2
  | [], _, .nil, .nil, _ => ⟨trivial, trivial⟩
  | _ :: _, hms, .cons _ _, .cons _ _, h => by
    obtain ⟨hx, hrest⟩ := h
    have hm := hms _ List.mem_cons_self
    have h1 := machineStep_ren hmo hm.1 hm.2 hdata hnow hev hx
    have h2 := reactMachines_ren hmo hdata hnow hev (fun m h => hms m (List.mem_cons_of_mem _ h)) hrest
    simp only [reactMachines]
    exact ⟨⟨h1.1, h2.1⟩, forall2_append h1.2 h2.2⟩

end Machine

variable {v : ServiceV T} {R : Renaming}

def StateRen (R : Renaming) (s s' : State v) : Prop :=
  Ty.rel0 R.ctr v.data s.data s'.data ∧ Machines.Renaming R.ctr s.machines s'.machines ∧
    Forall2 (Pending.Rel R) s.pending s'.pending ∧ R.ctr.point .ms s.now s'.now ∧
    (∀ k, R.ctr.rel (s.fresh + k) (s'.fresh + k)) ∧ ∀ k, R.wire.rel (s.nextId + k) (s'.nextId + k)

def AccRen (R : Renaming) (a a' : Acc v) : Prop :=
  StateRen R a.state a'.state ∧ Forall2 (Ty.rel0 R.ctr v.event) a.events a'.events ∧
    Forall2 (OutLine.Rel R) a.out a'.out ∧ Forall2 (fun x y : OwnSend v => OwnRequestV.Rel R.ctr x.1 y.1) a.own a'.own

def ExRen (R : Renaming) : Except Fault (Acc v) → Except Fault (Acc v) → Prop
  | .error f, .error f' => f = f'
  | .ok a, .ok a' => AccRen R a a'
  | _, _ => False

theorem AccRen.ofState {s s' : State v} (h : StateRen R s s') :
    AccRen R ({ state := s } : Acc v) { state := s' } :=
  ⟨h, trivial, trivial, trivial⟩

structure Ordered (v : ServiceV T) : Prop where
  equi : v.Equivariant
  keys : ∀ m ∈ v.machines, m.key.comparable T = true

theorem react_ren (ho : Ordered v) (hmo : R.ctr.Mono) {s s' : State v} (hs : StateRen R s s') {ev ev' : v.event.den0 T}
    (hev : Ty.rel0 R.ctr v.event ev ev') :
    StateRen R (react s ev).1 (react s' ev').1 ∧
      Forall2 (Started.Rel R.ctr) (react s ev).2 (react s' ev').2 := by
  obtain ⟨hdata, hmach, hpend, hnow, hf, hn⟩ := hs
  have hdata' : Ty.rel0 R.ctr v.data (v.apply.fn (.inl (s.data, s.now, ()), ev, ()))
      (v.apply.fn (.inl (s'.data, s'.now, ()), ev', ())) :=
    (ho.equi.self R.ctr).apply.app _ _ ⟨Ty.relWith_adt.2 ⟨hdata, Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩
  have hm := reactMachines_ren hmo hdata' hnow hev (fun m hm => ⟨ho.equi.machines m hm, ho.keys m hm⟩) hmach
  unfold react
  dsimp only
  refine ⟨⟨hdata', hm.1, hpend, hnow, hf, hn⟩, forall2_append hm.2 ?_⟩
  have hx : ∀ x ∈ v.reactions, Forall2 (Started.Rel R.ctr)
      ((x.requestsAt ev (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) s.now).map (.reaction x.name, ·))
      ((x.requestsAt ev' (v.apply.fn (.inl (s'.data, s'.now, ()), ev', ())) s'.now).map (.reaction x.name, ·)) :=
    fun x hx => forall2_map2 (fun _ _ h => ⟨.reaction x.name, Ty.relWith_dsl.1 h⟩)
      (Ty.relWith_list.1 (RequestFun.apply_rel x.react ((ho.equi.self R.ctr).reactions x hx)
        (by exact Ty.relWith_tuple.2 ⟨Ty.relWith_adt.2 ⟨hdata', Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩)))
  clear hm hpend
  revert hx
  induction v.reactions with
  | nil => intro; trivial
  | cons x xs ih =>
    intro hx
    simp only [List.flatMap_cons]
    exact forall2_append (hx x List.mem_cons_self) (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem start_ren : {reqs reqs' : List (Requester T × RequestV T v.event)} →
    Forall2 (Started.Rel R.ctr) reqs reqs' → (hok : ∀ x ∈ reqs, ReqOk v x.2) → (hok' : ∀ x ∈ reqs', ReqOk v x.2) →
    {a a' : Acc v} → AccRen R a a' → AccRen R (start a reqs hok) (start a' reqs' hok')
  | [], [], _, _, _, _, _, ha => ha
  | (snd, req) :: reqs, (snd', req') :: reqs', ⟨⟨hs, he⟩, h⟩, hok, hok', a, a', ha => by
    cases he with
    | @external r r' hrr =>
      have hx : (r.ownerIn v.declared).get (hok _ List.mem_cons_self) =
          (r'.ownerIn v.declared).get (hok' _ List.mem_cons_self) := by
        cases hrr; rfl
      obtain ⟨⟨hdata, hmach, hpend, hnow, hf, hn⟩, hev, hout, hown⟩ := ha
      have hline : OutLine.Rel R ⟨a.state.nextId, (r.ownerIn v.declared).get (hok _ List.mem_cons_self), r.name,
          ⟨r.payload, r.value⟩⟩ ⟨a'.state.nextId, (r'.ownerIn v.declared).get (hok' _ List.mem_cons_self), r'.name,
          ⟨r'.payload, r'.value⟩⟩ := by
        cases hrr with
        | mk _ _ _ _ hv _ _ => exact ⟨from_zero hn, hx, rfl, .mk hv⟩
      exact start_ren h _ _ ⟨⟨hdata, hmach, forall2_append hpend ⟨⟨from_zero hn, hs, hx, hrr⟩, trivial⟩, hnow, hf,
        from_succ hn⟩, hev, forall2_append hout ⟨hline, trivial⟩, hown⟩
    | own ho =>
      obtain ⟨hst, hev, hout, hown⟩ := ha
      exact start_ren h _ _ ⟨hst, hev, hout, forall2_append hown ⟨ho, trivial⟩⟩
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => h.elim

theorem applyEvents_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) : {evs evs' : List (v.event.den0 T)} →
    Forall2 (Ty.rel0 R.ctr v.event) evs evs' → {a a' : Acc v} → AccRen R a a' →
    AccRen R (applyEvents a evs) (applyEvents a' evs')
  | [], [], _, _, _, ha => ha
  | ev :: evs, ev' :: evs', ⟨hev, h⟩, a, a', ha => by
    rw [applyEvents_cons, applyEvents_cons]
    have hr := react_ren ho hmo ha.1 hev
    obtain ⟨_, hevs, hout, hown⟩ := ha
    exact applyEvents_ren ho hmo h (start_ren hr.2 _ _ (a := (a.applied ev).1) (a' := (a'.applied ev').1)
      ⟨hr.1, forall2_append hevs ⟨hev, trivial⟩, hout, hown⟩)
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

def RanRen (R : Renaming) {j : Ty} : Except Fault (Ran v j) → Except Fault (Ran v j) → Prop
  | .error f, .error f' => f = f'
  | .ok (.rejected a x), .ok (.rejected a' x') => AccRen R a a' ∧ Ty.rel0 R.ctr j x x'
  | .ok (.accepted a), .ok (.accepted a') => AccRen R a a'
  | _, _ => False

theorem afterCtx_rel {Q : ValRen} {d i : Ty} {s : Side} {cx cx' : (s.commandContext d i).den0 T} {x x' : d.den0 T}
    (hcx : Ty.rel0 Q (s.commandContext d i) cx cx') (hx : Ty.rel0 Q d x x') :
    Ty.rel0 Q (s.after d i) (afterCtx cx x) (afterCtx cx' x') := by
  cases s <;> exact Ty.relWith_adt.2 ⟨hcx, hx, trivial⟩

theorem ctx_ren {a a' : Acc v} (ha : AccRen R a a') {i : Ty} {c c' : v.caller.den0 T} (hc : Ty.rel0 R.ctr v.caller c c')
    {x x' : i.den0 T} (hi : Ty.rel0 R.ctr i x x') :
    Ty.rel0 R.ctr (Ty.commandContext v.data v.caller i) (ctx a.state a.state.data c x) (ctx a'.state a'.state.data c' x') :=
  Ty.relWith_adt.2 ⟨ha.1.1, hc, hi, Ty.relWith_point.2 ha.1.2.2.2.1, Ty.relWith_dsl.2 (from_zero ha.1.2.2.2.2.1), trivial⟩

theorem ownCtx_ren {a a' : Acc v} (ha : AccRen R a a') {i : Ty} {x x' : i.den0 T} (hi : Ty.rel0 R.ctr i x x') :
    Ty.rel0 R.ctr (Ty.ownCommandContext v.data i) (ownCtx a.state a.state.data x) (ownCtx a'.state a'.state.data x') :=
  Ty.relWith_adt.2 ⟨ha.1.1, hi, Ty.relWith_point.2 ha.1.2.2.2.1, Ty.relWith_dsl.2 (from_zero ha.1.2.2.2.2.1), trivial⟩

theorem execCommand_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) {a a' : Acc v} (ha : AccRen R a a')
    {side : Side} {x : CommandEntry T v.data v.event side} (hself : x.Self R.ctr)
    {cx cx' : (side.commandContext v.data x.payload).den0 T}
    (hcx : Ty.rel0 R.ctr (side.commandContext v.data x.payload) cx cx') :
    RanRen R (execCommand a x cx) (execCommand a' x cx') := by
  obtain ⟨-, -, hdec, hens⟩ := hself
  unfold execCommand
  dsimp only
  have hd := hdec.app (cx, ()) (cx', ()) ⟨hcx, trivial⟩
  revert hd
  generalize x.decide.fn (cx, ()) = dc
  generalize x.decide.fn (cx', ()) = dc'
  intro hd
  obtain ⟨⟨hdata, hmach, hpend, hnow, hf, hn⟩, hevs0, hout, hown⟩ := ha
  have ha1 : AccRen R { a with state := { a.state with fresh := a.state.fresh + 1 } }
      { a' with state := { a'.state with fresh := a'.state.fresh + 1 } } :=
    ⟨⟨hdata, hmach, hpend, hnow, from_succ hf, hn⟩, hevs0, hout, hown⟩
  match dc, dc', Ty.relWith_adt.1 hd with
  | .inl (evs, ()), .inl (evs', ()), ⟨hevs, _⟩ =>
    dsimp only
    have hb := applyEvents_ren ho hmo (Ty.relWith_list.1 hevs) ha1
    revert hb
    generalize applyEvents _ evs = b
    generalize applyEvents _ evs' = b'
    intro hb
    show RanRen R (match broken _ with | _ :: _ => _ | [] => _) (match broken _ with | _ :: _ => _ | [] => _)
    rw [broken_rulesAt_rel hens (x := afterCtx cx b.state.data) (x' := afterCtx cx' b'.state.data)
      (afterCtx_rel hcx hb.1.1)]
    cases broken (rulesAt x.ensures (afterCtx cx' b'.state.data)) with
    | cons n ns => rfl
    | nil => exact hb
  | .inr (.inl (j, ())), .inr (.inl (j', ())), ⟨hj, _⟩ => exact ⟨ha1, hj⟩

theorem runCommand_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) {a a' : Acc v} (ha : AccRen R a a')
    {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) {i i' : x.payload.den0 T}
    (hi : Ty.rel0 R.ctr x.payload i i')
    {f f' : Fun T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))} (hf : Fun.Rel R.ctr f f') :
    ExRen R (runCommand a x i f) (runCommand a' x i' f') := by
  obtain ⟨-, hacc, -, -⟩ := (ho.equi.self R.ctr).ownCommands x hx
  have he := execCommand_ren ho hmo ha ((ho.equi.self R.ctr).ownCommands x hx) (ownCtx_ren ha hi)
  unfold runCommand rulesBroken
  rw [broken_rulesAt_rel hacc hi]
  cases broken (rulesAt x.validates i') with
  | cons n ns => rfl
  | nil =>
  dsimp only
  revert he
  generalize execCommand a x (ownCtx a.state a.state.data i) = y
  generalize execCommand a' x (ownCtx a'.state a'.state.data i') = y'
  intro he
  match y, y', he with
  | .error _, .error _, h => exact h
  | .ok (.accepted b), .ok (.accepted b'), hb =>
    exact applyEvents_ren ho hmo (Ty.relWith_list.1 (hf.app (okNil, ()) (okNil, ()) ⟨okNil_rel, trivial⟩)) hb
  | .ok (.rejected b j), .ok (.rejected b' j'), ⟨hb, hj⟩ =>
    exact applyEvents_ren ho hmo (Ty.relWith_list.1 (hf.app (.inr (.inl (j, ())), ()) (.inr (.inl (j', ())), ())
      ⟨Ty.relWith_adt.2 ⟨hj, trivial⟩, trivial⟩)) hb

theorem execQuery_ren (ho : Ordered v) {s s' : State v} (hs : StateRen R s s') {x : QueryV T v.data v.caller}
    (hx : x ∈ v.queries) {c c' : v.caller.den0 T} (hc : Ty.rel0 R.ctr v.caller c c')
    {i i' : x.payload.den0 T} (hi : Ty.rel0 R.ctr x.payload i i') :
    match execQuery s x c i, execQuery s' x c' i' with
    | .error rs, .error rs' => rs = rs'
    | .ok o, .ok o' => Ty.rel0 R.ctr x.result o o'
    | _, _ => False := by
  obtain ⟨hcl, hacc, hres⟩ := (ho.equi.self R.ctr).queries x hx
  unfold execQuery
  rw [admit_rel ho.equi hcl hacc hc hi]
  cases admit x.callers x.validates c' i' with
  | some _ => rfl
  | none =>
    exact hres.app (queryContext s s.data c i, ()) (queryContext s' s'.data c' i', ())
      ⟨Ty.relWith_adt.2 ⟨hs.1, hc, hi, Ty.relWith_point.2 hs.2.2.2.1, trivial⟩, trivial⟩

theorem runQuery_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) {a a' : Acc v} (ha : AccRen R a a') {x : OwnQueryV T v.data}
    (hx : x ∈ v.ownQueries) {i i' : x.payload.den0 T} (hi : Ty.rel0 R.ctr x.payload i i')
    {f f' : Fun T (Ty.fn [x.result] (.list v.event))} (hf : Fun.Rel R.ctr f f') :
    ExRen R (runQuery a x i f) (runQuery a' x i' f') := by
  obtain ⟨-, hacc, hres⟩ := (ho.equi.self R.ctr).ownQueries x hx
  unfold runQuery rulesBroken
  rw [broken_rulesAt_rel hacc hi]
  cases broken (rulesAt x.validates i') with
  | cons n ns => rfl
  | nil =>
  exact applyEvents_ren ho hmo (Ty.relWith_list.1 (hf.app _ _ ⟨hres.app (ownQueryContext a.state a.state.data i, ())
      (ownQueryContext a'.state a'.state.data i', ())
      ⟨Ty.relWith_adt.2 ⟨ha.1.1, hi, Ty.relWith_point.2 ha.1.2.2.2.1, trivial⟩, trivial⟩, trivial⟩)) ha

theorem runOwn_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) {a a' : Acc v} (ha : AccRen R a a') {req req' : OwnSend v}
    (he : OwnRequestV.Rel R.ctr req.1 req'.1) : ExRen R (runOwn a req) (runOwn a' req') :=
  runOwn_lift (Q := ExRen R) (fun _ hmem _ _ hval _ _ hf => runCommand_ren ho hmo ha hmem hval hf)
    (fun _ hmem _ _ hval _ _ hf => runQuery_ren ho hmo ha hmem hval hf) he

theorem settle_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) : (fuel : Nat) → {a a' : Acc v} → AccRen R a a' →
    ExRen R (settle fuel a) (settle fuel a')
  | fuel, a, a', ha => by
    have hown := ha.2.2.2
    rw [settle.eq_def, settle.eq_def]
    match h1 : a.own, h2 : a'.own, fuel, hown with
    | [], [], _, _ => exact ha
    | _ :: _, _ :: _, 0, _ => rfl
    | req :: rest, req' :: rest', f + 1, ⟨he, hr⟩ =>
      dsimp only
      have hb := runOwn_ren ho hmo (a := { a with own := rest }) (a' := { a' with own := rest' })
        ⟨ha.1, ha.2.1, ha.2.2.1, hr⟩ he
      revert hb
      generalize runOwn { a with own := rest } req = y
      generalize runOwn { a' with own := rest' } req' = y'
      intro hb
      match y, y', hb with
      | .error _, .error _, hb => exact hb
      | .ok _, .ok _, hb => exact settle_ren ho hmo f hb
    | [], _ :: _, _, h | _ :: _, [], _, h => exact h.elim

theorem machineInvariants_ren {data data' : v.data.den0 T}
    (hdata : Ty.rel0 R.ctr v.data data data') {now now' : Int}
    (hnow : R.ctr.point .ms now now') : {ms : List (MachineV T v.data v.event)} → (∀ m ∈ ms, m.Equivariant) →
    {l l' : Machines ms} → Machines.Renaming R.ctr l l' →
    (l.toSigma.flatMap fun ⟨m, insts⟩ => (insts.1.flatMap fun i =>
        broken (rulesAt m.invariants (.inl (data, i.key, i.state, now, ())))).map (InvariantRule.mk (some m.name))) =
      (l'.toSigma.flatMap fun ⟨m, insts⟩ => (insts.1.flatMap fun i =>
        broken (rulesAt m.invariants (.inl (data', i.key, i.state, now', ())))).map (InvariantRule.mk (some m.name)))
  | [], _, .nil, .nil, _ => rfl
  | m :: _, hms, .cons _ _, .cons _ _, h => by
    obtain ⟨hi, hr⟩ := h
    simp only [PerMachine.toSigma_cons, List.flatMap_cons]
    rw [machineInvariants_ren hdata hnow (fun m' h => hms m' (List.mem_cons_of_mem _ h)) hr]
    refine congrArg (· ++ _) (congrArg (List.map _) (forall2_flatMap (fun i i' h => ?_) hi))
    exact broken_rulesAt_rel ((hms m List.mem_cons_self).self R.ctr).invariants
      (Ty.relWith_adt.2 ⟨hdata, h.1, h.2, Ty.relWith_point.2 hnow, trivial⟩)

theorem invariants_ren (ho : Ordered v) {s s' : State v} (hs : StateRen R s s') :
    invariants s = invariants s' := by
  obtain ⟨hdata, hmach, -, hnow, -, -⟩ := hs
  unfold invariants
  rw [machineInvariants_ren hdata hnow ho.equi.machines hmach]
  exact congrArg (List.map _ · ++ _) (broken_rulesAt_rel (ho.equi.self R.ctr).invariants hdata)

def Halt.Renaming (R : Renaming) : Halt T → Halt T → Prop
  | .resolved w, .resolved w' => WireVal.Rel R.ctr w w'
  | .rejected w, .rejected w' => WireVal.Rel R.ctr w w'
  | .invalid w, .invalid w' => w = w'
  | .notEnabled w, .notEnabled w' => w = w'
  | .fault f, .fault f' => f = f'
  | _, _ => False

def Outcome.Renaming (R : Renaming) : Outcome T → Outcome T → Prop
  | .accepted, .accepted => True
  | .halted h, .halted h' => Halt.Renaming R h h'
  | _, _ => False

def SteppedRen (R : Renaming) (r r' : Stepped v) : Prop :=
  StateRen R r.state r'.state ∧ Outcome.Renaming R r.outcome r'.outcome ∧
    Forall2 (Ty.rel0 R.ctr v.event) r.events r'.events ∧ Forall2 (OutLine.Rel R) r.out r'.out

theorem finish_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) {s0 s0' : State v} (hs0 : StateRen R s0 s0') {a a' : Acc v}
    (ha : AccRen R a a') :
    SteppedRen R (finish s0 a) (finish s0' a') := by
  have h := settle_ren ho hmo v.cascadeLimit ha
  unfold finish ended
  revert h
  generalize settle v.cascadeLimit a = y
  generalize settle v.cascadeLimit a' = y'
  intro h
  match y, y', h with
  | .error _, .error _, h => exact ⟨hs0, h, trivial, trivial⟩
  | .ok b, .ok b', hb =>
    dsimp only
    rw [invariants_ren ho hb.1]
    cases invariants b'.state with
    | cons n ns => exact ⟨hs0, rfl, trivial, trivial⟩
    | nil => exact ⟨hb.1, trivial, hb.2.1, hb.2.2.1⟩

section Fire
variable {d e : Ty}

theorem fireKey_ren {m : MachineV T d e} (hm : m.Equivariant) {data data' : d.den0 T}
    (hdata : Ty.rel0 R.ctr d data data') {now now' : Int} (hnow : R.ctr.point .ms now now')
    {k k' : m.key.den0 T} (hk : Ty.rel0 R.ctr m.key k k') : {l l' : List (Instance m)} → Instances.Renaming R.ctr l l' →
    Option.Rel (fun x y => Instances.Renaming R.ctr x.1 y.1 ∧ Forall2 (Started.Rel R.ctr) x.2 y.2)
      (fireKey m data now k l) (fireKey m data' now' k' l')
  | [], [], _ => .none
  | i :: is, i' :: is', ⟨hi, h⟩ => by
    unfold fireKey
    rw [Ty.eqWith_eq, show (Ty.semWith Dsl.base T m.key).2 k i.key = (Ty.semWith Dsl.base T m.key).2 k' i'.key from
      Ty.rel0_deq m.key hm.key hk hi.1]
    split
    · have ht := timerAt_rel hm hdata hi.1 hi.2
      unfold timerOf
      revert ht
      generalize m.timerAt data i.key i.state = a
      generalize m.timerAt data' i'.key i'.state = b
      intro ht
      cases ht with
      | none => exact .none
      | @some a b hab =>
        obtain ⟨due, tg⟩ := a
        obtain ⟨due', tg'⟩ := b
        have hle := (ValRen.point_ms_iff hab.1 hnow).2.1
        dsimp only
        by_cases hd : due ≤ now
        · have hd' : due' ≤ now' := hle.1 hd
          simp only [hd, hd', ↓reduceIte]
          have he := enter_rel hm hdata hnow hi.1 hab.2
          exact .some ⟨⟨he.1, h⟩, he.2⟩
        · have hd' : ¬ due' ≤ now' := fun h' => hd (hle.2 h')
          simp only [hd, hd', ↓reduceIte]
          exact .none
    · have ih := fireKey_ren hm hdata hnow hk h
      revert ih
      generalize fireKey m data now k is = p
      generalize fireKey m data' now' k' is' = q
      intro ih
      cases ih with
      | none => exact .none
      | some hx => exact .some ⟨⟨hi, hx.1⟩, hx.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem fireAt_ren {data data' : d.den0 T} (hdata : Ty.rel0 R.ctr d data data')
    {now now' : Int} (hnow : R.ctr.point .ms now now') :
    {ms : List (MachineV T d e)} → (∀ m ∈ ms, m.Equivariant) → (j : Fin ms.length) → {k k' : (ms.get j).key.den0 T} →
    Ty.rel0 R.ctr _ k k' → {l l' : Machines ms} → Machines.Renaming R.ctr l l' →
    Option.Rel (fun x y => Machines.Renaming R.ctr x.1 y.1 ∧ Forall2 (Started.Rel R.ctr) x.2 y.2)
      (fireAt data now j k l) (fireAt data' now' j k' l')
  | [], _, j, _, _, _, _, _, _ => j.elim0
  | m :: _, hms, ⟨0, _⟩, k, k', hk, .cons l rest, .cons l' rest', hlr => by
    obtain ⟨hl, hr⟩ : _ ∧ _ := hlr
    have hone := fireKey_ren (hms m List.mem_cons_self) hdata hnow hk hl
    have e : ∀ (k : m.key.den0 T) (l : Instances m) (now : Int) (data : d.den0 T),
        (fireAt data now (ms := m :: _) ⟨0, by simp⟩ k (.cons l rest)) =
          (fireIn m data now k l).map fun x => (.cons x.1 rest, x.2) := fun _ _ _ _ => rfl
    have e' : ∀ (k : m.key.den0 T) (l : Instances m) (now : Int) (data : d.den0 T),
        (fireAt data now (ms := m :: _) ⟨0, by simp⟩ k (.cons l rest')) =
          (fireIn m data now k l).map fun x => (.cons x.1 rest', x.2) := fun _ _ _ _ => rfl
    rw [e, e', ← fireIn_val m data now k l, ← fireIn_val m data' now' k' l'] at *
    revert hone
    generalize fireIn m data now k l = p
    generalize fireIn m data' now' k' l' = q
    intro hone
    cases p <;> cases q <;> simp only [Option.map_none, Option.map_some] at hone ⊢
    · exact .none
    · cases hone
    · cases hone
    · cases hone with
      | some hx => exact .some ⟨⟨hx.1, hr⟩, hx.2⟩
  | _ :: _, hms, ⟨j + 1, h⟩, _, _, hk, .cons l rest, .cons l' rest', hlr => by
    obtain ⟨hl, hr⟩ : _ ∧ _ := hlr
    have ih := fireAt_ren hdata hnow (fun m h => hms m (List.mem_cons_of_mem _ h)) ⟨j, Nat.lt_of_succ_lt_succ h⟩ hk hr
    simp only [fireAt]
    revert ih
    generalize fireAt data now _ _ rest = p
    generalize fireAt data' now' _ _ rest' = q
    intro ih
    cases ih with
    | none => exact .none
    | some hy => exact .some ⟨⟨hl, hy.1⟩, hy.2⟩

end Fire

inductive TimerRen (R : ValRen) : Option (TimerRef v) → Option (TimerRef v) → Prop
  | none : TimerRen R none none
  | some (j : Fin v.machines.length) {k k' : (v.machines.get j).key.den0 T} : Ty.rel0 R _ k k' →
      TimerRen R (some ⟨j, k⟩) (some ⟨j, k'⟩)

theorem fire_ren (ho : Ordered v) {s s' : State v} (hs : StateRen R s s') {t t' : Option (TimerRef v)}
    (ht : TimerRen R.ctr t t') :
    Option.Rel (fun x y => StateRen R x.1 y.1 ∧ Forall2 (Started.Rel R.ctr) x.2 y.2) (fire s t) (fire s' t') := by
  cases ht with
  | none => exact .some ⟨hs, trivial⟩
  | some j hk =>
  have h := fireAt_ren hs.1 hs.2.2.2.1 ho.equi.machines j hk hs.2.1
  simp only [fire]
  revert h
  generalize fireAt s.data s.now _ _ s.machines = p
  generalize fireAt s'.data s'.now _ _ s'.machines = q
  intro h
  cases h with
  | none => exact .none
  | some h =>
    obtain ⟨hdata, -, hpend, hnow, hf, hn⟩ := hs
    exact .some ⟨⟨hdata, h.1, hpend, hnow, hf, hn⟩, h.2⟩

theorem timely_rel (ho : Ordered v) {s s' : State v} (hs : StateRen R s s') {t t' : Int}
    (ht : R.ctr.point .ms t t') : timely s t = timely s' t' := by
  unfold timely
  have key : ∀ {ms : List (MachineV T v.data v.event)}, (∀ m ∈ ms, m.Equivariant) → ∀ {l l' : Machines ms},
      Machines.Renaming R.ctr l l' →
      (l.toSigma.all fun ⟨m, insts⟩ => match m.bound with
        | some b => insts.1.all fun i => match timerOf s.data i with
          | some (d, _) => decide (Stays s.now t (d + b)) | none => true
        | none => true) =
      (l'.toSigma.all fun ⟨m, insts⟩ => match m.bound with
        | some b => insts.1.all fun i => match timerOf s'.data i with
          | some (d, _) => decide (Stays s'.now t' (d + b)) | none => true
        | none => true) := by
    intro ms hms l l' hl
    induction ms with
    | nil => cases l; cases l'; rfl
    | cons m ms ih =>
      cases l with
      | cons x xs => cases l' with
        | cons y ys =>
          simp only [PerMachine.toSigma_cons, List.all_cons]
          rw [ih (fun m' h' => hms m' (List.mem_cons_of_mem _ h')) hl.2]
          congr 1
          cases m.bound with
          | none => rfl
          | some b =>
            refine forall2_all_eq (fun i i' hi => ?_) hl.1
            have htm := timerAt_rel (hms m List.mem_cons_self) hs.1 hi.1 hi.2
            unfold timerOf
            revert htm
            generalize m.timerAt s.data i.key i.state = a
            generalize m.timerAt s'.data i'.key i'.state = c
            intro htm
            cases htm with
            | none => rfl
            | some hab =>
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
              have e1 := ValRen.point_ms_eq ht
              have e2 := ValRen.point_ms_eq hab.1
              have e3 := ValRen.point_ms_eq hs.2.2.2.1
              omega
  exact key ho.equi.machines hs.2.1

/-- Inputs of states at `now` and `now'` that the renaming relates. A clock line is related by the time it moves to,
since a renaming maps instants, not the lengths between them. -/
inductive Input.Renaming (R : Renaming) (now now' : Int) : Input v → Input v → Prop
  | command (i : Fin v.commands.length) {c c' : v.caller.den0 T} {x x' : (v.commands.get i).payload.den0 T} :
      Ty.rel0 R.ctr v.caller c c' → Ty.rel0 R.ctr _ x x' →
      Input.Renaming R now now' (.command i c x) (.command i c' x')
  | query (i : Fin v.queries.length) {c c' : v.caller.den0 T} {x x' : (v.queries.get i).payload.den0 T} :
      Ty.rel0 R.ctr v.caller c c' → Ty.rel0 R.ctr _ x x' →
      Input.Renaming R now now' (.query i c x) (.query i c' x')
  | response {to to' : Nat} {w w' : WireVal T} : R.wire.rel to to' → WireVal.Rel R.ctr w w' →
      Input.Renaming R now now' (.response to w) (.response to' w')
  | event (i : Fin v.subscriptions.length) {x x' : (v.subscriptions.get i).event.den0 T} :
      Ty.rel0 R.ctr _ x x' → Input.Renaming R now now' (.event i x) (.event i x')
  | clock {n n' : Nat} : R.ctr.point .ms (now + n) (now' + n') → Input.Renaming R now now' (.clock n) (.clock n')
  | timer {t t' : TimerRef v} : TimerRen R.ctr (some t) (some t') → Input.Renaming R now now' (.timer t) (.timer t')

def BegunRen (R : Renaming) : Begun v → Begun v → Prop
  | .done h, .done h' => Halt.Renaming R h h'
  | .cascade a, .cascade a' => AccRen R a a'
  | _, _ => False

theorem tick_ren [Runnable v] (ho : Ordered v) {s s' : State v} (hs : StateRen R s s') {t t' : Int}
    (ht : R.ctr.point .ms t t') {tm tm' : Option (TimerRef v)} (htm : TimerRen R.ctr tm tm') :
    BegunRen R (tick s t tm) (tick s' t' tm') := by
  simp only [tick]
  rw [timely_rel ho hs ht]
  cases timely s' t' with
  | false => rfl
  | true =>
    simp only [ite_true]
    have hf := fire_ren ho (s := { s with now := t }) (s' := { s' with now := t' })
      ⟨hs.1, hs.2.1, hs.2.2.1, ht, hs.2.2.2.2⟩ htm
    split <;> split
    · rfl
    · rename_i h1 _ _ h2; rw [h1, h2] at hf; cases hf
    · rename_i _ _ h1 h2; rw [h1, h2] at hf; cases hf
    · rename_i _ _ h1 _ _ h2
      rw [h1, h2] at hf
      cases hf with
      | some h => exact start_ren h.2 _ _ (AccRen.ofState h.1)

theorem haltState_ren {s s' : State v} (hs : StateRen R s s') {h h' : Halt T} (hh : Halt.Renaming R h h') :
    StateRen R (haltState s h) (haltState s' h') := by
  cases h <;> cases h' <;> (try cases hh) <;> (try exact hs)
  obtain ⟨hdata, hmach, hpend, hnow, hfr, hn⟩ := hs
  exact ⟨hdata, hmach, hpend, hnow, from_succ hfr, hn⟩

theorem response_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) {s s' : State v} (hs : StateRen R s s') {to to' : Nat}
    (hto : R.wire.rel to to') {t : Ty} {x x' : t.den0 T}
    (hx : Ty.rel0 R.ctr t x x') :
    BegunRen R (begin s (.response to ⟨t, x⟩)) (begin s' (.response to' ⟨t, x'⟩)) := by
  have hf := forall2_find? (p := (·.id == to)) (q := (·.id == to')) (fun _ _ h => PartialBijection.rel_beq h.1 hto) hs.2.2.1
  simp only [begin]
  revert hf
  generalize s.pending.find? _ = a
  generalize s'.pending.find? _ = b
  intro hf
  cases hf with
  | none => rfl
  | @some p p' hp =>
    obtain ⟨pid, psnd, pext, preq⟩ := p
    obtain ⟨pid', psnd', pext', preq'⟩ := p'
    obtain ⟨-, -, -, hrq⟩ := hp
    cases hrq with
    | @mk name payload result rejection value value' holds holds' onResponse onResponse' hfree hval hholds hon =>
      dsimp only
      cases Ty.same t (responseTy result rejection) with
      | none => rfl
      | some e =>
        obtain ⟨e⟩ := e
        subst e
        dsimp only
        have hb : ExternalRequestV.holds ⟨name, payload, result, rejection, value, holds, onResponse, hfree⟩ x =
            ExternalRequestV.holds ⟨name, payload, result, rejection, value', holds', onResponse', hfree⟩ x' := by
          unfold ExternalRequestV.holds
          cases hholds with
          | command => rfl
          | query hh => exact toBool_rel (hh.app (value, x, ()) (value', x', ()) ⟨hval, hx, trivial⟩)
        rw [hb]
        cases ExternalRequestV.holds ⟨name, payload, result, rejection, value', holds', onResponse', hfree⟩ x' with
        | false => rfl
        | true =>
          obtain ⟨hdata, hmach, hpend, hnow, hfr, hn⟩ := hs
          refine applyEvents_ren ho hmo (Ty.relWith_list.1 (hon.app (x, ()) (x', ()) ⟨hx, trivial⟩))
              (AccRen.ofState (s := s.filterPending (·.id != to))
                (s' := s'.filterPending (·.id != to')) ⟨hdata, hmach, ?_, hnow, hfr, hn⟩)
          exact forall2_filter (fun _ _ h => by simp only [bne, PartialBijection.rel_beq h.1 hto]) hpend

theorem begin_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) {s s' : State v} (hs : StateRen R s s') {x x' : Input v}
    (hx : Input.Renaming R s.now s'.now x x') : BegunRen R (begin s x) (begin s' x') := by
  cases hx with
  | command i hc hi =>
    obtain ⟨hcl, hacc, -, -⟩ := (ho.equi.self R.ctr).commands _ (List.get_mem v.commands i)
    have he := execCommand_ren ho hmo (AccRen.ofState hs) ((ho.equi.self R.ctr).commands _ (List.get_mem _ _))
      (ctx_ren (AccRen.ofState hs) hc hi)
    simp only [begin]
    rw [admit_rel ho.equi hcl hacc hc hi]
    cases admit (v.commands.get i).callers (v.commands.get i).validates _ _ with
    | some _ => rfl
    | none =>
    dsimp only
    revert he
    generalize execCommand (v := v) _ _ _ = y
    generalize execCommand (v := v) _ _ _ = y'
    intro he
    match y, y', he with
    | .error _, .error _, h => exact h
    | .ok (.rejected _ _), .ok (.rejected _ _), ⟨_, hj⟩ => exact .mk hj
    | .ok (.accepted _), .ok (.accepted _), hb => exact hb
  | query i hc hi =>
    have he := execQuery_ren ho hs (List.get_mem _ _) hc hi
    simp only [begin]
    revert he
    generalize execQuery s _ _ _ = y
    generalize execQuery s' _ _ _ = y'
    intro he
    match y, y', he with
    | .error _, .error _, h => exact h
    | .ok _, .ok _, h => exact .mk h
  | response hto hw =>
    cases hw with
    | mk hx => exact response_ren ho hmo hs hto hx
  | @event i y y' hx =>
    obtain ⟨hdata, hmach, hpend, hnow, hfr, hn⟩ := hs
    simp only [begin]
    exact applyEvents_ren ho hmo (evs := [_]) (evs' := [_])
      ⟨((ho.equi.self R.ctr).subscriptions _ (List.get_mem _ _)).app (y, ()) (y', ()) ⟨hx, trivial⟩, trivial⟩
      (AccRen.ofState ⟨hdata, hmach, hpend, hnow, hfr, hn⟩)
  | clock ht => exact tick_ren ho hs ht .none
  | timer htm => exact tick_ren ho hs hs.2.2.2.1 htm

theorem step_ren [Runnable v] (ho : Ordered v) (hmo : R.ctr.Mono) {s s' : State v} (hs : StateRen R s s') {x x' : Input v}
    (hx : Input.Renaming R s.now s'.now x x') : SteppedRen R (step v s x) (step v s' x') := by
  have h := begin_ren ho hmo hs hx
  simp only [step]
  revert h
  generalize begin s x = b
  generalize begin s' x' = b'
  intro h
  match b, b', h with
  | .done _, .done _, h => exact ⟨haltState_ren hs h, h, trivial, trivial⟩
  | .cascade _, .cascade _, ha => exact finish_ren ho hmo hs ha

section Inverse
variable {R : Renaming}

theorem machines_ren_inv {d e : Ty} {P : ValRen} : {ms : List (MachineV T d e)} → {l l' : Machines ms} →
    Machines.Renaming P l l' → Machines.Renaming P.inv l' l
  | _, .nil, .nil, _ => trivial
  | _, .cons _ _, .cons _ _, h => by
    obtain ⟨h, hs⟩ := h
    exact (⟨h.inv fun _ _ hi => hi.inv, machines_ren_inv hs⟩ : _ ∧ _)

theorem stateRen_inv {s s' : State v} (h : StateRen R s s') : StateRen R.inv s' s := by
  obtain ⟨hdata, hm, hp, hnow, hf, hn⟩ := h
  exact ⟨Ty.rel0_inv.1 hdata, machines_ren_inv hm, hp.inv fun _ _ h => h.inv,
    ValRen.point_inv.1 hnow, hf, hn⟩

theorem mono_inv {P : ValRen} (h : P.Mono) : P.inv.Mono := fun h1 h2 => (h h1 h2).symm

end Inverse

end Step

end Tazuna.Ir
