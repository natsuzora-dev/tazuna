import Tazuna.Semantics.FaultCover
import Tazuna.Semantics.Sends
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Fire

namespace Tazuna.Ir

open Step

section
variable {v : ServiceV}

theorem ownCommand_isSome {n : String} {i j : Ty}
    (h : ∃ x ∈ v.commands, x.name = n ∧ x.input = i ∧ x.rejection = j) :
    (Step.ownCommand (v := v) n i j).isSome = true := by
  obtain ⟨x, hx, rfl, rfl, rfl⟩ := h
  unfold Step.ownCommand
  rw [List.findSome?_isSome_iff]
  refine ⟨⟨x, hx⟩, List.mem_attach _ _, ?_⟩
  obtain ⟨⟨hi'⟩, e1⟩ := Option.isSome_iff_exists.1 (Ty_same_self x.input)
  obtain ⟨⟨hj'⟩, e2⟩ := Option.isSome_iff_exists.1 (Ty_same_self x.rejection)
  simp only [beq_self_eq_true, ite_true, e1, e2, Option.isSome_some]

theorem ownQuery_isSome {n : String} {i o : Ty}
    (h : ∃ x ∈ v.queries, x.name = n ∧ x.input = i ∧ x.output = o) :
    (Step.ownQuery (v := v) n i o).isSome = true := by
  obtain ⟨x, hx, rfl, rfl, rfl⟩ := h
  unfold Step.ownQuery
  rw [List.findSome?_isSome_iff]
  refine ⟨⟨x, hx⟩, List.mem_attach _ _, ?_⟩
  obtain ⟨⟨hi'⟩, e1⟩ := Option.isSome_iff_exists.1 (Ty_same_self x.input)
  obtain ⟨⟨ho'⟩, e2⟩ := Option.isSome_iff_exists.1 (Ty_same_self x.output)
  simp only [beq_self_eq_true, ite_true, e1, e2, Option.isSome_some]

theorem ownCommand_name {n : String} {i j : Ty} {y} (h : Step.ownCommand (v := v) n i j = some y) : y.1.name = n := by
  unfold Step.ownCommand at h
  obtain ⟨⟨x, hx⟩, -, hy⟩ := List.exists_of_findSome?_eq_some h
  simp only at hy
  split at hy
  · rename_i hn
    split at hy <;> try cases hy
    exact beq_iff_eq.1 hn
  · cases hy

theorem ownQuery_name {n : String} {i o : Ty} {y} (h : Step.ownQuery (v := v) n i o = some y) : y.1.name = n := by
  unfold Step.ownQuery at h
  obtain ⟨⟨x, hx⟩, -, hy⟩ := List.exists_of_findSome?_eq_some h
  simp only at hy
  split at hy
  · rename_i hn
    split at hy <;> try cases hy
    exact beq_iff_eq.1 hn
  · cases hy

/-- An own effect the service runs: a command or query of its own of that name and types, from its caller, and every
one of that name takes `Own`. -/
def OwnOk (v : ServiceV) : OwnEffectV v.event → Prop
  | .command n c i j _ _ => (Ty.same c v.caller).isSome ∧ (Step.ownCommand (v := v) n i j).isSome ∧
      ∀ x ∈ v.commands, x.name = n → ownIn x.callers = true
  | .query n c i o _ _ => (Ty.same c v.caller).isSome ∧ (Step.ownQuery (v := v) n i o).isSome ∧
      ∀ x ∈ v.queries, x.name = n → ownIn x.callers = true

/-- An effect the service starts: a request to a handle it declares, or an own effect it runs. -/
def EffOk (v : ServiceV) : EffectV v.event → Prop
  | .request r => (r.ownerIn v.declared).isSome
  | .own o => OwnOk v o

/-- The effect targets a fault breaks are the service's. -/
def EffAtomsIn (v : ServiceV) (f : Fault) : Prop :=
  ∀ n, FaultTarget.effect n ∈ f.atoms → FaultTarget.effect n ∈ faultTargetsOf v

def QueueOk (v : ServiceV) (a : Acc v) : Prop := ∀ o ∈ a.own, OwnOk v o

/-- How a part of a step ends: a fault that breaks only effect targets the service has, or own effects queued that
the service runs. -/
def RunsIn (v : ServiceV) (e : Except Fault (Acc v)) : Prop :=
  (∀ f, e = .error f → EffAtomsIn v f) ∧ ∀ a, e = .ok a → QueueOk v a

theorem effAtoms_ensures (c : String) (rs : List String) : EffAtomsIn v (.ensures c rs) := by
  intro n hn
  simp [Fault.atoms] at hn

theorem effAtoms_invariant (bs : List InvariantRule) : EffAtomsIn v (.invariant bs) := by
  intro n hn
  simp [Fault.atoms] at hn

theorem effAtoms_cascade : EffAtomsIn v .cascadeLimit := by
  intro n hn
  simp [Fault.atoms] at hn

theorem effAtoms_effect {n : String} {w : Unaccepted} (h : FaultTarget.effect n ∈ faultTargetsOf v) :
    EffAtomsIn v (.invalidEffect n w) := by
  intro m hm
  simp only [Fault.atoms, List.mem_singleton, FaultTarget.effect.injEq] at hm
  exact hm ▸ h

theorem effect_command {x : CommandV v.records v.event v.caller} (hx : x ∈ v.commands) (ho : ownIn x.callers = true) :
    FaultTarget.effect x.name ∈ faultTargetsOf v :=
  (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (by
    simp only [List.mem_append, List.mem_filterMap]
    exact .inl (.inr ⟨x, hx, by simp [ho]⟩))

theorem effect_query {x : QueryV v.records v.caller} (hx : x ∈ v.queries) (ho : ownIn x.callers = true) :
    FaultTarget.effect x.name ∈ faultTargetsOf v :=
  (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (by
    simp only [List.mem_append, List.mem_filterMap]
    exact .inr ⟨x, hx, by simp [ho]⟩)

theorem runsIn_bind {x : Except Fault (Acc v)} {k : Acc v → Except Fault (Acc v)} (hx : RunsIn v x)
    (hk : ∀ a, x = .ok a → QueueOk v a → RunsIn v (k a)) : RunsIn v (x >>= k) := by
  cases hxe : x with
  | error e =>
    refine ⟨fun f hf => ?_, fun a ha => ?_⟩
    · cases hf; exact hx.1 _ hxe
    · cases ha
  | ok a => exact hk a hxe (hx.2 a hxe)

theorem start_runs (effs : List (Requester × EffectV v.event)) (he : ∀ x ∈ effs, EffOk v x.2) :
    (a : Acc v) → QueueOk v a → RunsIn v (start a effs) := by
  unfold start
  induction effs with
  | nil => intro a ha; exact ⟨fun f hf => (nomatch hf), fun b hb => by cases hb; exact ha⟩
  | cons se effs ih =>
    intro a ha
    simp only [List.foldlM_cons]
    obtain ⟨snd, eff⟩ := se
    have hse := he _ List.mem_cons_self
    have hrest := ih fun x hx => he x (List.mem_cons_of_mem _ hx)
    cases eff with
    | request r =>
      simp only [EffOk] at hse
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hse
      simp only [ho]
      exact hrest _ ha
    | own o =>
      refine hrest _ fun o' ho' => ?_
      rcases List.mem_append.1 ho' with h | h
      · exact ha o' h
      · rw [List.mem_singleton.1 h]; exact hse

variable (hreact : ∀ (s : State v) ev, ∀ x ∈ (react s ev).2, EffOk v x.2)
include hreact

theorem applyEvents_runs (evs : List v.event.den0) : (a : Acc v) → QueueOk v a → RunsIn v (applyEvents a evs) := by
  unfold applyEvents
  induction evs with
  | nil => intro a ha; exact ⟨fun f hf => (nomatch hf), fun b hb => by cases hb; exact ha⟩
  | cons ev evs ih =>
    intro a ha
    simp only [List.foldlM_cons]
    exact runsIn_bind (start_runs _ (hreact _ _) _ ha) fun b _ hb => ih b hb

theorem execCommand_runs (a : Acc v) (ha : QueueOk v a) (x : CommandV v.records v.event v.caller)
    (caller : (Ty.origin v.caller).den0) (input : x.input.den0) :
    (∀ f, execCommand a x caller input = .error f → EffAtomsIn v f) ∧
      ∀ r, execCommand a x caller input = .ok r → ∀ a', (r = .accepted a' ∨ ∃ j, r = .rejected a' j) → QueueOk v a' := by
  refine ⟨fun f hf => ?_, fun r hr a' ha' => ?_⟩
  · unfold execCommand at hf
    split at hf
    · cases hf
    · dsimp only at hf
      split at hf
      · simp only [bind, Except.bind] at hf
        split at hf
        · rename_i e he
          cases hf
          exact (applyEvents_runs hreact _ _ (by exact ha)).1 _ he
        · split at hf
          · cases hf; exact effAtoms_ensures _ _
          · cases hf
      · cases hf
  · rcases execCommand_acc a x caller input hr a' ha' with rfl | ⟨_, he⟩
    · exact ha
    · exact (applyEvents_runs hreact _ _ (by exact ha)).2 _ he

theorem runCommand_runs (a : Acc v) (ha : QueueOk v a) {x : CommandV v.records v.event v.caller} (hx : x ∈ v.commands)
    (ho : ownIn x.callers = true) (caller : (Ty.origin v.caller).den0) (input : x.input.den0)
    (onAnswer : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) :
    RunsIn v (runCommand a x caller input onAnswer) := by
  have he := execCommand_runs hreact a ha x caller input
  unfold runCommand
  simp only [bind, Except.bind]
  split
  · rename_i e hee
    exact ⟨fun f hf => (by cases hf; exact he.1 _ hee), fun b hb => by cases hb⟩
  · rename_i r hr
    split
    · exact ⟨fun f hf => (by cases hf; exact effAtoms_effect (effect_command hx ho)), fun b hb => by cases hb⟩
    · exact applyEvents_runs hreact _ _ (he.2 _ hr _ (.inl rfl))
    · exact applyEvents_runs hreact _ _ (he.2 _ hr _ (.inr ⟨_, rfl⟩))

theorem runQuery_runs (a : Acc v) (ha : QueueOk v a) {x : QueryV v.records v.caller} (hx : x ∈ v.queries)
    (ho : ownIn x.callers = true) (caller : (Ty.origin v.caller).den0) (input : x.input.den0)
    (onAnswer : Fun (Ty.fn [x.output] (.list v.event))) : RunsIn v (runQuery a x caller input onAnswer) := by
  unfold runQuery
  split
  · exact ⟨fun f hf => (by cases hf; exact effAtoms_effect (effect_query hx ho)), fun b hb => by cases hb⟩
  · exact applyEvents_runs hreact _ _ ha

theorem runOwn_runs (a : Acc v) (ha : QueueOk v a) (eff : OwnEffectV v.event) (he : OwnOk v eff) :
    RunsIn v (runOwn a eff) := by
  cases eff with
  | command name c i j value onAnswer =>
    obtain ⟨hc, hx, hown⟩ := he
    obtain ⟨⟨hcp⟩, ec⟩ := Option.isSome_iff_exists.1 hc
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 hx
    have hn := ownCommand_name ey
    unfold runOwn
    simp only [ec, ey]
    obtain ⟨x, hmem, hi, hj⟩ := y
    subst hi hj
    exact runCommand_runs hreact a ha hmem (hown x hmem hn) _ _ _
  | query name c i o value onAnswer =>
    obtain ⟨hc, hx, hown⟩ := he
    obtain ⟨⟨hcp⟩, ec⟩ := Option.isSome_iff_exists.1 hc
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 hx
    have hn := ownQuery_name ey
    unfold runOwn
    simp only [ec, ey]
    obtain ⟨x, hmem, hi, ho⟩ := y
    subst hi ho
    exact runQuery_runs hreact a ha hmem (hown x hmem hn) _ _ _

theorem settle_runs : (fuel : Nat) → (a : Acc v) → QueueOk v a → RunsIn v (settle fuel a)
  | fuel, a, ha => by
    rw [settle.eq_def]
    split
    · exact ⟨fun f hf => (nomatch hf), fun b hb => by cases hb; exact ha⟩
    · exact ⟨fun f hf => (by cases hf; exact effAtoms_cascade), fun b hb => by cases hb⟩
    · rename_i eff rest f hown
      refine runsIn_bind (runOwn_runs hreact _ (fun o ho => ha o (by rw [hown]; exact List.mem_cons_of_mem _ ho)) eff
        (ha eff (by rw [hown]; exact List.mem_cons_self))) fun b _ hb => settle_runs f b hb

theorem finish_runs (s0 : State v) (x : Except Fault (Acc v)) (hx : RunsIn v x) :
    ∀ f, (finish s0 x).outcome = .halted (.fault f) → EffAtomsIn v f := by
  intro f hf
  unfold finish ended at hf
  have hs := runsIn_bind (k := settle v.cascadeNat) hx fun a _ ha => settle_runs hreact _ a ha
  cases hse : x >>= settle v.cascadeNat with
  | error e =>
    rw [hse] at hf
    obtain rfl : e = f := by simpa using hf
    exact hs.1 e hse
  | ok a =>
    rw [hse] at hf
    simp only at hf
    split at hf
    · cases hf; exact effAtoms_invariant _
    · cases hf

variable (hfire : ∀ (s : State v) t r, fire s t = some r → ∀ x ∈ r.2, EffOk v x.2)
include hfire

/-- Every effect target a step's fault breaks is the service's, where the effects its reactions, machines and
timers start are ones it starts. -/
theorem step_effAtoms (s : State v) (x : Input v) :
    ∀ f, (step v s x).outcome = .halted (.fault f) → EffAtomsIn v f := by
  have h0 : QueueOk v ({ state := s } : Acc v) := fun o ho => by cases ho
  refine Step.step_cases (fun r hb f hf => ?_) (fun a hb => finish_runs hreact _ a ?_)
  · have h := Step.done_inv hb
    cases x with
    | command i caller input =>
      obtain ⟨w, rfl, -⟩ | ⟨b, j, rfl, -⟩ | ⟨f', rfl, he⟩ := h <;> cases hf
      exact (execCommand_runs hreact _ h0 _ _ _).1 f he
    | query => obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := h <;> cases hf
    | answer to w =>
      obtain ⟨t, value⟩ := w
      obtain ⟨rfl, -⟩ | ⟨p, e, rs, -, -, -, rfl⟩ := h <;> cases hf
    | event => exact h.elim
    | clock => obtain ⟨why, -, rfl⟩ | ⟨-, -, rfl⟩ := h <;> cases hf
  · have hc := Step.cascade_inv hb
    cases x with
    | command i caller input =>
      obtain ⟨b, rfl, he⟩ := hc
      exact ⟨fun f hf => (nomatch hf), fun b' hb' => by
        cases hb'; exact (execCommand_runs hreact _ h0 _ _ _).2 _ he _ (.inl rfl)⟩
    | query => exact hc.elim
    | answer to w =>
      obtain ⟨t, value⟩ := w
      obtain ⟨p, e, -, -, rfl⟩ := hc
      exact applyEvents_runs hreact _ _ fun o ho => by cases ho
    | event => obtain rfl := hc; exact applyEvents_runs hreact _ _ h0
    | clock =>
      obtain ⟨s', effs, -, hfi, rfl⟩ := hc
      exact start_runs _ (hfire _ _ _ hfi) _ fun o ho => by cases ho

/-- Every target a step's fault breaks is one of `faultTargetsOf`, where the effects the service's reactions, machines
and timers start are ones it starts. -/
theorem faultTargets_cover_runs (s : State v) (x : Input v) (f : Fault)
    (hf : (step v s x).outcome = .halted (.fault f)) : ∀ a ∈ f.atoms, a ∈ faultTargetsOf v := by
  intro a ha
  rcases faultTargets_cover s x f hf a ha with h | ⟨n, rfl⟩
  · exact h
  · exact step_effAtoms hreact hfire s x f hf n ha

end

section
variable {s : SpecV} {P : List AnySite} {v : ServiceV} (chk : Checked P v) (hv : v ∈ s.services)
  (hnamed : ∀ r ∈ rootFuns v, ∀ h ∈ r.2.uses handlesC, h.Named s)

include chk hv in
/-- An effect whose handles are named handles of the spec and whose own effects send handles the service sends is one
the service starts: check lists what it sends with `Own` among the callers, and declares what it requests. -/
theorem effOk_of_sent {H : List HandleSite} (hH : ∀ h ∈ H, h.Named s) (eff : EffectV v.event)
    (h : Sent H v.sentHandles (.dsl .effect [v.event]) eff) : EffOk v eff := by
  cases eff with
  | request r =>
    obtain ⟨n, hn, hd⟩ := hH _ h
    have hext : r.handle.kind.isExternal = true := by
      cases hr : r.rejection <;> simp [RequestV.handle, hr, HandleSite.kind, DeclKind.isExternal]
    rw [hext] at hd
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hd
    obtain ⟨xd, hxd, hb⟩ := List.any_eq_true.1 (hd v hv)
    simp only [EffOk, RequestV.ownerIn, requestOwner, Option.isSome_map, List.find?_isSome]
    refine ⟨xd, hxd, ?_⟩
    obtain ⟨_, d⟩ := xd
    cases hr : r.rejection <;>
      simp_all [RequestV.handle, HandleSite.name, HandleSite.declaredBy, HandleSite.kind, HandleSite.types,
        requestDeclaredBy]
  | own o =>
    cases o with
    | command n c i j value onAnswer =>
      obtain ⟨rr, hm⟩ := h
      obtain ⟨hl, ho⟩ := chk.sends _ hm
      simp only [ServiceV.lists, Bool.and_eq_true, List.any_eq_true] at hl
      obtain ⟨hc, x, hx, hnm⟩ := hl
      obtain ⟨rfl, rfl, rfl⟩ := HandleSite.names_command.1 hnm
      refine ⟨hc, ownCommand_isSome ⟨x, hx, rfl, rfl, rfl⟩, fun y hy hyn => ?_⟩
      simp only [ServiceV.takesOwn, bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
        bne_iff_ne, ne_eq] at ho
      exact (ho y hy).resolve_left (by simp [hyn])
    | query n c i o value onAnswer =>
      obtain ⟨rr, hm⟩ := h
      obtain ⟨hl, ho⟩ := chk.sends _ hm
      simp only [ServiceV.lists, Bool.and_eq_true, List.any_eq_true] at hl
      obtain ⟨hc, x, hx, hnm⟩ := hl
      obtain ⟨rfl, rfl, rfl⟩ := HandleSite.names_query.1 hnm
      refine ⟨hc, ownQuery_isSome ⟨x, hx, rfl, rfl, rfl⟩, fun y hy hyn => ?_⟩
      simp only [ServiceV.takesOwn, bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
        bne_iff_ne, ne_eq] at ho
      exact (ho y hy).resolve_left (by simp [hyn])

include hnamed in
/-- A root function's value holds only the spec's named handles it uses and sends only what the service sends. -/
theorem root_sent {r : AnyClosure} (hr : r ∈ rootFuns v) : Sent (r.2.uses handlesC) v.sentHandles r.1 r.2.eval :=
  Closure.sent r.2 (fun x hx => ⟨hx, by obtain ⟨n, hn, -⟩ := hnamed r hr x hx; simp [hn]⟩)
    (fun w hw x hx => List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, List.mem_append_left _ hw, hx⟩⟩)

include chk hv hnamed

theorem enter_effOk {m : MachineV v.records v.event} (hm : m ∈ v.machines) (records : v.records.den0) (now : Int)
    (key : m.key.den0) (st : m.state.den0) : ∀ x ∈ (enter m records now key st).2, EffOk v x.2 := by
  intro x hx
  simp only [enter, List.mem_map] at hx
  obtain ⟨eff, heff, rfl⟩ := hx
  have hr : m.effect.any ∈ rootFuns v :=
    List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inr
      (List.mem_flatMap.2 ⟨m, hm, by simp⟩))))))))
  have hs := root_sent hnamed hr (Ty.up _ m.effect.hps (.inl (records, key, st, now, ()), ()))
    (sents_data _ (by simpa [Ty.isData] using m.effect.hps) _)
  exact effOk_of_sent chk hv (fun h hh => hnamed _ hr h hh) eff (hs eff heff)

theorem reaction_effOk {x : ReactionV v.records v.event} (hx : x ∈ v.reactions) (ev : v.event.den0)
    (records : v.records.den0) (now : Int) : ∀ eff ∈ x.effectsAt ev records now, EffOk v eff := by
  intro eff heff
  have hr : x.react.any ∈ rootFuns v :=
    List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2 ⟨x, hx, rfl⟩))))))
  have hs := root_sent hnamed hr (Ty.up _ x.react.hps (.inl (records, now, ()), ev, ()))
    (sents_data _ (by simpa [Ty.isData] using x.react.hps) _)
  exact effOk_of_sent chk hv (fun h hh => hnamed _ hr h hh) eff (hs eff heff)

theorem react_effOk (st : State v) (ev : v.event.den0) : ∀ x ∈ (react st ev).2, EffOk v x.2 := by
  let records := v.apply.fn (.inl (st.records, st.now, ()), ev, ())
  have hm := mem_reactMachines_effs records st.now ev st.machines
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨sm, hsm, h⟩ := hm x h
    simp only [machineStep, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, ⟨k, -, rfl⟩, h⟩ := h
    revert h
    unfold reactKey
    split
    · split
      · exact enter_effOk chk hv hnamed (PerMachine.fst_mem hsm) _ _ _ _ x
      · intro h; cases h
    · exact enter_effOk chk hv hnamed (PerMachine.fst_mem hsm) _ _ _ _ x
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, eff, heff, rfl⟩ := h
    exact reaction_effOk chk hv hnamed hy ev records st.now eff heff

theorem fire_effOk (st : State v) (t : Option (TimerRef v)) (r : State v × List (Requester × EffectV v.event))
    (h : fire st t = some r) : ∀ x ∈ r.2, EffOk v x.2 := fun x hx => by
  obtain ⟨ms, hms, k, s', hx⟩ := mem_fire_eff h x hx
  exact enter_effOk chk hv hnamed (PerMachine.fst_mem hms) _ _ _ _ x hx

/-- Every target a step's fault breaks is one of `faultTargetsOf`, for a service of a spec that passed check: an
effect's handle is one its functions write (`Sent`), which check lists with `Own` among the callers or declares. -/
theorem faultTargets_cover_checked (st : State v) (x : Input v) (f : Fault)
    (hf : (step v st x).outcome = .halted (.fault f)) : ∀ a ∈ f.atoms, a ∈ faultTargetsOf v :=
  faultTargets_cover_runs (react_effOk chk hv hnamed) (fire_effOk chk hv hnamed) st x f hf

end

end Tazuna.Ir
