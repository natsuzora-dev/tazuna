import Tazuna.Smt.Unsat

/-! `faultVerdict_within` for a step: where the solver finds no model of an input kind's bound question and of its questions about the
targets a fault `f` falls under (the invariant or `ensures` rules of its name, the cascade bound, the own command or
query it names), no step of that kind from a state of the right shape whose invariants hold faults with `f`. Steps that fault leave the state they began with, and the others commit only states whose invariants hold, so
every state a run reaches from an initial state whose invariants hold is such a state. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

theorem instBrokenT_mono {g : String} {cs cs' : List InstanceChecks} (hsub : ∀ c ∈ cs, c ∈ cs')
    (h : Holds M (instBrokenT g cs)) : Holds M (instBrokenT g cs') := by
  unfold instBrokenT at h ⊢
  rw [holds_anyT] at h ⊢
  obtain ⟨x, hx, hh⟩ := h
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
  exact ⟨_, List.mem_flatMap.2 ⟨c, hsub c hc, hx⟩, hh⟩

/-- Every rule the fault `f` names is a target of `gs` that `br` holds of. -/
def BreaksAll (f : Fault) (gs : List FaultTarget) (br : FaultTarget → Prop) : Prop :=
  ∀ a ∈ f.atoms, ∃ g ∈ gs, g = a ∧ br g

theorem BreaksAll.mono {f : Fault} {gs gs' : List FaultTarget} {br br' : FaultTarget → Prop} (h : BreaksAll f gs br)
    (hg : ∀ g ∈ gs, br g → g ∈ gs' ∧ br' g) : BreaksAll f gs' br' := fun a ha => by
  obtain ⟨g, hmem, hm, hb⟩ := h a ha
  exact ⟨g, (hg g hmem hb).1, hm, (hg g hmem hb).2⟩

/-- A fault of one own effect is broken where that effect's target is. -/
theorem breaksAll_effect {name : String} {why : Unaccepted} {gs : List FaultTarget} {br : FaultTarget → Prop}
    (hmem : .effect name ∈ gs) (hb : br (.effect name)) : BreaksAll (.invalidEffect name why) gs br := by
  intro a ha
  simp only [Fault.atoms, List.mem_singleton] at ha
  subst ha
  exact ⟨_, hmem, rfl, hb⟩

/-- An internal step's fault breaks its kind's targets, as the kind's terms say. -/
theorem kind_breaks {shs : List (PendingShape v.event)} {f : Fault} : (k : OwnKindOut L v shs) → k.fault? M = some f →
    BreaksAll f k.targets fun g => Holds M (k.breaks g)
  | .command name o, h => by
    simp only [OwnKindOut.fault?] at h
    split at h
    · rename_i hcall
      split at h
      · rename_i n ns hl
        cases h
        refine breaksAll_effect (by simp [OwnKindOut.targets]) ?_
        simp only [OwnKindOut.breaks, ite_true, holds_or, holds_not, holds_allT_rules, hl]
        exact .inr (by simp)
      · rename_i hl
        split at h
        · rename_i n rest hok hens
          cases h
          intro a ha
          simp only [Fault.atoms, List.mem_map] at ha
          obtain ⟨r, hr, rfl⟩ := ha
          obtain ⟨hmem, hb⟩ := brokenT_of_mem (M := M) (r := r) (by rw [hens]; exact hr)
          refine ⟨.ensures name r, by simp [OwnKindOut.targets, hmem], rfl, ?_⟩
          simp only [OwnKindOut.breaks, ite_true]
          exact (holds_andT _ _).2 ⟨by simpa [Holds] using hcall, (holds_andT _ _).2 ⟨(holds_allT_rules _).2 hl,
            (holds_andT _ _).2 ⟨by simpa [Holds] using hok, hb⟩⟩⟩
        · cases h
    · rename_i hcall
      cases h
      refine breaksAll_effect (by simp [OwnKindOut.targets]) ?_
      simp only [OwnKindOut.breaks, ite_true, holds_or, holds_not]
      exact .inl (by simpa [Holds] using hcall)
  | .query name o, h => by
    simp only [OwnKindOut.fault?] at h
    split at h
    · split at h
      · rename_i n ns hl
        cases h
        refine breaksAll_effect (by simp [OwnKindOut.targets]) ?_
        simp only [OwnKindOut.breaks, ite_true, holds_or, holds_not, holds_allT_rules, hl]
        exact .inr (by simp)
      · cases h
    · rename_i hcall
      cases h
      refine breaksAll_effect (by simp [OwnKindOut.targets]) ?_
      simp only [OwnKindOut.breaks, ite_true, holds_or, holds_not]
      exact .inl (by simpa [Holds] using hcall)
  | .missing name, h => by
    simp only [OwnKindOut.fault?, Option.some.injEq] at h
    subst h
    exact breaksAll_effect (by simp [OwnKindOut.targets]) (by simp [OwnKindOut.breaks, holds_tt])

theorem kind_breaks_ne {shs : List (PendingShape v.event)} {k : OwnKindOut L v shs} {g : FaultTarget} (h : Holds M (k.breaks g)) : g ≠ .cascade ∧ ∀ m r, g ≠ .invariant m r := by
  refine ⟨?_, fun m r => ?_⟩ <;> rintro rfl <;> cases k <;> simp [OwnKindOut.breaks, Holds, Term.denote, Val.toBool] at h

/-- The cascade's fault breaks one of its targets, as its terms say: an internal step it runs breaks one of its
kind's, or a place past the bound is occupied. -/
theorem settle_breaks {shs : List (PendingShape v.event)} {f : Fault} (o : SettleOut L v shs) (h : o.fault? M = some f) :
    BreaksAll f o.targets fun g => Holds M (o.breaks g) := by
  unfold SettleOut.fault? at h
  split at h
  · rename_i st hst
    have hmem := List.mem_of_find?_eq_some hst
    have hpred := List.find?_some hst
    simp only [Bool.and_eq_true] at hpred
    obtain ⟨k, hk, hkf⟩ := Option.bind_eq_some_iff.1 h
    have hkm := List.mem_of_find?_eq_some hk
    have htest := List.find?_some hk
    refine (kind_breaks k.2 hkf).mono fun g hg hbr => ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨st, hmem,
      List.mem_flatMap.2 ⟨k, hkm, hg⟩⟩), ?_⟩
    have hb : Holds M (anyT (o.steps.map fun st => andT st.1 (anyT (st.2.kinds.map fun k => andT k.1 (k.2.breaks g))))) :=
      (holds_anyT _).2 ⟨_, List.mem_map_of_mem hmem, (holds_andT _ _).2 ⟨hpred.1,
        (holds_anyT _).2 ⟨_, List.mem_map_of_mem hkm, (holds_andT _ _).2 ⟨htest, hbr⟩⟩⟩⟩
    obtain ⟨hnc, hni⟩ := kind_breaks_ne hbr
    cases g with
    | cascade => exact absurd rfl hnc
    | invariant m r => exact absurd rfl (hni m r)
    | _ => exact hb
  · split at h
    · rename_i hover
      cases h
      intro a ha
      simp only [Fault.atoms, List.mem_singleton] at ha
      subst ha
      exact ⟨.cascade, by simp [SettleOut.targets], rfl, hover⟩
    · cases h

theorem settle_targets_ne {shs : List (PendingShape v.event)} {o : SettleOut L v shs} {g : FaultTarget} (h : g ∈ o.targets) : ∀ m r, g ≠ .invariant m r := by
  intro m r hg
  subst hg
  simp only [SettleOut.targets, List.mem_append, List.mem_flatMap, List.mem_singleton] at h
  rcases h with ⟨_, _, k, _, hk⟩ | h
  · cases hk' : k.2 <;> simp [hk', OwnKindOut.targets] at hk
  · cases h

/-- Where a step's end faults with `f`, the cascade breaks its targets, or the cascade
does not fault and the end breaks invariant targets. -/
theorem finished_faults {shs : List (PendingShape v.event)} {fo : FinishOut L v shs} {s0 : State v} {a : Step.Acc v}
    {res : Result v} {f : Fault} (hf : Finished M L T shs fo s0 a res)
    (ho : res.outcome = .halted (.fault f)) :
    (BreaksAll f fo.settle.targets fun g => Holds M (fo.settle.breaks g)) ∨
    (¬ Holds M fo.settle.faultT ∧ BreaksAll f (invariantTargets fo.invariants fo.checks) fun g =>
      ∃ mach rule, g = .invariant mach rule ∧ Holds M (fo.broken mach rule)) := by
  obtain ⟨hF, hm⟩ := hf
  cases hfo : fo.settle.fault? M with
  | some f' =>
    rw [hfo] at hm
    simp only at hm
    subst hm
    cases ho
    exact .inl (settle_breaks _ hfo)
  | none =>
    rw [hfo] at hm hF
    refine .inr ⟨by simp [Holds, hF, Val.toBool], ?_⟩
    simp only at hm
    split at hm
    · rename_i b bs hl
      subst hm
      cases ho
      intro t ht
      simp only [Fault.atoms, List.mem_map] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      rw [← hl] at hx
      rcases List.mem_append.1 hx with h | h
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
        obtain ⟨hmemg, hb⟩ := brokenT_of_mem hn
        exact ⟨.invariant none n, List.mem_append_left _ (List.mem_map_of_mem hmemg), rfl,
          none, n, rfl, hb⟩
      · obtain ⟨mc, hmc, hmach, hmemg, hb⟩ := instBrokenT_of_mem v.machines fo.checks h
        refine ⟨.invariant (some mc.1.name) x.rule,
          List.mem_append_right _ (List.mem_flatMap.2 ⟨mc, hmc, List.mem_map_of_mem hmemg⟩), ?_, some mc.1.name,
          x.rule, rfl, ?_⟩
        · simp [hmach]
        · refine instBrokenT_mono (fun c hc => ?_) hb
          simp only [List.mem_singleton] at hc
          subst hc
          simp only [machineChecks, List.mem_filterMap]
          exact ⟨mc, hmc, by simp⟩
    · obtain ⟨_, h⟩ := hm
      rw [h.result] at ho
      cases ho

theorem breaks_of_finished {shs : List (PendingShape v.event)} {k : StepKind} {o : StepOut L v shs k} {cmd : Option String} {fo : FinishOut L v shs} (hfo : o.finish? = some fo)
    (hreach : Holds M o.reached) {s0 : State v} {a : Step.Acc v} {res : Result v}
    {f : Fault} (hf : Finished M L T shs fo s0 a res) (ho : res.outcome = .halted (.fault f)) :
    BreaksAll f (o.targets cmd) fun g => Holds M (o.breaks cmd g) := by
  rcases finished_faults hf ho with h | ⟨hF, h⟩
  · refine h.mono fun g hg hb => ⟨by simp [StepOut.targets, hfo, hg], ?_⟩
    have hs : Holds M (anyT (o.topBreaks cmd g ++ [andT o.reached (fo.settle.breaks g)])) :=
      (holds_anyT _).2 ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (holds_andT _ _).2 ⟨hreach, hb⟩⟩
    cases g with
    | invariant m r => exact absurd rfl (settle_targets_ne hg m r)
    | _ => simpa only [StepOut.breaks, hfo] using hs
  · refine h.mono fun g hg hb => ⟨by simp [StepOut.targets, StepOut.invTargets, hfo, hg], ?_⟩
    obtain ⟨mach, rule, rfl, hb⟩ := hb
    simp only [StepOut.breaks, hfo]
    exact (holds_andT _ _).2 ⟨hreach, (holds_andT _ _).2 ⟨(holds_not _).2 hF, hb⟩⟩

/-- Where a step's terms say what its result is and the result faults with `f`, every rule `f` names is met by one of
the step's targets that its terms break. `cmd` is the command the input names. -/
theorem rel_faults {shs : List (PendingShape v.event)} {s : State v} {k : StepKind} {o : StepOut L v shs k} {x : Input v} {res : Result v}
    {f : Fault} {cmd : Option String} (hcmd : ∀ i c y, x = .command i c y → cmd = some (v.commands.get i).name)
    (hrel : o.Rel M L T shs s x res) (ho : res.outcome = .halted (.fault f)) :
    BreaksAll f (o.targets cmd) fun g => Holds M (o.breaks cmd g) := by
  cases o with
  | command co =>
    cases x with
    | command i caller input =>
      have hc := hcmd i caller input rfl
      simp only [StepOut.Rel, CommandOut.Rel] at hrel
      split at hrel
      · rename_i hcall
        split at hrel
        · subst hrel; cases ho
        · rename_i hrules
          split at hrel
          · rename_i hok
            split at hrel
            · rename_i n rest hens
              subst hrel; cases ho
              intro t ht
              simp only [Fault.atoms, List.mem_map] at ht
              obtain ⟨r, hr, rfl⟩ := ht
              obtain ⟨hmem, hb⟩ := brokenT_of_mem (M := M) (r := r) (by rw [hens]; exact hr)
              refine ⟨.ensures (v.commands.get i).name r, by simp [StepOut.targets, StepOut.topTargets, hc, hmem],
                rfl, ?_⟩
              simp only [StepOut.breaks, StepOut.topBreaks, hc, ite_true]
              exact (holds_anyT _).2 ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
                (holds_andT _ _).2 ⟨hcall, (holds_andT _ _).2 ⟨(holds_allT_rules _).2 hrules,
                  (holds_andT _ _).2 ⟨hok, hb⟩⟩⟩⟩
            · rename_i hens
              refine breaks_of_finished rfl ?_ hrel ho
              simp only [StepOut.reached]
              exact (holds_andT _ _).2 ⟨hcall, (holds_andT _ _).2 ⟨(holds_allT_rules _).2 hrules,
                (holds_andT _ _).2 ⟨hok, (holds_allT_rules _).2 hens⟩⟩⟩
          · obtain ⟨-, j, hj, -⟩ := hrel
            rw [hj] at ho; cases ho
      · subst hrel; cases ho
    | _ => cases hrel
  | query qo =>
    cases x with
    | query i caller input =>
      obtain ⟨-, hq⟩ := hrel
      rw [ho] at hq
      cases hq
    | _ => cases hrel
  | answer ao =>
    cases x with
    | answer to value =>
      simp only [StepOut.Rel, AnswerOut.Rel] at hrel
      split at hrel
      · subst hrel; cases ho
      · rename_i hrules
        exact breaks_of_finished rfl ((holds_allT_rules _).2 hrules) hrel ho
    | _ => cases hrel
  | unmatched u =>
    cases x with
    | answer to value => simp only [StepOut.Rel] at hrel; subst hrel; cases ho
    | _ => cases hrel
  | event eo =>
    cases x with
    | event i value => exact breaks_of_finished rfl holds_tt hrel ho
    | _ => cases hrel
  | clock co =>
    cases x with
    | clock time t =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hfw
        split at hrel
        · rename_i hti
          split at hrel
          · rename_i hfound
            refine breaks_of_finished rfl ?_ hrel ho
            simp only [StepOut.reached, ClockOut.taken]
            exact (holds_andT _ _).2 ⟨hfw, (holds_andT _ _).2 ⟨hti, by simpa [Holds] using hfound⟩⟩
          · subst hrel; cases ho
        · subst hrel; cases ho
      · subst hrel; cases ho
    | _ => cases hrel

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

theorem bound_holds {side held cond : Term .bool} (h : ¬ Holds M (.or (.not side) (andT held (.not cond)))) :
    Holds M side ∧ (Holds M held → Holds M cond) := by
  rw [holds_or, holds_not, holds_andT, holds_not] at h
  exact ⟨Classical.byContradiction fun h' => h (.inl h'),
    fun hh => Classical.byContradiction fun h' => h (.inr ⟨hh, h'⟩)⟩

/-- A command input decodes from the symbolic input of its command. -/
theorem command?_of_decode {shs : List (PendingShape v.event)} {n : Nat} {hc : v.caller.isData = true}
    {inp : SymInput L v shs n} {x : Input v} (hx : inp.decode M L hc = some x) :
    ∀ i c y, x = .command i c y → inp.command? = some (v.commands.get i).name := by
  intro i c y hxc
  subst hxc
  cases inp with
  | command i' sc si =>
    obtain ⟨_, _, h, -, -⟩ := decode_command hx
    cases h; rfl
  | query i' sc si => obtain ⟨_, _, h, -, -⟩ := decode_query hx; cases h
  | answer k j to w => obtain ⟨_, _, _, h, -, -⟩ := decode_answer hx; cases h
  | unmatched t to w => obtain ⟨_, _, _, h, -, -⟩ := decode_answer hx; cases h
  | event i' sv => obtain ⟨_, h, -⟩ := decode_event hx; cases h
  | clock st tm => obtain ⟨_, _, h, -, -⟩ := decode_clock hx; cases h

end

/-- Whether the own kinds' codes fit where a step on the input runs a cascade: every kind's step but a query's. -/
def inputSitesFit (L : Layout) (P : List AnySite) {v : ServiceV} : Input v → Prop
  | .query .. => True
  | _ => SitesFit L P v

/-- Whether the step from `s` on `x` stays within the bounds: the codes of what it applies, the cascade's own kinds'
codes (no query runs a cascade), the invariants at `s`, and what the step applies all fit. -/
def StepFits (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (s : State v) (x : Input v) : Prop :=
  kindCodesFit L.count x.kind ∧ inputSitesFit L P x ∧
    (v.invariants.fits L.count).1 ∧ v.invariants.appFits L.count (s.records, ()) ∧
    instChecksFit L.count s.records s.now s.machines ∧ stepFits L.count L.written T (shapes v) s x

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV} {coded : StateCoded L v}

theorem codesFit_of_decode {shs : List (PendingShape v.event)} {n : Nat} {hc : v.caller.isData = true}
    {inp : SymInput L v shs n} {x : Input v} (hx : inp.decode M L hc = some x) (h : kindCodesFit L.count x.kind) :
    codesFit L.count inp := by
  cases inp with
  | command => obtain ⟨_, _, rfl, -, -⟩ := decode_command hx; exact h
  | query => obtain ⟨_, _, rfl, -, -⟩ := decode_query hx; exact h
  | answer => obtain ⟨_, _, _, rfl, -, -⟩ := decode_answer hx; exact h
  | unmatched => trivial
  | event => obtain ⟨_, rfl, -⟩ := decode_event hx; exact h
  | clock _ tm => obtain ⟨_, tx, rfl, -, -⟩ := decode_clock hx; cases tm <;> cases tx <;> exact h

theorem sites_of_decode {P : List AnySite} (senv : ServiceEnv L v (shapes v)) {S : SymState L v (shapes v)}
    {inp : SymInput L v (shapes v) senv.nT} {t : EncodedStep L v inp.stepKind} (henc : encodeStep L T P v senv S inp = .ok t)
    {hc : v.caller.isData = true} {x : Input v} (hx : inp.decode M L hc = some x) (h : inputSitesFit L P x) :
    Holds M t.sites := by
  have hs := step_sites (M := M) senv S henc
  cases inp with
  | command => obtain ⟨_, _, rfl, -, -⟩ := decode_command hx; exact hs.2 h
  | query => exact hs.2 trivial
  | answer => obtain ⟨_, _, _, rfl, -, -⟩ := decode_answer hx; exact hs.2 h
  | unmatched => exact hs.2 trivial
  | event => obtain ⟨_, rfl, -⟩ := decode_event hx; exact hs.2 h
  | clock => obtain ⟨_, _, rfl, -, -⟩ := decode_clock hx; exact hs.2 h

/-- The context of an input kind's questions holds wherever the symbolic state and input decode to a state of the
right shape whose names are below its counter and to an input, in the case the questions ask about. -/
theorem stepAsk_context {P : List AnySite} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v)) {inp : SymInput L v (shapes v) senv.nT} {a : StepAsk L v inp.stepKind}
    (ha : stepAsk L T P v senv coded inp = .ok a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk T s)
    {hc : v.caller.isData = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : ∀ t, encodeStep L T P v senv (SymState.vars (L := L) 0) inp = .ok t → Holds M t.out.case)
    (hsb : L.written.state s = true) (hxb : L.written.input x = true) (X : List (Term .bool)) :
    ∀ c ∈ (a.script X).context, Holds M c := by
  have ok := stepAsk_ok ha
  obtain ⟨iwf, shape, hiwf, hshape, hcx⟩ := ok.context
  have hR := decode_state hS
  have hc := stateContext_holds chk coded hS hsupp
  intro c hc'
  simp only [StepAsk.script, hcx, List.mem_append, asking, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨rfl | rfl, -⟩
  rotate_left 6
  · exact (boundsT_state hR).2 hsb
  · exact (inputT_iff hx).2 hxb
  · exact hc.1
  · exact SymInput.wf_of_decode hiwf hx
  · exact hc.2.1
  · exact hc.2.2
  · exact hcase _ ok.step
  · exact shapes_holds s.records hR.records v.machines _ s.machines hR.machines chk.keys
      (fun sm h => (hkeys sm h).2.2) hshape

/-- A model satisfying none of a script's assertions somewhere, where its context holds, fails one of its own. -/
theorem stepAsk_own {k : StepKind} {a : StepAsk L v k} {X : List (Term .bool)}
    (hctx : ∀ c ∈ (a.script X).context, Holds M c) (h : ∃ c ∈ (a.script X).script.asserts, ¬ Holds M c) :
    ∃ c ∈ X, ¬ Holds M c := by
  obtain ⟨c, hc', hna⟩ := h
  simp only [TypedScript.script, StepAsk.script, List.mem_append] at hc'
  rcases hc' with hc' | hc'
  · exact (hna (hctx c hc')).elim
  · exact ⟨c, hc', hna⟩

/-- The side conditions of an input kind's questions hold the step's codes and sites. -/
theorem stepAsk_side {P : List AnySite} {senv : ServiceEnv L v (shapes v)} {inp : SymInput L v (shapes v) senv.nT}
    {a : StepAsk L v inp.stepKind} (ha : stepAsk L T P v senv coded inp = .ok a) (h : Holds M a.side) :
    Holds M a.t.codes ∧ Holds M a.t.sites := by
  obtain ⟨_, _, _, _, -, -, -, hsd⟩ := (stepAsk_ok ha).invariants
  rw [hsd] at h
  simp only [holds_andT] at h
  exact ⟨h.1, h.2.1⟩

/-- Where the side conditions hold at a decoded state, the invariants' terms hold exactly when every invariant holds
there. -/
theorem StepAskOk.held_iff {P : List AnySite} (chk : Checked P T v) {senv : ServiceEnv L v (shapes v)}
    {inp : SymInput L v (shapes v) senv.nT} {a : StepAsk L v inp.stepKind} (ok : StepAskOk L T P v senv coded inp a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s) (hside : Holds M a.side) :
    Holds M a.held ↔ Step.invariants s = [] := by
  obtain ⟨rules, ci, checks, ck, hrules, hchecks, hheld, hsd⟩ := ok.invariants
  rw [hsd] at hside
  rw [hheld, holds_andT]
  simp only [holds_andT] at hside
  obtain ⟨-, -, hci0, hci, hck⟩ := hside
  have hinvc := (ServiceCode.of_ok (encodeStep_service ok.step)).2
  have hR := decode_state hS
  have hfd : (Ty.fn [v.records] Ty.rules).isData = true := by
    simp [Ty.isData, Ty.isDatas, Ty.rules, v.records_data]
  have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
  have hb := invariants_rel v.invariants v.records_data hfd (v.invariants.code_fn hinvc hci0) s.records hR.records
    hrules hci
  have hbs := (instChecks_encode s.records s.now hR.records hR.now v.machines _ _ s.machines hR.machines hord hchecks).2 hck
  have hsplit : Step.invariants s =
      (Step.broken (v.invariants.fn (s.records, ()))).map (InvariantRule.mk none) ++
        instancesBroken s.records s.now s.machines := rfl
  rw [hsplit, List.append_eq_nil_iff, List.map_eq_nil_iff, ← hb, ← hbs]
  exact ⟨fun h => ⟨(holds_allT_rules _).1 h.1, nil_of_instHold _ _ h.2⟩,
    fun h => ⟨(holds_allT_rules _).2 h.1, instHold_of_nil _ _ h.2⟩⟩

/-- Where the symbolic state and input decode to a state of the right shape whose names are below its counter and
whose invariants hold and to an input, in the case the questions ask about, and the kind's bound question has no
model there or the step fits the slots, the side conditions, the invariants' terms and the step's condition hold,
and the step's terms say what the step from the state on the input does. -/
theorem stepAsk_step {P : List AnySite} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v)) {inp : SymInput L v (shapes v) senv.nT} {a : StepAsk L v inp.stepKind}
    (ha : stepAsk L T P v senv coded inp = .ok a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk T s) (hheld : Step.invariants s = [])
    {hc : v.caller.isData = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : ∀ t, encodeStep L T P v senv (SymState.vars (L := L) 0) inp = .ok t → Holds M t.out.case) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.script.asserts, ¬ Holds M c) ∨ StepFits L T P v s x) :
    Holds M a.side ∧ Holds M a.held ∧ Holds M a.t.cond ∧ a.t.out.Rel M L T (shapes v) s x (step T v s x) := by
  have ok := stepAsk_ok ha
  have hctx := stepAsk_context chk senv ha hS hsupp hkeys hx hcase hsb hxb [.or (.not a.side) (andT a.held (.not a.t.cond))]
  have hhit := hcase _ ok.step
  simp only [StepAsk.bound] at hb
  have hR := decode_state hS
  have henc := step_encode chk senv hR hinv hx ok.step
  have hsc : Holds M a.side ∧ (Holds M a.held → Holds M a.t.cond) := by
    rcases hb with hb | ⟨hcf, hsf, hif, haf, hkf, hstf⟩
    · obtain ⟨c, hc', hna⟩ := stepAsk_own hctx hb
      simp only [List.mem_singleton] at hc'
      subst hc'
      exact bound_holds hna
    · obtain ⟨rules, ci, checks, ck, hrules, hchecks, -, hsd⟩ := ok.invariants
      have hinvc := (ServiceCode.of_ok (encodeStep_service ok.step)).2
      have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
      have hcodes := henc.1.2 (codesFit_of_decode hx hcf)
      have hsites := sites_of_decode senv ok.step hx hsf
      have hci0 := (v.invariants.code_exact (M := M) hinvc).1.2 hif
      have hci := (invariants_exact v.invariants v.records_data hinvc hci0 s.records hR.records hrules).2 haf
      have hck := (instChecks_encode s.records s.now hR.records hR.now v.machines _ _ s.machines hR.machines hord
        hchecks).1.2 hkf
      refine ⟨?_, fun _ => ((henc.2 hcodes hsites hhit).1).2 hstf⟩
      rw [hsd]
      simp only [holds_andT]; exact ⟨hcodes, hsites, hci0, hci, hck⟩
  obtain ⟨hside, hcondOf⟩ := hsc
  have hparts := stepAsk_side ha hside
  have hheldH := (ok.held_iff chk hS hside).2 hheld
  have hcond := hcondOf hheldH
  exact ⟨hside, hheldH, hcond, ((henc.2 hparts.1 hparts.2 hhit).2.1) hcond⟩

/-- A question built by `StepAsk.ask` has no model where the step does what its goal says: the context, the side
conditions, the invariants' terms and the step's condition hold, so the goal does not. -/
theorem stepAsk_goal {P : List AnySite} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v)) {inp : SymInput L v (shapes v) senv.nT} {a : StepAsk L v inp.stepKind}
    (ha : stepAsk L T P v senv coded inp = .ok a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk T s)
    {hc : v.caller.isData = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : ∀ t, encodeStep L T P v senv (SymState.vars (L := L) 0) inp = .ok t → Holds M t.out.case) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true)
    (hside : Holds M a.side) (hheld : Holds M a.held) (hcond : Holds M a.t.cond) {goal : Term .bool}
    (hun : ∃ c ∈ (a.script [a.side, a.held, a.t.cond, goal]).script.asserts, ¬ Holds M c) : ¬ Holds M goal := by
  intro hg
  obtain ⟨c, hc', hna⟩ := stepAsk_own (stepAsk_context chk senv ha hS hsupp hkeys hx hcase hsb hxb _) hun
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl
  · exact hna hside
  · exact hna hheld
  · exact hna hcond
  · exact hna hg

/-- An input kind's bound question is built and has no model, or `F` holds: what every line rests the step's fit on. -/
def BoundLine (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v) (F : Prop)
    (inp : SymInput L v (shapes v) senv.nT) : Prop :=
  ∃ a, stepAsk L T P v senv coded inp = .ok a ∧ (Unsat L a.bound ∨ F)

/-- The questions of an input kind open with its bound question. -/
theorem questions_bound {P : List AnySite} {senv : ServiceEnv L v (shapes v)} {inp : SymInput L v (shapes v) senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v (shapes v) senv.nT)} (hq : questions L T P v senv coded inp = .ok (gs, qs)) :
    ∃ a, stepAsk L T P v senv coded inp = .ok a ∧ ∃ q ∈ qs, q.target = none ∧ q.ask = a.bound := by
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  exact ⟨a, ha, _, List.mem_cons_self .., rfl, rfl⟩

/-- `faultVerdict_within` for one input kind, in one model: where the symbolic state and input decode to a state of the right shape
whose names are below its counter and whose invariants hold and to an input of the kind, the model satisfies no
question about a target that meets `g`, and it satisfies the kind's bound question nowhere or the step fits the slots, the step does not fault with a fault `g`
covers. -/
theorem question_fault {P : List AnySite} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v)) (inp : SymInput L v (shapes v) senv.nT)
    {gs : List FaultTarget} {qs : List (Question L v (shapes v) senv.nT)} (hq : questions L T P v senv coded inp = .ok
    (gs, qs))
    {a : StepAsk L v inp.stepKind} (ha : stepAsk L T P v senv coded inp = .ok a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk T s) (hheld : Step.invariants s = [])
    {hc : v.caller.isData = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : ∀ t, encodeStep L T P v senv (SymState.vars (L := L) 0) inp = .ok t → Holds M t.out.case) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.script.asserts, ¬ Holds M c) ∨ StepFits L T P v s x)
    (g0 : FaultTarget) (f : Fault) (hf : g0.covers f = true)
    (hun : ∀ q ∈ qs, (∃ g, q.target = some g ∧ g = g0) → ∃ a ∈ q.script.asserts, ¬ Holds M a) :
    (step T v s x).outcome ≠ .halted (.fault f) := by
  intro hfault
  simp only [questions, ha] at hq
  cases pure_ok.1 hq
  obtain ⟨hside, hheldH, hcond, hrel⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb hb
  obtain ⟨g, hg, hn, hbr⟩ := rel_faults (command?_of_decode hx) hrel hfault g0 (List.contains_iff_mem.1 hf)
  exact stepAsk_goal chk senv ha hS hsupp hkeys hx hcase hsb hxb hside hheldH hcond (hun ⟨inp, some g, _, _⟩
    (List.mem_cons_of_mem _ (List.mem_map.2 ⟨g, (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 hg, rfl⟩)) ⟨g, rfl, hn⟩) hbr

/-- What an input kind's bound question says where it has no model: wherever the symbolic state decodes to a state of
the right shape whose names are below its counter and whose invariants hold and the symbolic input to an input, in
the case the questions ask about, the step's codes, the cascade's codes and the step's condition hold, so the step
stays within the bounds. -/
theorem bound_cond {P : List AnySite} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v)) (inp : SymInput L v (shapes v) senv.nT)
    {a : StepAsk L v inp.stepKind} (ha : stepAsk L T P v senv coded inp = .ok a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk T s) (hheld : Step.invariants s = [])
    {hc : v.caller.isData = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : ∀ t, encodeStep L T P v senv (SymState.vars (L := L) 0) inp = .ok t → Holds M t.out.case) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true)
    (hun : ∃ c ∈ a.bound.script.asserts, ¬ Holds M c) :
    ∃ t, encodeStep L T P v senv (SymState.vars (L := L) 0) inp = .ok t ∧ Holds M t.codes ∧ Holds M t.sites ∧
      Holds M t.cond := by
  obtain ⟨hside, -, hcond, -⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb (.inl hun)
  have hparts := stepAsk_side ha hside
  exact ⟨a.t, (stepAsk_ok ha).step, hparts.1, hparts.2, hcond⟩


end

end Tazuna.Smt
