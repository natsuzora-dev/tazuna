import Tazuna.Smt.Unsat

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

theorem instBrokenT_mono {g : String} {cs cs' : List InstanceChecks} (hsub : ∀ c ∈ cs, c ∈ cs')
    (h : Holds M (instBrokenT g cs)) : Holds M (instBrokenT g cs') := by
  unfold instBrokenT at h ⊢
  rw [holds_anyT] at h ⊢
  obtain ⟨x, hx, hh⟩ := h
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
  exact ⟨_, List.mem_flatMap.2 ⟨c, hsub c hc, hx⟩, hh⟩

def BreaksAll (f : Fault) (gs : List FaultTarget) (br : FaultTarget → Prop) : Prop :=
  ∀ a ∈ f.atoms, ∃ g ∈ gs, g = a ∧ br g

theorem BreaksAll.mono {f : Fault} {gs gs' : List FaultTarget} {br br' : FaultTarget → Prop} (h : BreaksAll f gs br)
    (hg : ∀ g ∈ gs, br g → g ∈ gs' ∧ br' g) : BreaksAll f gs' br' := fun a ha => by
  obtain ⟨g, hmem, hm, hb⟩ := h a ha
  exact ⟨g, (hg g hmem hb).1, hm, (hg g hmem hb).2⟩

theorem breaksAll_ownRequest {name : String} {rs : List String} {gs : List FaultTarget} {br : FaultTarget → Prop}
    (hmem : .ownRequest name ∈ gs) (hb : br (.ownRequest name)) : BreaksAll (.invalidOwnRequest name rs) gs br := by
  intro a ha
  simp only [Fault.atoms, List.mem_singleton] at ha
  subst ha
  exact ⟨_, hmem, rfl, hb⟩

theorem kind_breaks {lf : LayoutFacts v} {f : Fault} : (k : OwnKindOut L v lf) → k.fault? M = some f →
    BreaksAll f k.targets fun g => Holds M (k.breaks g)
  | .command name o, h => by
    simp only [OwnKindOut.fault?] at h
    split at h
    · rename_i n ns hl
      cases h
      refine breaksAll_ownRequest (by simp [OwnKindOut.targets]) ?_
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
        exact (holds_andT _ _).2 ⟨(holds_allT_rules _).2 hl, (holds_andT _ _).2 ⟨by simpa [Holds] using hok, hb⟩⟩
      · cases h
  | .query name o, h => by
    simp only [OwnKindOut.fault?] at h
    split at h
    · rename_i n ns hl
      cases h
      refine breaksAll_ownRequest (by simp [OwnKindOut.targets]) ?_
      simp only [OwnKindOut.breaks, ite_true, holds_or, holds_not, holds_allT_rules, hl]
      exact .inr (by simp)
    · cases h

theorem kind_breaks_ne {lf : LayoutFacts v} {k : OwnKindOut L v lf} {g : FaultTarget} (h : Holds M (k.breaks g)) : g ≠ .cascade ∧ ∀ m r, g ≠ .invariant m r := by
  refine ⟨?_, fun m r => ?_⟩ <;> rintro rfl <;> cases k <;> simp [OwnKindOut.breaks, Holds, Term.denote, Val.toBool] at h

theorem settle_breaks {lf : LayoutFacts v} {f : Fault} (o : SettleOut L v lf) (h : o.fault? M = some f) :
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

theorem settle_targets_ne {lf : LayoutFacts v} {o : SettleOut L v lf} {g : FaultTarget} (h : g ∈ o.targets) : ∀ m r, g ≠ .invariant m r := by
  intro m r hg
  subst hg
  simp only [SettleOut.targets, List.mem_append, List.mem_flatMap, List.mem_singleton] at h
  rcases h with ⟨_, _, k, _, hk⟩ | h
  · cases hk' : k.2 <;> simp [hk', OwnKindOut.targets] at hk
  · cases h

theorem finished_faults {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {res : Stepped v} {f : Fault} (hf : Finished M L lf fo s0 a res)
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

theorem breaks_of_finished {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind} {o : StepOut L v lf k} {cmd : Option String} {fo : FinishOut L v lf} (hfo : o.finish? = some fo)
    (hreach : Holds M o.reached) {s0 : State v} {a : Step.Acc v} {res : Stepped v}
    {f : Fault} (hf : Finished M L lf fo s0 a res) (ho : res.outcome = .halted (.fault f)) :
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

theorem rel_faults {v : ServiceV T} {lf : LayoutFacts v} {s : State v} {k : StepKind} {o : StepOut L v lf k} {x : Input v} {res : Stepped v}
    {f : Fault} {cmd : Option String} (hcmd : ∀ i c y, x = .command i c y → cmd = some (v.commands.get i).name)
    (hrel : o.Rel M L lf s x res) (ho : res.outcome = .halted (.fault f)) :
    BreaksAll f (o.targets cmd) fun g => Holds M (o.breaks cmd g) := by
  cases o with
  | command co =>
    cases x with
    | command i caller payload =>
      have hc := hcmd i caller payload rfl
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
    | query i caller payload =>
      obtain ⟨-, hq⟩ := hrel
      rw [ho] at hq
      cases hq
    | _ => cases hrel
  | response ao =>
    cases x with
    | response to value =>
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      split at hrel
      · rename_i hh
        exact breaks_of_finished (o := StepOut.response ao) rfl hh hrel ho
      · subst hrel; cases ho
    | _ => cases hrel
  | event eo =>
    cases x with
    | event i value => exact breaks_of_finished rfl holds_tt hrel.2 ho
    | _ => cases hrel
  | clock co =>
    cases x with
    | clock _ | timer _ =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfound
          refine breaks_of_finished rfl ?_ hrel ho
          simp only [StepOut.reached, ClockOut.taken]
          exact (holds_andT _ _).2 ⟨hti, by simpa [Holds] using hfound⟩
        · subst hrel; cases ho
      · subst hrel; cases ho
    | _ => cases hrel

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

theorem command?_of_decode {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {x : Input v} (hx : inp.decode M L hc = some x) :
    ∀ i c y, x = .command i c y → inp.command? = some (v.commands.get i).name := by
  intro i c y hxc
  subst hxc
  cases inp with
  | command i' sc si =>
    obtain ⟨_, _, h, -, -⟩ := decode_command hx
    cases h; rfl
  | query i' sc si => obtain ⟨_, _, h, -, -⟩ := decode_query hx; cases h
  | response k j to w => obtain ⟨_, _, _, h, -, -⟩ := decode_response hx; cases h
  | event i' sv => obtain ⟨_, h, -⟩ := decode_event hx; cases h
  | clock => obtain ⟨_, h, -⟩ := decode_clock hx; cases h
  | timer => obtain ⟨_, h, -⟩ := decode_timer hx; cases h

end

def inputSitesFit (L : Layout) (P : List (AnySite T)) {v : ServiceV T} : Input v → Prop
  | .query .. => True
  | _ => SitesFit L P v

def StepFits (L : Layout) (P : List (AnySite T)) (v : ServiceV T) [Runnable v] (s : State v) (x : Input v) : Prop :=
  kindCodesFit L.count x.kind ∧ inputSitesFit L P x ∧
    RuleV.fits L.count v.invariants ∧ RuleV.appFits L.count v.invariants s.data ∧
    instChecksFit L.count s.data s.now s.machines ∧ stepFits L.count L.written s x

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T} {lf : LayoutFacts v} {coded : StateCoded L lf}

theorem codesFit_of_decode {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {x : Input v} (hx : inp.decode M L hc = some x) (h : kindCodesFit L.count x.kind) :
    codesFit L.count inp := by
  cases inp with
  | command => obtain ⟨_, _, rfl, -, -⟩ := decode_command hx; exact h
  | query => obtain ⟨_, _, rfl, -, -⟩ := decode_query hx; exact h
  | response => obtain ⟨_, _, _, rfl, -, -⟩ := decode_response hx; exact h
  | event => obtain ⟨_, rfl, -⟩ := decode_event hx; exact h
  | clock => obtain ⟨_, rfl, -⟩ := decode_clock hx; exact h
  | timer => obtain ⟨_, rfl, -⟩ := decode_timer hx; exact h

theorem sites_of_decode {P : List (AnySite T)} (senv : ServiceEnv L P v lf) {S : SymState L v}
    {inp : SymInput L v lf senv.nT} {t : EncodedStep L v lf inp.stepKind} (henc : encodeStep L P v senv S inp = t)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x) (h : inputSitesFit L P x) :
    Holds M t.sites := by
  subst henc
  have hs := step_sites (M := M) senv S inp
  cases inp with
  | command => obtain ⟨_, _, rfl, -, -⟩ := decode_command hx; exact hs.2 h
  | query => exact hs.2 trivial
  | response => obtain ⟨_, _, _, rfl, -, -⟩ := decode_response hx; exact hs.2 h
  | event => obtain ⟨_, rfl, -⟩ := decode_event hx; exact hs.2 h
  | clock => obtain ⟨_, rfl, -⟩ := decode_clock hx; exact hs.2 h
  | timer => obtain ⟨_, rfl, -⟩ := decode_timer hx; exact hs.2 h

theorem stepAsk_context {P : List (AnySite T)} (chk : Checked P v)
    (senv : ServiceEnv L P v lf) {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv coded inp = a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).out.case)
    (hsb : L.written.state s = true) (hxb : L.written.input x = true) :
    ∀ c ∈ a.context, Holds M c := by
  have ok := stepAsk_ok ha
  obtain ⟨iwf, hiwf, hcx⟩ := ok.context
  have hR := decode_state hS
  have hc := stateContext_holds chk coded hS hsupp
  intro c hc'
  rw [hcx, List.mem_map] at hc'
  obtain ⟨c, hc', rfl⟩ := hc'
  rw [holds_strip]
  simp only [List.mem_append, asking, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨rfl | rfl, -⟩
  rotate_left 6
  · exact (boundsT_state hR).2 hsb
  · exact (inputT_iff hx).2 hxb
  · exact hc.1
  · exact SymInput.wf_of_decode hiwf hx
  · exact hc.2.1
  · exact hc.2.2
  · exact ok.step ▸ hcase
  · exact shapes_holds s.data hR.data v.machines _ s.machines hR.machines chk.keys
      (fun sm h => (hkeys sm h).2.2) senv.machines

/-- A question whose context holds fails at one of its own assertions. -/
theorem TypedScript.own {q : TypedScript} (hctx : ∀ c ∈ q.context, Holds M c)
    (h : ∃ c ∈ q.tree.asserts, ¬ Holds M c) : ∃ c ∈ q.asserts, ¬ Holds M c := by
  obtain ⟨c, hc', hna⟩ := h
  simp only [TypedScript.tree, List.mem_append] at hc'
  rcases hc' with hc' | hc'
  · exact (hna (hctx c hc')).elim
  · exact ⟨c, hc', hna⟩

theorem stepAsk_side {P : List (AnySite T)} {senv : ServiceEnv L P v lf} {inp : SymInput L v lf senv.nT}
    {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv coded inp = a) (h : Holds M a.side) :
    Holds M a.t.codes ∧ Holds M a.t.sites := by
  obtain ⟨_, _, _, _, -, -, -, hsd⟩ := (stepAsk_ok ha).invariants
  rw [hsd] at h
  simp only [holds_andT] at h
  exact ⟨h.1, h.2.1⟩

theorem StepAskOk.held_iff {P : List (AnySite T)} (chk : Checked P v) {senv : ServiceEnv L P v lf}
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ok : StepAskOk L P v lf senv coded inp a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s) (hside : Holds M a.side) :
    Holds M a.held ↔ Step.invariants s = [] := by
  obtain ⟨rules, ci, checks, ck, hrules, hchecks, hheld, hsd⟩ := ok.invariants
  rw [hsd] at hside
  rw [hheld, holds_andT]
  simp only [holds_andT] at hside
  obtain ⟨-, -, hci0, hci, hck⟩ := hside
  have hinvc := (ServiceCode.of_ok (ok.step ▸ encodeStep_service senv _ inp)).2
  have hR := decode_state hS
  have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
  have hb := invariants_rel v.invariants v.data_isStructureFree (RuleV.codes_rel hinvc hci0) s.data hR.data
    hrules hci
  have hbs := (instChecks_encode s.data s.now hR.data hR.now v.machines _ _ s.machines hR.machines hord hchecks).2 hck
  have hsplit : Step.invariants s =
      (Step.broken (rulesAt v.invariants s.data)).map (InvariantRule.mk none) ++
        instancesBroken s.data s.now s.machines := rfl
  rw [hsplit, List.append_eq_nil_iff, List.map_eq_nil_iff, ← hb, ← hbs]
  exact ⟨fun h => ⟨(holds_allT_rules _).1 h.1, nil_of_instHold _ _ h.2⟩,
    fun h => ⟨(holds_allT_rules _).2 h.1, instHold_of_nil _ _ h.2⟩⟩

theorem stepAsk_step [Runnable v] {P : List (AnySite T)} (chk : Checked P v)
    (senv : ServiceEnv L P v lf) {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv coded inp = a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s) (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).out.case) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.tree.asserts, ¬ Holds M c) ∨ StepFits L P v s x) :
    Holds M a.side ∧ Holds M a.held ∧ Holds M a.t.cond ∧ a.t.out.Rel M L lf s x (step v s x) := by
  have ok := stepAsk_ok ha
  have hctx := stepAsk_context chk senv ha hS hsupp hkeys hx hcase hsb hxb
  have hhit := ok.step ▸ hcase
  have hR := decode_state hS
  have henc := step_encode chk senv hR hinv hx ok.step
  have hsc : Holds M a.side ∧ (Holds M a.held → Holds M a.t.cond) := by
    rcases hb with hb | ⟨hcf, hsf, hif, haf, hkf, hstf⟩
    · obtain ⟨c, hc', hna⟩ := TypedScript.own (q := a.bound) (by rw [a.bound_trees.1]; exact hctx) hb
      rw [a.bound_trees.2, List.mem_singleton] at hc'
      subst hc'
      rw [ok.bound, ok.cond M] at hna
      exact ⟨Classical.byContradiction fun h => hna (.inl h),
        fun hh => Classical.byContradiction fun h => hna (.inr ⟨hh, h⟩)⟩
    · obtain ⟨rules, ci, checks, ck, hrules, hchecks, -, hsd⟩ := ok.invariants
      have hinvc := (ServiceCode.of_ok (ok.step ▸ encodeStep_service senv _ inp)).2
      have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
      have hcodes := henc.1.2 (codesFit_of_decode hx hcf)
      have hsites := sites_of_decode senv ok.step hx hsf
      have hci0 := (RuleV.codes_exact (M := M) hinvc).2 hif
      have hci := (invariants_exact v.invariants v.data_isStructureFree hinvc hci0 s.data hR.data hrules).2 haf
      have hck := (instChecks_encode s.data s.now hR.data hR.now v.machines _ _ s.machines hR.machines hord
        hchecks).1.2 hkf
      refine ⟨?_, fun _ => ((henc.2 hcodes hsites hhit).1).2 hstf⟩
      rw [hsd]
      simp only [holds_andT]; exact ⟨hcodes, hsites, hci0, hci, hck⟩
  obtain ⟨hside, hcondOf⟩ := hsc
  have hparts := stepAsk_side ha hside
  have hheldH := (ok.held_iff chk hS hside).2 hheld
  have hcond := hcondOf hheldH
  exact ⟨hside, hheldH, hcond, ((henc.2 hparts.1 hparts.2 hhit).2.1) hcond⟩

/-- A question asked after the step's targets' prefix, whose own assertion is `goal`: where the step's context, side
conditions, invariants and condition hold, the goal fails. -/
theorem stepAsk_goalOf {P : List (AnySite T)} (chk : Checked P v)
    (senv : ServiceEnv L P v lf) {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv coded inp = a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).out.case) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true)
    (hside : Holds M a.side) (hheld : Holds M a.held) (hcond : Holds M a.t.cond) {goal : Term .bool} {q : TypedScript}
    (hq : q.context = a.context ++ [a.side, a.held, a.cond] ∧ q.asserts = [goal.strip])
    (hun : ∃ c ∈ q.tree.asserts, ¬ Holds M c) : ¬ Holds M goal := by
  have hctx := stepAsk_context chk senv ha hS hsupp hkeys hx hcase hsb hxb
  have hcond' := ((stepAsk_ok ha).cond M).2 hcond
  intro hg
  obtain ⟨c, hc', hna⟩ := TypedScript.own (q := q) (by
    rw [hq.1]
    intro c hc'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with hc' | rfl | rfl | rfl
    · exact hctx c hc'
    · exact hside
    · exact hheld
    · exact hcond') hun
  rw [hq.2, List.mem_singleton] at hc'
  subst hc'
  exact hna ((holds_strip M goal).2 hg)

theorem stepAsk_goal {P : List (AnySite T)} (chk : Checked P v)
    (senv : ServiceEnv L P v lf) {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv coded inp = a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).out.case) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true)
    (hside : Holds M a.side) (hheld : Holds M a.held) (hcond : Holds M a.t.cond) {goal : Term .bool}
    (hun : ∃ c ∈ (a.ask goal).tree.asserts, ¬ Holds M c) : ¬ Holds M goal :=
  stepAsk_goalOf chk senv ha hS hsupp hkeys hx hcase hsb hxb hside hheld hcond (a.ask_trees goal) hun

def BoundObligation (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (coded : StateCoded L lf) (F : Prop)
    (inp : SymInput L v lf senv.nT) : Prop :=
  Unsat L lf.table (stepAsk L P v senv coded inp).bound ∨ F

theorem questions_bound {P : List (AnySite T)} {senv : ServiceEnv L P v lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs)) :
    ∃ q ∈ qs, q.target = none ∧ q.ask = (stepAsk L P v senv coded inp).bound := by
  simp only [questions, Prod.mk.injEq] at hq
  obtain ⟨-, rfl⟩ := hq
  exact ⟨_, List.mem_cons_self .., rfl, rfl⟩

theorem question_fault [Runnable v] {P : List (AnySite T)} (chk : Checked P v)
    (senv : ServiceEnv L P v lf) (inp : SymInput L v lf senv.nT)
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = (gs, qs))
    {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv coded inp = a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s) (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).out.case) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.tree.asserts, ¬ Holds M c) ∨ StepFits L P v s x)
    (g0 : FaultTarget) (f : Fault) (hf : g0.covers f = true)
    (hun : ∀ q ∈ qs, (∃ g, q.target = some g ∧ g = g0) → ∃ a ∈ q.tree.asserts, ¬ Holds M a) :
    (step v s x).outcome ≠ .halted (.fault f) := by
  intro hfault
  obtain ⟨hside, hheldH, hcond, hrel⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb hb
  obtain ⟨g, hg, hn, hbr⟩ := rel_faults (command?_of_decode hx) hrel hfault g0 (List.contains_iff_mem.1 hf)
  have hgm : g ∈ stepTargets L v a.t := (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hgm
  have ok := stepAsk_ok ha
  subst ha
  have hmem : (⟨inp, some (stepTargets L v (stepAsk L P v senv coded inp).t)[j],
      (stepAsk L P v senv coded inp).target j,
      ((stepAsk L P v senv coded inp).t.out.breaks inp.command?
        (stepTargets L v (stepAsk L P v senv coded inp).t)[j]).isFalse⟩ : Question L v lf senv.nT) ∈ qs := by
    simp only [questions, Prod.mk.injEq] at hq
    obtain ⟨-, rfl⟩ := hq
    exact List.mem_cons_of_mem _ (List.mem_mapIdx.2 ⟨j, hj, rfl⟩)
  refine stepAsk_goalOf chk senv rfl hS hsupp hkeys hx hcase hsb hxb hside hheldH hcond
    ⟨((stepAsk L P v senv coded inp).target_trees j).1, ?_⟩ (hun _ hmem ⟨_, rfl, hn⟩) hbr
  rw [((stepAsk L P v senv coded inp).target_trees j).2, ok.goal hj]
  rfl

theorem bound_cond [Runnable v] {P : List (AnySite T)} (chk : Checked P v)
    (senv : ServiceEnv L P v lf) (inp : SymInput L v lf senv.nT)
    {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv coded inp = a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s) (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).out.case) (hsb : L.written.state s = true)
    (hxb : L.written.input x = true)
    (hun : ∃ c ∈ a.bound.tree.asserts, ¬ Holds M c) :
    Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).codes ∧
      Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).sites ∧
      Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).cond := by
  obtain ⟨hside, -, hcond, -⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb (.inl hun)
  have hparts := stepAsk_side ha hside
  rw [(stepAsk_ok ha).step]
  exact ⟨hparts.1, hparts.2, hcond⟩


end

end Tazuna.Smt
