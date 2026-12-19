import Tazuna.Smt.Unsat

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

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

theorem brokenT_of_mem {X : TermTable} {M : SolverModel} {rules : List (String × Tm .bool)} {r : String}
    (h : r ∈ brokenIn X M rules) : r ∈ ruleNames rules ∧ ∃ p ∈ rules, p.1 = r ∧ ¬ X.Holds M p.2 := by
  obtain ⟨rule, hm, hb, rfl⟩ := mem_brokenIn h
  exact ⟨mem_ruleNames hm, rule, hm, rfl, hb⟩

theorem instBrokenT_of_mem {X : TermTable} {M : SolverModel} {d e : Ty} :
    (ms : List (MachineV T d e)) → (checks : PerMachine (fun _ => InstanceChecks) ms) →
    {b : InvariantRule} → b ∈ checksBroken X M ms checks →
    ∃ mc ∈ checks.toSigma, b.machine = some mc.1.name ∧
      b.rule ∈ ruleNames (mc.2.slots.flatMap (·.rules)) ∧
      ∃ c ∈ mc.2.slots, X.Holds M c.occupied ∧ ∃ p ∈ c.rules, p.1 = b.rule ∧ ¬ X.Holds M p.2
  | [], .nil, _, h => by cases h
  | m :: ms, .cons cs rest, b, h => by
    simp only [checksBroken, List.mem_append, List.mem_map] at h
    rcases h with ⟨n, h, rfl⟩ | h
    · obtain ⟨c, hc, ho, hn⟩ := mem_instBroken h
      obtain ⟨rule, hm, hb, rfl⟩ := mem_brokenIn hn
      exact ⟨⟨m, cs⟩, by simp [PerMachine.toSigma], rfl, mem_ruleNames (List.mem_flatMap.2 ⟨c, hc, hm⟩),
        c, hc, ho, rule, hm, rfl, hb⟩
    · obtain ⟨mc, hmc, rest'⟩ := instBrokenT_of_mem ms rest h
      exact ⟨mc, by simp [hmc], rest'⟩

theorem kind_breaks {X : TermTable} {lf : LayoutFacts v} {f : Fault} : (k : OwnKindOut L v lf) →
    k.fault? X M = some f → BreaksAll f k.targets (k.Breaks X M)
  | .command name o, h => by
    simp only [OwnKindOut.fault?] at h
    split at h
    · rename_i n ns hl
      cases h
      refine breaksAll_ownRequest (by simp [OwnKindOut.targets]) ⟨rfl, .inr fun hall => ?_⟩
      rw [(brokenIn_nil X M o.rules).2 hall] at hl
      cases hl
    · rename_i hl
      split at h
      · rename_i n rest hok hens
        cases h
        intro a ha
        simp only [Fault.atoms, List.mem_map] at ha
        obtain ⟨r, hr, rfl⟩ := ha
        obtain ⟨hmem, hb⟩ := brokenT_of_mem (X := X) (M := M) (r := r) (by rw [hens]; exact hr)
        exact ⟨.ensures name r, by simp [OwnKindOut.targets, hmem], rfl, rfl, (brokenIn_nil X M o.rules).1 hl,
          hok, hb⟩
      · cases h
  | .query name o, h => by
    simp only [OwnKindOut.fault?] at h
    split at h
    · rename_i n ns hl
      cases h
      refine breaksAll_ownRequest (by simp [OwnKindOut.targets]) ⟨rfl, .inr fun hall => ?_⟩
      rw [(brokenIn_nil X M o.rules).2 hall] at hl
      cases hl
    · cases h

theorem kind_breaks_ne {X : TermTable} {lf : LayoutFacts v} {k : OwnKindOut L v lf} {g : FaultTarget}
    (h : k.Breaks X M g) : g ≠ .cascade ∧ ∀ m r, g ≠ .invariant m r := by
  refine ⟨?_, fun m r => ?_⟩ <;> rintro rfl <;> cases k <;> simp [OwnKindOut.Breaks] at h

theorem settle_breaks {X : TermTable} {lf : LayoutFacts v} {f : Fault} (o : SettleOut L v lf)
    (h : o.fault? X M = some f) : BreaksAll f o.targets (o.Breaks X M) := by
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
    obtain ⟨hnc, hni⟩ := kind_breaks_ne hbr
    have hb : ∃ s ∈ o.steps, X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g :=
      ⟨st, hmem, hpred.1, k, hkm, htest, hbr⟩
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

theorem finished_faults {X : TermTable} {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v}
    {a : Step.Acc v} {res : Stepped v} {f : Fault} (hf : Finished X M L lf fo s0 a res)
    (ho : res.outcome = .halted (.fault f)) :
    BreaksAll f fo.settle.targets (fo.settle.Breaks X M) ∨
    (¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧
      BreaksAll f (invariantTargets fo.invariants fo.checks) fun g =>
        ∃ mach rule, g = .invariant mach rule ∧ fo.Broken X M mach rule) := by
  obtain ⟨hF, hm⟩ := hf
  cases hfo : fo.settle.fault? X M with
  | some f' =>
    rw [hfo] at hm
    simp only at hm
    subst hm
    cases ho
    exact .inl (settle_breaks _ hfo)
  | none =>
    rw [hfo] at hm hF
    refine .inr ⟨by simpa [TermTable.Holds] using hF, ?_⟩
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
        exact ⟨.invariant none n, List.mem_append_left _ (List.mem_map_of_mem hmemg), rfl, none, n, rfl, hb⟩
      · obtain ⟨mc, hmc, hmach, hmemg, c, hc, hocc, p, hp, hpr, hpn⟩ := instBrokenT_of_mem v.machines fo.checks h
        refine ⟨.invariant (some mc.1.name) x.rule,
          List.mem_append_right _ (List.mem_flatMap.2 ⟨mc, hmc, List.mem_map_of_mem hmemg⟩), by simp [hmach],
          some mc.1.name, x.rule, rfl, mc.2, ?_, c, hc, hocc, p, hp, hpr, hpn⟩
        simp only [machineChecks, List.mem_filterMap]
        exact ⟨mc, hmc, by simp⟩
    · obtain ⟨_, h⟩ := hm
      rw [h.result] at ho
      cases ho

theorem breaks_of_finished {X : TermTable} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind} {o : StepOut L v lf k}
    {cmd : Option String} {fo : FinishOut L v lf} (hfo : o.finish? = some fo) (hreach : o.Reached X M) {s0 : State v}
    {a : Step.Acc v} {res : Stepped v} {f : Fault} (hf : Finished X M L lf fo s0 a res)
    (ho : res.outcome = .halted (.fault f)) :
    BreaksAll f (o.targets cmd) (o.Breaks X M cmd) := by
  rcases finished_faults hf ho with h | ⟨hF, h⟩
  · refine h.mono fun g hg hb => ⟨by simp [StepOut.targets, hfo, hg], ?_⟩
    cases g with
    | invariant m r => exact absurd rfl (settle_targets_ne hg m r)
    | _ => exact .inr ⟨fo, hfo, hreach, hb⟩
  · refine h.mono fun g hg hb => ⟨by simp [StepOut.targets, StepOut.invTargets, hfo, hg], ?_⟩
    obtain ⟨mach, rule, rfl, hb⟩ := hb
    exact ⟨fo, hfo, hreach, hF, hb⟩

theorem rel_faults {X : TermTable} {v : ServiceV T} {lf : LayoutFacts v} {s : State v} {k : StepKind}
    {o : StepOut L v lf k} {x : Input v} {res : Stepped v}
    {f : Fault} {cmd : Option String} (hcmd : ∀ i c y, x = .command i c y → cmd = some (v.commands.get i).name)
    (hrel : o.Rel X M L lf s x res) (ho : res.outcome = .halted (.fault f)) :
    BreaksAll f (o.targets cmd) (o.Breaks X M cmd) := by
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
              obtain ⟨hmem, hb⟩ := brokenT_of_mem (X := X) (M := M) (r := r) (by rw [hens]; exact hr)
              refine ⟨.ensures (v.commands.get i).name r, by simp [StepOut.targets, StepOut.topTargets, hc, hmem],
                rfl, .inl ⟨hc, hcall, (brokenIn_nil X M _).1 hrules, hok, hb⟩⟩
            · rename_i hens
              exact breaks_of_finished (o := .command co) rfl ⟨hcall, (brokenIn_nil X M _).1 hrules, hok, (brokenIn_nil X M _).1 hens⟩
                hrel ho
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
    | event i value => exact breaks_of_finished (o := .event eo) rfl trivial hrel.2 ho
    | _ => cases hrel
  | clock co =>
    cases x with
    | clock _ | timer _ =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfound
          exact breaks_of_finished (o := .clock co) rfl ⟨hti, hfound⟩ hrel ho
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
open TermTable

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

theorem sites_of_decode [Runnable v] {X : TermTable} {S : SymState L v} {n : Nat} {inp : SymInput L v lf n}
    {t : EncodedStep L v lf inp.stepKind} (hm : StepMeans P X S inp t) {hc : v.caller.isStructureFree T = true}
    {x : Input v} (hx : inp.decode M L hc = some x) (h : inputSitesFit L P x) : X.Holds M t.sites := by
  have hs := (hm M).2.1
  cases inp with
  | command => obtain ⟨_, _, rfl, -, -⟩ := decode_command hx; exact hs.2 h
  | query => exact hs.2 trivial
  | response => obtain ⟨_, _, _, rfl, -, -⟩ := decode_response hx; exact hs.2 h
  | event => obtain ⟨_, rfl, -⟩ := decode_event hx; exact hs.2 h
  | clock => obtain ⟨_, rfl, -⟩ := decode_clock hx; exact hs.2 h
  | timer => obtain ⟨_, rfl, -⟩ := decode_timer hx; exact hs.2 h

theorem StepAsk.holds_side {k : StepKind} (a : StepAsk L v lf k) : Holds M a.side ↔ a.kind.tab.Holds M a.kind.side :=
  TermTable.holds_tree a.kind.valid_side M

theorem StepAsk.holds_held {k : StepKind} (a : StepAsk L v lf k) : Holds M a.held ↔ a.kind.tab.Holds M a.kind.held :=
  TermTable.holds_tree a.kind.valid_held M

theorem StepAsk.holds_cond {k : StepKind} (a : StepAsk L v lf k) : Holds M a.cond ↔ a.kind.tab.Holds M a.kind.cond :=
  TermTable.holds_tree a.kind.valid_cond M

theorem stepAsk_context [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {inp : SymInput L v lf senv.nT}
    {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv chk coded inp = a)
    {s : State v} (hS : a.S.decode a.kind.tab M L lf = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true) :
    ∀ c ∈ a.context, Holds M c := by
  subst ha
  have K := stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)
  obtain ⟨wf, iwf, below, names, case, shape, bc, ic, asked, hctx, hasked, hst, -, hiwf, -, hcs, hshape, hbc, hic⟩ :=
    K.contextMeans
  have hR := decode_state hS
  intro c hc'
  simp only [StepAsk.context, List.mem_map] at hc'
  obtain ⟨c, hc', rfl⟩ := hc'
  refine (TermTable.holds_tree ((stepAsk L P v senv chk coded inp).kind.valid_context hc') M).2 ?_
  rw [hctx] at hc'
  have hx' : inp.decode M L chk.callerStructureFree = some x := hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with (rfl | rfl | rfl | rfl | rfl | rfl) | hc'
  · exact (hst M s hS hsupp).1
  · exact hiwf M x hx'
  · exact (hst M s hS hsupp).2.1
  · exact (hst M s hS hsupp).2.2
  · exact (hcs M).2 hcase
  · exact hshape M s.data s.machines chk.keys hR.data hR.machines fun sm h => (hkeys sm h).2.2
  · rcases hasked c hc' with rfl | rfl
    · exact (hbc M s.data s.machines hR.data hR.machines).2 hsb
    · exact (hic M x hx').2 hxb

/-- A question whose context holds fails at one of its own assertions. -/
theorem TypedScript.own {q : TypedScript} (hctx : ∀ c ∈ q.context, Holds M c)
    (h : ∃ c ∈ q.tree.asserts, ¬ Holds M c) : ∃ c ∈ q.asserts, ¬ Holds M c := by
  obtain ⟨c, hc', hna⟩ := h
  simp only [TypedScript.tree, List.mem_append] at hc'
  rcases hc' with hc' | hc'
  · exact (hna (hctx c hc')).elim
  · exact ⟨c, hc', hna⟩

theorem stepAsk_side [Runnable v] {chk : Checked P v} {senv : ServiceEnv L P v lf} {inp : SymInput L v lf senv.nT}
    {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv chk coded inp = a) (h : a.kind.tab.Holds M a.kind.side) :
    a.kind.tab.Holds M a.t.codes ∧ a.kind.tab.Holds M a.t.sites := by
  subst ha
  obtain ⟨_, _, _, _, -, -, -, -, hsd, -⟩ := (stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)).sideMeans
  rw [hsd] at h
  exact ⟨h.1, h.2.1⟩

theorem checksBroken_nil {X : TermTable} {d e : Ty} : (ms : List (MachineV T d e)) →
    (checks : PerMachine (fun _ => InstanceChecks) ms) →
    (checksBroken X M ms checks = [] ↔ ∀ cs ∈ checks.toList, instBroken X M cs = [])
  | [], .nil => by simp [checksBroken, PerMachine.toList]
  | _ :: ms, .cons cs rest => by
    simp only [checksBroken, List.append_eq_nil_iff, List.map_eq_nil_iff, PerMachine.toList, List.mem_cons,
      forall_eq_or_imp, checksBroken_nil ms rest]

theorem KindMeans.held_iff [Runnable v] {chk : Checked P v} {senv : ServiceEnv L P v lf} {X : TermTable}
    {S : SymState L v} {inp : SymInput L v lf senv.nT} {t : EncodedStep L v lf inp.stepKind}
    {context : List (Tm .bool)} {side held cond bound : Tm .bool} {goals : List (Tm .bool)}
    (K : KindMeans L P v senv chk X S inp t context side held cond bound goals)
    {s : State v} (hS : S.decode X M L lf = some s) (hside : X.Holds M side) :
    X.Holds M held ↔ Step.invariants s = [] := by
  obtain ⟨rules, ci, checks, ck, -, -, -, -, hsd, hheld, hci, hck⟩ := K.sideMeans
  rw [hsd] at hside
  obtain ⟨-, -, hfit, hci0, hck0⟩ := hside
  have hR := decode_state hS
  have hb := ((hci M hfit s.data hR.data).2) hci0
  have hbs := (hck M s.data s.now s.machines hR.data hR.now hR.machines).2 (fun m hm => chk.keyComparable m hm) hck0
  have hsplit : Step.invariants s =
      (Step.broken (rulesAt v.invariants s.data)).map (InvariantRule.mk none) ++
        instancesBroken s.data s.now s.machines := rfl
  rw [hheld M, hsplit, List.append_eq_nil_iff, List.map_eq_nil_iff, ← hb, ← hbs, brokenIn_nil,
    checksBroken_nil]

theorem stepAsk_step [Runnable v] (chk : Checked P v)
    (senv : ServiceEnv L P v lf) {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv chk coded inp = a)
    {s : State v} (hS : a.S.decode a.kind.tab M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.tree.asserts, ¬ Holds M c) ∨ StepFits L P v s x) :
    a.kind.tab.Holds M a.kind.side ∧ a.kind.tab.Holds M a.kind.held ∧ a.kind.tab.Holds M a.t.cond ∧
      a.t.out.Rel a.kind.tab M L lf s x (step v s x) := by
  have hctx := stepAsk_context chk senv ha hS hsupp hkeys hx hcase hsb hxb
  subst ha
  have K := stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)
  have hm := K.step
  have hR := decode_state hS
  have hsc : (stepAsk L P v senv chk coded inp).kind.tab.Holds M (stepAsk L P v senv chk coded inp).kind.side ∧
      ((stepAsk L P v senv chk coded inp).kind.tab.Holds M (stepAsk L P v senv chk coded inp).kind.held →
        (stepAsk L P v senv chk coded inp).kind.tab.Holds M (stepAsk L P v senv chk coded inp).t.cond) := by
    rcases hb with hb | ⟨hcf, hsf, hif, haf, hkf, hstf⟩
    · obtain ⟨c, hc', hna⟩ :=
        TypedScript.own (q := (stepAsk L P v senv chk coded inp).bound)
          (by rw [(stepAsk L P v senv chk coded inp).bound_trees.1]; exact hctx) hb
      rw [(stepAsk L P v senv chk coded inp).bound_trees.2, List.mem_singleton] at hc'
      subst hc'
      rw [StepAsk.boundT, Holds, TermTable.holds_tree (stepAsk L P v senv chk coded inp).kind.valid_bound, K.boundMeans M,
        K.condEq] at hna
      exact ⟨Classical.byContradiction fun h => hna (.inl h),
        fun hh => Classical.byContradiction fun h => hna (.inr ⟨hh, h⟩)⟩
    · obtain ⟨rules, ci, checks, ck, -, -, -, -, hsd, -, hci, hck⟩ := K.sideMeans
      have hcodes := ((hm M).1).2 (codesFit_of_decode hx hcf)
      have hsites := sites_of_decode hm hx hsf
      have hci0 := ((hci M hif s.data hR.data).1).2 haf
      have hck0 := ((hck M s.data s.now s.machines hR.data hR.now hR.machines).1).2 hkf
      refine ⟨(hsd M).2 ⟨hcodes, hsites, hif, hci0, hck0⟩, fun _ => ?_⟩
      exact (((hm M).2.2 s x hc hR hinv hx hcodes hsites hcase).1).2 hstf
  obtain ⟨hside, hcondOf⟩ := hsc
  have hparts := stepAsk_side rfl hside
  have hheldH := (K.held_iff hS hside).2 hheld
  have hcond := hcondOf hheldH
  exact ⟨hside, hheldH, hcond, ((hm M).2.2 s x hc hR hinv hx hparts.1 hparts.2 hcase).2.1 hcond⟩

/-- `stepAsk_step`'s step, read in a table that keeps the step's: what a goal built in a fork of the step's table
is about. -/
theorem stepAsk_rel_at [Runnable v] (chk : Checked P v)
    (senv : ServiceEnv L P v lf) {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv chk coded inp = a)
    {s : State v} (hS : a.S.decode a.kind.tab M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.tree.asserts, ¬ Holds M c) ∨ StepFits L P v s x) {X : TermTable} (hX : a.kind.tab.Le X) :
    a.t.out.Rel X M L lf s x (step v s x) := by
  obtain ⟨hside, -, hcond, -⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb hb
  have hparts := stepAsk_side ha hside
  subst ha
  have K := stepAsk_means L P v senv chk coded inp hX
  have K0 := stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)
  have hR := StateRel.le hX K0.vars.1 (decode_state hS)
  have hcv : (stepAsk L P v senv chk coded inp).t.cond.Valid (stepAsk L P v senv chk coded inp).kind.tab :=
    K0.condEq ▸ (stepAsk L P v senv chk coded inp).kind.valid_cond
  have hhit : (stepAsk L P v senv chk coded inp).t.out.Hit X M := by
    rw [K.hit M, TermTable.den_le hX M K0.vars.1.2.2.2.2.1.1]
    exact (K0.hit M).1 hcase
  exact ((K.step M).2.2 s x hc hR hinv hx ((TermTable.Holds.le hX K0.out.2.1.1).2 hparts.1)
    ((TermTable.Holds.le hX K0.out.2.2.1).2 hparts.2) hhit).2.1 ((TermTable.Holds.le hX hcv.1).2 hcond)

/-- A question asked after the step's targets' prefix, whose own assertion is `goal`: where the step's context, side
conditions, invariants and condition hold, the goal fails. -/
theorem stepAsk_goalOf [Runnable v] (chk : Checked P v)
    (senv : ServiceEnv L P v lf) {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv chk coded inp = a)
    {s : State v} (hS : a.S.decode a.kind.tab M L lf = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hside : a.kind.tab.Holds M a.kind.side) (hheld : a.kind.tab.Holds M a.kind.held)
    (hcond : a.kind.tab.Holds M a.t.cond) {goal : Term .bool} {q : TypedScript}
    (hq : q.context = a.context ++ [a.side, a.held, a.cond] ∧ q.asserts = [goal])
    (hun : ∃ c ∈ q.tree.asserts, ¬ Holds M c) : ¬ Holds M goal := by
  have hctx := stepAsk_context chk senv ha hS hsupp hkeys hx hcase hsb hxb
  have hcond' : Holds M a.cond := by
    subst ha
    rw [StepAsk.holds_cond, (stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)).condEq]
    exact hcond
  intro hg
  obtain ⟨c, hc', hna⟩ := TypedScript.own (q := q) (by
    rw [hq.1]
    intro c hc'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with hc' | rfl | rfl | rfl
    · exact hctx c hc'
    · exact a.holds_side.2 hside
    · exact a.holds_held.2 hheld
    · exact hcond') hun
  rw [hq.2, List.mem_singleton] at hc'
  subst hc'
  exact hna hg

theorem stepAsk_goal [Runnable v] (chk : Checked P v)
    (senv : ServiceEnv L P v lf) {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (ha : stepAsk L P v senv chk coded inp = a)
    {s : State v} (hS : a.S.decode a.kind.tab M L lf = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hside : a.kind.tab.Holds M a.kind.side) (hheld : a.kind.tab.Holds M a.kind.held)
    (hcond : a.kind.tab.Holds M a.t.cond) {r : Tm .bool × TermTable} {hle : a.kind.tab.Le r.2}
    {hv : r.1.Valid r.2} (hun : ∃ c ∈ (a.ask r hle hv).tree.asserts, ¬ Holds M c) : ¬ r.2.Holds M r.1 :=
  fun h => stepAsk_goalOf chk senv ha hS hsupp hkeys hx hcase hsb hxb hside hheld hcond (a.ask_trees r hle hv) hun
    ((TermTable.holds_tree hv M).2 h)

def BoundObligation (L : Layout) (P : List (AnySite T)) (v : ServiceV T) [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (senv : ServiceEnv L P v lf) (coded : StateCoded L lf) (F : Prop)
    (inp : SymInput L v lf senv.nT) : Prop :=
  Unsat L lf.table (stepAsk L P v senv chk coded inp).bound ∨ F

theorem questions_bound {P : List (AnySite T)} [Runnable v] {chk : Checked P v} {senv : ServiceEnv L P v lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv chk coded inp = (gs, qs)) :
    ∃ q ∈ qs, q.target = none ∧ q.ask = (stepAsk L P v senv chk coded inp).bound := by
  simp only [questions] at hq
  obtain ⟨-, rfl⟩ := hq
  exact ⟨_, List.mem_cons_self .., rfl, rfl⟩

theorem question_fault [Runnable v] (chk : Checked P v)
    (senv : ServiceEnv L P v lf) (inp : SymInput L v lf senv.nT)
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv chk coded inp = (gs, qs))
    {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv chk coded inp = a)
    {s : State v} (hS : a.S.decode a.kind.tab M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.tree.asserts, ¬ Holds M c) ∨ StepFits L P v s x)
    (g0 : FaultTarget) (f : Fault) (hf : g0.covers f = true)
    (hun : ∀ q ∈ qs, (∃ g, q.target = some g ∧ g = g0) → ∃ a ∈ q.tree.asserts, ¬ Holds M a) :
    (step v s x).outcome ≠ .halted (.fault f) := by
  intro hfault
  obtain ⟨hside, hheldH, hcond, hrel⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb hb
  obtain ⟨g, hg, hn, hbr⟩ := rel_faults (command?_of_decode hx) hrel hfault g0 (List.contains_iff_mem.1 hf)
  have hgm : g ∈ stepTargets L v a.t := (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hgm
  subst ha
  have K := stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)
  have hlen := forall2_length K.goalsMean
  obtain ⟨gj, hgj', hgj⟩ := forall2_getElem? K.goalsMean (List.getElem?_eq_getElem hj)
  have hlenf : ((stepAsk L P v senv chk coded inp).kind.tab.falses (stepAsk L P v senv chk coded inp).kind.goals).length =
      (stepTargets L v (stepAsk L P v senv chk coded inp).t).length := by
    rw [TermTable.falses_eq, List.length_map, hlen]
  have hjz : j < ((stepTargets L v (stepAsk L P v senv chk coded inp).t).zip
      ((stepAsk L P v senv chk coded inp).kind.tab.falses (stepAsk L P v senv chk coded inp).kind.goals)).length := by
    simp [List.length_zip, hlenf, hj]
  have hmem : (⟨inp, some (stepTargets L v (stepAsk L P v senv chk coded inp).t)[j], .target j,
      (stepAsk L P v senv chk coded inp).target j,
      ((stepTargets L v (stepAsk L P v senv chk coded inp).t).zip
        ((stepAsk L P v senv chk coded inp).kind.tab.falses (stepAsk L P v senv chk coded inp).kind.goals))[j].2⟩ :
        Question L v lf senv.nT) ∈ qs := by
    simp only [questions, questionsOf] at hq
    obtain ⟨-, rfl⟩ := hq
    rw [stepAsk_targets]
    refine List.mem_cons_of_mem _ (List.mem_mapIdx.2 ⟨j, hjz, ?_⟩)
    simp only [List.getElem_zip]
    rfl
  refine stepAsk_goalOf chk senv rfl hS hsupp hkeys hx hcase hsb hxb hside hheldH hcond
    ⟨((stepAsk L P v senv chk coded inp).target_trees j).1, ?_⟩ (hun _ hmem ⟨_, rfl, hn⟩)
    ((TermTable.holds_tree ((stepAsk L P v senv chk coded inp).kind.valid_goal (List.mem_of_getElem? hgj')) M).2
      ((hgj M).2 hbr))
  rw [((stepAsk L P v senv chk coded inp).target_trees j).2, hgj']
  rfl

end

end Tazuna.Smt
