import Tazuna.Smt.MachineStarts
import Tazuna.Smt.MachineReactExact

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {d e : Ty}

def encodeMachine (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) (me : MachineEnv L m)
    (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) (now : Term .int) (ev : Term (L.sort e)) : ReactOut L m × Term .bool :=
  let (rc, c0) := me.code.react
  let (o, c1) := encodeReact L hd he m me rc tbl data now ev
  (o, andT c0 c1)

def encodeMachines (hd : d.termCoded = true) (he : e.termCoded = true) :
    (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => Term (L.sort m.table)) ms →
    (data : Term (L.sort d)) → (now : Term .int) → (ev : Term (L.sort e)) → PerMachine (ReactOut L) ms × Term .bool
  | [], .nil, .nil, _, _, _ => (.nil, tt)
  | m :: ms, .cons me mes, .cons x xs, data, now, ev =>
    let (a, c) := encodeMachine L hd he m me x data now ev
    let (as, cs) := encodeMachines hd he ms mes xs data now ev
    (.cons a as, andT c cs)

def encodeInstChecks : (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => Term (L.sort m.table)) ms →
    (data : Term (L.sort d)) → (now : Term .int) → PerMachine (fun _ => InstanceChecks) ms × Term .bool
  | [], .nil, .nil, _, _ => (.nil, tt)
  | m :: ms, .cons me mes, .cons x xs, data, now =>
    let (inv, c0) := me.code.invariants.1
    let (cs, c1) := encodeInstInvariants L m me inv x data now
    let (rest, c2) := encodeInstChecks ms mes xs data now
    (.cons cs rest, andT c0 (andT c1 c2))

def checksBroken (M : SolverModel) :
    (ms : List (MachineV T d e)) → PerMachine (fun _ => InstanceChecks) ms → List InvariantRule
  | [], .nil => []
  | m :: ms, .cons cs rest => (instBroken M cs).map (InvariantRule.mk (some m.name)) ++ checksBroken M ms rest

end

section
variable {v : ServiceV T}

abbrev reactedBy (s : State v) (data : v.data.den0 T) (ev : v.event.den0 T) : List (Requester T × RequestV T v.event) :=
  v.reactions.flatMap fun x => (x.requestsAt ev data s.now).map (.reaction x.name, ·)

theorem react_eq (s : State v) (ev : v.event.den0 T) :
    Step.react s ev =
      ({ s with data := v.apply.fn (.inl (s.data, s.now, ()), ev, ()),
                machines := (Step.reactMachines (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) s.now ev s.machines).1 },
        (s.machines.toSigma.flatMap fun sm => (Step.machineStep (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) s.now ev sm.1 sm.2).2) ++
          reactedBy s (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) ev) := by
  simp only [Step.react, (Step.reactMachines_toSigma _ s.now ev s.machines).2]

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem machine_starts (m : MachineV T d e) (hor : m.key.orderable T = true)
    (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) {data : Term (L.sort d)} {now : Term .int} {evT : Term (L.sort e)}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    (hevT : RelV (T := T) L e (Ty.up _ m.event_isStructureFree ev) (evT.denote M))
    (tbl : m.table.den0 T) {x : Term (L.sort m.table)} (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    {me : MachineEnv L m} {mo : ReactOut L m} {c : Term .bool} {hdT : d.termCoded = true} {heT : e.termCoded = true}
    (henc : encodeMachine L hdT heT m me x data now evT = (mo, c)) (hc : Holds M c) :
    ∃ svX E, SlotsDen M (mo.starts.map StartSlot.slot) svX ∧
      Holds2 (EStart (L := L) m (instancesOf m tbl) dat tnow ev) E svX ∧
      E.Perm (Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ())))) := by
  have h1 := me.code.react_eq
  unfold encodeMachine at henc
  dsimp only at henc
  generalize h2 : encodeReact L hdT heT m me me.code.react.1 x data now evT = r at henc
  obtain ⟨o, c1⟩ := r
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
  obtain ⟨hc0, hc1⟩ := (holds_andT _ _).1 hc
  exact (react_step m hor h1 hc0 dat tnow ev hdata hnow hevT tbl htbl h2 hc1).2

end

section
variable {L : Layout} {M : SolverModel} {v : ServiceV T}

def instancesBroken (dat : v.data.den0 T) (tnow : Int) {ms : List (MachineV T v.data v.event)} (sms : Step.Machines ms) :
    List InvariantRule :=
  sms.toSigma.flatMap fun ⟨m, insts⟩ =>
    (insts.1.flatMap fun i => Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ())))).map
      (InvariantRule.mk (some m.name))

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem instCheckAt_cond (m : MachineV T d e) {F : Found L (Ty.machineContext d m.key m.state)}
    {inv : RulesCode L (Ty.machineContext d m.key m.state)}
    {data : Term (L.sort d)} {now : Term .int} {sl : InstanceSlot L m} {c : InstanceCheck (L.sort m.key)} {cj : Term .bool}
    (hg : instCheckAt L m F inv data now sl = (c, cj)) : ∃ X, cj = .ite sl.flag X tt := by
  obtain ⟨f, k, x⟩ := sl
  exact ⟨_, (congrArg Prod.snd hg).symm⟩

theorem instCheck_exact (m : MachineV T d e) {F : Found L (Ty.machineContext d m.key m.state)}
    {inv : RulesCode L (Ty.machineContext d m.key m.state)} {ci : Term .bool}
    (hci : RuleV.codes L rfl m.invariants = .ok (inv, ci)) (hcic : Holds M ci) (dat : d.den0 T) (tnow : Int) {data : Term (L.sort d)} {now : Term .int}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    {f : Term .bool} {tk : Term (L.sort m.key)} {te : Term (L.sort m.state)} {zk zv : Val}
    (hf : f.denote M = .bool true) (hxs : [tk.denote M, te.denote M] = [zk, zv])
    (k0 : m.key.den0 T) (e0 : m.state.den0 T)
    (hk : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) zk)
    (he : RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) zv)
    {c : InstanceCheck (L.sort m.key)} {cj : Term .bool} (hg : instCheckAt L m F inv data now ⟨f, tk, te⟩ = (c, cj)) :
    Holds M cj ↔ RuleV.appFits L.count m.invariants (.inl (dat, k0, e0, tnow, ())) := by
  simp only [List.cons.injEq, and_true] at hxs
  obtain ⟨htk, hte⟩ := hxs
  have h1 : ctorOf L T (Ty.machineContext d m.key m.state) 0 _ = .ok (instContextT L m F tk te data now) :=
    ctorOf_found L (T := T) F 0 _
  simp only [instCheckAt] at hg
  generalize instContextT L m F tk te data now = ctx at h1 hg
  generalize h3 : inv.apply ctx = rc at hg
  obtain ⟨rs, c1⟩ := rc
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 hg
  have hctx := ctorOf_rel (L := L) (M := M) ⟨0, by simp⟩ _ _ h1
    (Ty.up _ m.data_isStructureFree dat, Ty.up _ m.key_isStructureFree k0, Ty.up _ m.state_isStructureFree e0, tnow, ())
    ⟨_, _, rfl, hdata, _, _, rfl, by simp only [htk]; exact hk, _, _, rfl, by simp only [hte]; exact he, _, _, rfl, (RelWith_point L).2 hnow, rfl⟩
  rw [← up_mctx m m.ctx_isStructureFree] at hctx
  have hcx : Smt.Rel M L _ (Ty.up _ m.ctx_isStructureFree (.inl (dat, k0, e0, tnow, ()))) ctx := hctx
  have hite : Holds M (.ite f c1 tt) ↔ Holds M c1 := by simp [holds_ite, hf, Val.toBool]
  rw [hite]
  exact RulesCode.apply_exact m.ctx_isStructureFree (by simp [Ty.machineContext, Ty.isFn]) _ hcx hci hcic h3

theorem instInvariants_exact (m : MachineV T d e) {inv : RulesCode L (Ty.machineContext d m.key m.state)}
    {ci : Term .bool} (hci : RuleV.codes L rfl m.invariants = .ok (inv, ci)) (hcic : Holds M ci) (dat : d.den0 T) (tnow : Int)
    {data : Term (L.sort d)} {now : Term .int} (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M))
    (hnow : now.denote M = .int tnow) {x : Term (L.sort m.table)} (tbl : m.table.den0 T)
    (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    {me : MachineEnv L m} {checks : InstanceChecks} {cond : Term .bool}
    (henc : encodeInstInvariants L m me inv x data now = (checks, cond)) :
    Holds M cond ↔ ∀ i ∈ instancesOf m tbl, RuleV.appFits L.count m.invariants (.inl (dat, i.key, i.state, tnow, ())) := by
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
  dsimp only [encodeInstInvariants]
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_isStructureFree tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS
  let inst : m.key.den T × m.state.den T → Step.Instance m :=
    fun y => instOf m (Ty.down _ m.key_isStructureFree y.1) (Ty.down _ m.state_isStructureFree y.2)
  have hF : Forall2 (fun sl c => ∃ s, s.slot = sl ∧ ∃ ch, instCheckAt L m me.checks.context.1 inv data now s = (ch, c))
      ((instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x).map InstanceSlot.slot)
        (((instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x).map
          (instCheckAt L m me.checks.context.1 inv data now)).map (·.2)) :=
    forall2_map _ (fun s c h => ⟨s, rfl, h⟩) (forall2_snd (forall2_map_self _ _))
  rw [allT_slots_exact (P := fun y => RuleV.appFits L.count m.invariants (.inl (dat, (inst y).key, (inst y).state, tnow, ())))
    _ ?_ hS hh hF]
  · have hperm : (ys.map inst).Perm (instancesOf m tbl) := by
      have := hp.map inst
      erw [Ty.up_table m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree tbl, List.map_map] at this
      refine (this.trans (List.Perm.of_eq (List.map_congr_left fun q _ => ?_))).trans (List.mergeSort_perm _ _).symm
      simp [inst, Ty.down_up]
    constructor
    · intro h i hi
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hi)
      exact h y hy
    · intro h y hy
      exact h (inst y) (hperm.mem_iff.1 (List.mem_map.2 ⟨y, hy, rfl⟩))
  · rintro _ cj ⟨⟨f, tk, te⟩, rfl, ch, hg⟩
    obtain ⟨X, hX⟩ := instCheckAt_cond m hg
    refine ⟨fun hf => ?_, fun y hf hey => ?_⟩
    · simp only [InstanceSlot.slot] at hf
      rw [hX]; simp [holds_ite, hf, Val.toBool, holds_tt]
    · obtain ⟨zk, zv, hz, hk, he⟩ := hey
      exact instCheck_exact m hci hcic dat tnow hdata hnow hf hz (Ty.down _ m.key_isStructureFree y.1)
        (Ty.down _ m.state_isStructureFree y.2) (by rw [Ty.up_down]; exact hk) (by rw [Ty.up_down]; exact he) hg

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

def machineFits (S : Ty → Nat) (sm : Step.MachineState T d e) (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) : Prop :=
  ((sm.1.instances.fits S).1 ∧ (sm.1.on.fits S).1 ∧ (sm.1.entry.fits S).1) ∧
    (sm.1.instances.appFits S (dat, ()) ∧ allFit (sm.1.instances.fn (dat, ())) (keyFits S sm.1 sm.2.1 dat tnow ev))

theorem machine_encode (m : MachineV T d e) (hor : m.key.orderable T = true)
    (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) {data : Term (L.sort d)} {now : Term .int} {evT : Term (L.sort e)}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    (hevT : RelV (T := T) L e (Ty.up _ m.event_isStructureFree ev) (evT.denote M))
    (tbl : m.table.den0 T) {x : Term (L.sort m.table)} (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    {me : MachineEnv L m} {mo : ReactOut L m} {c : Term .bool} {hdT : d.termCoded = true} {heT : e.termCoded = true}
    (henc : encodeMachine L hdT heT m me x data now evT = (mo, c)) :
    (Holds M c ↔ machineFits L.count ⟨m, instancesIn m tbl⟩ dat tnow ev) ∧
    (Holds M c → ∃ tbl', RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl') (mo.table.denote M) ∧
      instancesIn m tbl' = (Step.machineStep dat tnow ev m (instancesIn m tbl)).1) := by
  have hpl := Ty.isKeyable_of_orderable _ hor
  have h1 := me.code.react_eq
  unfold encodeMachine at henc
  dsimp only at henc
  generalize h2 : encodeReact L hdT heT m me me.code.react.1 x data now evT = r at henc
  obtain ⟨o, c1⟩ := r
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
  refine ⟨?_, fun hc => ?_⟩
  · rw [holds_andT, machineFits, ← reactCode_exact (M := M) m h1]
    exact ⟨fun ⟨hc0, hc1⟩ => ⟨hc0, (react_exact m hpl h1 hc0 dat tnow ev hdata hnow hevT tbl htbl h2).1 hc1⟩,
      fun ⟨hc0, p1⟩ => ⟨hc0, (react_exact m hpl h1 hc0 dat tnow ev hdata hnow hevT tbl htbl h2).2 p1⟩⟩
  · obtain ⟨hc0, hc1⟩ := (holds_andT _ _).1 hc
    exact (react_step m hor h1 hc0 dat tnow ev hdata hnow hevT tbl htbl h2 hc1).1

end

section
variable {d e : Ty}

def instChecksFit (S : Ty → Nat) (dat : d.den0 T) (now : Int) : {ms : List (MachineV T d e)} → Step.Machines ms → Prop
  | _, .nil => True
  | m :: _, .cons insts rest => RuleV.fits S m.invariants ∧
      (∀ i ∈ insts.1, RuleV.appFits S m.invariants (.inl (dat, i.key, i.state, now, ()))) ∧ instChecksFit S dat now rest

end

section
variable {L : Layout} {M : SolverModel} {v : ServiceV T}

theorem machines_encode (dat : v.data.den0 T) (tnow : Int) (ev : v.event.den0 T) {data : Term (L.sort v.data)} {now : Term .int} {evT : Term (L.sort v.event)}
    (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    (hevT : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (evT.denote M)) {hrT : v.data.termCoded = true}
    {heT : v.event.termCoded = true} :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) → (outs : PerMachine (ReactOut L) ms) →
    {c : Term .bool} → MachinesRel M L ms xs sms → (∀ m ∈ ms, m.key.orderable T = true) →
    encodeMachines L hrT heT ms mes xs data now evT = (outs, c) →
    (Holds M c ↔ ∀ sm ∈ sms.toSigma, machineFits L.count sm dat tnow ev) ∧
    (Holds M c → MachinesRel M L ms (outs.map (·.table)) (Step.reactMachines dat tnow ev sms).1)
  | [], .nil, .nil, .nil, outs, c, _, _, henc => by
    simp only [encodeMachines, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    exact ⟨by simp [holds_tt], fun _ => trivial⟩
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, outs, c, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, hor, henc => by
    simp only [encodeMachines] at henc
    generalize h1 : encodeMachine L hrT heT m me x data now evT = r1 at henc
    generalize h2 : encodeMachines L hrT heT ms mes xs data now evT = r2 at henc
    obtain ⟨a, c1⟩ := r1
    obtain ⟨as, c2⟩ := r2
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
    subst hsm
    have E := machine_encode m (hor m (by simp)) dat tnow ev hdata hnow hevT tbl htbl h1
    have IH := machines_encode dat tnow ev hdata hnow hevT ms mes xs sms as hrest (fun m' hm => hor m' (by simp [hm])) h2
    refine ⟨?_, fun hc => ?_⟩
    · rw [holds_andT, E.1, IH.1]
      simp only [PerMachine.toSigma_cons, List.mem_cons, forall_eq_or_imp]
    · obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
      obtain ⟨tbl', ht', hi'⟩ := E.2 hc1
      exact ⟨⟨tbl', ht', hi'.symm⟩, IH.2 hc2⟩

theorem instChecks_encode (dat : v.data.den0 T) (tnow : Int) {data : Term (L.sort v.data)} {now : Term .int}
    (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow) :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) → MachinesRel M L ms xs sms →
    (∀ m ∈ ms, m.key.comparable T = true) → {checks : PerMachine (fun _ => InstanceChecks) ms} → {c : Term .bool} →
    encodeInstChecks L ms mes xs data now = (checks, c) →
    (Holds M c ↔ instChecksFit L.count dat tnow sms) ∧
    (Holds M c → checksBroken M ms checks = instancesBroken dat tnow sms)
  | [], .nil, .nil, .nil, _, _, checks, c, henc => by
    simp only [encodeInstChecks, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    exact ⟨by simp [instChecksFit, holds_tt], fun _ => rfl⟩
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, hord, checks, c, henc => by
    have h1 := me.code.invariants.2
    simp only [encodeInstChecks] at henc
    generalize h2 : encodeInstInvariants L m me me.code.invariants.1.1 x data now = r1 at henc
    generalize h3 : encodeInstChecks L ms mes xs data now = r2 at henc
    obtain ⟨cs, c1⟩ := r1
    obtain ⟨rest, c2⟩ := r2
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
    subst hsm
    have hdata' : RelV L v.data (Ty.up _ m.data_isStructureFree dat) (data.denote M) := hdata
    have e0 := RuleV.codes_exact (M := M) h1
    have IH := instChecks_encode dat tnow hdata hnow ms mes xs sms hrest (fun m' hm => hord m' (by simp [hm])) h3
    refine ⟨?_, fun hc => ?_⟩
    · simp only [instChecksFit]
      rw [holds_andT, holds_andT, e0, IH.1]
      constructor
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (instInvariants_exact m h1 (e0.2 p0) dat tnow hdata' hnow tbl htbl h2).1 p1, p2⟩
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (instInvariants_exact m h1 (e0.2 p0) dat tnow hdata' hnow tbl htbl h2).2 p1, p2⟩
    · obtain ⟨hc0, hc12⟩ := (holds_andT _ _).1 hc
      obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc12
      have hinv := RuleV.codes_rel h1 hc0
      have hb := instBroken_eq m (hord m (by simp)) hinv dat tnow hdata' hnow tbl htbl h2 hc1
      have ih := IH.2 hc2
      simp only [checksBroken, PerMachine.toSigma_cons, List.flatMap_cons, instancesBroken] at ih ⊢
      rw [hb]
      exact congrArg _ ih

end

end Tazuna.Smt
