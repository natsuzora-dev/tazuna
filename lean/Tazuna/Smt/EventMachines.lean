import Tazuna.Smt.MachineStarts

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {d e : Ty}

noncomputable def checksBroken (X : TermTable) (M : SolverModel) :
    (ms : List (MachineV T d e)) → PerMachine (fun _ => InstanceChecks) ms → List InvariantRule
  | [], .nil => []
  | m :: ms, .cons cs rest => (instBroken X M cs).map (InvariantRule.mk (some m.name)) ++ checksBroken X M ms rest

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
variable {L : Layout} {M : SolverModel} {v : ServiceV T}

def instancesBroken (dat : v.data.den0 T) (tnow : Int) {ms : List (MachineV T v.data v.event)} (sms : Step.Machines ms) :
    List InvariantRule :=
  sms.toSigma.flatMap fun ⟨m, insts⟩ =>
    (insts.1.flatMap fun i => Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ())))).map
      (InvariantRule.mk (some m.name))

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

def machineFits (S : Ty → Nat) (sm : Step.MachineState T d e) (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) : Prop :=
  ((sm.1.instances.fits S).1 ∧ (sm.1.on.fits S).1 ∧ (sm.1.entry.fits S).1) ∧
    (sm.1.instances.appFits S (dat, ()) ∧ allFit (sm.1.instances.fn (dat, ())) (keyFits S sm.1 sm.2.1 dat tnow ev))

end

section
variable {d e : Ty}

def instChecksFit (S : Ty → Nat) (dat : d.den0 T) (now : Int) : {ms : List (MachineV T d e)} → Step.Machines ms → Prop
  | _, .nil => True
  | m :: _, .cons insts rest => RuleV.fits S m.invariants ∧
      (∀ i ∈ insts.1, RuleV.appFits S m.invariants (.inl (dat, i.key, i.state, now, ()))) ∧ instChecksFit S dat now rest

end

section
variable {L : Layout} {d e : Ty}
open TermTable

/-- A machine's reaction and the condition its handlers and their applications fit under. -/
def encodeMachine {m : MachineV T d e} {me : MachineEnv L m} {X0 : TermTable} (hme : me.Ok X0) {t : TermTable}
    (h0 : X0.Le t) (tbl : TmIn t (L.sort m.table)) (data : TmIn t (L.sort d)) (now : TmIn t .int)
    (ev : TmIn t (L.sort e)) : Grown t fun u => In (ReactOut.Valid (L := L) (m := m)) u × TmIn u .bool :=
  (ReactCode.fitsIn hme.1.1 h0).bind fun h1 c0 =>
  (encodeReact hme hme.1.1 (h0.trans h1) (tbl.lift h1) (data.lift h1) (now.lift h1) (ev.lift h1)).bind fun h2 o =>
  (G.andT (c0.lift h2) o.2).bind fun h3 c => .pure (o.1.lift h3, c)

/-- One machine's reaction: its condition is exact for the machine's fittings; where it holds, the new table is the
machine step's and the started requests are each reacting key's. -/
theorem encodeMachine_keeps {m : MachineV T d e} (hor : m.key.orderable T = true) {me : MachineEnv L m}
    {X0 : TermTable} (hme : me.Ok X0) {t : TermTable} (h0 : X0.Le t) (tbl : TmIn t (L.sort m.table))
    (data : TmIn t (L.sort d)) (now : TmIn t .int) (ev : TmIn t (L.sort e)) :
    (encodeMachine hme h0 tbl data now ev).Keeps fun X r =>
      ∀ M (dat : d.den0 T) (tnow : Int) (evv : e.den0 T) (tblv : m.table.den0 T),
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L e (Ty.up _ m.event_isStructureFree evv) (X.den M ev.id) →
        RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tblv) (X.den M tbl.id) →
        (X.Holds M r.2.tm ↔ machineFits L.count ⟨m, instancesIn m tblv⟩ dat tnow evv) ∧
        (X.Holds M r.2.tm →
          (∃ tbl', RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl') (X.den M r.1.val.table.id) ∧
            instancesIn m tbl' = (Step.machineStep dat tnow evv m (instancesIn m tblv)).1) ∧
          ∃ svX E, SlotsDen X M (r.1.val.starts.map StartSlot.slot) svX ∧
            Holds2 (EStart (L := L) m (instancesOf m tblv) dat tnow evv) E svX ∧
            E.Perm (Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ()))))) := by
  unfold encodeMachine
  refine .bind (ReactCode.fitsIn_keeps _ _) fun h1 c0 hc0 => ?_
  refine .bind (encodeReact_keeps hor hme hme.1.1 _ _ _ _ _) fun h2 o ho => ?_
  refine .bind (G.andT_holds _ _) fun h3 c hc X hX => ?_
  intro M dat tnow evv tblv hdat hnw hevr htb
  have hcX : X.Holds M c.tm ↔ X.Holds M c0.tm ∧ X.Holds M o.2.tm := hc X hX M
  show (X.Holds M c.tm ↔ _) ∧ (X.Holds M c.tm → _)
  rw [hcX, hc0 X (h2.trans (h3.trans hX)) M]
  have E := fun hf : (m.instances.fits L.count).1 ∧ (m.on.fits L.count).1 ∧ (m.entry.fits L.count).1 =>
    ho X (h3.trans hX) M hf.1 hf.2.1 hf.2.2 dat tnow evv tblv hdat hnw hevr htb
  exact ⟨⟨fun h => ⟨h.1, (E h.1).1.1 h.2⟩, fun h => ⟨h.1, (E h.1).1.2 h.2⟩⟩, fun h => (E h.1).2 h.2⟩

/-- Every machine's reaction is in `u`. -/
def ReactOutsValid {ms : List (MachineV T d e)} (u : TermTable) (x : PerMachine (ReactOut L) ms) : Prop :=
  ∀ p ∈ x.toSigma, p.2.Valid u

instance {ms : List (MachineV T d e)} : Stays (α := PerMachine (ReactOut L) ms) ReactOutsValid :=
  ⟨fun h hle p hp => (Stays.le (V := ReactOut.Valid) (h p hp) hle)⟩

theorem ReactOutsValid.tables {ms : List (MachineV T d e)} {u : TermTable} {x : PerMachine (ReactOut L) ms}
    (h : ReactOutsValid u x) : ∀ p ∈ (x.map (·.table)).toSigma, p.2.Valid u := fun p hp => by
  rw [PerMachine.toSigma_map] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact (h q hq).1

theorem ReactOutsValid.starts {ms : List (MachineV T d e)} {u : TermTable} {x : PerMachine (ReactOut L) ms}
    (h : ReactOutsValid u x) : ∀ p ∈ (x.map (·.starts)).toSigma, SlotsValid u (p.2.map StartSlot.slot) := fun p hp => by
  rw [PerMachine.toSigma_map] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact (h q hq).2

/-- The machines' reactions and their condition. -/
def encodeMachines {X0 : TermTable} : (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) →
    (∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → X0.Le t → TablesIn L ms t → TmIn t (L.sort d) → TmIn t .int →
    TmIn t (L.sort e) → Grown t fun u => In (ReactOutsValid (L := L) (ms := ms)) u × TmIn u .bool
  | [], .nil, _, _, _, _, _, _, _ => (G.lit true).bind fun _ c => .pure (⟨.nil, fun _ h => nomatch h⟩, c)
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data, now, ev =>
    (encodeMachine (hme ⟨m, me⟩ List.mem_cons_self) h0 ⟨x.id, hxs ⟨m, x⟩ List.mem_cons_self⟩ data now ev).bind
      fun h1 a =>
    (encodeMachines ms mes (fun p hp => hme p (List.mem_cons_of_mem _ hp)) (h0.trans h1)
      ⟨xs, fun p hp => (hxs p (List.mem_cons_of_mem _ hp)).le h1⟩ (data.lift h1) (now.lift h1) (ev.lift h1)).bind
      fun h2 as =>
    (G.andT (a.2.lift h2) as.2).bind fun h3 c =>
    .pure (⟨.cons a.1.val as.1.val, List.forall_mem_cons.2 ⟨Stays.le (V := ReactOut.Valid) a.1.valid (h2.trans h3),
      Stays.le (V := ReactOutsValid) as.1.valid h3⟩⟩, c)

end

section
variable {L : Layout} {v : ServiceV T}
open TermTable

/-- The machines' reactions: the condition is exact for every machine's fittings; where it holds, the new tables are
the machines' after the event. -/
theorem encodeMachines_keeps {X0 : TermTable} : (ms : List (MachineV T v.data v.event)) →
    (mes : PerMachine (MachineEnv L) ms) → (hme : ∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → (h0 : X0.Le t) →
    (xs : TablesIn L ms t) → (data : TmIn t (L.sort v.data)) → (now : TmIn t .int) → (ev : TmIn t (L.sort v.event)) →
    (∀ m ∈ ms, m.key.orderable T = true) →
    (encodeMachines ms mes hme h0 xs data now ev).Keeps fun X r =>
      ∀ M (dat : v.data.den0 T) (tnow : Int) (evv : v.event.den0 T) (sms : Step.Machines ms),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree evv) (X.den M ev.id) →
        MachinesRel X M L ms xs.val sms →
        (X.Holds M r.2.tm ↔ ∀ sm ∈ sms.toSigma, machineFits L.count sm dat tnow evv) ∧
        (X.Holds M r.2.tm → MachinesRel X M L ms (r.1.val.map (·.table)) (Step.reactMachines dat tnow evv sms).1)
  | [], .nil, _, _, _, ⟨.nil, _⟩, _, _, _, _ => by
    unfold encodeMachines
    refine .bind (G.lit_holds true) fun h1 c hc X hX => ?_
    intro M dat tnow evv sms _ _ _ _
    cases sms
    exact ⟨(hc X hX M).trans (by simp), fun _ => trivial⟩
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data, now, ev, hor => by
    unfold encodeMachines
    refine .bind (encodeMachine_keeps (hor m (by simp)) _ _ _ _ _ _) fun h1 a ha => ?_
    refine .bind (encodeMachines_keeps ms mes _ _ _ _ _ _ fun m' hm => hor m' (by simp [hm])) fun h2 as has => ?_
    refine .bind (G.andT_holds _ _) fun h3 c hc X hX => ?_
    intro M dat tnow evv sms hdat hnw hevr hms
    cases sms with
    | cons insts sms =>
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := hms
    subst hsm
    have E := ha X (h2.trans (h3.trans hX)) M dat tnow evv tbl hdat hnw hevr htbl
    have IH := has X (h3.trans hX) M dat tnow evv sms hdat hnw hevr hrest
    have hcX : X.Holds M c.tm ↔ X.Holds M a.2.tm ∧ X.Holds M as.2.tm := hc X hX M
    show (X.Holds M c.tm ↔ _) ∧ (X.Holds M c.tm → _)
    refine ⟨?_, fun hc => ?_⟩
    · rw [hcX, E.1, IH.1]
      simp only [PerMachine.toSigma_cons, List.mem_cons, forall_eq_or_imp]
    · obtain ⟨tbl', ht', hi'⟩ := (E.2 (hcX.1 hc).1).1
      exact ⟨⟨tbl', ht', hi'.symm⟩, IH.2 (hcX.1 hc).2⟩

/-- Every slot's checks are in `u`. -/
def ChecksValid {d e : Ty} {ms : List (MachineV T d e)} (u : TermTable)
    (x : PerMachine (fun _ => InstanceChecks) ms) : Prop :=
  ∀ p ∈ x.toSigma, AllIn InstanceCheck.Valid u p.2.slots

/-- Instance checks per machine in `u`: the plain checks with one proof. -/
abbrev ChecksIn {d e : Ty} (ms : List (MachineV T d e)) := In (ChecksValid (ms := ms))

variable (L) in
/-- The machines' instance invariants: each machine's checks over its table, and their condition. -/
def encodeInstChecks {X0 : TermTable} : (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → X0.Le t → TablesIn L ms t → TmIn t (L.sort v.data) →
    TmIn t .int → Grown t (fun u => ChecksIn ms u × TmIn u .bool)
  | [], .nil, _, _, _, _, _, _ => (G.lit true).bind fun _ c => .pure (⟨.nil, fun _ h => nomatch h⟩, c)
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data, now =>
    have hcode := (hme ⟨m, me⟩ List.mem_cons_self).1
    (encodeInstInvariants me hcode.2.2.1 h0 ⟨x.id, hxs ⟨m, x⟩ List.mem_cons_self⟩ data now).bind fun h1 r1 =>
    (encodeInstChecks ms mes (fun p hp => hme p (List.mem_cons_of_mem _ hp)) (h0.trans h1)
      ⟨xs, fun p hp => (hxs p (List.mem_cons_of_mem _ hp)).le h1⟩ (data.lift h1) (now.lift h1)).bind fun h2 r2 =>
    (G.andT (r1.2.lift h2) r2.2).bind fun h3 a =>
    (G.andT ⟨me.code.invariants.2.id, hcode.2.2.2.1.le (h0.trans (h1.trans (h2.trans h3)))⟩ a).bind fun h4 c =>
    .pure (⟨.cons r1.1.val r2.1.val, fun p hp => by
      rw [PerMachine.toSigma_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Stays.le (V := AllIn InstanceCheck.Valid) r1.1.valid (h2.trans (h3.trans h4))
      · exact Stays.le (V := AllIn InstanceCheck.Valid) (r2.1.valid p hp) (h3.trans h4)⟩, c)

/-- The machines' instance invariants: the condition is exact for every machine's invariants fitting and holding of
each instance; where it holds, the broken rules read off the checks are the instances'. -/
theorem encodeInstChecks_keeps {X0 : TermTable} : (ms : List (MachineV T v.data v.event)) →
    (mes : PerMachine (MachineEnv L) ms) → (hme : ∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → (h0 : X0.Le t) →
    (xs : TablesIn L ms t) → (data : TmIn t (L.sort v.data)) → (now : TmIn t .int) →
    (encodeInstChecks L ms mes hme h0 xs data now).Keeps fun X r =>
      ∀ M (dat : v.data.den0 T) (tnow : Int) (sms : Step.Machines ms),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        MachinesRel X M L ms xs.val sms →
        (X.Holds M r.2.tm ↔ instChecksFit L.count dat tnow sms) ∧
        ((∀ m ∈ ms, m.key.comparable T = true) → X.Holds M r.2.tm →
          checksBroken X M ms r.1.val = instancesBroken dat tnow sms)
  | [], .nil, _, _, _, _, _, _ => by
    unfold encodeInstChecks
    refine Grown.Keeps.bind (G.lit_holds _) fun {t1} h1 c hc => fun X hX => ?_
    dsimp only [Grown.pure]
    intro M dat tnow sms _ _ _
    cases sms
    exact ⟨by simp [instChecksFit, hc X hX M], fun _ _ => rfl⟩
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data, now => by
    unfold encodeInstChecks
    have hc0 := ((hme ⟨m, me⟩ List.mem_cons_self).1.le h0).2.2.2.2
    refine Grown.Keeps.bind (encodeInstInvariants_keeps me _ _ _ _ _) fun {t1} h1 r1 hr1 => ?_
    refine Grown.Keeps.bind (encodeInstChecks_keeps ms mes _ _ _ _ _) fun {t2} h2 r2 hr2 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun {t3} h3 a ha => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun {t4} h4 c hc => fun X hX => ?_
    dsimp only [Grown.pure]
    have hA := hr1 X (h2.trans (h3.trans (h4.trans hX)))
    have hR := hr2 X (h3.trans (h4.trans hX))
    have hc0X : ∀ M, (X.Holds M me.code.invariants.2 ↔ RuleV.fits L.count m.invariants) := fun M => by
      rw [Holds.le (h1.trans (h2.trans (h3.trans (h4.trans hX)))) (((hme ⟨m, me⟩ List.mem_cons_self).1.le h0).2.2.2.1).1]
      exact hc0 M
    intro M dat tnow sms hdat hnw hms
    cases sms with
    | cons insts sms =>
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := hms
    subst hsm
    have hdat' : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M (data.lift h1).id) := hdat
    have hnw' : X.den M (now.lift h1).id = .int tnow := hnw
    have IH := hR M dat tnow sms hdat' hnw' hrest
    have hcX : X.Holds M c.tm ↔ X.Holds M me.code.invariants.2 ∧ X.Holds M r1.2.tm ∧ X.Holds M r2.2.tm := by
      rw [hc X hX M, TmIn.tm_mk, ha X (h4.trans hX) M, TmIn.lift_tm]
    refine ⟨?_, fun hko hcH => ?_⟩
    · simp only [instChecksFit]
      rw [hcX, hc0X M, IH.1]
      constructor
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (hA M p0 dat tnow tbl hdat hnw htbl).1.1 p1, p2⟩
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (hA M p0 dat tnow tbl hdat hnw htbl).1.2 p1, p2⟩
    · obtain ⟨hh0, hh1, hh2⟩ := hcX.1 hcH
      have hb := (hA M ((hc0X M).1 hh0) dat tnow tbl hdat hnw htbl).2 (hko m (by simp)) hh1
      have ih := IH.2 (fun m' hm => hko m' (by simp [hm])) hh2
      simp only [checksBroken, PerMachine.toSigma_cons, List.flatMap_cons, instancesBroken] at ih ⊢
      rw [hb]
      exact congrArg _ ih

end

end Tazuna.Smt
