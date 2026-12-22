import Tazuna.Smt.MachineStarts

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {d e : Ty}

def encodeMachine (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) (me : MachineEnv L m)
    (tbl : Tm (L.sort m.table)) (data : Tm (L.sort d)) (now : Tm .int) (ev : Tm (L.sort e)) : B (ReactOut L m × Tm .bool) := do
  let (rc, c0) ← me.code.react
  let (o, c1) ← encodeReact L hd he m me rc tbl data now ev
  pure (o, ← B.andT c0 c1)

def encodeMachines (hd : d.termCoded = true) (he : e.termCoded = true) :
    (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => Tm (L.sort m.table)) ms →
    (data : Tm (L.sort d)) → (now : Tm .int) → (ev : Tm (L.sort e)) → B (PerMachine (ReactOut L) ms × Tm .bool)
  | [], .nil, .nil, _, _, _ => do pure (.nil, ← tt)
  | m :: ms, .cons me mes, .cons x xs, data, now, ev => do
    let (a, c) ← encodeMachine L hd he m me x data now ev
    let (as, cs) ← encodeMachines hd he ms mes xs data now ev
    pure (.cons a as, ← B.andT c cs)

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

/-- One machine's reaction: its condition is exact for the machine's fittings; where it holds, the new table is the
machine step's and the started requests are each reacting key's. -/
theorem encodeMachine_made (m : MachineV T d e) (hor : m.key.orderable T = true) {X0 : TermTable}
    {me : MachineEnv L m} (hme : me.Ok X0) {hd : d.termCoded = true} {he : e.termCoded = true}
    {tbl : Tm (L.sort m.table)} {data : Tm (L.sort d)} {now : Tm .int} {ev : Tm (L.sort e)} {st : TermTable}
    (h0 : X0.Le st) (htv : tbl.Valid st) (hdv : data.Valid st) (hnv : now.Valid st)
    (hev : ev.Valid st) :
    Made st (encodeMachine L hd he m me tbl data now ev st) fun X r =>
      r.1.table.Valid X ∧ SlotsValid X (r.1.starts.map StartSlot.slot) ∧ r.2.Valid X ∧
      ∀ M (dat : d.den0 T) (tnow : Int) (evv : e.den0 T) (tblv : m.table.den0 T),
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L e (Ty.up _ m.event_isStructureFree evv) (X.den M ev.id) →
        RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tblv) (X.den M tbl.id) →
        (X.Holds M r.2 ↔ machineFits L.count ⟨m, instancesIn m tblv⟩ dat tnow evv) ∧
        (X.Holds M r.2 →
          (∃ tbl', RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl') (X.den M r.1.table.id) ∧
            instancesIn m tbl' = (Step.machineStep dat tnow evv m (instancesIn m tblv)).1) ∧
          ∃ svX E, SlotsDen X M (r.1.starts.map StartSlot.slot) svX ∧
            Holds2 (EStart (L := L) m (instancesOf m tblv) dat tnow evv) E svX ∧
            E.Perm (Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ()))))) := by
  simp only [encodeMachine]
  refine Made.bind' (MachineCode.react_made hme.1 h0) fun rc st1 h1 hrc => ?_
  obtain ⟨rc, c0⟩ := rc
  have hrc1 := hrc _ (Le.refl _)
  have hr := encodeReact_made m hor (hme.le (h0.trans h1)) hrc1.1 (Le.refl _) (htv.le h1) (hdv.le h1) (hnv.le h1)
    (hev.le h1) (hd := hd) (he := he)
  refine Made.bind' hr fun o st2 h2 ho => ?_
  obtain ⟨o, c1⟩ := o
  have ha := B.andT_holds (hrc1.2.1.le h2) (ho _ (Le.refl _)).2.2.1
  refine Made.bind' ha fun c st3 h3 hc => Made.pure' fun X hX => ?_
  have hoX := ho X (h3.trans hX)
  refine ⟨hoX.1, hoX.2.1, (hc X hX).1, fun M dat tnow evv tblv hdat hnw hevr htb => ?_⟩
  rw [(hc X hX).2 M, (hrc X (h2.trans (h3.trans hX))).2.2 M]
  have E := fun hf : (m.instances.fits L.count).1 ∧ (m.on.fits L.count).1 ∧ (m.entry.fits L.count).1 =>
    hoX.2.2.2 M hf.1 hf.2.1 hf.2.2 dat tnow evv tblv hdat hnw hevr htb
  exact ⟨⟨fun h => ⟨h.1, (E h.1).1.1 h.2⟩, fun h => ⟨h.1, (E h.1).1.2 h.2⟩⟩, fun h => (E h.1).2 h.2⟩

end

section
variable {L : Layout} {v : ServiceV T}
open TermTable

/-- The machines' reactions: the condition is exact for every machine's fittings; where it holds, the new tables are
the machines' after the event. -/
theorem encodeMachines_made {hd : v.data.termCoded = true} {he : v.event.termCoded = true} {X0 : TermTable}
    {data : Tm (L.sort v.data)} {now : Tm .int} {ev : Tm (L.sort v.event)} :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → (∀ m ∈ ms, m.key.orderable T = true) →
    (∀ p ∈ mes.toSigma, p.2.Ok X0) → {st : TermTable} → X0.Le st → (∀ p ∈ xs.toSigma, p.2.Valid st) →
    data.Valid st → now.Valid st → ev.Valid st →
    Made st (encodeMachines L hd he ms mes xs data now ev st) fun X r =>
      (∀ p ∈ (r.1.map (·.table)).toSigma, p.2.Valid X) ∧
      (∀ p ∈ (r.1.map (·.starts)).toSigma, SlotsValid X (p.2.map StartSlot.slot)) ∧ r.2.Valid X ∧
      ∀ M (dat : v.data.den0 T) (tnow : Int) (evv : v.event.den0 T) (sms : Step.Machines ms),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree evv) (X.den M ev.id) →
        MachinesRel X M L ms xs sms →
        (X.Holds M r.2 ↔ ∀ sm ∈ sms.toSigma, machineFits L.count sm dat tnow evv) ∧
        (X.Holds M r.2 → MachinesRel X M L ms (r.1.map (·.table)) (Step.reactMachines dat tnow evv sms).1)
  | [], .nil, .nil, _, _, st, _, _, _, _, _ => by
    simp only [encodeMachines]
    exact Made.bind' tt_made fun t st1 h1 ht => Made.pure' fun X hX => ⟨by simp [PerMachine.map],
      by simp [PerMachine.map], (ht X hX).1, fun M dat tnow evv sms _ _ _ _ => by
        cases sms; exact ⟨by simp [TermTable.Holds, (ht X hX).2 M, Val.toBool], fun _ => trivial⟩⟩
  | m :: ms, .cons me mes, .cons x xs, hor, hme, st, h0, hxs, hdv, hnv, hev => by
    simp only [encodeMachines]
    have hm1 := encodeMachine_made m (hor m (by simp)) (hme ⟨m, me⟩ (by simp)) (hd := hd) (he := he) h0
      (hxs ⟨m, x⟩ (by simp)) hdv hnv hev
    refine Made.bind' hm1 fun ac st1 h1 hac => ?_
    obtain ⟨a, c⟩ := ac
    have hr := encodeMachines_made (hd := hd) (he := he) ms mes xs (fun m' hm => hor m' (by simp [hm]))
      (fun p hp => hme p (by simp [hp])) (h0.trans h1) (fun p hp => (hxs p (by simp [hp])).le h1) (hdv.le h1)
      (hnv.le h1) (hev.le h1)
    refine Made.bind' hr fun asc st2 h2 has => ?_
    obtain ⟨as, cs⟩ := asc
    refine Made.bind' (B.andT_holds ((hac _ (Le.refl _)).2.2.1.le h2) (has _ (Le.refl _)).2.2.1)
      fun c' st3 h3 hc' => Made.pure' fun X hX => ?_
    have hA := hac X (h2.trans (h3.trans hX))
    have hR := has X (h3.trans hX)
    refine ⟨?_, ?_, (hc' X hX).1, fun M dat tnow evv sms hdat hnw hevr hms => ?_⟩
    · simp only [PerMachine.map, PerMachine.toSigma_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨hA.1, hR.1⟩
    · simp only [PerMachine.map, PerMachine.toSigma_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨hA.2.1, hR.2.1⟩
    cases sms with
    | cons insts sms =>
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := hms
    subst hsm
    have E := hA.2.2.2 M dat tnow evv tbl hdat hnw hevr htbl
    have IH := hR.2.2.2 M dat tnow evv sms hdat hnw hevr hrest
    refine ⟨?_, fun hc => ?_⟩
    · rw [(hc' X hX).2 M, E.1, IH.1]
      simp only [PerMachine.toSigma_cons, List.mem_cons, forall_eq_or_imp]
    · obtain ⟨hc1, hc2⟩ := ((hc' X hX).2 M).1 hc
      obtain ⟨tbl', ht', hi'⟩ := (E.2 hc1).1
      exact ⟨⟨tbl', ht', hi'.symm⟩, IH.2 hc2⟩

/-- Every slot's checks are in `u`. -/
def ChecksValid {d e : Ty} {ms : List (MachineV T d e)} (u : TermTable)
    (x : PerMachine (fun _ => InstanceChecks) ms) : Prop :=
  ∀ p ∈ x.toSigma, ∀ c ∈ p.2.slots, c.occupied.Valid u ∧ c.key.Valid u ∧ ∀ q ∈ c.rules, q.2.Valid u

/-- Instance checks per machine in `u`: the plain checks with one proof. -/
abbrev ChecksIn {d e : Ty} (ms : List (MachineV T d e)) := In (ChecksValid (ms := ms))

variable (L) in
/-- The machines' instance invariants: each machine's checks over its table, and their condition. -/
def encodeInstChecks {X0 : TermTable} : (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → X0.Le t → TablesIn L ms t → TmIn t (L.sort v.data) →
    TmIn t .int → Grown t (fun u => ChecksIn ms u × TmIn u .bool)
  | [], .nil, _, _, _, _, _, _ => (G.lit true).bind fun _ c => .pure (⟨.nil, fun _ h => nomatch h⟩, c)
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data, now =>
    have hcode := (hme ⟨m, me⟩ List.mem_cons_self).1.le h0
    (B.grown _ (encodeInstInvariants_made m me hcode.2.2.1 (Le.refl _) (hxs ⟨m, x⟩ List.mem_cons_self) data.valid
      now.valid)).bind fun h1 r1 =>
    (encodeInstChecks ms mes (fun p hp => hme p (List.mem_cons_of_mem _ hp)) (h0.trans h1)
      ⟨xs, fun p hp => (hxs p (List.mem_cons_of_mem _ hp)).le h1⟩ (data.lift h1) (now.lift h1)).bind fun h2 r2 =>
    have hr1 : (∀ c ∈ r1.val.1.slots, c.occupied.Valid _ ∧ c.key.Valid _ ∧ ∀ q ∈ c.rules, q.2.Valid _) ∧
        r1.val.2.Valid _ := ⟨(r1.holds _ h2).1, (r1.holds _ h2).2.1⟩
    (G.andT ⟨r1.val.2.id, hr1.2⟩ r2.2).bind fun h3 a =>
    (G.andT ⟨me.code.invariants.2.id, hcode.2.2.2.1.le (h1.trans (h2.trans h3))⟩ a).bind fun h4 c =>
    .pure (⟨.cons r1.val.1 r2.1.val, fun p hp c' hc' => by
      have l := h3.trans h4
      rw [PerMachine.toSigma_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · have h := hr1.1 c' hc'
        exact ⟨h.1.le l, h.2.1.le l, fun q hq => (h.2.2 q hq).le l⟩
      · have h := r2.1.valid p hp c' hc'
        exact ⟨h.1.le l, h.2.1.le l, fun q hq => (h.2.2 q hq).le l⟩⟩, c)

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
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 r1 hr1 => ?_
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
    have hcX : X.Holds M c.tm ↔ X.Holds M me.code.invariants.2 ∧ X.Holds M r1.val.2 ∧ X.Holds M r2.2.tm := by
      rw [hc X hX M, TmIn.tm_mk, ha X (h4.trans hX) M, TmIn.tm_mk]
    refine ⟨?_, fun hko hcH => ?_⟩
    · simp only [instChecksFit]
      rw [hcX, hc0X M, IH.1]
      constructor
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (hA.2.2 M p0 dat tnow tbl hdat hnw htbl).1.1 p1, p2⟩
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (hA.2.2 M p0 dat tnow tbl hdat hnw htbl).1.2 p1, p2⟩
    · obtain ⟨hh0, hh1, hh2⟩ := hcX.1 hcH
      have hb := (hA.2.2 M ((hc0X M).1 hh0) dat tnow tbl hdat hnw htbl).2 (hko m (by simp)) hh1
      have ih := IH.2 (fun m' hm => hko m' (by simp [hm])) hh2
      simp only [checksBroken, PerMachine.toSigma_cons, List.flatMap_cons, instancesBroken] at ih ⊢
      rw [hb]
      exact congrArg _ ih

end

end Tazuna.Smt
