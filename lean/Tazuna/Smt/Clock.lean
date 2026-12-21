import Tazuna.Smt.Fire
import Tazuna.Smt.Finish

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def dueOf {d e : Ty} {m : MachineV T d e} (dat : d.den0 T) (now : Int) (i : Step.Instance m) : Option Int :=
  (Step.timerOf dat i).bind fun (due, _) => if due ≤ now then some due else none

def dueSlots {L : Layout} {d e : Ty} {m : MachineV T d e}
    (St : List (InstanceSlot L m × TimerRead (L.sort m.state))) (now : Tm .int) : B (List (Tm .bool)) :=
  St.mapM fun (⟨f, _, _⟩, r) => do B.and f (← dueT r now)

section
variable {M : SolverModel}

def DueRel (X : TermTable) (M : SolverModel) (t : Tm .bool) (o : Option Int) : Prop := X.den M t.id = .bool o.isSome

/-- Whether any term is true, as `B.anyT` reads it: whether any of the related options is set. -/
theorem anyDue_den {X : TermTable} : {ts : List (Tm .bool)} → {os : List (Option Int)} → Forall2 (DueRel X M) ts os →
    (ts.any fun a => (X.den M a.id).toBool) = !(os.filterMap id).isEmpty
  | [], [], _ => rfl
  | u :: ts, o :: os, ⟨hu, hs⟩ => by
    rw [List.any_cons, anyDue_den hs, hu]
    cases o <;> simp [Val.toBool]

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {d e : Ty}
open TermTable

theorem dues_rel (m : MachineV T d e) {X : TermTable} (dat : d.den0 T) {now : Tm .int} {tnow : Int}
    (hnow : X.den M now.id = .int tnow) :
    {St : List (InstanceSlot L m × TimerRead (L.sort m.state))} → {ts : List (Tm .bool)} →
    Forall2 (fun x t => X.den M t.id = .bool ((X.den M x.1.flag.id).toBool && ((X.den M x.2.isSet.id).toBool &&
      decide ((X.den M x.2.due.id).toInt ≤ (X.den M now.id).toInt)))) St ts →
    {sv : List (Bool × List Val)} → {ys : List (m.key.den T × m.state.den T)} →
    SlotsDen X M (St.map (·.1.slot)) sv → (∀ p ∈ St, TimerOk X M L m dat p.1 p.2) →
    Holds2 (ETab L m.key m.state) ys sv →
    ∃ os, Forall2 (DueRel X M) ts os ∧ os.filterMap id = (ys.map (instOfD m)).filterMap (dueOf dat tnow)
  | [], [], _, [], ys, _, _, hy => by
    cases ys with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons _ _ => exact hy.elim
  | (⟨f, tk, te⟩, tm) :: St, t :: ts, ⟨ht, hts⟩, (b, vs) :: sv, ys, ⟨hf, hx, hS⟩, hT, hy => by
    have hT' : ∀ p ∈ St, TimerOk X M L m dat p.1 p.2 := fun p hp => hT p (by simp [hp])
    cases b with
    | false =>
      obtain ⟨os, h1', h2'⟩ := dues_rel m dat hnow hts hS hT' (by simpa [Holds2, occupied] using hy)
      refine ⟨none :: os, ⟨?_, h1'⟩, by simpa using h2'⟩
      show X.den M t.id = _
      rw [ht]; simp only at hf ⊢; rw [hf]; rfl
    | true =>
      match ys, hy with
      | y :: ys, ⟨hey, hy⟩ =>
        obtain ⟨os, h1', h2'⟩ := dues_rel m dat hnow hts hS hT' hy
        have hf' : X.den M f.id = .bool true := hf
        obtain ⟨his, hdl⟩ := hT (⟨f, tk, te⟩, tm) (by simp) hf' y (hx ▸ hey)
        refine ⟨dueOf dat tnow (instOfD m y) :: os, ⟨?_, h1'⟩, ?_⟩
        · show X.den M t.id = _
          rw [ht]
          simp only at his ⊢
          rw [hf', his]
          unfold dueOf Step.timerOf MachineV.timerAt
          cases htm : Step.timerVal (m.timerFn (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()), ())) with
          | none => simp [Val.toBool]
          | some p =>
            obtain ⟨dl, tg⟩ := p
            have hX := (hdl dl tg htm).1
            simp only [hX, hnow, Val.toBool, Val.toInt, Option.isSome_some, Bool.true_and, Option.bind_some]
            by_cases hle : dl ≤ tnow <;> simp [hle]
        · simp only [List.filterMap_cons, id, List.map_cons, h2']
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => h.elim
  | [], [], _, _ :: _, _, h, _, _ | _ :: _, _ :: _, _, [], _, h, _, _ => h.elim

/-- Each instance slot's due flag at `now`: occupied and its timer set and due; read as the instances' due times. -/
theorem dueSlots_made (m : MachineV T d e) {now : Tm .int} {st : TermTable} (hn : now.Valid st)
    {St : List (InstanceSlot L m × TimerRead (L.sort m.state))} (hS : SlotsValid st (St.map (·.1.slot)))
    (hr : ∀ p ∈ St, p.2.Valid st) :
    Made st (dueSlots St now st) fun X ts => (∀ t ∈ ts, t.Valid X) ∧ ∀ M (dat : d.den0 T) (tnow : Int),
      X.den M now.id = .int tnow → ∀ sv ys, SlotsDen X M (St.map (·.1.slot)) sv →
      (∀ p ∈ St, TimerOk X M L m dat p.1 p.2) → Holds2 (ETab L m.key m.state) ys sv →
      ∃ os, Forall2 (DueRel X M) ts os ∧ os.filterMap id = (ys.map (instOfD m)).filterMap (dueOf dat tnow) := by
  unfold dueSlots
  refine (Made.mapM (R := fun x X t => t.Valid X ∧ ∀ M, X.den M t.id = .bool ((X.den M x.1.flag.id).toBool &&
      ((X.den M x.2.isSet.id).toBool && decide ((X.den M x.2.due.id).toInt ≤ (X.den M now.id).toInt)))) St
    fun x hx st' h' => ?_).mono fun X ts _ h => ⟨fun t ht => by
      obtain ⟨_, _, hR⟩ := forall2_mem_right h t ht; exact hR.1,
      fun M dat tnow hnow sv ys hSd hT hy => dues_rel m dat hnow (Ir.forall2_imp (fun _ _ h => h.2 M) h) hSd hT hy⟩
  obtain ⟨⟨f, k, en⟩, r⟩ := x
  have hfv : f.Valid st := (hS _ (List.mem_map_of_mem hx)).1
  have hrv := hr _ hx
  dsimp only
  refine Made.bind' (dueT_made (hrv.1.le h') (hrv.2.1.le h') (hn.le h')) fun u st1 h1 hu => ?_
  have ha := B.and_made (hfv.le (h'.trans h1)) (hu _ (Le.refl _)).1
  refine ha.mono fun X t hX ht => ⟨ht.1, fun M => ?_⟩
  rw [ht.2 M, (hu X (ha.le.trans hX)).2 M, toBool_bool]

end

section
variable (L : Layout) {P : List (AnySite T)} {d e : Ty}

def timersAll : (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => Tm (L.sort m.table)) ms →
    (data : Tm (L.sort d)) → B (PerMachine (fun m => List (InstanceSlot L m × TimerRead (L.sort m.state))) ms × Tm .bool)
  | [], .nil, .nil, _ => do pure (.nil, ← tt)
  | m :: ms, .cons me mes, .cons x xs, data => do
    let td := me.code.timer
    let (tms, c) ← encodeTimers L m me td x data
    let (rest, cs) ← timersAll ms mes xs data
    pure (.cons tms rest, ← B.andT (← td.fits) (← B.andT c cs))

def lateAll : (ms : List (MachineV T d e)) →
    PerMachine (fun m => List (InstanceSlot L m × TimerRead (L.sort m.state))) ms → Tm .int → B (List (Tm .bool))
  | [], .nil, _ => pure []
  | m :: ms, .cons St tmss, time => match m.bound with
    | none => lateAll ms tmss time
    | some b => do pure ((← dueSlots St (← B.sub time (← B.int (b + 1)))) ++ (← lateAll ms tmss time))

def timelyT (now time : Tm .int) (lates : List (Tm .bool)) : B (Tm .bool) := do
  B.or (← B.eq time now) (← B.not (← B.anyT lates))

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

def timersFit (S : Ty → Nat) {d e : Ty} (dat : d.den0 T) : {ms : List (MachineV T d e)} → Step.Machines ms → Prop
  | _, .nil => True
  | m :: _, .cons insts rest => m.timerFits S ∧
      (∀ i ∈ insts.1, m.timerAppFits S (.inl (dat, i.key, i.state, ()))) ∧ timersFit S dat rest

theorem timely_iff_lates (s : State v) (time : Int) :
    Step.timely s time = true ↔ time = s.now ∨ Step.lates s.data s.machines.toSigma time = [] := by
  by_cases hn : time = s.now
  · simp only [hn, true_or, iff_true, Step.timely, List.all_eq_true]
    rintro ⟨m, insts⟩ _
    cases m.bound with
    | none => rfl
    | some b =>
      simp only [List.all_eq_true]
      intro i _
      cases Step.timerOf s.data i with
      | none => rfl
      | some p => simp
  simp only [hn, false_or, Step.timely, Step.lates, List.all_eq_true, List.flatMap_eq_nil_iff]
  refine forall_congr' fun ⟨m, insts⟩ => imp_congr_right fun _ => ?_
  cases m.bound with
  | none => simp
  | some b =>
    simp only [List.all_eq_true, List.filterMap_eq_nil_iff]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    cases Step.timerOf s.data i with
    | none => simp
    | some p => obtain ⟨d, _⟩ := p; simp [hn]; omega

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}
open TermTable

/-- Each machine's timer reads: its slots view its table, and each read of an occupied slot is its instance's timer. -/
def TimersRel (X : TermTable) (M : SolverModel) (L : Layout) {d e : Ty} (dat : d.den0 T) : (ms : List (MachineV T d e)) →
    PerMachine (MachineEnv L) ms → PerMachine (fun m => Tm (L.sort m.table)) ms →
    PerMachine (fun m => List (InstanceSlot L m × TimerRead (L.sort m.state))) ms → Prop
  | [], .nil, .nil, .nil => True
  | m :: ms, .cons me mes, .cons x xs, .cons St tmss =>
    (∀ tblv : m.table.den0 T, RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tblv) (X.den M x.id) →
      ∃ sv ys, SlotsDen X M (St.map (·.1.slot)) sv ∧ sv.length = me.table.n ∧ (∀ p ∈ sv, p.2.length = 2) ∧
        ys.Perm (Ty.up _ m.table_isStructureFree tblv).1 ∧ Holds2 (ETab L m.key m.state) ys sv) ∧
    (∀ p ∈ St, TimerOk X M L m dat p.1 p.2) ∧ TimersRel X M L dat ms mes xs tmss

/-- The machines' timer reads: valid, and where the timers fit, the condition is exact for their fitting and, where it
holds, the reads are the instances' timers. -/
theorem timersAll_made {X0 : TermTable} {data : Tm (L.sort v.data)} :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) → (∀ p ∈ mes.toSigma, p.2.Ok X0) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → {st : TermTable} → X0.Le st →
    (∀ p ∈ xs.toSigma, p.2.Valid st) → data.Valid st →
    Made st (timersAll L ms mes xs data st) fun X r =>
      (∀ p ∈ r.1.toSigma, SlotsValid X (p.2.map (·.1.slot)) ∧ ∀ q ∈ p.2, q.2.Valid X) ∧ r.2.Valid X ∧
      ∀ M (dat : v.data.den0 T) (sms : Step.Machines ms),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → MachinesRel X M L ms xs sms →
        (X.Holds M r.2 ↔ timersFit L.count dat sms) ∧ (X.Holds M r.2 → TimersRel X M L dat ms mes xs r.1)
  | [], .nil, _, .nil, st, _, _, _ => by
    simp only [timersAll]
    refine Made.bind' tt_made fun c st1 _ hc => Made.pure' fun X hX => ⟨by simp, (hc X hX).1, fun M dat sms _ _ => ?_⟩
    cases sms
    exact ⟨by simp [timersFit, Holds, (hc X hX).2 M, Val.toBool], fun _ => trivial⟩
  | m :: ms, .cons me mes, hmes, .cons x xs, st, h0, hxs, hd => by
    have hme : me.Ok X0 := hmes ⟨m, me⟩ (by simp)
    have hx : x.Valid st := hxs ⟨_, x⟩ (by simp [PerMachine.toSigma])
    simp only [timersAll]
    refine Made.bind' (encodeTimers_made m me hme.1.2.1 h0 hx hd) fun r1 st1 h1 hr1 => ?_
    obtain ⟨tms, c⟩ := r1
    refine Made.bind' (timersAll_made ms mes (fun p hp => hmes p (by simp [hp])) xs (h0.trans h1)
      (fun p hp => (hxs p (by simp [PerMachine.toSigma, hp])).le h1) (hd.le h1)) fun r2 st2 h2 hr2 => ?_
    obtain ⟨rest, cs⟩ := r2
    refine Made.bind' (TimerDef.fits_made hme.1.2.1 (h0.trans (h1.trans h2))) fun fz st3 h3 hfz => ?_
    refine Made.bind' (B.andT_holds ((hr1 _ (h2.trans h3)).2.2.1) ((hr2 _ h3).2.1)) fun cc st4 h4 hcc => ?_
    refine Made.bind' (B.andT_holds (hfz _ h4).1 (hcc _ (Le.refl _)).1) fun c' st5 h5 hc' => Made.pure' fun X hX => ?_
    have x4 : st4.Le X := h5.trans hX
    have x3 : st3.Le X := h4.trans x4
    have x2 : st2.Le X := h3.trans x3
    have x1 : st1.Le X := h2.trans x2
    obtain ⟨hv1, hvr1, -, hsem1⟩ := hr1 X x1
    obtain ⟨hv2, -, hsem2⟩ := hr2 X x2
    refine ⟨?_, (hc' X hX).1, fun M dat sms hdat hms => ?_⟩
    · intro p hp
      simp only [PerMachine.toSigma_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hv1, fun q hq => hvr1 q hq⟩
      · exact hv2 p hp
    cases sms with
    | cons insts sms =>
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := hms
    subst hsm
    have hdat' : RelV L v.data (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) := hdat
    have hfit := (hsem1 M tbl htbl).2
    have ih := hsem2 M dat sms hdat hrest
    have ec : X.Holds M c' ↔ m.timerFits L.count ∧ X.Holds M c ∧ X.Holds M cs := by
      rw [(hc' X hX).2 M, (hfz X x3).2 M, (hcc X x4).2 M]
    refine ⟨?_, fun hc => ?_⟩
    · simp only [timersFit]
      rw [ec, ih.1]
      constructor
      · rintro ⟨p0, p1, p2⟩; exact ⟨p0, (hfit p0 dat hdat').1.1 p1, p2⟩
      · rintro ⟨p0, p1, p2⟩; exact ⟨p0, (hfit p0 dat hdat').1.2 p1, p2⟩
    · obtain ⟨p0, p1, p2⟩ := ec.1 hc
      exact ⟨fun tblv h => (hsem1 M tblv h).1, (hfit p0 dat hdat').2 p1, ih.2 p2⟩

/-- The late flags of the machines with a bound: read as the instances late at `time`. -/
theorem lateAll_made {time : Tm .int} :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) →
    (tmss : PerMachine (fun m => List (InstanceSlot L m × TimerRead (L.sort m.state))) ms) → {st : TermTable} →
    (∀ p ∈ tmss.toSigma, SlotsValid st (p.2.map (·.1.slot)) ∧ ∀ q ∈ p.2, q.2.Valid st) → time.Valid st →
    Made st (lateAll L ms tmss time st) fun X ls => (∀ l ∈ ls, l.Valid X) ∧
      ∀ M (dat : v.data.den0 T) (t : Int) (sms : Step.Machines ms), X.den M time.id = .int t →
        MachinesRel X M L ms xs sms → TimersRel X M L dat ms mes xs tmss →
        ∃ os, Forall2 (DueRel X M) ls os ∧ (os.filterMap id).Perm (Step.lates dat sms.toSigma t)
  | [], .nil, .nil, .nil, st, _, _ => by
    simp only [lateAll]
    exact Made.pure' fun X _ => ⟨fun _ h => (nomatch h), fun M dat t sms _ _ _ => by
      cases sms; exact ⟨[], trivial, by simp [Step.lates]⟩⟩
  | m :: ms, .cons me mes, .cons x xs, .cons St tmss, st, hv, ht => by
    have hS := hv ⟨m, St⟩ (by simp)
    have hv' : ∀ p ∈ tmss.toSigma, SlotsValid st (p.2.map (·.1.slot)) ∧ ∀ q ∈ p.2, q.2.Valid st :=
      fun p hp => hv p (by simp [hp])
    cases hb : m.bound with
    | none =>
      simp only [lateAll, hb]
      refine (lateAll_made ms mes xs tmss hv' ht).mono fun X ls _ h => ⟨h.1, fun M dat t sms htime hms hT => ?_⟩
      cases sms with
      | cons insts sms =>
      obtain ⟨os, hf, he⟩ := h.2 M dat t sms htime hms.2 hT.2.2
      refine ⟨os, hf, ?_⟩
      simp only [PerMachine.toSigma_cons, Step.lates, List.flatMap_cons, hb, List.nil_append]
      exact he
    | some b =>
      simp only [lateAll, hb]
      refine Made.bind' (B.int_made (b + 1)) fun i st1 h1 hi => ?_
      refine Made.bind' (B.sub_made (ht.le h1) (hi _ (Le.refl _)).1) fun nw st2 h2 hnw => ?_
      refine Made.bind' (dueSlots_made m (hnw _ (Le.refl _)).1 (hS.1.le (h1.trans h2))
        (fun p hp => (hS.2 p hp).le (h1.trans h2))) fun ds st3 h3 hds => ?_
      refine Made.bind' (lateAll_made ms mes xs tmss
        (fun p hp => have h := hv' p hp; ⟨h.1.le (h1.trans (h2.trans h3)), fun q hq => (h.2 q hq).le (h1.trans (h2.trans h3))⟩)
        (ht.le (h1.trans (h2.trans h3)))) fun ls st4 h4 hls => Made.pure' fun X hX => ?_
      have x3 : st3.Le X := h4.trans hX
      have x2 : st2.Le X := h3.trans x3
      have x1 : st1.Le X := h2.trans x2
      obtain ⟨hdv, hdsem⟩ := hds X x3
      obtain ⟨hlv, hlsem⟩ := hls X hX
      refine ⟨fun l hl => ?_, fun M dat t sms htime hms hT => ?_⟩
      · rcases List.mem_append.1 hl with h | h
        · exact hdv l h
        · exact hlv l h
      cases sms with
      | cons insts sms =>
      obtain ⟨⟨tbl, htbl, hsm⟩, hmr⟩ := hms
      obtain ⟨hview, hTo, hTr⟩ := hT
      subst hsm
      have hnow : X.den M nw.id = .int (t - (b + 1)) := by
        rw [(hnw X x2).2 M, (hi X x1).2 M, htime]; rfl
      obtain ⟨sv, ys, hSd, -, -, hp, hh⟩ := hview tbl htbl
      have hperm : (ys.map (instOfD m)).Perm (instancesOf m tbl) := instancesOf_perm m tbl hp
      obtain ⟨os1, hf1, he1⟩ := hdsem M dat _ hnow sv ys hSd hTo hh
      obtain ⟨os2, hf2, he2⟩ := hlsem M dat t sms htime hmr hTr
      refine ⟨os1 ++ os2, forall2_append hf1 hf2, ?_⟩
      rw [List.filterMap_append, he1]
      simp only [PerMachine.toSigma_cons, Step.lates, List.flatMap_cons, hb]
      exact (hperm.filterMap _).append he2

/-- The timeliness condition: the clock's time is now, or no instance's timer is late at it. -/
theorem timelyT_made {now time : Tm .int} {lates : List (Tm .bool)} {st : TermTable} (hn : now.Valid st)
    (ht : time.Valid st) (hl : ∀ l ∈ lates, l.Valid st) :
    Made st (timelyT now time lates st) fun X r => r.Valid X ∧ ∀ M (s : State v) (t : Int) os,
      X.den M now.id = .int s.now → X.den M time.id = .int t → Forall2 (DueRel X M) lates os →
      (os.filterMap id).Perm (Step.lates s.data s.machines.toSigma t) → (X.Holds M r ↔ Step.timely s t = true) := by
  unfold timelyT
  refine Made.bind' (B.eq_made ht hn) fun q st1 h1 hq => ?_
  refine Made.bind' (B.anyT_made fun l h => (hl l h).le h1) fun a st2 h2 ha => ?_
  refine Made.bind' (B.not_made (ha _ (Le.refl _)).1) fun na st3 h3 hna => ?_
  have vo := B.or_made (st := st3) ((hq _ (h2.trans h3)).1) (hna _ (Le.refl _)).1
  refine vo.mono fun X r hX hr => ⟨hr.1, fun M s t os hnow htime hF hP => ?_⟩
  have x3 : st3.Le X := vo.le.trans hX
  have x2 : st2.Le X := h3.trans x3
  have x1 : st1.Le X := h2.trans x2
  have hhas := anyDue_den hF
  have hE : (os.filterMap id).isEmpty = (Step.lates s.data s.machines.toSigma t).isEmpty := by
    cases h1 : os.filterMap id <;> cases h2 : Step.lates s.data s.machines.toSigma t <;>
      simp_all [List.Perm.eq_nil]
  rw [timely_iff_lates, TermTable.Holds, hr.2 M, (hq X x1).2 M, (hna X x3).2 M, (ha X x2).2 M, hhas, hE, hnow, htime]
  simp [Val.toBool, List.isEmpty_iff, BEq.beq, Val.beq]

end

section
variable (L : Layout) {P : List (AnySite T)} {d e : Ty}

structure RoundStarts {v : ServiceV T} (L : Layout) (lf : LayoutFacts v) where
  news : List (PendingSlot L T)
  newsCount : Tm .int
  owns : List (OwnSlot L v.event)
  ownsCount : Tm .int

def roundStarts {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds) (senv : StepEnv L lf) :
    (ms : List (MachineV T d v.event)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => List (StartSlot L m)) ms → (nid q : Tm .int) →
    B (RoundStarts L lf)
  | [], .nil, .nil, _, _ => do let z ← B.int 0; pure ⟨[], z, [], z⟩
  | m :: ms, .cons me mes, .cons st sts, nid, q => do
    let SO ← startParts L senv me (shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩) (fun _ => pure nid) (fun _ => pure q) st
    let rc ← reqCount L senv.requests me st
    let oc ← ownCount L senv.requests me st
    let rest ← roundStarts lf os senv ms mes sts (← B.add nid rc) (← B.add q oc)
    pure ⟨SO.1 ++ rest.news, ← B.add rc rest.newsCount, SO.2 ++ rest.owns, ← B.add oc rest.ownsCount⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}
open TermTable

/-- A round of timer firings' start slots, numbered from `nid` and queued from `q`: the external requests and own
requests the fired instances send, counted. -/
theorem roundStarts_made (hP : SitesUnique P) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → {st : TermTable} → senv.pdflt.Valid st →
    (∀ p ∈ sts.toSigma, SlotsValid st (p.2.map StartSlot.slot)) → {nid q : Tm .int} → nid.Valid st →
    q.Valid st →
    Made st (roundStarts L lf os senv ms mes sts nid q st) fun X r =>
      SlotsValid X (r.news.map PendingSlot.slot) ∧ r.newsCount.Valid X ∧ SlotsValid X (r.owns.map OwnSlot.slot) ∧
      r.ownsCount.Valid X ∧ ∀ M (reqss : PerMachine (fun _ => List (Requester T × RequestV T v.event)) ms),
        StartsRel X M L true ms sts reqss →
        (∀ x ∈ reqss.toList.flatten, x.2.Reach P) → (∀ x ∈ reqss.toList.flatten, ShapedFrom lf.shapes ds x.1 x.2) →
        ∀ n0 q0 : Nat, X.den M nid.id = .int n0 → X.den M q.id = .int q0 →
        X.den M r.newsCount.id = .int (Step.externalRequests reqss.toList.flatten).length ∧
          NewsRel X M L lf ds r.news (Step.externalRequests reqss.toList.flatten) n0 ∧
          X.den M r.ownsCount.id = .int (Step.queuedOf reqss.toList.flatten).length ∧
          OwnRel X M L r.owns (Step.queuedOf reqss.toList.flatten) q0
  | [], .nil, .nil, st, _, _, nid, q, _, _ => by
    simp only [roundStarts]
    refine Made.bind' (B.int_made 0) fun z st1 _ hz => Made.pure' fun X hX => ⟨fun _ h => (nomatch h),
      (hz X hX).1, fun _ h => (nomatch h), (hz X hX).1, fun M reqss _ _ _ n0 q0 _ _ => ?_⟩
    cases reqss
    exact ⟨(hz X hX).2 M, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩,
      (hz X hX).2 M, ownRel_nil q0⟩
  | m :: ms, .cons me mes, .cons ws sts, st, hpd, hsts, nid, q, hn, hq => by
    have hws0 : SlotsValid st (ws.map StartSlot.slot) := hsts ⟨m, ws⟩ (by simp)
    have hws : ∀ {X : TermTable}, st.Le X → ∀ w ∈ ws, w.flag.Valid X ∧ w.key.Valid X ∧ w.requests.Valid X :=
      fun hle w hw => have h := slotsValid_of_mem (hws0.le hle) hw; ⟨h.1, h.2.1, h.2.2.1⟩
    simp only [roundStarts]
    refine Made.bind' (startParts_made hP hshs senv (m := m) rfl me ws (NB := fun _ _ r => r = nid)
      (NQ := fun _ _ r => r = q) hpd (fun w hw => hws (Le.refl _) w hw)
      (fun _ _ st' h' => Made.pure' fun X hX => ⟨hn.le (h'.trans hX), rfl⟩)
      (fun _ _ st' h' => Made.pure' fun X hX => ⟨hq.le (h'.trans hX), rfl⟩)) fun SO st1 h1 hSO => ?_
    refine Made.bind' (reqCount_made senv me ws fun w hw => ⟨(hws h1 w hw).1, (hws h1 w hw).2.2⟩)
      fun rc st2 h2 hrc => ?_
    refine Made.bind' (ownCount_made senv me ws fun w hw => ⟨(hws (h1.trans h2) w hw).1,
      (hws (h1.trans h2) w hw).2.2⟩) fun oc st3 h3 hoc => ?_
    have l03 : st.Le st3 := h1.trans (h2.trans h3)
    refine Made.bind' (B.add_made (hn.le l03) ((hrc _ h3).1)) fun n1 st4 h4 hn1 => ?_
    refine Made.bind' (B.add_made (hq.le (l03.trans h4)) ((hoc _ h4).1)) fun q1 st5 h5 hq1 => ?_
    have l05 : st.Le st5 := l03.trans (h4.trans h5)
    refine Made.bind' (roundStarts_made hP hshs os senv ms mes sts (hpd.le l05)
      (fun p hp => (hsts p (by simp [hp])).le l05) ((hn1 _ h5).1) (hq1 _ (Le.refl _)).1) fun R st6 h6 hR => ?_
    have hR6 := hR _ (Le.refl _)
    refine Made.bind' (B.add_made ((hrc _ (h3.trans (h4.trans (h5.trans h6)))).1) hR6.2.1) fun k st7 h7 hk => ?_
    refine Made.bind' (B.add_made ((hoc _ (h4.trans (h5.trans (h6.trans h7)))).1) (hR6.2.2.2.1.le h7))
      fun ko st8 h8 hko => Made.pure' fun X hX => ?_
    have x7 : st7.Le X := h8.trans hX
    have x6 : st6.Le X := h7.trans x7
    have x5 : st5.Le X := h6.trans x6
    have x4 : st4.Le X := h5.trans x5
    have x3 : st3.Le X := h4.trans x4
    have x2 : st2.Le X := h3.trans x3
    have x1 : st1.Le X := h2.trans x2
    obtain ⟨hSO1, hSO2, hSO⟩ := hSO X x1
    obtain ⟨hr1, -, hr3, -, hr⟩ := hR X x6
    refine ⟨slotsValid_append_map hSO1 hr1, (hk X x7).1, slotsValid_append_map hSO2 hr3, (hko X hX).1,
      fun M reqss hst hreach hshaped n0 q0 hn0 hq0 => ?_⟩
    cases reqss with
    | cons reqs reqss =>
    obtain ⟨hst1, hrest⟩ := hst
    obtain ⟨α, κ, F, E, items, svX, hX', hh, hEp, -, hone, rfl⟩ := hst1
    have hsent : ∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x := by
      intro a ha x hx
      have hmem : (Requester.machine m.name ⟨m.key, κ a⟩, x) ∈ items.flatMap (sentList m κ F) :=
        List.mem_flatMap.2 ⟨a, hEp.mem_iff.1 ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩
      exact ⟨hreach _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem),
        hshaped _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem)⟩
    obtain ⟨hnews, hown⟩ := hSO M κ F (fun _ => n0) (fun _ => q0) svX E hX' hh hsent
      fun _ _ _ _ _ => ⟨fun rn h => h ▸ hn0, fun rq h => h ▸ hq0⟩
    have hone' := hone rfl
    have hpR : (E.flatMap fun a => (Step.externalRequests (sentList m κ F a)).zipIdx n0).Perm
        ((Step.externalRequests (items.flatMap (sentList m κ F))).zipIdx n0) := by
      rw [externalRequests_flatMap, zipIdx_once _ items (hone'.imp fun h => h.imp (fun h => by simp [sentList, h])
        (fun h => by simp [sentList, h])) n0]
      exact List.Perm.flatMap_right _ hEp
    have hpO : (E.flatMap fun a => ((Step.queuedOf (sentList m κ F a)).map RequestV.own).zipIdx q0).Perm
        (((Step.queuedOf (items.flatMap (sentList m κ F))).map RequestV.own).zipIdx q0) := by
      rw [queuedOf_flatMap, zipIdx_once _ items (hone'.imp fun h => h.imp (fun h => by simp [sentList, h])
        (fun h => by simp [sentList, h])) q0]
      exact List.Perm.flatMap_right _ hEp
    have hN := newsAt_perm hnews hpR
    have hO := ownAt_perm hown hpO
    have hsumR := (hrc X x2).2 M κ F svX E hX' hh
    have hsumO := (hoc X x3).2 M κ F svX E hX' hh
    have hlenR : (E.map fun a => (Step.externalRequests (sentList m κ F a)).length).sum =
        (Step.externalRequests (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, externalRequests_flatMap, length_flatMap']
    have hlenO : (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum =
        (Step.queuedOf (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, ← List.length_map (f := RequestV.own), queuedOf_flatMap, length_flatMap']
      simp
    rw [hlenR] at hsumR; rw [hlenO] at hsumO
    have hn' : X.den M n1.id = .int ((n0 + (Step.externalRequests (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      rw [(hn1 X x4).2 M, hn0, hsumR]; simp [Val.toInt]
    have hq' : X.den M q1.id = .int ((q0 + (Step.queuedOf (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      rw [(hq1 X x5).2 M, hq0, hsumO]; simp [Val.toInt]
    obtain ⟨hk', hnews2, hko', hown2⟩ := hr M reqss hrest (fun x h => hreach x (by simp [h]))
      (fun x h => hshaped x (by simp [h])) _ _ hn' hq'
    have hfl : ∀ reqs reqs' : List (Requester T × RequestV T v.event),
        Step.externalRequests (reqs ++ reqs') = Step.externalRequests reqs ++ Step.externalRequests reqs' ∧
        Step.queuedOf (reqs ++ reqs') = Step.queuedOf reqs ++ Step.queuedOf reqs' := fun _ _ => by
      simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
    rw [PerMachine.toList_cons, List.flatten_cons, (hfl _ _).1, (hfl _ _).2]
    refine ⟨?_, newsRel_append hN hnews2, ?_, ownRel_append hO hown2⟩
    · rw [(hk X x7).2 M, hsumR, hk']; simp [Val.toInt]
    · rw [(hko X hX).2 M, hsumO, hko']; simp [Val.toInt]

theorem fired_done {lf : LayoutFacts v} (s : State v) (time : Int) {X : TermTable}
    {s' : State v} {reqs : List (Requester T × RequestV T v.event)} (hs' : s' = { s with now := time, machines := s'.machines })
    {tables : PerMachine (fun m => Tm (L.sort m.table)) v.machines} {nextId queued : Tm .int} {news : List (PendingSlot L T)}
    {owns : List (OwnSlot L v.event)} {data : Tm (L.sort v.data)} {fresh : Tm .int}
    (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (X.den M data.id))
    (hfresh : X.den M fresh.id = .int (Int.ofNat s.fresh)) (hms : MachinesRel X M L v.machines tables s'.machines)
    (hn : X.den M nextId.id = .int ((s.nextId + (Step.externalRequests reqs).length : Nat) : Int))
    (hnews : NewsRel X M L lf v.declared news (Step.externalRequests reqs) s.nextId)
    (hq : X.den M queued.id = .int ((0 + (Step.queuedOf reqs).length : Nat) : Int))
    (hown : OwnRel X M L owns (Step.queuedOf reqs) 0) (hok : ∀ x ∈ reqs, ReqOk v x.2) :
    AccRel X M L lf { state := { s with now := time } } ⟨data, tables, nextId, news, owns, queued, []⟩
      fresh 0 (.ok (Step.start { state := s' } reqs hok)) := by
  refine ⟨s.data, s'.machines, s.fresh, [], Step.externalRequests reqs, Step.queuedOk reqs hok, fun ps hps => ?_, hdata, hms,
    hfresh, hn, hnews, by rw [← Step.queuedOk_val reqs hok, List.length_map] at hq; simpa using hq,
    by rw [Step.queuedOk_val]; simpa using hown, eventsRel_nil⟩
  have hn' : s'.nextId = s.nextId := by rw [hs']
  rw [Step.start_requests _ reqs hok ps (by rw [hn']; exact hps)]
  have hl := forall2_zipIdx_length _ _ hps
  obtain ⟨_, _, _, _, _, _, _⟩ := s'
  simp only [State.mk.injEq, true_and] at hs'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs'
  simp [Step.Acc.wrote, Step.Acc.queued, hl]

end

section
variable (L : Layout) {P : List (AnySite T)} {d e : Ty}

variable {L} in
def splitTerm {m : MachineV T d e} {ms : List (MachineV T d e)} :
    Option ((j : Fin (m :: ms).length) × Tm (L.sort ((m :: ms).get j).key)) →
      Option (Tm (L.sort m.key)) × Option ((j : Fin ms.length) × Tm (L.sort (ms.get j).key))
  | none => (none, none)
  | some ⟨⟨0, _⟩, k⟩ => (some k, none)
  | some ⟨⟨j + 1, h⟩, k⟩ => (none, some ⟨⟨j, Nat.lt_of_succ_lt_succ h⟩, k⟩)

def encodeFires : (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms →
    PerMachine (fun m => List (InstanceSlot L m × TimerRead (L.sort m.state))) ms →
    Option ((j : Fin ms.length) × Tm (L.sort (ms.get j).key)) → (data : Tm (L.sort d)) →
    (now : Tm .int) → B (PerMachine (FireOut L) ms × Tm .bool)
  | [], .nil, .nil, _, _, _ => do pure (.nil, ← tt)
  | m :: ms, .cons me mes, .cons St tmss, tm, data, now => do
    let fx := me.code.entry
    let (o, c) ← encodeFire L m me fx St (splitTerm tm).1 data now
    let (os, cs) ← encodeFires ms mes tmss (splitTerm tm).2 data now
    pure (.cons o os, ← B.andT fx.fits (← B.andT c cs))

variable {L} in
def foundT : (ms : List (MachineV T d e)) → PerMachine (FireOut L) ms →
    Option ((j : Fin ms.length) × Tm (L.sort (ms.get j).key)) → B (Tm .bool)
  | [], .nil, _ => tt
  | _ :: ms, .cons o os, tm => match (splitTerm tm).1 with
    | none => foundT ms os (splitTerm tm).2
    | some _ => do B.and o.hit (← foundT ms os (splitTerm tm).2)

structure ClockOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  timely : Tm .bool
  found : Tm .bool
  finish : FinishOut L v lf

variable {L} in
def ClockOut.Valid {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : ClockOut L v lf) : Prop :=
  o.timely.Valid X ∧ o.found.Valid X ∧ o.finish.Valid X

variable {L} in
theorem ClockOut.Valid.le {v : ServiceV T} {lf : LayoutFacts v} {o : ClockOut L v lf} {X X' : TermTable}
    (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, FinishOut.Valid.le h.2.2 hle⟩

/-- A tick's out lines whose terms are in `u`: the plain record with one proof. -/
structure ClockIn (v : ServiceV T) (lf : LayoutFacts v) (u : TermTable) where
  val : ClockOut L v lf
  valid : val.Valid u

variable {L} in
/-- Whether the tick is taken: timely, and the timer it names, if any, is due. -/
def ClockIn.taken {v : ServiceV T} {lf : LayoutFacts v} {u : TermTable} (o : ClockIn L v lf u) :
    Grown u (TmIn · .bool) :=
  G.andT ⟨o.val.timely.id, o.valid.1⟩ ⟨o.val.found.id, o.valid.2.1⟩

variable {L} in
theorem ClockIn.taken_holds {v : ServiceV T} {lf : LayoutFacts v} {u : TermTable} (o : ClockIn L v lf u) :
    o.taken.Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M o.val.timely ∧ X.Holds M o.val.found) :=
  G.andT_holds _ _

end

section
variable (S : Ty → Nat) {d e : Ty}

def firesFit (dat : d.den0 T) (now : Int) : {ms : List (MachineV T d e)} → Option (TimerAt ms) → Step.Machines ms → Prop
  | _, _, .nil => True
  | m :: _, t, .cons insts rest => (m.entry.fits S).1 ∧
      (∀ i ∈ insts.1, Step.firesOpt m dat now (Step.TimerAt.split t).1 i = true → ∀ dl tg,
        Step.timerOf dat i = some (dl, tg) → m.entry.appFits S (.inl (dat, i.key, tg, now, ()), ())) ∧
      firesFit dat now (Step.TimerAt.split t).2 rest

def clockFit {v : ServiceV T} (s : State v) (t : Option (TimerRef v)) : Prop :=
  timersFit S s.data s.machines ∧ firesFit S s.data s.now t s.machines

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}
open TermTable

/-- What `foundT` reads in `X`: the selected machine's hit, or true when no timer is selected. -/
noncomputable def foundB {d e : Ty} (X : TermTable) (M : SolverModel) : (ms : List (MachineV T d e)) → PerMachine (FireOut L) ms →
    Option ((j : Fin ms.length) × Tm (L.sort (ms.get j).key)) → Bool
  | [], .nil, _ => true
  | _ :: ms, .cons o os, tm => ((splitTerm tm).1.isNone || (X.den M o.hit.id).toBool) && foundB X M ms os (splitTerm tm).2

theorem foundT_made {d e : Ty} : (ms : List (MachineV T d e)) → (os : PerMachine (FireOut L) ms) →
    (tm : Option ((j : Fin ms.length) × Tm (L.sort (ms.get j).key))) → {st : TermTable} →
    (∀ p ∈ os.toSigma, p.2.hit.Valid st) →
    Made st (foundT ms os tm st) fun X f => f.Valid X ∧ ∀ M, X.den M f.id = .bool (foundB X M ms os tm)
  | [], .nil, _, st, _ => tt_made.mono fun X f _ h => ⟨h.1, fun M => h.2 M⟩
  | _ :: ms, .cons o os, tm, st, hv => by
    have hv' : ∀ p ∈ os.toSigma, p.2.hit.Valid st := fun p hp => hv p (by simp [hp])
    simp only [foundT, foundB]
    rcases (splitTerm tm).1 with _ | k
    · exact (foundT_made ms os _ hv').mono fun X f _ h => ⟨h.1, fun M => by rw [h.2 M]; rfl⟩
    · refine Made.bind' (foundT_made ms os _ hv') fun f st1 h1 hf => ?_
      have va := B.and_made ((hv ⟨_, o⟩ (by simp)).le h1) (hf _ (Le.refl _)).1
      refine va.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
      rw [hr.2 M, (hf X (va.le.trans hX)).2 M]
      rfl

theorem splitTerm_valid {d e : Ty} {m : MachineV T d e} {ms : List (MachineV T d e)} {X : TermTable} :
    {tm : Option ((j : Fin (m :: ms).length) × Tm (L.sort ((m :: ms).get j).key))} → (∀ k ∈ tm, k.2.Valid X) →
    (∀ kt ∈ (splitTerm tm).1, kt.Valid X) ∧ (∀ k ∈ (splitTerm tm).2, k.2.Valid X)
  | none, _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | some ⟨⟨0, _⟩, k⟩, h => ⟨fun kt hk => by cases hk; exact h _ rfl, fun _ h => (nomatch h)⟩
  | some ⟨⟨_ + 1, _⟩, k⟩, h => ⟨fun _ h => (nomatch h), fun k' hk => by cases hk; exact h _ rfl⟩

theorem timerDen_cons {d e : Ty} {m : MachineV T d e} {ms : List (MachineV T d e)} {X : TermTable} :
    {tm : Option ((j : Fin (m :: ms).length) × Tm (L.sort ((m :: ms).get j).key))} → {t : Option (TimerAt (m :: ms))} →
    TimerDen X M L (m :: ms) tm t →
    Option.Rel (fun kt k => RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (X.den M kt.id)) (splitTerm tm).1
      (Step.TimerAt.split t).1 ∧ TimerDen X M L ms (splitTerm tm).2 (Step.TimerAt.split t).2
  | none, none, _ => ⟨.none, trivial⟩
  | some ⟨_, _⟩, some ⟨⟨0, _⟩, _⟩, ⟨rfl, hr⟩ => ⟨.some hr, trivial⟩
  | some ⟨_, _⟩, some ⟨⟨_ + 1, _⟩, _⟩, ⟨rfl, hr⟩ => ⟨.none, rfl, hr⟩

/-- The machines' timer firings at `now`: the condition is exact for their fitting; where it holds, `foundB` is
whether the firing step fires, and the fired tables and start slots hold the step's machines and requests. -/
theorem encodeFires_made {X0 : TermTable} {data : Tm (L.sort v.data)} {now : Tm .int} :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) → (∀ p ∈ mes.toSigma, p.2.Ok X0) →
    (∀ m ∈ ms, m.key.comparable T = true) →
    (tmss : PerMachine (fun m => List (InstanceSlot L m × TimerRead (L.sort m.state))) ms) →
    (tm : Option ((j : Fin ms.length) × Tm (L.sort (ms.get j).key))) → {st : TermTable} → X0.Le st →
    (∀ p ∈ tmss.toSigma, SlotsValid st (p.2.map (·.1.slot)) ∧ ∀ q ∈ p.2, q.2.Valid st) →
    (∀ k ∈ tm, k.2.Valid st) → data.Valid st → now.Valid st →
    Made st (encodeFires L ms mes tmss tm data now st) fun X r =>
      (∀ p ∈ r.1.toSigma, p.2.table.Valid X ∧ p.2.hit.Valid X ∧ SlotsValid X (p.2.starts.map StartSlot.slot)) ∧
      r.2.Valid X ∧ ∀ M (dat : v.data.den0 T) (tnow : Int) (xs : PerMachine (fun m => Tm (L.sort m.table)) ms)
        (sms : Step.Machines ms) (t : Option (TimerAt ms)),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        MachinesRel X M L ms xs sms → TimersRel X M L dat ms mes xs tmss → TimerDen X M L ms tm t →
        (X.Holds M r.2 ↔ firesFit L.count dat tnow t sms) ∧
        (X.Holds M r.2 → match Step.fireOpt dat tnow t sms with
          | none => foundB X M ms r.1 tm = false
          | some (sms', reqs) => foundB X M ms r.1 tm = true ∧ MachinesRel X M L ms (r.1.map (·.table)) sms' ∧
              ∃ reqss, StartsRel X M L true ms (r.1.map (·.starts)) reqss ∧ reqss.toList.flatten = reqs)
  | [], .nil, _, _, .nil, none, st, _, _, _, _, _ => by
    simp only [encodeFires]
    refine Made.bind' tt_made fun c st1 _ hc => Made.pure' fun X hX => ⟨by simp, (hc X hX).1,
      fun M dat tnow xs sms t _ _ _ _ htm => ?_⟩
    cases sms
    cases t with
    | none => exact ⟨by simp [firesFit, Holds, (hc X hX).2 M, Val.toBool], fun _ => ⟨rfl, trivial, .nil, trivial, rfl⟩⟩
    | some t => exact htm.elim
  | [], _, _, _, _, some k, _, _, _, _, _, _ => k.1.elim0
  | m :: ms, .cons me mes, hmes, hord, .cons St tmss, tm, st, h0, htv, hkv, hd, hn => by
    have hme : me.Ok X0 := hmes ⟨m, me⟩ (by simp)
    have hSt := htv ⟨m, St⟩ (by simp)
    have hsp := splitTerm_valid hkv
    have ho := hord m (by simp)
    simp only [encodeFires]
    refine Made.bind' (encodeFire_made m ho hme hme.1.1.2.2 h0 hSt.1 hSt.2 hsp.1 hd hn) fun r1 st1 h1 hr1 => ?_
    obtain ⟨o, c⟩ := r1
    refine Made.bind' (encodeFires_made ms mes (fun p hp => hmes p (by simp [hp])) (fun m' hm => hord m' (by simp [hm]))
      tmss (splitTerm tm).2 (h0.trans h1)
      (fun p hp => have h := htv p (by simp [hp]); ⟨h.1.le h1, fun q hq => (h.2 q hq).le h1⟩)
      (fun k hk => (hsp.2 k hk).le h1) (hd.le h1) (hn.le h1)) fun r2 st2 h2 hr2 => ?_
    obtain ⟨os, cs⟩ := r2
    refine Made.bind' (B.andT_holds ((hr1 _ h2).2.2.2.1) (hr2 _ (Le.refl _)).2.1) fun cc st3 h3 hcc => ?_
    refine Made.bind' (B.andT_holds (hme.1.1.2.2.1.2.1.le (h0.trans (h1.trans (h2.trans h3))))
      (hcc _ (Le.refl _)).1) fun c' st4 h4 hc' => Made.pure' fun X hX => ?_
    have x3 : st3.Le X := h4.trans hX
    have x2 : st2.Le X := h3.trans x3
    have x1 : st1.Le X := h2.trans x2
    obtain ⟨hov, hhv, hsv, -, hsem1⟩ := hr1 X x1
    obtain ⟨hosv, -, hsem2⟩ := hr2 X x2
    have hfxX := hme.1.1.2.2.le (h0.trans (h1.trans x1))
    refine ⟨?_, (hc' X hX).1, fun M dat tnow xs sms t hdat hnow hms hT htm => ?_⟩
    · intro p hp
      simp only [PerMachine.toSigma_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hov, hhv, hsv⟩
      · exact hosv p hp
    cases xs with
    | cons x xs =>
    cases sms with
    | cons insts sms =>
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := hms
    obtain ⟨hview, hTo, hTr⟩ := hT
    subst hsm
    have hdat' : RelV L v.data (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) := hdat
    obtain ⟨hk1, hsr⟩ := timerDen_cons htm
    have IH := hsem2 M dat tnow xs sms (Step.TimerAt.split t).2 hdat hnow hrest hTr hsr
    obtain ⟨sv, ys, hSd, hlen, hl2, hp, hh⟩ := hview tbl htbl
    have ec : X.Holds M c' ↔ (m.entry.toClosure.fits L.count).1 ∧ X.Holds M c ∧ X.Holds M cs := by
      rw [(hc' X hX).2 M, (hcc X x3).2 M, (hfxX.2 M).1]
    simp only [firesFit, foundB]
    rw [Step.fireOpt_cons]
    generalize (splitTerm tm).1 = kt? at hk1 hsem1 ⊢
    generalize (Step.TimerAt.split t).1 = k? at hk1 ⊢
    have hkc : KeyCodeRel X M L m kt? k? := by
      cases hk1 with
      | none => trivial
      | some hr => exact hr
    refine ⟨?_, fun hc => ?_⟩
    · rw [ec, IH.1]
      constructor
      · rintro ⟨p1, p2, p3⟩
        exact ⟨p1, (hsem1 M p1 dat tnow k? tbl sv ys hdat' hnow hkc hSd hlen hl2 hp hh hTo).2.1.1 p2, p3⟩
      · rintro ⟨p1, p2, p3⟩
        exact ⟨p1, (hsem1 M p1 dat tnow k? tbl sv ys hdat' hnow hkc hSd hlen hl2 hp hh hTo).2.1.2 p2, p3⟩
    · obtain ⟨p1, hc2, hc3⟩ := ec.1 hc
      obtain ⟨hhit, -, hpost⟩ := hsem1 M p1 dat tnow k? tbl sv ys hdat' hnow hkc hSd hlen hl2 hp hh hTo
      obtain ⟨⟨tbl', ht', hi'⟩, svX, E, hX', hhX, hEp⟩ := hpost hc2
      have hm' := IH.2 hc3
      have hfb : (kt?.isNone || (X.den M o.hit.id).toBool) =
          (k?.isNone || (instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) := by
        cases hk1 with
        | none => rfl
        | some _ => rw [hhit]; rfl
      rw [hfb, fireOne_cons m ho dat tnow k? (instancesIn m tbl)]
      have e : (k?.isNone || (instancesIn m tbl).1.any (Step.firesOpt m dat tnow k?)) =
          (k?.isNone || (instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) := rfl
      cases hb : (k?.isNone || (instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) with
      | false => simp only [e, hb]; simp
      | true =>
        simp only [e, hb, ite_true, Option.bind_some, Bool.true_and]
        revert hm'
        cases Step.fireOpt dat tnow (Step.TimerAt.split t).2 sms with
        | none => intro hm'; simpa using hm'
        | some p =>
          obtain ⟨sms', reqs⟩ := p
          rintro ⟨hf', hrel, reqss, hst, hfl⟩
          refine ⟨hf', ⟨⟨tbl', ht', ?_⟩, hrel⟩, .cons ((instancesOf m tbl).flatMap (sentList m Step.Instance.key
            fun i => firedList m dat tnow (Step.firesOpt m dat tnow k? i) i)) reqss,
            ⟨⟨_, Step.Instance.key, _, E, _, svX, hX', hhX, hEp,
            instancesOk_lt (insts := instancesIn m tbl) m ho (instancesOf_ok m tbl),
            fun _ => fired_once m ho dat tnow k? (instancesIn m tbl), rfl⟩, hst⟩, ?_⟩
          · exact Subtype.ext hi'.symm
          · rw [PerMachine.toList_cons, List.flatten_cons, hfl]; rfl

end

section
variable (L : Layout) {P : List (AnySite T)}

/-- A tick's step from `S` at `time`, firing the timer `tm` names if any: its timeliness, whether the timer is due,
the second half, and its condition. -/
def encodeClock {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (time : TmIn t .int)
    (tm : Option ((j : Fin v.machines.length) × TmIn t (L.sort (v.machines.get j).key))) :
    Grown t (fun u => ClockIn L v lf u × TmIn u .bool) :=
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hfin := senv.ok.code.1
  let tm0 : Option ((j : Fin v.machines.length) × Tm (L.sort (v.machines.get j).key)) := tm.map fun k => ⟨k.1, k.2.tm⟩
  have htm0 : ∀ k ∈ tm0, k.2.Valid t := fun k hk => by
    obtain ⟨k', -, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact k'.2.valid
  (B.grown _ (timersAll_made (X0 := senv.tab) v.machines senv.machines senv.ok.machines S.val.machines h0
    S.valid.2.2.2.2.2 S.valid.1)).bind fun h1 r0 =>
  have hr01 := r0.holds _ (.refl _)
  (B.grown _ (lateAll_made v.machines senv.machines S.val.machines r0.val.1 hr01.1 (time.valid.le h1))).bind
    fun h2 lt =>
  (B.grown _ (encodeFires_made (X0 := senv.tab) v.machines senv.machines senv.ok.machines
    (fun m hm => chk.keyComparable m hm) r0.val.1 tm0 (h0.trans (h1.trans h2))
    (fun p hp => have h := hr01.1 p hp; ⟨h.1.le h2, fun q hq => (h.2 q hq).le h2⟩)
    (fun k hk => (htm0 k hk).le (h1.trans h2)) (S.valid.1.le (h1.trans h2)) (time.valid.le (h1.trans h2)))).bind
    fun h3 rf =>
  have hrf3 := rf.holds _ (.refl _)
  (G.int 0).bind fun h4 z =>
  have l04 := h1.trans (h2.trans (h3.trans h4))
  (B.grown _ (roundStarts_made chk.sites hshs senv.owners senv.toStepEnv v.machines senv.machines
    (rf.val.1.map (·.starts)) (senv.ok.pdflt.le (h0.trans l04)) (fun p hp => by
      rw [PerMachine.toSigma_map] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (hrf3.1 q hq).2.2.le h4) (S.valid.2.2.2.1.le l04) z.valid)).bind fun h5 R =>
  have hR5 := R.holds _ (.refl _)
  (B.grown _ (foundT_made v.machines rf.val.1 tm0 fun p hp => (hrf3.1 p hp).2.1.le (h4.trans h5))).bind
    fun h6 fd =>
  (G.add ⟨S.val.nextId.id, S.valid.2.2.2.1.le (l04.trans (h5.trans h6))⟩
    ⟨R.val.newsCount.id, hR5.2.1.le h6⟩).bind fun h7 nid =>
  have l07 := l04.trans (h5.trans (h6.trans h7))
  have l37 := h4.trans (h5.trans (h6.trans h7))
  (B.grown _ (encodeFinish_made (live := live) chk hshs hshp senv hfin.1 hfin.2.1 J hJl hJr (h0.trans l07)
    (h0.trans l07) (time.valid.le l07) (S.valid.2.2.1.le l07) (S.valid.2.2.2.2.1.le l07)
    (o := ⟨S.val.data, rf.val.1.map (·.table), nid.tm, R.val.news, R.val.owns, R.val.ownsCount, []⟩)
    ⟨S.valid.1.le l07, fun p hp => by
      rw [PerMachine.toSigma_map] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (hrf3.1 q hq).1.le l37, nid.valid, hR5.1.le (h6.trans h7), hR5.2.2.1.le (h6.trans h7),
      hR5.2.2.2.1.le (h6.trans h7), slotsValid_nil⟩)).bind fun h8 fr =>
  have hfr8 := fr.holds _ (.refl _)
  (B.grown _ (timelyT_made (v := v) (S.valid.2.1.le (l07.trans h8)) (time.valid.le (l07.trans h8))
    fun l hl => (lt.holds _ (h3.trans (l37.trans h8))).1 l hl)).bind fun h9 tl =>
  (G.lit true).bind fun h10 u =>
  (G.ite ⟨fd.val.id, (fd.holds _ (h7.trans (h8.trans (h9.trans h10)))).1⟩ ⟨fr.val.cond.id, hfr8.2.1.le (h9.trans h10)⟩
    u).bind fun h11 ci =>
  have l7_11 := h8.trans (h9.trans (h10.trans h11))
  (G.andT ⟨rf.val.2.id, (rf.holds _ (h4.trans (h5.trans (h6.trans (h7.trans l7_11))))).2.1⟩ ci).bind fun h12 c2 =>
  (G.andT ⟨r0.val.2.id, hr01.2.1.le (h2.trans (h3.trans (l37.trans (l7_11.trans h12))))⟩ c2).bind fun h13 cond =>
  have l9_13 := h10.trans (h11.trans (h12.trans h13))
  .pure (⟨⟨tl.val, fd.val, fr.val.out⟩, (tl.holds _ l9_13).1,
    (fd.holds _ (h7.trans (h8.trans (h9.trans l9_13)))).1, (fr.holds _ (h9.trans l9_13)).1⟩, cond)

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}
open TermTable

def ClockOut.Rel (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v)
    (s : State v) (time : Int) (o : ClockOut L v lf) (r : Stepped v) : Prop :=
  if (X.den M o.timely.id).toBool then
    if (X.den M o.found.id).toBool then Finished X M L lf o.finish s { state := { s with now := time } } r
    else r = ⟨s, .halted (.notEnabled .timerNotDue), [], []⟩
  else r = ⟨s, .halted (.notEnabled .timerLate), [], []⟩

/-- A clock step: the condition is exact for the timers and the firing fitting and, where a timer fires, the step's
second half fitting; where it holds, the outputs read off are the tick's, and the fired requests are coded. -/
theorem encodeClock_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (time : TmIn t .int)
    (tm : Option ((j : Fin v.machines.length) × TmIn t (L.sort (v.machines.get j).key))) :
    (encodeClock L chk senv J hJl hJr h0 S time tm).Keeps fun X r =>
      ∀ M, (v.apply.toClosure.fits L.count).1 → RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s : State v), Step.PendingInv P s → StateRel X M L lf S.val s → ∀ (t : Int) (tr : Option (TimerRef v)),
        X.den M time.id = .int t → TimerDen X M L v.machines (tm.map fun k => ⟨k.1, k.2.tm⟩) tr →
        (∀ s' reqs hok, Step.fire { s with now := t } tr = some (s', reqs) → J (Step.start { state := s' } reqs hok)) →
        let r' := (Step.tick s t tr).finish s
        (X.Holds M r.2.tm ↔
          clockFit L.count { s with now := t } tr ∧
          ∀ s' reqs, Step.fire { s with now := t } tr = some (s', reqs) →
            ∀ hok, finishFits L.count L.written (Step.start { state := s' } reqs hok)) ∧
        (X.Holds M r.2.tm → r.1.val.Rel X M L lf s t r') ∧
        (X.Holds M r.2.tm → ∀ s' reqs, Step.fire { s with now := t } tr = some (s', reqs) →
          ∀ hok, QueueCoded L (Step.start { state := s' } reqs hok)) := by
  have hshp := lf.shapesHold chk.sites chk.reach
  unfold encodeClock
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 r0 hr0 => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t2} h2 lt hlt => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t3} h3 rf hrf => ?_
  refine Grown.Keeps.bind (G.int_keeps _) fun {t4} h4 z hz => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t5} h5 R hRS => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t6} h6 fd hfd => ?_
  refine Grown.Keeps.bind (G.add_keeps _ _) fun {t7} h7 nid hnid => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t8} h8 fr hfr => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t9} h9 tl htl => ?_
  refine Grown.Keeps.bind (G.lit_keeps _) fun {t10} h10 u hu => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      if (X.den M fd.val.id).toBool then X.den M fr.val.cond.id else X.den M u.id)
    (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t11} h11 ci hci => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t12} h12 c2 hc2 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t13} h13 cond hcond => fun X hX => ?_
  dsimp only [Grown.pure]
  obtain ⟨⟨tmss, ct⟩, r0h⟩ := r0
  obtain ⟨lates, lth⟩ := lt
  obtain ⟨⟨os, cf⟩, rfh⟩ := rf
  obtain ⟨⟨news, n, owns, no⟩, Rh⟩ := R
  obtain ⟨found, fdh⟩ := fd
  obtain ⟨⟨fo, cfin⟩, frh⟩ := fr
  obtain ⟨tl, tlh⟩ := tl
  intro M hfA hfI hcfx s hinv hR t tr htime htm hJ
  have x12 : t12.Le X := h13.trans hX
  have x11 : t11.Le X := h12.trans x12
  have x10 : t10.Le X := h11.trans x11
  have x9 : t9.Le X := h10.trans x10
  have x8 : t8.Le X := h9.trans x9
  have x7 : t7.Le X := h8.trans x8
  have x6 : t6.Le X := h7.trans x7
  have x5 : t5.Le X := h6.trans x6
  have x4 : t4.Le X := h5.trans x5
  have x3 : t3.Le X := h4.trans x4
  have x2 : t2.Le X := h3.trans x3
  have x1 : t1.Le X := h2.trans x2
  obtain ⟨-, -, hTs⟩ := hr0 X x1
  obtain ⟨-, hLs⟩ := hlt X x2
  obtain ⟨-, -, hFs⟩ := hrf X x3
  obtain ⟨-, -, -, -, hRSs⟩ := hRS X x5
  obtain ⟨-, hfds⟩ := hfd X x6
  obtain ⟨-, -, -, hfins⟩ := hfr X x8
  obtain ⟨-, htls⟩ := htl X x9
  have hz0 : X.den M z.id = .int ((0 : Nat) : Int) := hz X x4 M
  have ET := hTs M s.data s.machines hR.data hR.machines
  have hinv0 : Step.PendingInv P ({ s with now := t } : State v) := hinv.congr rfl
  have parts : X.Holds M ct → X.Holds M cf →
      match Step.fire { s with now := t } tr with
      | none => foundB X M v.machines os (tm.map fun k => ⟨k.1, k.2.tm⟩) = false
      | some (s', reqs) => foundB X M v.machines os (tm.map fun k => ⟨k.1, k.2.tm⟩) = true ∧
          (∀ hok, AccRel X M L lf { state := { s with now := t } } ⟨S.val.data, os.map (·.table), nid.tm, news, owns, no, []⟩
            S.val.fresh 0 (.ok (Step.start { state := s' } reqs hok))) ∧
          Step.PendingInv P s' ∧ Step.RequestsReach P reqs ∧ Step.RequestsFrom v reqs := by
    intro hct hcf
    have hm := (hFs M s.data t S.val.machines s.machines tr hR.data htime hR.machines (ET.2 hct) htm).2 hcf
    have hfire : Step.fire { s with now := t } tr = (Step.fireOpt s.data t tr s.machines).map fun x =>
        ({ s with now := t, machines := x.1 }, x.2) := Step.fire_eq _ tr
    rw [hfire]
    revert hm
    cases hsel : Step.fireOpt s.data t tr s.machines with
    | none => intro hm; exact hm
    | some p =>
      obtain ⟨sms', reqs⟩ := p
      rintro ⟨hfb, hrel, reqss, hst', hfl⟩
      have hf : Step.fire { s with now := t } tr = some ({ s with now := t, machines := sms' }, reqs) := by
        rw [hfire, hsel]; rfl
      obtain ⟨hinv', hreach, hfrom⟩ := Step.fire_inv chk.machines _ hinv0 tr hf
      obtain ⟨hcnt, hnews, hcntO, hown⟩ := hRSs M reqss hst' (fun x hx => hreach x (hfl ▸ hx))
        (fun x hx => hshp x (hfrom x (hfl ▸ hx))) s.nextId 0 hR.nextId hz0
      rw [hfl] at hcnt hnews hcntO hown
      have hn' : X.den M nid.id = .int ((s.nextId + (Step.externalRequests reqs).length : Nat) : Int) := by
        rw [hnid X x7 M]; dsimp only; rw [hR.nextId, hcnt]; simp [Val.toInt]
      have hq : X.den M no.id = .int ((0 + (Step.queuedOf reqs).length : Nat) : Int) := by rw [hcntO]; simp
      exact ⟨hfb, fun hok => fired_done (lf := lf) s t rfl hR.data hR.fresh hrel hn' hnews hq hown hok, hinv', hreach,
        hfrom⟩
  have fin : ∀ s' reqs hok, Step.fire { s with now := t } tr = some (s', reqs) → Step.PendingInv P s' →
      Step.RequestsReach P reqs → Step.RequestsFrom v reqs →
      AccRel X M L lf { state := { s with now := t } } ⟨S.val.data, os.map (·.table), nid.tm, news, owns, no, []⟩ S.val.fresh 0
        (.ok (Step.start { state := s' } reqs hok)) →
      (X.Holds M cfin ↔ finishFits L.count L.written (Step.start { state := s' } reqs hok)) ∧
      (X.Holds M cfin → Finished X M L lf fo s { state := { s with now := t } }
        (Step.finish s (Step.start { state := s' } reqs hok))) :=
    fun s' reqs hok hfire hinv' hreach hfrom hdone =>
      hfins M hfA hfI hcfx s { state := { s with now := t } } _ rfl htime hR.pending hdone
        (Step.start_inv chk.sites chk.reach { state := s' } reqs hok hinv' hreach hfrom)
        (Step.start_queue { state := s' } reqs hok (by simp [Step.QueueOk]) hreach) (hJ s' reqs hok hfire)
  have ec : X.Holds M cond.tm ↔ X.Holds M ct ∧ X.Holds M cf ∧ X.Holds M ci.tm := by
    rw [hcond X hX M, TmIn.tm_mk, hc2 X x12 M, TmIn.tm_mk]
  have eci : X.Holds M ci.tm ↔ (foundB X M v.machines os (tm.map fun k => ⟨k.1, k.2.tm⟩) = true → X.Holds M cfin) := by
    show (X.den M ci.id).toBool = true ↔ _
    simp only [TermTable.Holds, hci X x11 M, hfds M, hu X x10 M, toBool_bool]
    cases foundB X M v.machines os (tm.map fun k => ⟨k.1, k.2.tm⟩) <;> simp [Val.toBool]
  refine ⟨?_, fun hc => ?_, fun hc s' reqs hfire hok => ?_⟩
  · rw [ec, ET.1, eci]
    unfold clockFit
    constructor
    · rintro ⟨htf, hcf, hrest⟩
      have FE := hFs M s.data t S.val.machines s.machines tr hR.data htime hR.machines (ET.2 (ET.1.2 htf)) htm
      refine ⟨⟨htf, FE.1.1 hcf⟩, fun s' reqs hfire hok => ?_⟩
      have hm := parts (ET.1.2 htf) hcf
      rw [hfire] at hm
      obtain ⟨hfb, hdone, hinv', hreach, hfrom⟩ := hm
      exact ((fin s' reqs hok hfire hinv' hreach hfrom (hdone hok)).1).1 (hrest hfb)
    · rintro ⟨⟨htf, hff⟩, hfit⟩
      have FE := hFs M s.data t S.val.machines s.machines tr hR.data htime hR.machines (ET.2 (ET.1.2 htf)) htm
      have hcf := FE.1.2 hff
      refine ⟨htf, hcf, fun hfb => ?_⟩
      have hm := parts (ET.1.2 htf) hcf
      revert hm
      cases hfire : Step.fire { s with now := t } tr with
      | none => intro hm; rw [hm] at hfb; cases hfb
      | some p =>
        obtain ⟨s', reqs⟩ := p
        rintro ⟨-, hdone, hinv', hreach, hfrom⟩
        exact ((fin s' reqs (Runnable.fire _ _ _ hfire) hfire hinv' hreach hfrom (hdone _)).1).2
          (hfit s' reqs hfire _)
  · obtain ⟨hct, hcf, hci'⟩ := ec.1 hc
    obtain ⟨dos, hF, hP⟩ := hLs M s.data t s.machines htime hR.machines (ET.2 hct)
    have hT := htls M s t dos hR.now htime hF hP
    simp only [ClockOut.Rel]
    by_cases htl : Step.timely s t = true
    case neg =>
      have hf : (X.den M tl.id).toBool = false := by
        cases h : (X.den M tl.id).toBool
        · rfl
        · exact absurd (hT.1 h) htl
      simp only [hf, Bool.false_eq_true, ite_false, Step.tick_late tr (Bool.eq_false_iff.2 htl),
        Step.Begun.finish_done, Step.haltState]
    simp only [show (X.den M tl.id).toBool = true from hT.2 htl, ite_true]
    have hm := parts hct hcf
    rw [hfds M]
    revert hm
    cases hfire : Step.fire { s with now := t } tr with
    | none =>
      intro hm
      rw [hm]
      simp only [toBool_bool, Bool.false_eq_true, ite_false, Step.tick_notDue htl hfire, Step.Begun.finish_done,
        Step.haltState]
    | some p =>
      obtain ⟨s', reqs⟩ := p
      rintro ⟨hfb, hdone, hinv', hreach, hfrom⟩
      rw [hfb]
      simp only [toBool_bool, ite_true]
      have hr : (Step.tick s t tr).finish s = Step.finish s (Step.start { state := s' } reqs (Runnable.fire _ _ _ hfire)) := by
        simp only [Step.tick, htl, ite_true]
        split
        · rename_i h'; rw [h'] at hfire; cases hfire
        · rename_i h'
          rw [h'] at hfire
          cases hfire
          rfl
      rw [hr]
      exact (fin s' reqs _ hfire hinv' hreach hfrom (hdone _)).2 (eci.1 hci' hfb)
  · obtain ⟨hct, hcf, -⟩ := ec.1 hc
    have hm := parts hct hcf
    rw [hfire] at hm
    obtain ⟨-, hdone, -⟩ := hm
    exact (hdone hok).queueCoded rfl _ rfl

end

end Tazuna.Smt
