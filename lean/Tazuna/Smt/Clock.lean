import Tazuna.Smt.Fire
import Tazuna.Smt.Finish

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def dueOf {d e : Ty} {m : MachineV T d e} (dat : d.den0 T) (now : Int) (i : Step.Instance m) : Option Int :=
  (Step.timerOf dat i).bind fun (due, _) => if due ≤ now then some due else none

/-- Of each instance slot, whether it is occupied and its timer is due at `now`. -/
def dueSlots {L : Layout} {d e : Ty} {m : MachineV T d e} {t : TermTable} (St : TimersIn L m t) (now : TmIn t .int) :
    Grown t (TmsIn .bool) :=
  G.mapT TmIn.plain St.val fun h x hx =>
    have hv := St.valid x hx
    (dueT ⟨x.2, hv.2.le h⟩ (now.lift h)).bind fun h1 u => G.and ⟨x.1.flag.id, hv.1.1.le (h.trans h1)⟩ u

section
variable {M : SolverModel}

def DueRel (X : TermTable) (M : SolverModel) (t : Tm .bool) (o : Option Int) : Prop := X.den M t.id = .bool o.isSome

/-- Whether any term is true, as `G.anyT` reads it: whether any of the related options is set. -/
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
theorem dueSlots_keeps {m : MachineV T d e} {t : TermTable} (St : TimersIn L m t) (now : TmIn t .int) :
    (dueSlots St now).Keeps fun X ts => ∀ M (dat : d.den0 T) (tnow : Int),
      X.den M now.id = .int tnow → ∀ sv ys, SlotsDen X M (St.val.map (·.1.slot)) sv →
      (∀ p ∈ St.val, TimerOk X M L m dat p.1 p.2) → Holds2 (ETab L m.key m.state) ys sv →
      ∃ os, Forall2 (DueRel X M) ts.val os ∧ os.filterMap id = (ys.map (instOfD m)).filterMap (dueOf dat tnow) :=
  (G.mapT_keeps (R := fun x X t => ∀ M, X.den M t.id = .bool ((X.den M x.1.flag.id).toBool &&
      ((X.den M x.2.isSet.id).toBool && decide ((X.den M x.2.due.id).toInt ≤ (X.den M now.id).toInt)))) _ _
    fun x hx _ h => .bind (dueT_keeps _ _) fun h1 u hu => (G.and_keeps _ _).mono fun X hX ht M => (ht M).trans (by
      rw [hu X ((Grown.le _).trans hX) M]; rfl)).mono fun X _ h M dat tnow hnow sv ys hSd hT hy =>
    dues_rel (now := now.tm) m dat hnow (Ir.forall2_imp (fun _ _ h => h M) h) hSd hT hy

end

section
variable {L : Layout} {d e : Ty}

/-- Every machine's timer reads are in `u`. -/
def TimersValid {ms : List (MachineV T d e)} (u : TermTable)
    (x : PerMachine (fun m => List (InstanceSlot L m × TimerRead (L.sort m.state))) ms) : Prop :=
  ∀ p ∈ x.toSigma, AllIn (BothIn (SlotOf (InstanceSlot.slot (L := L) (m := p.1))) TimerRead.Valid) u p.2

instance {ms : List (MachineV T d e)} : Stays (TimersValid (L := L) (ms := ms)) :=
  ⟨fun h hle p hp => Stays.le (h p hp) hle⟩

/-- The machines' timer reads and their condition. -/
def timersAll {X0 : TermTable} : (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) →
    (∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → X0.Le t → TablesIn L ms t → TmIn t (L.sort d) →
    Grown t fun u => In (TimersValid (L := L) (ms := ms)) u × TmIn u .bool
  | [], .nil, _, _, _, _, _ => (G.lit true).bind fun _ c => .pure (⟨.nil, fun _ h => nomatch h⟩, c)
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data =>
    have hm := (hme ⟨m, me⟩ List.mem_cons_self).1.2.1
    (encodeTimers me hm h0 ⟨x.id, hxs ⟨m, x⟩ List.mem_cons_self⟩ data).bind fun h1 a =>
    (timersAll ms mes (fun p hp => hme p (List.mem_cons_of_mem _ hp)) (h0.trans h1)
      ⟨xs, fun p hp => (hxs p (List.mem_cons_of_mem _ hp)).le h1⟩ (data.lift h1)).bind fun h2 as =>
    (TimerDef.fitsIn hm (h0.trans (h1.trans h2))).bind fun h3 f =>
    (G.andT (a.2.lift (h2.trans h3)) (as.2.lift h3)).bind fun h4 cc =>
    (G.andT (f.lift h4) cc).bind fun h5 c =>
    have l3 := h3.trans (h4.trans h5)
    .pure (⟨.cons a.1.val as.1.val, List.forall_mem_cons.2 ⟨Stays.le a.1.valid (h2.trans l3),
      Stays.le (V := TimersValid) as.1.valid l3⟩⟩, c)

/-- Of each instance of the machines with a bound, whether its timer is late at `time`. -/
def lateAll : (ms : List (MachineV T d e)) → {t : TermTable} → In (TimersValid (L := L) (ms := ms)) t → TmIn t .int →
    Grown t (TmsIn .bool)
  | [], _, _, _ => .pure ⟨[], fun _ h => nomatch h⟩
  | m :: ms, _, ⟨.cons St tmss, h⟩, time => match m.bound with
    | none => lateAll ms ⟨tmss, fun p hp => h p (List.mem_cons_of_mem _ hp)⟩ time
    | some b =>
      (G.int (b + 1)).bind fun h1 i =>
      (G.sub (time.lift h1) i).bind fun h2 nw =>
      (dueSlots (m := m) ⟨St, Stays.le (h ⟨m, St⟩ List.mem_cons_self) (h1.trans h2)⟩ nw).bind fun h3 ds =>
      have l3 := h1.trans (h2.trans h3)
      (lateAll ms ⟨tmss, fun p hp => Stays.le (h p (List.mem_cons_of_mem _ hp)) l3⟩ (time.lift l3)).bind fun h4 ls =>
      .pure ⟨ds.val ++ ls.val, fun a ha => (List.mem_append.1 ha).elim (fun h => (ds.valid a h).le h4) (ls.valid a)⟩

/-- Whether the clock may read `time`: it is `now`, or no timer is late at it. -/
def timelyT {t : TermTable} (now time : TmIn t .int) (lates : TmsIn .bool t) : Grown t (TmIn · .bool) :=
  (G.eq time now).bind fun h1 q =>
  (G.anyT lates.val fun a ha => (lates.valid a ha).le h1).bind fun h2 a =>
  (G.not a).bind fun h3 n => G.or (q.lift (h2.trans h3)) n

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

/-- The machines' timer reads: where the timers fit, the condition is exact for their fitting and, where it holds, the
reads are the instances' timers. -/
theorem timersAll_keeps {X0 : TermTable} : (ms : List (MachineV T v.data v.event)) →
    (mes : PerMachine (MachineEnv L) ms) → (hme : ∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → (h0 : X0.Le t) →
    (xs : TablesIn L ms t) → (data : TmIn t (L.sort v.data)) → (timersAll ms mes hme h0 xs data).Keeps fun X r =>
      ∀ M (dat : v.data.den0 T) (sms : Step.Machines ms),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → MachinesRel X M L ms xs.val sms →
        (X.Holds M r.2.tm ↔ timersFit L.count dat sms) ∧ (X.Holds M r.2.tm → TimersRel X M L dat ms mes xs.val r.1.val)
  | [], .nil, _, _, _, ⟨.nil, _⟩, _ => by
    unfold timersAll
    refine .bind (G.lit_holds true) fun h1 c hc X hX => ?_
    intro M dat sms _ _
    cases sms
    exact ⟨(hc X hX M).trans (by simp [timersFit]), fun _ => trivial⟩
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data => by
    unfold timersAll
    refine .bind (encodeTimers_keeps me _ _ _ _) fun h1 a ha => ?_
    refine .bind (timersAll_keeps ms mes _ _ _ _) fun h2 as has => ?_
    refine .bind (TimerDef.fitsIn_keeps _ _) fun h3 f hf => ?_
    refine .bind (G.andT_holds _ _) fun h4 cc hcc => ?_
    refine .bind (G.andT_holds _ _) fun h5 c hc X hX => ?_
    intro M dat sms hdat hms
    cases sms with
    | cons insts sms =>
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := hms
    subst hsm
    have x4 := h5.trans hX
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    have hsem1 := ha X (h2.trans x2) M tbl htbl
    have ih := has X x2 M dat sms hdat hrest
    have ec : X.Holds M c.tm ↔ m.timerFits L.count ∧ X.Holds M a.2.tm ∧ X.Holds M as.2.tm :=
      (hc X hX M).trans (and_congr (hf X x3 M) (hcc X x4 M))
    show (X.Holds M c.tm ↔ _) ∧ (X.Holds M c.tm → _)
    refine ⟨?_, fun hc => ?_⟩
    · simp only [timersFit]
      rw [ec, ih.1]
      exact and_congr_right fun p0 => and_congr_left fun _ => (hsem1.2 p0 dat hdat).1
    · obtain ⟨p0, p1, p2⟩ := ec.1 hc
      exact ⟨fun tblv h => (ha X (h2.trans x2) M tblv h).1, (hsem1.2 p0 dat hdat).2 p1, ih.2 p2⟩

/-- The late flags of the machines with a bound: read as the instances late at `time`. -/
theorem lateAll_keeps : (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → {t : TermTable} →
    (tmss : In (TimersValid (L := L) (ms := ms)) t) → (time : TmIn t .int) → (lateAll ms tmss time).Keeps fun X ls =>
      ∀ M (dat : v.data.den0 T) (tm : Int) (sms : Step.Machines ms), X.den M time.id = .int tm →
        MachinesRel X M L ms xs sms → TimersRel X M L dat ms mes xs tmss.val →
        ∃ os, Forall2 (DueRel X M) ls.val os ∧ (os.filterMap id).Perm (Step.lates dat sms.toSigma tm)
  | [], .nil, .nil, _, ⟨.nil, _⟩, _ => fun X _ M dat tm sms _ _ _ => by
    cases sms; exact ⟨[], trivial, by simp [Step.lates]⟩
  | m :: ms, .cons me mes, .cons x xs, _, ⟨.cons St tmss, hv⟩, time => by
    cases hb : m.bound with
    | none =>
      simp only [lateAll, hb]
      refine (lateAll_keeps ms mes xs ⟨tmss, _⟩ time).mono fun X _ h M dat t sms htime hms hT => ?_
      cases sms with
      | cons insts sms =>
      obtain ⟨os, hf, he⟩ := h M dat t sms htime hms.2 hT.2.2
      refine ⟨os, hf, ?_⟩
      simp only [PerMachine.toSigma_cons, Step.lates, List.flatMap_cons, hb, List.nil_append]
      exact he
    | some b =>
      simp only [lateAll, hb]
      refine .bind (G.int_keeps _) fun h1 i hi => ?_
      refine .bind (G.sub_keeps _ _) fun h2 nw hnw => ?_
      refine .bind (dueSlots_keeps _ _) fun h3 ds hds => ?_
      refine .bind (lateAll_keeps ms mes xs _ _) fun h4 ls hls X hX => ?_
      intro M dat t sms htime hms hT
      cases sms with
      | cons insts sms =>
      obtain ⟨⟨tbl, htbl, hsm⟩, hmr⟩ := hms
      obtain ⟨hview, hTo, hTr⟩ := hT
      subst hsm
      have x3 := h4.trans hX
      have x2 := h3.trans x3
      have hnow : X.den M nw.id = .int (t - (b + 1)) := by
        rw [hnw X x2 M, hi X (h2.trans x2) M, TmIn.lift_id, htime]; rfl
      obtain ⟨sv, ys, hSd, -, -, hp, hh⟩ := hview tbl htbl
      have hperm : (ys.map (instOfD m)).Perm (instancesOf m tbl) := instancesOf_perm m tbl hp
      obtain ⟨os1, hf1, he1⟩ := hds X x3 M dat _ hnow sv ys hSd hTo hh
      obtain ⟨os2, hf2, he2⟩ := hls X hX M dat t sms htime hmr hTr
      refine ⟨os1 ++ os2, forall2_append hf1 hf2, ?_⟩
      rw [List.filterMap_append, he1]
      simp only [PerMachine.toSigma_cons, Step.lates, List.flatMap_cons, hb]
      exact (hperm.filterMap _).append he2

/-- The timeliness condition: the clock's time is now, or no instance's timer is late at it. -/
theorem timelyT_keeps {t : TermTable} (now time : TmIn t .int) (lates : TmsIn .bool t) :
    (timelyT now time lates).Keeps fun X r => ∀ M (s : State v) (tm : Int) os,
      X.den M now.id = .int s.now → X.den M time.id = .int tm → Forall2 (DueRel X M) lates.val os →
      (os.filterMap id).Perm (Step.lates s.data s.machines.toSigma tm) → (X.Holds M r.tm ↔ Step.timely s tm = true) := by
  unfold timelyT
  refine .bind (G.eq_keeps _ _) fun h1 q hq => .bind (G.anyT_keeps _ _) fun h2 a ha => .bind (G.not_keeps _) fun h3 na hna =>
    (G.or_keeps _ _).mono fun X hX hr M s t os hnow htime hF hP => ?_
  have x3 := (Grown.le _).trans hX
  have hhas := anyDue_den hF
  have hE : (os.filterMap id).isEmpty = (Step.lates s.data s.machines.toSigma t).isEmpty := by
    cases h1 : os.filterMap id <;> cases h2 : Step.lates s.data s.machines.toSigma t <;>
      simp_all [List.Perm.eq_nil]
  refine (iff_of_eq (congrArg (Val.toBool · = true) (hr M))).trans ?_
  rw [timely_iff_lates, TmIn.lift_id, hq X (h2.trans (h3.trans x3)) M, hna X x3 M, ha X (h3.trans x3) M, hhas, hE,
    hnow, htime]
  simp [Val.toBool, List.isEmpty_iff, BEq.beq, Val.beq]

end

section
variable (L : Layout) {P : List (AnySite T)} {d e : Ty}

/-- What a round of timer firings sends: its pending entries and own requests, each with how many they are. -/
structure RoundIn (L : Layout) (T : TypeTable) (e : Ty) (t : TermTable) where
  news : SlotsBy (PendingSlot.slot (L := L) (T := T)) t
  newsCount : TmIn t .int
  owns : OwnsIn L e t
  ownsCount : TmIn t .int

/-- How many own requests the starts send: `0` where the layout has none. -/
def ownCount (K : RequestKeys L e) {m : MachineV T d e} (me : MachineEnv L m) {t : TermTable} (ws : StartsIn L m t) :
    Grown t (TmIn · .int) :=
  if K.owns.isEmpty then G.int 0 else (startCounts L K true me ws).bind fun _ cs => G.sumT cs

/-- What the fired instances' starts send, all numbered from `nid` and placed from `q`: at most one of them sends. -/
def roundStarts {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))}
    (os : Owners L v.event ds) (senv : StepEnv L lf) :
    (ms : List (MachineV T d v.event)) → PerMachine (MachineEnv L) ms →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → {t : TermTable} →
    (∀ p ∈ sts.toSigma, SlotsValid t (p.2.map StartSlot.slot)) → TmIn t (L.sort (pendingEntry T)) → (nid q : TmIn t .int) →
    Grown t (RoundIn L T v.event)
  | [], .nil, .nil, _, _, _, _, _ => (G.int 0).bind fun _ z => .pure ⟨⟨[], slotsValid_nil⟩, z, ⟨[], slotsValid_nil⟩, z⟩
  | m :: ms, .cons me mes, .cons st sts, _, h, dflt, nid, q =>
    let ws : StartsIn L m _ := ⟨st, h ⟨m, st⟩ (by simp)⟩
    (startNews L senv me (shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩) dflt ws
      fun h _ => .pure (nid.lift h)).bind fun h1 ps =>
    (startOwns L senv.requests me (ws.lift h1) fun h _ => .pure (q.lift (h1.trans h))).bind fun h2 os' =>
    have l2 := h1.trans h2
    (startCounts L senv.requests false me (ws.lift l2)).bind fun h3 cR =>
    (G.sumT cR).bind fun h4 rc =>
    have l4 := l2.trans (h3.trans h4)
    (ownCount L senv.requests me (ws.lift l4)).bind fun h5 oc =>
    (G.add (nid.lift (l4.trans h5)) (rc.lift h5)).bind fun h6 n1 =>
    (G.add (q.lift (l4.trans (h5.trans h6))) (oc.lift h6)).bind fun h7 q1 =>
    have l7 := l4.trans (h5.trans (h6.trans h7))
    (roundStarts lf os senv ms mes sts (fun p hp => (h p (by simp [hp])).le l7) (dflt.lift l7) (n1.lift h7) q1).bind
      fun h8 R =>
    have l58 := h6.trans (h7.trans h8)
    (G.add (rc.lift (h5.trans l58)) R.newsCount).bind fun h9 k =>
    (G.add (oc.lift (l58.trans h9)) (R.ownsCount.lift h9)).bind fun h10 ko =>
    have l4_8 := h5.trans l58
    .pure ⟨(slotsAppend ps (h2.trans (h3.trans (h4.trans l4_8))) R.news).lift (h9.trans h10), k.lift h10,
      (slotsAppend os' (h3.trans (h4.trans l4_8)) R.owns).lift (h9.trans h10), ko⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}
open TermTable

/-- What the round sent for `reqs`, numbered from `n0` and `q0`, and how many. -/
def RoundAt (X : TermTable) (M : SolverModel) (lf : LayoutFacts v) (ds : List (String × (ExternalDeclaredV T)))
    {t : TermTable} (r : RoundIn L T v.event t) (reqs : List (Requester T × RequestV T v.event)) (n0 q0 : Nat) : Prop :=
  X.den M r.newsCount.id = .int (Step.externalRequests reqs).length ∧
    NewsRel X M L lf ds r.news.val (Step.externalRequests reqs) n0 ∧
    X.den M r.ownsCount.id = .int (Step.queuedOf reqs).length ∧ OwnRel X M L r.owns.val (Step.queuedOf reqs) q0

theorem ownCount_keeps {e : Ty} (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    {d : Ty} {m : MachineV T d e} (me : MachineEnv L m) {t : TermTable} (ws : StartsIn L m t) :
    (ownCount L K me ws).Keeps fun X r => ∀ M {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) (E : List α)
      sv, SlotsDen X M (ws.val.map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
      X.den M r.id = .int (E.map fun a => (sideOf true (F a)).length).sum := by
  unfold ownCount
  split
  · rename_i ho
    exact (G.int_keeps 0).mono fun X _ h M α κ F E sv _ hE' => by rw [h M, queued_zero K ho hE']; rfl
  · refine .bind (startCounts_keeps K hE true me ws) fun _ cs hcs X hX M α κ F E sv hS hE' => ?_
    rw [G.sumT_keeps _ X hX M, count_sum m κ F _ ws.val cs.val sv E hS hE' (hcs X ((Grown.le _).trans hX) M κ F)]

/-- Where at most one item sends, numbering every item from `n0` numbers the items' requests in order. -/
theorem once_perm {α β : Type} (H : α → List β) {E items : List α} (hEp : E.Perm items)
    (hone : items.Pairwise fun a b => H a = [] ∨ H b = []) (n0 : Nat) :
    (E.flatMap fun a => (H a).zipIdx n0).Perm ((items.flatMap H).zipIdx n0) := by
  rw [zipIdx_once _ items hone n0]; exact List.Perm.flatMap_right _ hEp

/-- A round of timer firings sends what the fired instances send. -/
theorem roundStarts_keeps (hP : SitesUnique P) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → {t : TermTable} →
    (h : ∀ p ∈ sts.toSigma, SlotsValid t (p.2.map StartSlot.slot)) → (dflt : TmIn t (L.sort (pendingEntry T))) →
    (nid q : TmIn t .int) → (roundStarts L lf os senv ms mes sts h dflt nid q).Keeps fun X r =>
      ∀ M (reqss : PerMachine (fun _ => List (Requester T × RequestV T v.event)) ms),
        StartsRel X M L true ms sts reqss →
        (∀ x ∈ reqss.toList.flatten, x.2.Reach P) → (∀ x ∈ reqss.toList.flatten, ShapedFrom lf.shapes ds x.1 x.2) →
        ∀ n0 q0 : Nat, X.den M nid.id = .int n0 → X.den M q.id = .int q0 → RoundAt X M lf ds r reqss.toList.flatten n0 q0
  | [], .nil, .nil, _, _, _, _, _ => by
    rw [roundStarts]
    refine .bind (G.int_keeps 0) fun _ z hz X hX M reqss _ _ _ n0 q0 _ _ => ?_
    cases reqss
    exact ⟨hz X hX M, newsAt_nil, hz X hX M, ownRel_nil q0⟩
  | m :: ms, .cons me mes, .cons ws sts, _, h, dflt, nid, q => by
    rw [roundStarts]
    refine .bind (startNews_keeps hP hshs senv rfl me _ _ (NB := fun _ _ i => i = nid.id)
      fun _ _ _ _ => rfl) fun h1 ps hps => ?_
    refine .bind (startOwns_keeps senv.requests senv.hE me _ (NQ := fun _ _ i => i = q.id)
      fun _ _ _ _ => rfl) fun h2 os' hos => ?_
    refine .bind (startCounts_keeps senv.requests senv.hE false me _) fun h3 cR hcR => .bind (G.sumT_keeps _) fun h4 rc hrc => ?_
    refine .bind (ownCount_keeps senv.requests senv.hE me _) fun h5 oc hoc => ?_
    refine .bind (G.add_keeps _ _) fun h6 n1 hn1 => .bind (G.add_keeps _ _) fun h7 q1 hq1 => ?_
    refine .bind (roundStarts_keeps hP hshs os senv ms mes sts _ _ _ _) fun h8 R hR => ?_
    refine .bind (G.add_keeps _ _) fun h9 k hk => .bind (G.add_keeps _ _) fun h10 ko hko X hX => ?_
    intro M reqss hst hreach hshaped n0 q0 hn0 hq0
    have x10 := (Grown.le _).trans hX
    have x9 := h10.trans x10
    have x8 := h9.trans x9
    have x7 := h8.trans x8
    have x6 := h7.trans x7
    have x5 := h6.trans x6
    have x4 := h5.trans x5
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    cases reqss with
    | cons reqs reqss =>
    obtain ⟨⟨α, κ, F, E, items, sv, hS, hE, hEp, -, hone, rfl⟩, hrest⟩ := hst
    rw [PerMachine.toList_cons, List.flatten_cons] at hreach hshaped ⊢
    have hsent : ∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x := by
      intro a ha x hx
      have hmem : (Requester.machine m.name ⟨m.key, κ a⟩, x) ∈ items.flatMap (sentList m κ F) :=
        List.mem_flatMap.2 ⟨a, hEp.mem_iff.1 ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩
      exact ⟨hreach _ (List.mem_append_left _ hmem), hshaped _ (List.mem_append_left _ hmem)⟩
    have hN := newsAt_perm (hps X (h2.trans x2) M κ F (fun _ => n0) sv E hS hE hsent fun _ _ _ _ _ _ h => h ▸ hn0)
      (once_perm _ hEp ((hone rfl).imp fun h => h.imp (fun h => by simp [Step.externalRequests, h])
        (fun h => by simp [Step.externalRequests, h])) n0)
    have hO := ownAt_perm (hos X x2 M κ F (fun _ => q0) sv E hS hE fun _ _ _ _ _ _ h => h ▸ hq0)
      (once_perm _ hEp ((hone rfl).imp fun h => h.imp (fun h => by simp [Step.queuedOf, h])
        (fun h => by simp [Step.queuedOf, h])) q0)
    rw [← externalRequests_flatMap] at hN
    rw [← queuedOf_flatMap] at hO
    have hlen := sent_lengths m κ F hEp
    have hrc' : X.den M rc.id = .int (Step.externalRequests (items.flatMap (sentList m κ F))).length := by
      rw [hrc X x4 M, ← hlen.1, count_sum m κ F _ ws cR.val sv E hS hE (hcR X x3 M κ F)]
    have hoc' : X.den M oc.id = .int (Step.queuedOf (items.flatMap (sentList m κ F))).length := by
      rw [← hlen.2]; exact hoc X x5 M κ F E sv hS hE
    obtain ⟨hk', hnews2, hko', hown2⟩ := hR X x8 M reqss hrest (fun x h => hreach x (List.mem_append_right _ h))
      (fun x h => hshaped x (List.mem_append_right _ h)) (n0 + (Step.externalRequests (items.flatMap (sentList m κ F))).length)
      (q0 + (Step.queuedOf (items.flatMap (sentList m κ F))).length)
      ((hn1 X x6 M).trans (by rw [TmIn.lift_id, TmIn.lift_id, hn0, hrc']; simp [Val.toInt]))
      ((hq1 X x7 M).trans (by rw [TmIn.lift_id, TmIn.lift_id, hq0, hoc']; simp [Val.toInt]))
    unfold RoundAt
    rw [externalRequests_append, queuedOf_append, List.length_append, List.length_append]
    refine ⟨(hk X x9 M).trans ?_, newsRel_append hN hnews2, (hko X x10 M).trans ?_, ownRel_append hO hown2⟩
    · rw [TmIn.lift_id, hrc', hk']; simp [Val.toInt]
    · rw [TmIn.lift_id, TmIn.lift_id, hoc', hko']; simp [Val.toInt]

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

/-- Every machine's firing is in `u`. -/
def FireOutsValid {ms : List (MachineV T d e)} (u : TermTable) (x : PerMachine (FireOut L) ms) : Prop :=
  ∀ p ∈ x.toSigma, p.2.Valid u

instance {ms : List (MachineV T d e)} : Stays (FireOutsValid L (ms := ms)) := ⟨fun h hle p hp => Stays.le (h p hp) hle⟩

/-- The machine and key of the timer a clock step fires, if it fires one, in `t`. -/
def ClockKeyValid (ms : List (MachineV T d e)) (t : TermTable) (k : (j : Fin ms.length) × Tm (L.sort (ms.get j).key)) :
    Prop := k.2.Valid t

instance {ms : List (MachineV T d e)} : Stays (ClockKeyValid L ms) := ⟨fun h hle => Tm.Valid.le h hle⟩

abbrev ClockKeyIn (ms : List (MachineV T d e)) := In (OptIn (ClockKeyValid L ms))

variable {L}

theorem splitTerm_valid {m : MachineV T d e} {ms : List (MachineV T d e)} {X : TermTable} :
    {tm : Option ((j : Fin (m :: ms).length) × Tm (L.sort ((m :: ms).get j).key))} → OptIn (ClockKeyValid L _) X tm →
    OptIn (@Tm.Valid (L.sort m.key)) X (splitTerm tm).1 ∧ OptIn (ClockKeyValid L ms) X (splitTerm tm).2
  | none, _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | some ⟨⟨0, _⟩, k⟩, h => ⟨fun kt hk => by cases hk; exact h _ rfl, fun _ h => (nomatch h)⟩
  | some ⟨⟨_ + 1, _⟩, k⟩, h => ⟨fun _ h => (nomatch h), fun k' hk => by cases hk; exact h _ rfl⟩

/-- The machines' timer firings and their condition. -/
def encodeFires {X0 : TermTable} : (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) →
    (∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → X0.Le t → In (TimersValid (L := L) (ms := ms)) t →
    ClockKeyIn L ms t → TmIn t (L.sort d) → TmIn t .int →
    Grown t fun u => In (FireOutsValid L (ms := ms)) u × TmIn u .bool
  | [], .nil, _, _, _, _, _, _, _ => (G.lit true).bind fun _ c => .pure (⟨.nil, fun _ h => nomatch h⟩, c)
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons St tmss, hv⟩, tm, data, now =>
    have hm := hme ⟨m, me⟩ List.mem_cons_self
    have hk := splitTerm_valid tm.valid
    (encodeFire hm hm.1.1.2.2 h0 ⟨St, hv ⟨m, St⟩ List.mem_cons_self⟩ ⟨_, hk.1⟩ data now).bind fun h1 a =>
    (encodeFires ms mes (fun p hp => hme p (List.mem_cons_of_mem _ hp)) (h0.trans h1)
      ⟨tmss, fun p hp => Stays.le (hv p (List.mem_cons_of_mem _ hp)) h1⟩ ⟨_, Stays.le (V := OptIn (ClockKeyValid L ms)) hk.2 h1⟩
      (data.lift h1) (now.lift h1)).bind fun h2 as =>
    (G.andT (a.2.lift h2) as.2).bind fun h3 cc =>
    (G.andT ⟨me.code.entry.fits.id, hm.1.1.2.2.1.2.1.le (h0.trans (h1.trans (h2.trans h3)))⟩ cc).bind fun h4 c =>
    .pure (⟨.cons a.1.val as.1.val, List.forall_mem_cons.2 ⟨Stays.le (V := FireOut.Valid) a.1.valid (h2.trans (h3.trans h4)),
      Stays.le (V := FireOutsValid L) as.1.valid (h3.trans h4)⟩⟩, c)

/-- Whether the timer the step fires, if it fires one, is due. -/
def foundT : (ms : List (MachineV T d e)) → {t : TermTable} → In (FireOutsValid L (ms := ms)) t →
    Option ((j : Fin ms.length) × Tm (L.sort (ms.get j).key)) → Grown t (TmIn · .bool)
  | [], _, _, _ => G.lit true
  | _ :: ms, _, ⟨.cons o os, h⟩, tm =>
    have hs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    match (splitTerm tm).1 with
    | none => foundT ms ⟨os, hs⟩ (splitTerm tm).2
    | some _ => (foundT ms ⟨os, hs⟩ (splitTerm tm).2).bind fun h1 f =>
      G.and ⟨o.hit.id, (h ⟨_, o⟩ List.mem_cons_self).2.1.le h1⟩ f

variable (L)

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
abbrev ClockIn (v : ServiceV T) (lf : LayoutFacts v) := In (α := ClockOut L v lf) ClockOut.Valid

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

theorem foundT_keeps {d e : Ty} : (ms : List (MachineV T d e)) → {t : TermTable} →
    (os : In (FireOutsValid L (ms := ms)) t) → (tm : Option ((j : Fin ms.length) × Tm (L.sort (ms.get j).key))) →
    (foundT ms os tm).Keeps fun X f => ∀ M, X.den M f.id = .bool (foundB X M ms os.val tm)
  | [], _, ⟨.nil, _⟩, _ => G.lit_keeps true
  | _ :: ms, _, ⟨.cons o os, h⟩, tm => by
    simp only [foundT, foundB]
    rcases (splitTerm tm).1 with _ | k
    · exact (foundT_keeps ms ⟨os, _⟩ _).mono fun X _ h M => by rw [h M]; rfl
    · refine .bind (foundT_keeps ms ⟨os, _⟩ _) fun h1 f hf => (G.and_keeps _ _).mono fun X hX hr M => ?_
      rw [hr M, hf X ((Grown.le _).trans hX) M]
      rfl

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
theorem encodeFires_keeps {X0 : TermTable} : (ms : List (MachineV T v.data v.event)) →
    (mes : PerMachine (MachineEnv L) ms) → (hme : ∀ p ∈ mes.toSigma, p.2.Ok X0) → (∀ m ∈ ms, m.key.comparable T = true) →
    {t : TermTable} → (h0 : X0.Le t) → (tmss : In (TimersValid (L := L) (ms := ms)) t) → (tm : ClockKeyIn L ms t) →
    (data : TmIn t (L.sort v.data)) → (now : TmIn t .int) →
    (encodeFires ms mes hme h0 tmss tm data now).Keeps fun X r =>
      ∀ M (dat : v.data.den0 T) (tnow : Int) (xs : PerMachine (fun m => Tm (L.sort m.table)) ms)
        (sms : Step.Machines ms) (t : Option (TimerAt ms)),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        MachinesRel X M L ms xs sms → TimersRel X M L dat ms mes xs tmss.val → TimerDen X M L ms tm.val t →
        (X.Holds M r.2.tm ↔ firesFit L.count dat tnow t sms) ∧
        (X.Holds M r.2.tm → match Step.fireOpt dat tnow t sms with
          | none => foundB X M ms r.1.val tm.val = false
          | some (sms', reqs) => foundB X M ms r.1.val tm.val = true ∧ MachinesRel X M L ms (r.1.val.map (·.table)) sms' ∧
              ∃ reqss, StartsRel X M L true ms (r.1.val.map (·.starts)) reqss ∧ reqss.toList.flatten = reqs)
  | [], .nil, _, _, _, _, ⟨.nil, _⟩, ⟨none, _⟩, _, _ => by
    unfold encodeFires
    refine .bind (G.lit_holds true) fun _ c hc X hX => ?_
    intro M dat tnow xs sms t _ _ _ _ htm
    cases sms
    cases t with
    | none => exact ⟨(hc X hX M).trans (by simp [firesFit]), fun _ => ⟨rfl, trivial, .nil, trivial, rfl⟩⟩
    | some t => exact htm.elim
  | [], _, _, _, _, _, _, ⟨some k, _⟩, _, _ => k.1.elim0
  | m :: ms, .cons me mes, hme, hord, _, h0, ⟨.cons St tmss, hv⟩, ⟨tm, htv⟩, data, now => by
    have ho := hord m (by simp)
    unfold encodeFires
    refine .bind (encodeFire_keeps ho _ _ _ _ _ _ _) fun h1 a ha => ?_
    refine .bind (encodeFires_keeps ms mes _ (fun m' hm => hord m' (by simp [hm])) _ _ _ _ _) fun h2 as has => ?_
    refine .bind (G.andT_holds _ _) fun h3 cc hcc => ?_
    refine .bind (G.andT_holds _ _) fun h4 c' hc' X hX => ?_
    have x3 := h4.trans hX
    have x2 := h3.trans x3
    have x1 := h2.trans x2
    have hfxX := (hme ⟨m, me⟩ List.mem_cons_self).1.1.2.2.le (h0.trans (h1.trans x1))
    have hsem1 := ha X x1
    have hsem2 := has X x2
    obtain ⟨⟨o, hov⟩, c⟩ := a
    obtain ⟨⟨os, hosv⟩, cs⟩ := as
    intro M dat tnow xs sms t hdat hnow hms hT htm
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
    have ec : X.Holds M c'.tm ↔ (m.entry.toClosure.fits L.count).1 ∧ X.Holds M c.tm ∧ X.Holds M cs.tm :=
      (hc' X hX M).trans (and_congr (hfxX.2 M).1 (hcc X x3 M))
    dsimp only [Grown.pure]
    simp only [firesFit, foundB]
    rw [Step.fireOpt_cons]
    dsimp only at hsem1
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
def encodeClock {v : ServiceV T} [Runnable v] {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (live : Option (List SiteId)) {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (time : TmIn t .int)
    (tm : Option ((j : Fin v.machines.length) × TmIn t (L.sort (v.machines.get j).key))) :
    Grown t (fun u => ClockIn L v lf u × TmIn u .bool) :=
  let tm0 : ClockKeyIn L v.machines t := ⟨tm.map fun k => ⟨k.1, k.2.tm⟩, fun k hk => by
    obtain ⟨k', -, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact k'.2.valid⟩
  (timersAll v.machines senv.machines senv.ok.machines h0 ⟨S.val.machines, S.valid.2.2.2.2.2⟩
    ⟨S.val.data.id, S.valid.1⟩).bind fun h1 r0 =>
  (lateAll v.machines r0.1 (time.lift h1)).bind fun h2 lt =>
  have l02 := h1.trans h2
  (encodeFires v.machines senv.machines senv.ok.machines (h0.trans l02) (r0.1.lift h2) (tm0.lift l02)
    ⟨S.val.data.id, S.valid.1.le l02⟩ (time.lift l02)).bind fun h3 rf =>
  (G.int 0).bind fun h4 z =>
  have l04 := h1.trans (h2.trans (h3.trans h4))
  (roundStarts L lf senv.owners senv.toStepEnv v.machines senv.machines (rf.1.val.map (·.starts))
    (fun p hp => by
      rw [PerMachine.toSigma_map] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (rf.1.valid q hq).2.2.le h4)
    ⟨senv.pdflt.id, senv.ok.pdflt.le (h0.trans l04)⟩ ⟨S.val.nextId.id, S.valid.2.2.2.1.le l04⟩ z).bind fun h5 R =>
  (foundT v.machines (rf.1.lift (h4.trans h5)) tm0.val).bind fun h6 fd =>
  (G.add ⟨S.val.nextId.id, S.valid.2.2.2.1.le (l04.trans (h5.trans h6))⟩
    (R.newsCount.lift h6)).bind fun h7 nid =>
  have l07 := l04.trans (h5.trans (h6.trans h7))
  have l37 := h4.trans (h5.trans (h6.trans h7))
  (encodeFinish L senv live (h0.trans l07) (time.lift l07) ⟨S.val.fresh.id, S.valid.2.2.1.le l07⟩
    ⟨S.val.pending.id, S.valid.2.2.2.2.1.le l07⟩
    ⟨⟨S.val.data, rf.1.val.map (·.table), nid.tm, R.news.val, R.owns.val, R.ownsCount.tm, []⟩,
    ⟨S.valid.1.le l07, fun p hp => by
      rw [PerMachine.toSigma_map] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (rf.1.valid q hq).1.le l37, nid.valid, R.news.valid.le (h6.trans h7), R.owns.valid.le (h6.trans h7),
      R.ownsCount.valid.le (h6.trans h7), slotsValid_nil⟩⟩).bind fun h8 fr =>
  (timelyT ⟨S.val.now.id, S.valid.2.1.le (l07.trans h8)⟩ (time.lift (l07.trans h8))
    (lt.lift (h3.trans (l37.trans h8)))).bind fun h9 tl =>
  (G.lit true).bind fun h10 u =>
  (G.ite (fd.lift (h7.trans (h8.trans (h9.trans h10)))) (fr.2.lift (h9.trans h10)) u).bind fun h11 ci =>
  have l7_11 := h8.trans (h9.trans (h10.trans h11))
  (G.andT (rf.2.lift (l37.trans l7_11)) ci).bind fun h12 c2 =>
  (G.andT (r0.2.lift (h2.trans (h3.trans (l37.trans (l7_11.trans h12))))) c2).bind fun h13 cond =>
  have l9_13 := h10.trans (h11.trans (h12.trans h13))
  .pure (⟨⟨tl.tm, fd.tm, fr.1.val⟩, tl.valid.le l9_13, fd.valid.le (h7.trans (h8.trans (h9.trans l9_13))), fr.1.valid.le (h9.trans l9_13)⟩, cond)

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

theorem encodeClock_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (time : TmIn t .int)
    (tm : Option ((j : Fin v.machines.length) × TmIn t (L.sort (v.machines.get j).key))) :
    (encodeClock L senv live h0 S time tm).Keeps fun X r =>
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
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  unfold encodeClock
  refine Grown.Keeps.bind (timersAll_keeps _ _ _ _ _ _) fun {t1} h1 r0 hr0 => ?_
  refine Grown.Keeps.bind (lateAll_keeps _ senv.machines S.val.machines _ _) fun {t2} h2 lt hlt => ?_
  refine Grown.Keeps.bind (encodeFires_keeps _ _ _ (fun m hm => chk.keyComparable m hm) _ _ _ _ _) fun {t3} h3 rf hrf => ?_
  refine Grown.Keeps.bind (G.int_keeps _) fun {t4} h4 z hz => ?_
  refine Grown.Keeps.bind (roundStarts_keeps chk.sites hshs _ _ _ _ _ _ _ _ _) fun {t5} h5 R hRS => ?_
  refine Grown.Keeps.bind (foundT_keeps _ _ _) fun {t6} h6 fd hfd => ?_
  refine Grown.Keeps.bind (G.add_keeps _ _) fun {t7} h7 nid hnid => ?_
  refine Grown.Keeps.bind (encodeFinish_keeps chk _ J hJl hJr _ _ _ _ _) fun {t8} h8 fr hfr => ?_
  refine Grown.Keeps.bind (timelyT_keeps (v := v) _ _ _) fun {t9} h9 tl htl => ?_
  refine Grown.Keeps.bind (G.lit_keeps _) fun {t10} h10 u hu => ?_
  refine Grown.Keeps.bind (G.ite_keeps _ _ _) fun {t11} h11 ci hci => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t12} h12 c2 hc2 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t13} h13 cond hcond => fun X hX => ?_
  dsimp only [Grown.pure]
  obtain ⟨⟨tmss, r0h⟩, ct⟩ := r0
  obtain ⟨⟨os, rfh⟩, cf⟩ := rf
  obtain ⟨news, n, owns, no⟩ := R
  obtain ⟨⟨fo, hfoV⟩, cfin⟩ := fr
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
  have hTs := hr0 X x1
  have hLs := hlt X x2
  have hFs := hrf X x3
  have hRSs := hRS X x5
  have hfds : ∀ M, X.den M fd.id = .bool (foundB X M v.machines os (tm.map fun k => ⟨k.1, k.2.tm⟩)) := hfd X x6
  obtain ⟨-, hfins⟩ := hfr X x8
  have htls := htl X x9
  have hz0 : X.den M z.id = .int ((0 : Nat) : Int) := hz X x4 M
  have ET := hTs M s.data s.machines hR.data hR.machines
  have hinv0 : Step.PendingInv P ({ s with now := t } : State v) := hinv.congr rfl
  have parts : X.Holds M ct.tm → X.Holds M cf.tm →
      match Step.fire { s with now := t } tr with
      | none => foundB X M v.machines os (tm.map fun k => ⟨k.1, k.2.tm⟩) = false
      | some (s', reqs) => foundB X M v.machines os (tm.map fun k => ⟨k.1, k.2.tm⟩) = true ∧
          (∀ hok, AccRel X M L lf { state := { s with now := t } } ⟨S.val.data, os.map (·.table), nid.tm, news.val, owns.val, no.tm, []⟩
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
        rw [hnid X x7 M, TmIn.lift_id]; erw [hR.nextId, hcnt]; simp [Val.toInt]
      have hq : X.den M no.id = .int ((0 + (Step.queuedOf reqs).length : Nat) : Int) := by rw [hcntO]; simp
      exact ⟨hfb, fun hok => fired_done (lf := lf) s t rfl hR.data hR.fresh hrel hn' hnews hq hown hok, hinv', hreach,
        hfrom⟩
  have fin : ∀ s' reqs hok, Step.fire { s with now := t } tr = some (s', reqs) → Step.PendingInv P s' →
      Step.RequestsReach P reqs → Step.RequestsFrom v reqs →
      AccRel X M L lf { state := { s with now := t } } ⟨S.val.data, os.map (·.table), nid.tm, news.val, owns.val, no.tm, []⟩ S.val.fresh 0
        (.ok (Step.start { state := s' } reqs hok)) →
      (X.Holds M cfin.tm ↔ finishFits L.count L.written (Step.start { state := s' } reqs hok)) ∧
      (X.Holds M cfin.tm → Finished X M L lf fo s { state := { s with now := t } }
        (Step.finish s (Step.start { state := s' } reqs hok))) :=
    fun s' reqs hok hfire hinv' hreach hfrom hdone =>
      hfins M hfA hfI hcfx s { state := { s with now := t } } _ rfl htime hR.pending hdone
        (Step.start_inv chk.sites chk.reach { state := s' } reqs hok hinv' hreach hfrom)
        (Step.start_queue { state := s' } reqs hok (by simp [Step.QueueOk]) hreach) (hJ s' reqs hok hfire)
  have ec : X.Holds M cond.tm ↔ X.Holds M ct.tm ∧ X.Holds M cf.tm ∧ X.Holds M ci.tm :=
    (hcond X hX M).trans (and_congr Iff.rfl (hc2 X x12 M))
  have eci : X.Holds M ci.tm ↔ (foundB X M v.machines os (tm.map fun k => ⟨k.1, k.2.tm⟩) = true → X.Holds M cfin.tm) := by
    show (X.den M ci.id).toBool = true ↔ _
    have h : X.den M ci.id = if (X.den M fd.id).toBool then X.den M cfin.id else X.den M u.id := hci X x11 M
    rw [h, hfds M, hu X x10 M]
    cases foundB X M v.machines os (tm.map fun k => ⟨k.1, k.2.tm⟩) <;> simp [Val.toBool, TermTable.Holds, TmIn.tm]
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
      have hf : (X.den M tl.tm.id).toBool = false := by
        cases h : (X.den M tl.tm.id).toBool
        · rfl
        · exact absurd (hT.1 h) htl
      simp only [hf, Bool.false_eq_true, ite_false, Step.tick_late tr (Bool.eq_false_iff.2 htl),
        Step.Begun.finish_done, Step.haltState]
    simp only [show (X.den M tl.tm.id).toBool = true from hT.2 htl, ite_true]
    have hm := parts hct hcf
    rw [show X.den M fd.tm.id = _ from hfds M]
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
