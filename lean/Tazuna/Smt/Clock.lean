import Tazuna.Smt.Fire
import Tazuna.Smt.Finish

/-! A clock line's step. Time moves to the line's time, then the one timer the line names fires: every slot's timer is
read off its state and the records (`timersAll`), and each machine's part (`encodeFire`) fires the slot whose key the
line names where the line names that machine and the timer is due. Keys are distinct, so at most one slot fires, and
its effects take the step's next ids in list order (`roundStarts`). A line that moves time past a waiting
timer's deadline plus its machine's firing bound is refused (`timelyT`, from the slots `lateAll` finds past their
bound), and so is a line that names a timer no slot holds due (`foundT`).

The condition fails only where a function the step would apply outgrows a slot count. It asks for each machine's
`due` and `effect` sources, for `due` at every instance, for `effect` where an instance fires, and the step's end
asks what `finishFits` says. It asks the firing's parts of a line that is not timely too, which the step refuses: a
slot count that only such a line outgrows makes a line within the bounds where it could be proved, never wrong. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-! Due timers. -/

/-- The deadline of an instance's timer at the records where it is due at `now`. -/
def dueOf {r e : Ty} {m : MachineV r e} (recs : r.den0) (now : Int) (i : Step.Instance m) : Option Int :=
  (Step.timerOf recs i).bind fun (d, _) => if d ≤ now then some d else none

/-- Per slot of a table with its timer term, whether it holds a timer due at `now`. -/
def dueSlots {L : Layout} {r e : Ty} {m : MachineV r e} (O : Found L (Ty.option (Ty.timer m.state))) (dtm : Nat)
    (St : List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) (now : TTerm .int) : List (TTerm .bool) :=
  St.map fun (⟨f, _, _⟩, tm) => .and f (dueT O.d dtm (O.view tm) now)

section
variable {M : Model}

/-- A slot's due term denotes whether the option `o` holds a deadline. -/
def DueRel (M : Model) (t : TTerm .bool) (o : Option Int) : Prop := t.raw.denote M = .bool o.isSome

theorem anyDue_den : {ts : List (TTerm .bool)} → {os : List (Option Int)} → Forall2 (DueRel M) ts os →
    (anyT ts).raw.denote M = .bool !(os.filterMap id).isEmpty
  | [], [], _ => rfl
  | u :: ts, o :: os, ⟨hu, hs⟩ => by
    have h := anyDue_den hs
    show Val.bool ((u.raw.denote M).toBool || ((anyT ts).raw.denote M).toBool) = _
    rw [hu, h]
    cases o <;> simp [Val.toBool]

end

section
variable {L : Layout} {M : Model} {r e : Ty}

/-- The due terms of a table's slots denote, slot by slot, the due deadlines of the instances they hold. -/
theorem dueSlots_rel (m : MachineV r e) (O : Found L (Ty.option (Ty.timer m.state))) {dtm n2 : Nat}
    (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (recs : r.den0) {now : TTerm .int} {tnow : Int} (hnow : now.raw.denote M = .int tnow) :
    {St : List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))} → {sv : List (Bool × List Val)} → {ys : List (m.key.den × m.state.den)} →
    SlotsDen M (St.map (·.1.slot)) sv → (∀ p ∈ St, TimerOk M L m recs p.1 p.2) →
    Holds2 (ETab L m.key m.state) ys sv →
    ∃ os, Forall2 (DueRel M) (dueSlots O dtm St now) os ∧
      os.filterMap id = (ys.map (instOfD m)).filterMap (dueOf recs tnow)
  | [], [], ys, _, _, hy => by
    cases ys with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons _ _ => exact hy.elim
  | (⟨f, tk, te⟩, tm) :: St, (b, vs) :: sv, ys, ⟨hf, hx, hS⟩, hT, hy => by
    have hand : ∀ a c : Term, (Term.and a c).denote M = .bool ((a.denote M).toBool && (c.denote M).toBool) :=
      fun _ _ => rfl
    have hT' : ∀ p ∈ St, TimerOk M L m recs p.1 p.2 := fun p hp => hT p (by simp [hp])
    cases b with
    | false =>
      obtain ⟨os, h1', h2'⟩ := dueSlots_rel m O h2 recs hnow hS hT' (by simpa [Holds2, occupied] using hy)
      refine ⟨none :: os, ⟨?_, h1'⟩, by simpa using h2'⟩
      show (Term.and f.raw _).denote M = _
      rw [hand, hf]; rfl
    | true =>
      match ys, hy with
      | y :: ys, ⟨hey, hy⟩ =>
        obtain ⟨os, h1', h2'⟩ := dueSlots_rel m O h2 recs hnow hS hT' hy
        have ht := hT (⟨f, tk, te⟩, tm) (by simp) hf y (hx ▸ hey)
        obtain ⟨his, hdl⟩ := timer_view m O.h h2 _ ht
        refine ⟨dueOf recs tnow (instOfD m y) :: os, ⟨?_, h1'⟩, ?_⟩
        · show (Term.and f.raw (Term.and (.is O.d 0 (O.view tm _).raw) (.le (.sel dtm 0 0 (.sel O.d 0 0 (O.view tm _).raw)) now.raw))).denote M = _
          erw [Found.raw_view]
          rw [hand, hand, hf, his]
          unfold dueOf Step.timerOf MachineV.timerAt
          cases htm : Step.timerVal (m.timerFn (.inl (recs, (instOfD m y).key, (instOfD m y).state, ()), ())) with
          | none => simp [Val.toBool]
          | some p =>
            obtain ⟨dl, tg⟩ := p
            have hX := (hdl dl tg htm).1
            generalize Term.sel dtm 0 0 (Term.sel O.d 0 0 tm.raw) = X at hX ⊢
            simp only [Term.denote, hX, hnow, Val.toBool, Val.toInt, Option.isSome_some, Bool.true_and, Option.bind_some]
            by_cases hle : dl ≤ tnow <;> simp [hle]
        · simp only [List.filterMap_cons, id, List.map_cons, h2']
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

end

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- Every machine's slots with their timers at the records, machines in order, and the condition that each machine's
`due` fits (its source, and at every instance). -/
def timersAll : (ms : List (MachineV r e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => TTerm (L.sort m.table)) ms →
    (records : TTerm (L.sort r)) → Except EncodeGap (PerMachine (fun m => List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) ms × TTerm .bool)
  | [], .nil, .nil, _ => pure (.nil, tt)
  | m :: ms, .cons me mes, .cons x xs, records => do
    let (tc, c0) ← m.timerCode L
    let (tms, c) ← encodeTimers L m me tc x records
    let (rest, cs) ← timersAll ms mes xs records
    pure (.cons tms rest, andT c0 (andT c cs))

/-- The slots a clock line to `time` would pass the firing bound of, machines in order (`Step.lates`): of each
machine that fires at most `b` late, the slots due at `time - (b + 1)`; a machine with no bound has none. -/
def lateAll : (ms : List (MachineV r e)) → PerMachine (MachineEnv L) ms →
    PerMachine (fun m => List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) ms → TTerm .int → List (TTerm .bool)
  | [], .nil, .nil, _ => []
  | m :: ms, .cons me mes, .cons St tmss, time => match m.bound with
    | none => lateAll ms mes tmss time
    | some b => dueSlots me.timerOption me.timer.d St (.sub time (.int (b + 1))) ++ lateAll ms mes tmss time

/-- Whether a clock line from `now` to `time` is timely (`Step.timely`), from the slots it would pass the firing bound
of (`lateAll`): it keeps the time, or passes none. -/
def timelyT (now time : TTerm .int) (lates : List (TTerm .bool)) : TTerm .bool := .or (.eq time now) (.not (anyT lates))

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- Every machine's timed slots are its table's slots, each with a timer term that denotes the timer its instance, if
any, waits for. -/
def TimersRel (M : Model) (L : Layout) {r e : Ty} (recs : r.den0) : (ms : List (MachineV r e)) →
    PerMachine (MachineEnv L) ms → PerMachine (fun m => TTerm (L.sort m.table)) ms → PerMachine (fun m => List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) ms →
      Prop
  | [], .nil, .nil, .nil => True
  | m :: ms, .cons me mes, .cons x xs, .cons St tmss =>
    (St.map (·.1) = instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x ∧ ∀ p ∈ St, TimerOk M L m recs p.1 p.2) ∧
      TimersRel M L recs ms mes xs tmss

/-- Whether every machine's `due` fits: its source, and at every instance at the records. -/
def timersFit (S : Ty → Nat) {r e : Ty} (recs : r.den0) : {ms : List (MachineV r e)} → Step.Machines ms → Prop
  | _, .nil => True
  | m :: _, .cons insts rest => m.timerFits S ∧
      (∀ i ∈ insts.1, m.timerAppFits S (.inl (recs, i.key, i.state, ()))) ∧ timersFit S recs rest

/-- Every machine's timers: the condition holds exactly when every `due` fits (`timersFit`), and wherever it holds
the timer terms denote the instances' timers. -/
theorem timersAll_encode (recs : v.records.den0) {records : TTerm (L.sort v.records)}
    (hrec : RelV L v.records (Ty.up _ v.records_data recs) (records.raw.denote M)) :
    (ms : List (MachineV v.records v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => TTerm (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    MachinesRel M L T ms xs sms → {tmss : PerMachine (fun m => List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) ms} → {c : TTerm .bool} →
    timersAll L ms mes xs records = .ok (tmss, c) →
    (Holds M c ↔ timersFit L.count recs sms) ∧ (Holds M c → TimersRel M L recs ms mes xs tmss)
  | [], .nil, .nil, .nil, _, tmss, c, henc => by
    simp only [timersAll, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    exact ⟨by simp [timersFit, holds_tt], fun _ => trivial⟩
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, tmss, c, henc => by
    obtain ⟨⟨tc, c0⟩, h1, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨tms, c1⟩, h2, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, c2⟩, h3, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    subst hsm
    have hrec' : RelV L v.records (Ty.up _ m.records_data recs) (records.raw.denote M) := hrec
    have e0 := m.timerCode_exact (M := M) h1
    have ih := timersAll_encode recs hrec ms mes xs sms hrest h3
    refine ⟨?_, fun hc => ?_⟩
    · simp only [timersFit]
      rw [holds_andT, holds_andT, e0, ih.1]
      constructor
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (timers_encode (T := T) m h1 (e0.2 p0) recs hrec' tbl htbl h2).1.1 p1, p2⟩
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (timers_encode (T := T) m h1 (e0.2 p0) recs hrec' tbl htbl h2).1.2 p1, p2⟩
    · obtain ⟨hc0, hc1, hc2⟩ : Holds M c0 ∧ Holds M c1 ∧ Holds M c2 := by
        rw [holds_andT, holds_andT] at hc; exact hc
      exact ⟨(timers_encode (T := T) m h1 hc0 recs hrec' tbl htbl h2).2 hc1, ih.2 hc2⟩

/-- The late terms of every machine's table denote the deadlines a clock line to `time` would pass the firing bound
of, in some order (`Step.lates`). -/
theorem lateAll_rel (recs : v.records.den0) {time : TTerm .int} {t : Int} (htime : time.raw.denote M = .int t) :
    (ms : List (MachineV v.records v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => TTerm (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    MachinesRel M L T ms xs sms → {tmss : PerMachine (fun m => List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) ms} → TimersRel M L recs ms mes xs tmss →
    ∃ os, Forall2 (DueRel M) (lateAll L ms mes tmss time) os ∧ (os.filterMap id).Perm (Step.lates recs sms.toSigma t)
  | [], .nil, .nil, .nil, _, .nil, _ => ⟨[], trivial, by simp [Step.lates]⟩
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, .cons tms tmss, ⟨ht, htr⟩ => by
    have hsig : (PerMachine.cons insts sms : Step.Machines (m :: ms)).toSigma = ⟨m, insts⟩ :: sms.toSigma := rfl
    cases hfir : m.bound with
    | none =>
      obtain ⟨os, hf, he⟩ := lateAll_rel recs htime ms mes xs sms hrest htr
      refine ⟨os, by simpa only [lateAll, hfir] using hf, ?_⟩
      simp only [hsig, Step.lates, List.flatMap_cons, hfir, List.nil_append]
      exact he
    | some b =>
    simp only [lateAll, hfir]
    have hnow : (TTerm.sub time (.int (b + 1))).raw.denote M = .int (t - (b + 1)) := by
      simp [Term.denote, htime, Val.toInt]
    subst hsm
    have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_data tbl) x := htbl
    obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
    erw [← instSlotsOf_slot] at hS
    have hzs : tms.map (·.1.slot) = (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x).map InstSlot.slot := by
      rw [← show tms.map (·.1) = instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x from ht.1, List.map_map]; rfl
    rw [← hzs] at hS
    have hperm : (ys.map (instOfD m)).Perm (instancesOf T m tbl) := instancesOf_perm m tbl hp
    obtain ⟨os1, hf1, he1⟩ := dueSlots_rel m me.timerOption me.timer.h recs hnow hS ht.2 hh
    obtain ⟨os2, hf2, he2⟩ := lateAll_rel recs htime ms mes xs sms hrest htr
    refine ⟨os1 ++ os2, forall2_append hf1 hf2, ?_⟩
    rw [List.filterMap_append, he1]
    simp only [hsig, Step.lates, List.flatMap_cons, hfir]
    exact (hperm.filterMap _).append he2

theorem timely_iff_lates (s : State v) (time : Int) :
    Step.timely s time = true ↔ time = s.now ∨ Step.lates s.records s.machines.toSigma time = [] := by
  by_cases hn : time = s.now
  · simp only [hn, true_or, iff_true, Step.timely, List.all_eq_true]
    rintro ⟨m, insts⟩ _
    cases m.bound with
    | none => rfl
    | some b =>
      simp only [List.all_eq_true]
      intro i _
      cases Step.timerOf s.records i with
      | none => rfl
      | some p => simp
  simp only [hn, false_or, Step.timely, Step.lates, List.all_eq_true, List.flatMap_eq_nil_iff]
  refine forall_congr' fun ⟨m, insts⟩ => imp_congr_right fun _ => ?_
  cases m.bound with
  | none => simp
  | some b =>
    simp only [List.all_eq_true, List.filterMap_eq_nil_iff]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    cases Step.timerOf s.records i with
    | none => simp
    | some p => obtain ⟨d, _⟩ := p; simp [hn]; omega

theorem holds_eq_of {a b : TTerm .int} {x y : Int} (ha : a.raw.denote M = .int x) (hb : b.raw.denote M = .int y) :
    Holds M (.eq a b) ↔ x = y := by
  show (Val.beq _ _ : Bool) = true ↔ _
  simp [ha, hb, Val.beq]

/-- The timely term holds exactly when the clock line is timely, where every `due` fits. -/
theorem timelyT_holds {shs : List (PendingShape v.event)} {S : SymState L v shs} {s : State v}
    (hR : StateRel M L T shs S s) {st : TTerm .int} {time : Int} (hst : st.raw.denote M = .int time)
    {mes : PerMachine (MachineEnv L) v.machines} {tmss : PerMachine (fun m => List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) v.machines} {ct : TTerm .bool}
    (h0 : timersAll L v.machines mes S.machines S.records = .ok (tmss, ct)) (hct : Holds M ct) :
    Holds M (timelyT S.now st (lateAll L v.machines mes tmss st)) ↔ Step.timely s time = true := by
  have ET := timersAll_encode (T := T) s.records hR.records v.machines mes S.machines s.machines hR.machines h0
  obtain ⟨os, hF, hP⟩ := lateAll_rel (T := T) s.records (time := st) hst v.machines mes S.machines s.machines hR.machines (ET.2 hct)
  have hhas := anyDue_den hF
  have hE : (os.filterMap id).isEmpty = (Step.lates s.records s.machines.toSigma time).isEmpty := by
    cases h1 : os.filterMap id <;> cases h2 : Step.lates s.records s.machines.toSigma time <;>
      simp_all [List.Perm.eq_nil]
  have hor : ∀ a c : TTerm .bool, Holds M (.or a c) ↔ Holds M a ∨ Holds M c := fun _ _ => by
    simp [Holds, TTerm.raw, Term.denote, Val.toBool]
  have hnot : ∀ a : TTerm .bool, Holds M (.not a) ↔ ¬ Holds M a := fun _ => by simp [Holds, TTerm.raw, Term.denote, Val.toBool]
  rw [timelyT, hor, hnot, timely_iff_lates, holds_eq_of hst hR.now]
  simp only [Holds, hhas, hE, Val.toBool, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, Decidable.not_not]

end

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- What a round's start slots start: the pending slots of the requests, machine by machine, with how many, and the
own slots of the own commands and queries they queue, with how many. -/
structure RoundStarts (L : Layout) {e : Ty} (shs : List (PendingShape e)) where
  news : List (PendingSlot L shs)
  newsCount : TTerm .int
  owns : List (OwnSlot L e)
  ownsCount : TTerm .int

/-- A round's start slots' requests and own commands and queries (`RoundStarts`), each machine's from the id `nid` and
the queue place `q` after the machines before it. A round fires at most one instance of a machine, so each of its
start slots' lists starts at the machine's first id and place. -/
def roundStarts (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (senv : StepEnv L shs) :
    (ms : List (MachineV r e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => List (StartSlot L m)) ms → (nid q : TTerm .int) →
    Except EncodeGap (RoundStarts L shs)
  | [], .nil, .nil, _, _ => pure ⟨[], .int 0, [], .int 0⟩
  | m :: ms, .cons me mes, .cons st sts, nid, q => do
    let js ← shapeIdxs shs ds ⟨[m.key], .machine m.name m.key⟩ (L.effectsOf e)
    let SO := startParts L senv me js (fun _ => nid) (fun _ => q) st
    let rest ← roundStarts shs ds senv ms mes sts (TTerm.share (.add nid (reqCount L me st)))
      (TTerm.share (.add q (ownCount L me st)))
    pure ⟨SO.1 ++ rest.news, .add (reqCount L me st) rest.newsCount, SO.2 ++ rest.owns,
      .add (ownCount L me st) rest.ownsCount⟩

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- `step_encode` for a round's start slots: where each machine fires at most one instance, the pending slots hold, where
flagged, the requests they start at the ids from `n0`, the own slots the own commands and queries at the places from
`q0`, and the count terms denote how many of each there are. -/
theorem roundStarts_rel {P : List AnySite} (hP : SitesUnique P) {shs : List (PendingShape v.event)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × ExternalDeclaredV)} (senv : StepEnv L shs) :
    (ms : List (MachineV v.records v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) →
    (effss : PerMachine (fun _ => List (Requester × EffectV v.event)) ms) → StartsRel M L T true ms sts effss →
    (∀ x ∈ effss.toList.flatten, x.2.Reach P) → (∀ x ∈ effss.toList.flatten, ShapedFrom shs ds x.1 x.2) →
    {nid q : TTerm .int} → {n0 q0 : Nat} → nid.raw.denote M = .int n0 → q.raw.denote M = .int q0 →
    {news : List (PendingSlot L shs)} → {cnt : TTerm .int} → {owns : List (OwnSlot L v.event)} → {ocnt : TTerm .int} →
    roundStarts L shs ds senv ms mes sts nid q = .ok ⟨news, cnt, owns, ocnt⟩ →
    cnt.raw.denote M = .int (Step.reqsOf effss.toList.flatten).length ∧
      NewsRel M L shs ds news (Step.reqsOf effss.toList.flatten) n0 ∧
      ocnt.raw.denote M = .int (Step.queuedOf effss.toList.flatten).length ∧
      OwnRel M L owns (Step.queuedOf effss.toList.flatten) q0
  | [], .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, news, cnt, owns, ocnt, henc => by
    simp only [roundStarts, pure, Except.pure, Except.ok.injEq, RoundStarts.mk.injEq] at henc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := henc
    exact ⟨rfl, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩, rfl, ownRel_nil _⟩
  | m :: ms, .cons me mes, .cons st sts, .cons effs effss, ⟨hst, hrest⟩, hreach, hshaped, nid, q, n0, q0, hn, hq, news,
    cnt, owns, ocnt, henc => by
    obtain ⟨js, h2, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, k, orest, ko⟩, h3, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    obtain ⟨α, κ, F, E, items, svX, hX, hh, hEp, -, hone, rfl⟩ := hst
    have hsent : ∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom shs ds (.machine m.name ⟨m.key, κ a⟩) x := by
      intro a ha x hx
      have hmem : (Requester.machine m.name ⟨m.key, κ a⟩, x) ∈ items.flatMap (sentList m κ F) :=
        List.mem_flatMap.2 ⟨a, hEp.mem_iff.1 ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩
      exact ⟨hreach _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem),
        hshaped _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem)⟩
    obtain ⟨hnews, hown⟩ := slots_parts hP hshs senv m h2 me κ F (fun _ => nid) (fun _ => q) (fun _ => n0) (fun _ => q0)
      st svX E hX hh hsent fun _ _ _ _ _ => ⟨hn, hq⟩
    have hone' := hone rfl
    have hpR : (E.flatMap fun a => (Step.reqsOf (sentList m κ F a)).zipIdx n0).Perm
        ((Step.reqsOf (items.flatMap (sentList m κ F))).zipIdx n0) := by
      rw [reqsOf_flatMap, zipIdx_once _ items (hone'.imp fun h => h.imp (fun h => by simp [sentList, h])
        (fun h => by simp [sentList, h])) n0]
      exact List.Perm.flatMap_right _ hEp
    have hpO : (E.flatMap fun a => ((Step.queuedOf (sentList m κ F a)).map EffectV.own).zipIdx q0).Perm
        (((Step.queuedOf (items.flatMap (sentList m κ F))).map EffectV.own).zipIdx q0) := by
      rw [queuedOf_flatMap, zipIdx_once _ items (hone'.imp fun h => h.imp (fun h => by simp [sentList, h])
        (fun h => by simp [sentList, h])) q0]
      exact List.Perm.flatMap_right _ hEp
    have hN := newsAt_perm hnews hpR
    have hO := ownAt_perm hown hpO
    obtain ⟨hsumR, hsumO⟩ := counts_den senv m me κ F hX hh
    have hlenR : (E.map fun a => (Step.reqsOf (sentList m κ F a)).length).sum =
        (Step.reqsOf (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, reqsOf_flatMap, length_flatMap']
    have hlenO : (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum =
        (Step.queuedOf (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, ← List.length_map (f := EffectV.own), queuedOf_flatMap, length_flatMap']
      simp
    rw [hlenR] at hsumR; rw [hlenO] at hsumO
    have hn' : (TTerm.share (.add nid (reqCount L me st))).raw.denote M =
        .int ((n0 + (Step.reqsOf (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      simp only [TTerm.raw_share, TTerm.raw, Term.denote_share, Term.denote, hn, hsumR, Val.toInt]; push_cast; rfl
    have hq' : (TTerm.share (.add q (ownCount L me st))).raw.denote M =
        .int ((q0 + (Step.queuedOf (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      simp only [TTerm.raw_share, TTerm.raw, Term.denote_share, Term.denote, hq, hsumO, Val.toInt]; push_cast; rfl
    obtain ⟨hk, hnews2, hko, hown2⟩ := roundStarts_rel hP hshs senv ms mes sts effss hrest
      (fun x h => hreach x (by simp [h])) (fun x h => hshaped x (by simp [h])) hn' hq' h3
    have hfl : ∀ effs effs' : List (Requester × EffectV v.event),
        Step.reqsOf (effs ++ effs') = Step.reqsOf effs ++ Step.reqsOf effs' ∧
        Step.queuedOf (effs ++ effs') = Step.queuedOf effs ++ Step.queuedOf effs' := fun _ _ => by
      simp [Step.reqsOf, Step.queuedOf, List.filter_append, List.filterMap_append]
    try rw [PerMachine.toList_cons, List.flatten_cons]
    rw [(hfl _ _).1, (hfl _ _).2]
    refine ⟨?_, newsRel_append hN hnews2, ?_, ownRel_append hO hown2⟩
    · simp only [TTerm.raw, Term.denote, hsumR, hk, Val.toInt, List.length_append]; push_cast; rfl
    · simp only [TTerm.raw, Term.denote, hsumO, hko, Val.toInt, List.length_append]; push_cast; rfl

end

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

variable {L} in
/-- The key term a clock line's timer term names of the first machine, if it names one there, and the timer term
among the rest otherwise (`Step.TimerAt.split`). -/
def splitTerm {m : MachineV r e} {ms : List (MachineV r e)} :
    Option ((j : Fin (m :: ms).length) × TTerm (L.sort ((m :: ms).get j).key)) →
      Option (TTerm (L.sort m.key)) × Option ((j : Fin ms.length) × TTerm (L.sort (ms.get j).key))
  | none => (none, none)
  | some ⟨⟨0, _⟩, k⟩ => (some k, none)
  | some ⟨⟨j + 1, h⟩, k⟩ => (none, some ⟨⟨j, Nat.lt_of_succ_lt_succ h⟩, k⟩)

/-- Every machine's part of a clock line's firing, machines in order, with the key term the line names of it. -/
def encodeFires : (ms : List (MachineV r e)) → PerMachine (MachineEnv L) ms →
    PerMachine (fun m => List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) ms → Option ((j : Fin ms.length) × TTerm (L.sort (ms.get j).key)) → (records : TTerm (L.sort r)) →
    (now : TTerm .int) → Except EncodeGap (PerMachine (FireOut L) ms × TTerm .bool)
  | [], .nil, .nil, _, _, _ => pure (.nil, tt)
  | m :: ms, .cons me mes, .cons St tmss, tm, records, now => do
    let (fx, c1) ← m.effect.code L
    let (o, c) ← encodeFire L m me fx St ((splitTerm tm).1.map (Code.ofSorted m.key · me.key)) records now
    let (os, cs) ← encodeFires ms mes tmss (splitTerm tm).2 records now
    pure (.cons o os, andT c1 (andT c cs))

variable {L} in
/-- Whether the timer a clock line names is found: the machine it names fires an instance. -/
def foundT : (ms : List (MachineV r e)) → PerMachine (FireOut L) ms → Option ((j : Fin ms.length) × TTerm (L.sort (ms.get j).key)) → TTerm .bool
  | [], .nil, _ => tt
  | _ :: ms, .cons o os, tm => match (splitTerm tm).1 with
    | none => foundT ms os (splitTerm tm).2
    | some _ => .and o.hit (foundT ms os (splitTerm tm).2)

/-- What a clock line's step encodes: whether time moves forward, whether the line is timely, whether the timer it
names is found, and the step's end. -/
structure ClockOut (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  forward : TTerm .bool
  timely : TTerm .bool
  found : TTerm .bool
  finish : FinishOut L v shs

/-- Whether the clock line takes place: time moves forward, the line is timely and its timer is found. -/
def ClockOut.taken {v : ServiceV} {shs : List (PendingShape v.event)} (o : ClockOut L v shs) : TTerm .bool := andT o.forward (andT o.timely o.found)

/-- A clock line's step from the state terms: the timer `tm` names, if any, fires at the line's time `time`, then the
step's end from the requests and own effects it starts. Each part's condition is asked only where the step reaches
it. -/
def encodeClock (P : List AnySite) (live : Option (List SiteId)) (v : ServiceV) (shs : List (PendingShape v.event))
    (senv : ServiceEnv L v shs) (fin : ServiceCode L v) (S : SymState L v shs) (time : TTerm .int)
    (tm : Option ((j : Fin v.machines.length) × TTerm (L.sort (v.machines.get j).key))) : Except EncodeGap (Encoded (ClockOut L v shs)) := do
  let (tmss, ct) ← timersAll L v.machines senv.machines S.machines S.records
  let lates := lateAll L v.machines senv.machines tmss time
  let (os, cf) ← encodeFires L v.machines senv.machines tmss tm S.records time
  let ⟨news, n, owns, no⟩ ← roundStarts L shs v.declared senv.toStepEnv v.machines senv.machines (os.map (·.starts)) S.nextId
    (.int 0)
  let found := foundT v.machines os tm
  let ⟨fo, cfin⟩ ← encodeFinish L T P live v shs senv fin.apply fin.invariants time S.fresh S.pending
    ⟨S.records, os.map (·.table), .share (.add S.nextId n), news, owns, .share no, []⟩
  let forward := TTerm.le S.now time
  pure ⟨⟨forward, timelyT S.now time lates, found, fo⟩, .ite forward (andT ct (andT cf (.ite found cfin tt))) tt⟩

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- What a clock line's firing leaves, in the form the step's end continues: the requests among the effects written
at the next ids and the own commands and queries queued, from the state at the line's time. -/
theorem fired_done {shs : List (PendingShape v.event)} (s : State v) (time : Int)
    {s' : State v} {effs : List (Requester × EffectV v.event)} (hs' : s' = { s with now := time, machines := s'.machines })
    {tables : PerMachine (fun m => TTerm (L.sort m.table)) v.machines} {nextId queued : TTerm .int} {news : List (PendingSlot L shs)}
    {owns : List (OwnSlot L v.event)} {records : TTerm (L.sort v.records)} {fresh : TTerm .int}
    (hrec : RelV L v.records (Ty.up _ v.records_data s.records) (records.raw.denote M))
    (hfresh : fresh.raw.denote M = .int (Int.ofNat s.fresh)) (hms : MachinesRel M L T v.machines tables s'.machines)
    (hn : nextId.raw.denote M = .int ((s.nextId + (Step.reqsOf effs).length : Nat) : Int))
    (hnews : NewsRel M L shs v.declared news (Step.reqsOf effs) s.nextId)
    (hq : queued.raw.denote M = .int ((0 + (Step.queuedOf effs).length : Nat) : Int))
    (hown : OwnRel M L owns (Step.queuedOf effs) 0) :
    AccRel M L T shs { state := { s with now := time } } ⟨records, tables, nextId, news, owns, queued, []⟩
      fresh 0
      (Step.start { state := s' } effs) := by
  refine ⟨s.records, s'.machines, s.fresh, [], Step.reqsOf effs, Step.queuedOf effs, fun ps hps => ?_, hrec, hms,
    hfresh, hn, hnews, by simpa using hq, by simpa using hown, eventsRel_nil⟩
  have hn' : s'.nextId = s.nextId := by rw [hs']
  rw [Step.start_requests _ effs ps (by rw [hn']; exact hps)]
  have hl := forall2_zipIdx_length _ _ hps
  obtain ⟨_, _, _, _, _, _, _⟩ := s'
  simp only [State.mk.injEq, true_and] at hs'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs'
  simp [Step.Acc.wrote, Step.Acc.queued, hl]

end

section
variable (S : Ty → Nat) {r e : Ty}

/-- Whether a clock line's `effect`s fit, machines in order: each machine's source, and applied at the state the
firing instance enters. -/
def firesFit (recs : r.den0) (now : Int) : {ms : List (MachineV r e)} → Option (TimerAt ms) → Step.Machines ms → Prop
  | _, _, .nil => True
  | m :: _, t, .cons insts rest => (m.effect.fits S).1 ∧
      (∀ i ∈ insts.1, Step.firesOpt m recs now (Step.TimerAt.split t).1 i = true → ∀ dl tg,
        Step.timerOf recs i = some (dl, tg) → m.effect.appFits S (.inl (recs, i.key, tg, now, ()), ())) ∧
      firesFit recs now (Step.TimerAt.split t).2 rest

/-- Whether a clock line's functions fit: every `due` at every instance, and the `effect` where the line's timer
fires. -/
def clockFit {v : ServiceV} (s : State v) (t : Option (TimerRef v)) : Prop :=
  timersFit S s.records s.machines ∧ firesFit S s.records s.now t s.machines

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- A clock line's timer term, machine by machine: the first machine's key term denotes the key the line names of
it, and the rest's timer term the timer among the rest. -/
theorem timerDen_cons {r e : Ty} {m : MachineV r e} {ms : List (MachineV r e)} :
    {tm : Option ((j : Fin (m :: ms).length) × TTerm (L.sort ((m :: ms).get j).key))} → {t : Option (TimerAt (m :: ms))} → TimerDen M L (m :: ms) tm t →
    Option.Rel (fun kt k => RelV L m.key (Ty.up _ m.key_data k) (kt.raw.denote M)) (splitTerm tm).1
      (Step.TimerAt.split t).1 ∧ TimerDen M L ms (splitTerm tm).2 (Step.TimerAt.split t).2
  | none, none, _ => ⟨.none, trivial⟩
  | some ⟨_, _⟩, some ⟨⟨0, _⟩, _⟩, ⟨rfl, hr⟩ => ⟨.some hr, trivial⟩
  | some ⟨_, _⟩, some ⟨⟨_ + 1, _⟩, _⟩, ⟨rfl, hr⟩ => ⟨.none, rfl, hr⟩

/-- Every machine's part of a clock line's firing: the condition holds exactly when its functions fit (`firesFit`), and
wherever it holds the found term says whether `Step.fireOpt` finds the timer, and where it does the new tables
denote the machines after it and the start slots hold its effects, machine by machine. -/
theorem fires_encode (recs : v.records.den0) (tnow : Int) {records : TTerm (L.sort v.records)} {now : TTerm .int}
    (hrec : RelV L v.records (Ty.up _ v.records_data recs) (records.raw.denote M)) (hnow : now.raw.denote M = .int tnow) :
    (ms : List (MachineV v.records v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => TTerm (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    MachinesRel M L T ms xs sms → (∀ m ∈ ms, m.key.ordered T = true) →
    {tmss : PerMachine (fun m => List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) ms} → TimersRel M L recs ms mes xs tmss →
    {tm : Option ((j : Fin ms.length) × TTerm (L.sort (ms.get j).key))} → {t : Option (TimerAt ms)} → TimerDen M L ms tm t →
    {os : PerMachine (FireOut L) ms} → {c : TTerm .bool} → encodeFires L ms mes tmss tm records now = .ok (os, c) →
    (Holds M c ↔ firesFit L.count recs tnow t sms) ∧
    (Holds M c → ∃ fb, (foundT ms os tm).raw.denote M = .bool fb ∧
      match Step.fireOpt recs tnow t sms with
      | none => fb = false
      | some (sms', effs) => fb = true ∧ MachinesRel M L T ms (os.map (·.table)) sms' ∧
          ∃ effss, StartsRel M L T true ms (os.map (·.starts)) effss ∧ effss.toList.flatten = effs)
  | [], .nil, .nil, .nil, _, _, .nil, _, _, none, _, os, c, henc => by
    simp only [encodeFires, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    exact ⟨by simp [firesFit, holds_tt], fun _ => ⟨true, rfl, rfl, trivial, .nil, trivial, rfl⟩⟩
  | [], _, _, _, _, _, _, _, _, some t, _, _, _, _ => t.machine.elim0
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, hord, .cons tms tmss, ⟨ht, htr⟩,
      tm, t, hsel, os, c, henc => by
    obtain ⟨⟨fx, c1⟩, h2, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c2⟩, h3, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨os', c3⟩, h4, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    subst hsm
    have hrec' : RelV L v.records (Ty.up _ m.records_data recs) (records.raw.denote M) := hrec
    have hord' : ∀ m' ∈ ms, m'.key.ordered T = true := fun m' hm => hord m' (by simp [hm])
    have ho := hord m (by simp)
    obtain ⟨hk1, hsr⟩ := timerDen_cons hsel
    have IH := fires_encode recs tnow hrec hnow ms mes xs sms hrest hord' htr hsr h4
    simp only [firesFit, foundT]
    rw [Step.fireOpt_cons]
    generalize (splitTerm tm).1 = kt? at hk1 h3 ⊢
    generalize (Step.TimerAt.split t).1 = k? at hk1 ⊢
    have hkc : KcRel M L m (kt?.map (Code.ofSorted m.key · me.key)) k? := by
      cases hk1 with
      | none => trivial
      | some hr => exact (rel_ofSorted _).2 hr
    refine ⟨?_, fun hc => ?_⟩
    · have e1 := (m.effect.code_exact (M := M) h2).1
      rw [holds_andT, holds_andT, e1, IH.1]
      constructor
      · rintro ⟨p1, p2, p3⟩
        exact ⟨p1, (fire_encode (T := T) m ho h2 (e1.2 p1) recs tnow hrec' hnow tbl htbl ht.1 ht.2 hkc h3).1.1 p2, p3⟩
      · rintro ⟨p1, p2, p3⟩
        exact ⟨p1, (fire_encode (T := T) m ho h2 (e1.2 p1) recs tnow hrec' hnow tbl htbl ht.1 ht.2 hkc h3).1.2 p2, p3⟩
    · obtain ⟨hc1, hc23⟩ := (holds_andT _ _).1 hc
      obtain ⟨hc2, hc3⟩ := (holds_andT _ _).1 hc23
      obtain ⟨⟨tbl', ht', hi'⟩, hhit, svX, E, hX, hhX, hEp⟩ :=
        (fire_encode (T := T) m ho h2 hc1 recs tnow hrec' hnow tbl htbl ht.1 ht.2 hkc h3).2 hc2
      obtain ⟨fb', hf', hm'⟩ := IH.2 hc3
      refine ⟨(k?.isNone || (instancesOf T m tbl).any (Step.firesOpt m recs tnow k?)) && fb', ?_, ?_⟩
      · cases hk1 with
        | none => simpa using hf'
        | some _ =>
          show (Term.and o.hit.raw (foundT ms os' (splitTerm tm).2).raw).denote M = _
          rw [show (Term.and o.hit.raw (foundT ms os' (splitTerm tm).2).raw).denote M =
            .bool ((o.hit.raw.denote M).toBool && ((foundT ms os' (splitTerm tm).2).raw.denote M).toBool) from rfl, hhit, hf']
          rfl
      rw [fireOne_cons (T := T) m ho recs tnow k? (instancesIn T m tbl)]
      have e : (k?.isNone || (instancesIn T m tbl).1.any (Step.firesOpt m recs tnow k?)) =
          (k?.isNone || (instancesOf T m tbl).any (Step.firesOpt m recs tnow k?)) := rfl
      cases hb : (k?.isNone || (instancesOf T m tbl).any (Step.firesOpt m recs tnow k?)) with
      | false => simp only [e, hb]; simp
      | true =>
        simp only [e, hb, ite_true, Option.bind_some, Bool.true_and]
        revert hm'
        cases Step.fireOpt recs tnow (Step.TimerAt.split t).2 sms with
        | none => intro hm'; simpa using hm'
        | some p =>
          obtain ⟨sms', effs⟩ := p
          rintro ⟨rfl, hrel, effss, hst, hfl⟩
          refine ⟨rfl, ⟨⟨tbl', ht', ?_⟩, hrel⟩, .cons ((instancesOf T m tbl).flatMap (sentList m Step.Instance.key
            fun i => firedList m recs tnow (Step.firesOpt m recs tnow k? i) i)) effss,
            ⟨⟨_, Step.Instance.key, _, E, _, svX, hX, hhX, hEp,
            instancesOk_lt (T := T) (insts := instancesIn T m tbl) m ho (instancesOf_ok (T := T) m tbl),
            fun _ => fired_once (T := T) m ho recs tnow k? (instancesIn T m tbl), rfl⟩, hst⟩, ?_⟩
          · exact Subtype.ext hi'.symm
          · rw [PerMachine.toList_cons, List.flatten_cons, hfl]; rfl

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- What a clock line's firing terms say, where the timers' and the firing's conditions hold: whether the line finds
its timer, and where it does, the step's end continues from what the firing leaves. -/
theorem clock_parts {P : List AnySite} (chk : Checked P T v)
    {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (s : State v) (hinv : Step.PendingInv P s) (time : Int) (t : Option (TimerRef v))
    {S : SymState L v shs} (hR : StateRel M L T shs S s) {st : TTerm .int} (hst : st.raw.denote M = .int time)
    {tm : Option ((j : Fin v.machines.length) × TTerm (L.sort (v.machines.get j).key))} (htm : TimerDen M L v.machines tm t) (senv : ServiceEnv L v shs)
    {tmss : PerMachine (fun m => List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) v.machines} {ct : TTerm .bool}
    (h0 : timersAll L v.machines senv.machines S.machines S.records = .ok (tmss, ct))
    {os : PerMachine (FireOut L) v.machines} {cf : TTerm .bool}
    (h1 : encodeFires L v.machines senv.machines tmss tm S.records st = .ok (os, cf))
    {news : List (PendingSlot L shs)} {n : TTerm .int} {owns : List (OwnSlot L v.event)} {no : TTerm .int}
    (h2 : roundStarts L shs v.declared senv.toStepEnv v.machines senv.machines (os.map (·.starts)) S.nextId (.int 0) =
      .ok ⟨news, n, owns, no⟩)
    (hct : Holds M ct) (hcf : Holds M cf) :
    ∃ fb, (foundT v.machines os tm).raw.denote M = .bool fb ∧
      match Step.fire { s with now := time } t with
      | none => fb = false
      | some (s', effs) => fb = true ∧
          AccRel M L T shs { state := { s with now := time } }
            ⟨S.records, os.map (·.table), .share (.add S.nextId n), news, owns, .share no, []⟩
            S.fresh 0 (Step.start { state := s' } effs) ∧
          Step.PendingInv P s' ∧ Step.EffsReach P effs ∧ Step.EffsFrom v effs := by
  have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
  have ET := timersAll_encode (T := T) s.records hR.records v.machines senv.machines S.machines s.machines hR.machines h0
  obtain ⟨fb, hfb, hm⟩ := (fires_encode (T := T) s.records time hR.records hst v.machines senv.machines S.machines s.machines
    hR.machines hord (ET.2 hct) htm h1).2 hcf
  refine ⟨fb, hfb, ?_⟩
  have hfire : Step.fire { s with now := time } t =
      (Step.fireOpt s.records time t s.machines).map fun x =>
        ({ s with now := time, machines := x.1 }, x.2) := Step.fire_eq _ t
  rw [hfire]
  revert hm
  cases hsel : Step.fireOpt s.records time t s.machines with
  | none => intro hm; exact hm
  | some p =>
    obtain ⟨sms', effs⟩ := p
    rintro ⟨rfl, hrel, effss, hst', hfl⟩
    have hf : Step.fire { s with now := time } t = some ({ s with now := time, machines := sms' }, effs) := by
      rw [hfire, hsel]; rfl
    have hinv0 : Step.PendingInv P ({ s with now := time } : State v) := hinv.congr rfl
    obtain ⟨hinv', hreach, hfrom⟩ := Step.fire_inv chk.machines _ hinv0 t hf
    obtain ⟨hcnt, hnews, hcntO, hown⟩ := roundStarts_rel chk.sites hshs senv.toStepEnv v.machines senv.machines _ effss
      hst' (fun x hx => hreach x (hfl ▸ hx)) (fun x hx => hshp x (hfrom x (hfl ▸ hx))) hR.nextId (q0 := 0) rfl h2
    rw [hfl] at hcnt hnews hcntO hown
    have hnid : (TTerm.share (.add S.nextId n)).raw.denote M =
        .int ((s.nextId + (Step.reqsOf effs).length : Nat) : Int) := by
      simp only [TTerm.raw_share, TTerm.raw, Term.denote_share, Term.denote, hR.nextId, hcnt, Val.toInt]; push_cast; rfl
    have hq : (TTerm.share no).raw.denote M = .int ((0 + (Step.queuedOf effs).length : Nat) : Int) := by
      simp only [TTerm.raw_share, Term.denote_share, hcntO]; simp
    exact ⟨rfl, fired_done (shs := shs) s time rfl hR.records hR.fresh hrel hnid hnews hq hown, hinv', hreach, hfrom⟩

/-- What a clock line's terms say of its result `r` from the state `s`, for the line to `time`. -/
def ClockOut.Rel (M : Model) (L : Layout) (T : List TypeDecl) {v : ServiceV} (shs : List (PendingShape v.event))
    (s : State v) (time : Int) (o : ClockOut L v shs) (r : Result v) : Prop :=
  if (o.forward.raw.denote M).toBool then
    if (o.timely.raw.denote M).toBool then
      if (o.found.raw.denote M).toBool then Finished M L T shs o.finish s { state := { s with now := time } } r
      else r = ⟨s, .halted (.refused .timerNotDue), [], []⟩
    else r = ⟨s, .halted (.refused .timerLate), [], []⟩
  else r = ⟨s, .halted (.refused .clockBackwards), [], []⟩

/-- A clock line: where the codes' conditions hold, the condition holds exactly when, for a time not before the
state's, the timers' and the firing's functions fit and, where the line's timer fires, the step's end fits; wherever
it holds, the line is refused for a time before the state's (`clockBackwards`), for a time past a waiting timer's
firing bound (`timerLate`) and for a timer it names that no instance holds due (`timerNotDue`), and otherwise time moves to the line's, the timer fires and the step ends as its end terms say (`Finished`), the cascade
it starts waiting only on own effects the own slots code. -/
theorem clock_encode {P : List AnySite} (chk : Checked P T v)
    {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (s : State v) (hinv : Step.PendingInv P s) (time : Int) (t : Option (TimerRef v))
    {fin : ServiceCode L v} (hfin : ServiceCode.of L v = .ok fin) (hcf0 : Holds M fin.fits)
    {S : SymState L v shs} (hR : StateRel M L T shs S s) {st : TTerm .int} (hst : st.raw.denote M = .int time)
    {tm : Option ((j : Fin v.machines.length) × TTerm (L.sort (v.machines.get j).key))} (htm : TimerDen M L v.machines tm t)
    (senv : ServiceEnv L v shs)
    {o : ClockOut L v shs} {cond : TTerm .bool}
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn T b o = .ok b' → J b')
    (hJ : ∀ s' effs a1, Step.fire { s with now := time } t = some (s', effs) →
      Step.start { state := s' } effs = .ok a1 → J a1)
    (henc : encodeClock L T P live v shs senv fin S st tm = .ok ⟨o, cond⟩)
    (hcfx : SitesFit L P v) :
    let r := step T v s (.clock time t)
    (Holds M cond ↔ (s.now ≤ time →
      clockFit L.count { s with now := time } t ∧
      ∀ s' effs, Step.fire { s with now := time } t = some (s', effs) →
        finishFits L.count L.written T shs (Step.start { state := s' } effs))) ∧
    (Holds M cond → o.Rel M L T shs s time r) ∧
    (Holds M cond → ¬ time < s.now → ∀ s' effs,
      Step.fire { s with now := time } t = some (s', effs) →
      ∀ a, Step.start { state := s' } effs = .ok a → QueueCoded L a) := by
  intro r
  obtain ⟨apply, ca, inv, ci'⟩ := fin
  obtain ⟨happ, hci⟩ := ServiceCode.of_ok hfin
  obtain ⟨hca, hcinv⟩ := (holds_andT _ _).1 hcf0
  obtain ⟨⟨tmss, ct⟩, h0, henc⟩ := bind_ok.1 henc
  let lates := lateAll L v.machines senv.machines tmss st
  obtain ⟨⟨os, cf⟩, h1, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨news, n, owns, no⟩, h2, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨fo, cfin⟩, h3, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
  have ET := timersAll_encode (T := T) s.records hR.records v.machines senv.machines S.machines s.machines hR.machines h0
  have hfw : (TTerm.le S.now st).raw.denote M = .bool (decide (s.now ≤ time)) := by
    simp only [TTerm.raw, Term.denote, hR.now, hst, Val.toInt]
  let s0 : State v := { s with now := time }
  have hinv0 : Step.PendingInv P s0 := hinv.congr rfl
  have fin : ∀ s' effs, Step.fire s0 t = some (s', effs) → Step.PendingInv P s' → Step.EffsReach P effs →
      Step.EffsFrom v effs →
      AccRel M L T shs { state := s0 }
        ⟨S.records, os.map (·.table), .share (.add S.nextId n), news, owns, .share no, []⟩
        S.fresh 0 (Step.start { state := s' } effs) → _ := fun s' effs hfire hinv' hreach hfrom hdone =>
    finish_encode chk hshs hshp happ hca hci hcinv senv s { state := s0 } rfl hst hR.pending hdone
      (fun a1 h => ⟨Step.start_inv chk.sites chk.reach { state := s' } effs hinv' hreach hfrom h,
        Step.start_queue { state := s' } effs h (by simp [Step.QueueOk]) hreach⟩) J hJl hJr
      (fun a1 h => hJ s' effs a1 hfire h) h3 hcfx
  refine ⟨?_, fun hc => ?_, fun hc hlt s' effs hfire a hstart => ?_⟩
  · rw [holds_ite, hfw]
    by_cases ht : s.now ≤ time
    · simp only [ht, decide_true, toBool_bool, ite_true, true_implies]
      rw [holds_andT, ET.1, holds_andT]
      unfold clockFit
      constructor
      · rintro ⟨htf, hcf, hrest⟩
        have FE := fires_encode (T := T) s.records time hR.records hst v.machines senv.machines S.machines s.machines hR.machines
          hord (ET.2 (ET.1.2 htf)) htm h1
        refine ⟨⟨htf, FE.1.1 hcf⟩, fun s' effs hfire => ?_⟩
        obtain ⟨fb, hfb, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 (ET.1.2 htf) hcf
        rw [hfire] at hm
        obtain ⟨rfl, hdone, hinv', hreach, hfrom⟩ := hm
        rw [holds_ite, hfb] at hrest
        simp only [toBool_bool, ite_true] at hrest
        exact ((fin s' effs hfire hinv' hreach hfrom hdone).1).1 hrest
      · rintro ⟨⟨htf, hff⟩, hfit⟩
        have FE := fires_encode (T := T) s.records time hR.records hst v.machines senv.machines S.machines s.machines hR.machines
          hord (ET.2 (ET.1.2 htf)) htm h1
        have hcf := FE.1.2 hff
        refine ⟨htf, hcf, ?_⟩
        obtain ⟨fb, hfb, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 (ET.1.2 htf) hcf
        rw [holds_ite, hfb]
        revert hm
        cases hfire : Step.fire { s with now := time } t with
        | none => intro hm; subst hm; simp only [toBool_bool, Bool.false_eq_true, ite_false]; exact holds_tt
        | some p =>
          obtain ⟨s', effs⟩ := p
          rintro ⟨rfl, hdone, hinv', hreach, hfrom⟩
          simp only [toBool_bool, ite_true]
          exact ((fin s' effs hfire hinv' hreach hfrom hdone).1).2 (hfit s' effs hfire)
    · simp only [ht, decide_false, toBool_bool, Bool.false_eq_true, ite_false, false_implies, iff_true]
      exact holds_tt
  · rw [holds_ite, hfw] at hc
    simp only [ClockOut.Rel, hfw]
    by_cases ht : s.now ≤ time
    · have hlt : ¬time < s.now := by omega
      simp only [ht, decide_true, toBool_bool, ite_true] at hc ⊢
      obtain ⟨hct, hc'⟩ := (holds_andT _ _).1 hc
      obtain ⟨hcf, hrest⟩ := (holds_andT _ _).1 hc'
      have hT := timelyT_holds hR hst h0 hct
      show if ((timelyT S.now st lates).raw.denote M).toBool then _ else _
      by_cases htl : Step.timely s time = true
      case neg =>
        have hf : ((timelyT S.now st lates).raw.denote M).toBool = false := by
          cases h : ((timelyT S.now st lates).raw.denote M).toBool
          · rfl
          · exact absurd (hT.1 h) htl
        have hcr : Step.clockRefusal s time = some .timerLate := by
          unfold Step.clockRefusal; simp [hlt, htl]
        simp only [hf, Bool.false_eq_true, ite_false, r, Step.step_clockRefused T hcr]
      have hcr : Step.clockRefusal s time = none := Step.clockRefusal_none.2 ⟨hlt, htl⟩
      simp only [show ((timelyT S.now st lates).raw.denote M).toBool = true from hT.2 htl, ite_true]
      obtain ⟨fb, hfb, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 hct hcf
      show if ((foundT v.machines os tm).raw.denote M).toBool then _ else _
      rw [hfb]
      revert hm
      cases hfire : Step.fire { s with now := time } t with
      | none =>
        intro hm; subst hm
        simp only [toBool_bool, Bool.false_eq_true, ite_false, r, Step.step_timerNotDue T hcr hfire]
      | some p =>
        obtain ⟨s', effs⟩ := p
        rintro ⟨rfl, hdone, hinv', hreach, hfrom⟩
        simp only [toBool_bool, ite_true]
        rw [holds_ite, hfb] at hrest
        simp only [toBool_bool, ite_true] at hrest
        have hr : r = Step.finish T s (Step.start { state := s' } effs) := by
          simp only [r, step, Step.begin, hcr]
          rw [show ({ s with now := time } : State v) = s0 from rfl, hfire]
          rfl
        rw [hr]
        exact (fin s' effs hfire hinv' hreach hfrom hdone).2 hrest
    · have hlt : time < s.now := by omega
      have hcr : Step.clockRefusal s time = some .clockBackwards := by unfold Step.clockRefusal; simp [hlt]
      simp only [ht, decide_false, toBool_bool, Bool.false_eq_true, ite_false, r, Step.step_clockRefused T hcr]
  · rw [holds_ite, hfw] at hc
    have ht : s.now ≤ time := by omega
    simp only [ht, decide_true, toBool_bool, ite_true] at hc
    obtain ⟨hct, hc'⟩ := (holds_andT _ _).1 hc
    obtain ⟨hcf, -⟩ := (holds_andT _ _).1 hc'
    obtain ⟨fb, -, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 hct hcf
    rw [show ({ s with now := time } : State v) = s0 from rfl] at hfire
    rw [hfire] at hm
    obtain ⟨-, hdone, -⟩ := hm
    exact hdone.queueCoded rfl a hstart

end

end Tazuna.Smt
