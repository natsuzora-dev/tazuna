import Tazuna.Smt.Fire
import Tazuna.Smt.Finish

/-! A clock line's step. Time moves to the line's time, then the one timer the line names fires: every slot's timer is
read off its state and the records (`timersAll`), and each machine's part (`encodeFire`) fires the slot whose key the
line names where the line names that machine and the timer is due. Keys are distinct, so at most one slot fires and
it starts at most one effect, which takes the step's next id (`roundStarts`). A line that moves time past a waiting
timer's deadline plus its machine's firing bound is refused (`timelyT`, from the slots `lateAll` finds past their
bound), and so is a line that names a timer no slot holds due (`foundT`).

The condition fails only where a function the step would apply outgrows a slot count. It asks for each machine's
`timer` and `effect` sources, for `timer` at every instance, for `effect` where an instance fires, and the step's end
asks what `finishFits` says. It asks the firing's parts of a line that is not timely too, which the step refuses: a
slot count that only such a line outgrows makes a line within the bounds where it could be proved, never wrong. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-! The earliest due deadline. -/

/-- The deadline of an instance's timer at the records where it is due at `now`. -/
def dueOf {r e : Ty} {m : MachineV r e} (recs : r.den0) (now : Int) (i : Step.Instance m) : Option Int :=
  (Step.timerOf recs i).bind fun (d, _) => if d ≤ now then some d else none

/-- Per slot of a table with its timer term, whether it holds a timer due at `now`, and its deadline. -/
def dueSlots (dopt dtm : Nat) (St : List (InstSlot × Term)) (now : Term) : List (Term × Term) :=
  St.map fun (⟨f, _, _⟩, tm) => (.and f (dueT dopt dtm tm now), Term.sel dtm 0 0 (Term.sel dopt 0 0 tm))

/-- Whether some slot is due, and the least deadline among the due ones. -/
def minDueT : List (Term × Term) → Term × Term
  | [] => (.bool false, .int 0)
  | (u, x) :: rest =>
    let h := Term.share (minDueT rest).1
    let v := Term.share (minDueT rest).2
    (.or u h, .ite (.and u (.or (.not h) (.lt x v))) x v)

section
variable {M : Model}

/-- A slot's due term and deadline denote the option `o`: due exactly when it holds a deadline, which is then the
deadline term's value. -/
def DueRel (M : Model) (t : Term × Term) (o : Option Int) : Prop :=
  t.1.denote M = .bool o.isSome ∧ ∀ d, o = some d → t.2.denote M = .int d

theorem foldl_min_assoc (a : Int) : (l : List Int) → (c : Int) → l.foldl min (min a c) = min a (l.foldl min c)
  | [], _ => rfl
  | x :: l, c => by simp only [List.foldl_cons]; rw [Int.min_assoc, foldl_min_assoc a l]

theorem minDue_den : {ts : List (Term × Term)} → {os : List (Option Int)} → Forall2 (DueRel M) ts os →
    (minDueT ts).1.denote M = .bool (os.filterMap id).min?.isSome ∧
      ∀ d, (os.filterMap id).min? = some d → (minDueT ts).2.denote M = .int d
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | (u, x) :: ts, o :: os, ⟨⟨hu, hx⟩, hs⟩ => by
    obtain ⟨h1, h2⟩ := minDue_den hs
    simp only [minDueT]
    have hor : ∀ a b : Term, (Term.or a b).denote M = .bool ((a.denote M).toBool || (b.denote M).toBool) := fun _ _ => rfl
    have hite : ∀ c a b : Term, (Term.ite c a b).denote M = if (c.denote M).toBool then a.denote M else b.denote M :=
      fun _ _ _ => rfl
    cases o with
    | none =>
      simp only [List.filterMap_cons, id, Option.isSome_none] at hu ⊢
      refine ⟨by rw [hor, hu, Term.denote_share, h1]; simp [Val.toBool], fun d hd => ?_⟩
      rw [hite]
      simp only [Term.denote, hu, Val.toBool, Bool.false_and, Bool.false_eq_true, ite_false, Term.denote_share]
      exact h2 d hd
    | some a =>
      simp only [List.filterMap_cons, id, Option.isSome_some] at hu ⊢
      refine ⟨by rw [hor, hu]; simp [Val.toBool, List.min?], fun d hd => ?_⟩
      have hxa := hx a rfl
      rw [hite]
      simp only [Term.denote, hu, Val.toBool, Bool.true_and, Term.denote_share]
      cases hrest : (os.filterMap id).min? with
      | none =>
        have hnil : os.filterMap id = [] := List.min?_eq_none_iff.1 hrest
        rw [hnil] at hd
        simp only [List.min?, Option.some.injEq] at hd
        subst hd
        rw [h1, hrest]
        simp [hxa]
      | some b =>
        have hb := h2 b hrest
        rw [h1, hrest, hb]
        have hne : os.filterMap id ≠ [] := fun h => by rw [h] at hrest; cases hrest
        obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil hne
        rw [hcl] at hrest hd
        have hmin : d = min a b := by
          simp only [List.min?, Option.some.injEq] at hrest hd
          rw [← hd, ← hrest, List.foldl_cons, foldl_min_assoc]
        subst hmin
        rw [hxa]
        by_cases hab : a < b
        · simp [Val.toInt, hab, Int.min_def, Int.le_of_lt hab]
        · have : min a b = b := Int.min_eq_right (by omega)
          simp [Val.toInt, hab, this]

theorem min?_perm {l l' : List Int} (h : l.Perm l') : l.min? = l'.min? := by
  cases hl : l.min? with
  | none =>
    have : l = [] := List.min?_eq_none_iff.1 hl
    subst this
    rw [List.perm_nil.1 h.symm]; rfl
  | some a =>
    obtain ⟨h1, h2⟩ := List.min?_eq_some_iff.1 hl
    exact (List.min?_eq_some_iff.2 ⟨h.mem_iff.1 h1, fun b hb => h2 b (h.mem_iff.2 hb)⟩).symm

end

section
variable {L : Layout} {M : Model} {r e : Ty}

/-- The due terms of a table's slots denote, slot by slot, the due deadlines of the instances they hold. -/
theorem dueSlots_rel (m : MachineV r e) {dopt n1 dtm n2 : Nat}
    (h1 : L.find? (Ty.option (Ty.timer m.state)) = some (dopt, n1)) (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (recs : r.den0) {now : Term} {tnow : Int} (hnow : now.denote M = .int tnow) :
    {St : List (InstSlot × Term)} → {sv : List (Bool × List Val)} → {ys : List (m.key.den × m.state.den)} →
    SlotsDen M (St.map (·.1.slot)) sv → (∀ p ∈ St, TimerOk M L m recs p.1 p.2) →
    Holds2 (ETab L m.key m.state) ys sv →
    ∃ os, Forall2 (DueRel M) (dueSlots dopt dtm St now) os ∧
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
      obtain ⟨os, h1', h2'⟩ := dueSlots_rel m h1 h2 recs hnow hS hT' (by simpa [Holds2, occupied] using hy)
      refine ⟨none :: os, ⟨⟨?_, fun _ h => nomatch h⟩, h1'⟩, by simpa using h2'⟩
      show (Term.and f _).denote M = _
      rw [hand, hf]; rfl
    | true =>
      match ys, hy with
      | y :: ys, ⟨hey, hy⟩ =>
        obtain ⟨os, h1', h2'⟩ := dueSlots_rel m h1 h2 recs hnow hS hT' hy
        have ht := hT (⟨f, tk, te⟩, tm) (by simp) hf y (hx ▸ hey)
        obtain ⟨his, hdl⟩ := timer_view m h1 h2 _ ht
        refine ⟨dueOf recs tnow (instOfD m y) :: os, ⟨⟨?_, fun d hd => ?_⟩, h1'⟩, ?_⟩
        · show (Term.and f (dueT dopt dtm tm now)).denote M = _
          rw [hand, dueT, hand, hf, his]
          unfold dueOf Step.timerOf MachineV.timerAt
          cases htm : Step.timerVal (m.timerFn (.inl ((instOfD m y).key, (instOfD m y).state, recs, ()), ())) with
          | none => simp [Val.toBool]
          | some p =>
            obtain ⟨dl, tg⟩ := p
            have hX := (hdl dl tg htm).1
            generalize Term.sel dtm 0 0 (Term.sel dopt 0 0 tm) = X at hX ⊢
            simp only [Term.denote, hX, hnow, Val.toBool, Val.toInt, Option.isSome_some, Bool.true_and,
              Option.bind_some]
            by_cases hle : dl ≤ tnow <;> simp [hle]
        · unfold dueOf Step.timerOf MachineV.timerAt at hd
          cases htm : Step.timerVal (m.timerFn (.inl ((instOfD m y).key, (instOfD m y).state, recs, ()), ())) with
          | none => rw [htm] at hd; cases hd
          | some p =>
            obtain ⟨dl, tg⟩ := p
            rw [htm] at hd
            simp only [Option.bind_some] at hd
            split at hd
            · cases hd; exact (hdl _ _ htm).1
            · cases hd
        · simp only [List.filterMap_cons, id, List.map_cons, h2']
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

end

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- Every machine's slots with their timers at the records, machines in order, and the condition that each machine's
`timer` fits (its source, and at every instance). -/
def timersAll : (ms : List (MachineV r e)) → PerMachine (MachineEnv L) ms → PerMachine (fun _ => Term) ms →
    (records : Term) → Except Refusal (PerMachine (fun _ => List (InstSlot × Term)) ms × Term)
  | [], .nil, .nil, _ => pure (.nil, tt)
  | m :: ms, .cons me mes, .cons x xs, records => do
    let (tc, c0) ← m.timerCode L
    let (tms, c) ← encodeTimers L m me tc x records
    let (rest, cs) ← timersAll ms mes xs records
    pure (.cons tms rest, andT c0 (andT c cs))

/-- The slots a clock line to `time` would pass the firing bound of, machines in order (`Step.lates`): of each
machine that fires at most `b` late, the slots due at `time - (b + 1)`; a machine with no bound has none. -/
def lateAll : (ms : List (MachineV r e)) → PerMachine (MachineEnv L) ms →
    PerMachine (fun _ => List (InstSlot × Term)) ms → Term → List (Term × Term)
  | [], .nil, .nil, _ => []
  | m :: ms, .cons me mes, .cons St tmss, time => match m.bound with
    | none => lateAll ms mes tmss time
    | some b => dueSlots me.dto me.dtm St (.sub time (.int (b + 1))) ++ lateAll ms mes tmss time

/-- Whether a clock line from `now` to `time` is timely (`Step.timely`), from the slots it would pass the firing bound
of (`lateAll`): it keeps the time, or passes none. -/
def timelyT (now time : Term) (lates : List (Term × Term)) : Term := .or (.eq time now) (.not (minDueT lates).1)

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- Every machine's timed slots are its table's slots, each with a timer term that denotes the timer its instance, if
any, waits for. -/
def TimersRel (M : Model) (L : Layout) {r e : Ty} (recs : r.den0) : (ms : List (MachineV r e)) →
    PerMachine (MachineEnv L) ms → PerMachine (fun _ => Term) ms → PerMachine (fun _ => List (InstSlot × Term)) ms →
      Prop
  | [], .nil, .nil, .nil => True
  | m :: ms, .cons me mes, .cons x xs, .cons St tmss =>
    (St.map (·.1) = instSlotsOf me.dd me.dt me.n x ∧ ∀ p ∈ St, TimerOk M L m recs p.1 p.2) ∧
      TimersRel M L recs ms mes xs tmss

/-- Whether every machine's `timer` fits: its source, and at every instance at the records. -/
def timersFit (S : Ty → Nat) {r e : Ty} (recs : r.den0) : {ms : List (MachineV r e)} → Step.Machines ms → Prop
  | _, .nil => True
  | m :: _, .cons insts rest => m.timerFits S ∧
      (∀ i ∈ insts, m.timerAppFits S (.inl (i.key, i.state, recs, ()))) ∧ timersFit S recs rest

/-- Every machine's timers: the condition holds exactly when every `timer` fits (`timersFit`), and wherever it holds
the timer terms denote the instances' timers. -/
theorem timersAll_encode (recs : v.records.den0) {records : Term}
    (hrec : RelV L v.records (Ty.up _ v.records_data recs) (records.denote M)) :
    (ms : List (MachineV v.records v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun _ => Term) ms) → (sms : Step.Machines ms) →
    MachinesRel M L T ms xs sms → {tmss : PerMachine (fun _ => List (InstSlot × Term)) ms} → {c : Term} →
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
    have hrec' : RelV L v.records (Ty.up _ m.records_data recs) (records.denote M) := hrec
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
theorem lateAll_rel (recs : v.records.den0) {time : Term} {t : Int} (htime : time.denote M = .int t) :
    (ms : List (MachineV v.records v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun _ => Term) ms) → (sms : Step.Machines ms) →
    MachinesRel M L T ms xs sms → {tmss : PerMachine (fun _ => List (InstSlot × Term)) ms} → TimersRel M L recs ms mes xs tmss →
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
    have hnow : (Term.sub time (.int (b + 1))).denote M = .int (t - (b + 1)) := by
      simp [Term.denote, htime, Val.toInt]
    obtain ⟨dd, n, dt, h1, _, _, _, _, _, _, _, _, _, _, _, _, dopt, n1, h3, dtm, n2, h4⟩ := me
    subst hsm
    have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_data tbl) x := htbl
    obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' h1
    rw [← instSlotsOf_slot] at hS
    have hzs : tms.map (·.1.slot) = (instSlotsOf dd dt n x).map InstSlot.slot := by
      rw [← show tms.map (·.1) = instSlotsOf dd dt n x from ht.1, List.map_map]; rfl
    rw [← hzs] at hS
    have hperm : (ys.map (instOfD m)).Perm (instancesOf T m tbl) := instancesOf_perm m tbl hp
    obtain ⟨os1, hf1, he1⟩ := dueSlots_rel m h3 h4 recs hnow hS ht.2 hh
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

theorem holds_eq_of {a b : Term} {x y : Int} (ha : a.denote M = .int x) (hb : b.denote M = .int y) :
    Holds M (.eq a b) ↔ x = y := by
  show (Val.beq _ _ : Bool) = true ↔ _
  simp [ha, hb, Val.beq]

/-- The timely term holds exactly when the clock line is timely, where every `timer` fits. -/
theorem timelyT_holds {shs : List (PendingShape v.event)} {S : SymState v} {s : State v}
    (hR : StateRel M L T shs S s) {st : Term} {time : Int} (hst : st.denote M = .int time)
    {mes : PerMachine (MachineEnv L) v.machines} {tmss : PerMachine (fun _ => List (InstSlot × Term)) v.machines} {ct : Term}
    (h0 : timersAll L v.machines mes S.machines S.records = .ok (tmss, ct)) (hct : Holds M ct) :
    Holds M (timelyT S.now st (lateAll L v.machines mes tmss st)) ↔ Step.timely s time = true := by
  have ET := timersAll_encode (T := T) s.records hR.records v.machines mes S.machines s.machines hR.machines h0
  obtain ⟨os, hF, hP⟩ := lateAll_rel (T := T) s.records hst v.machines mes S.machines s.machines hR.machines (ET.2 hct)
  obtain ⟨hhas, -⟩ := minDue_den hF
  rw [min?_perm hP] at hhas
  have hor : ∀ a c : Term, Holds M (.or a c) ↔ Holds M a ∨ Holds M c := fun _ _ => by
    simp [Holds, Term.denote, Val.toBool]
  have hnot : ∀ a : Term, Holds M (.not a) ↔ ¬ Holds M a := fun _ => by simp [Holds, Term.denote, Val.toBool]
  rw [timelyT, hor, hnot, timely_iff_lates, holds_eq_of hst hR.now]
  simp only [Holds, hhas, Val.toBool, Option.isSome_iff_ne_none, ne_eq, List.min?_eq_none_iff, Decidable.not_not]

end

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- What a round's start slots start: the pending slots of the requests, machine by machine, with how many, and the
own slots of the own commands and queries they queue, with how many. -/
structure RoundStarts where
  news : List PendingSlot
  newsCount : Term
  owns : List OwnSlot
  ownsCount : Term

/-- A round's start slots' requests and own commands and queries (`RoundStarts`). A round fires at most one
instance, so every request slot takes the round's next id `nid` and every own slot the round's queue place `q`. -/
def roundStarts (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (senv : StepEnv L shs) :
    (ms : List (MachineV r e)) → PerMachine (MachineEnv L) ms → PerMachine (fun _ => List StartSlot) ms → (nid q : Term) →
    Except Refusal RoundStarts
  | [], .nil, .nil, _, _ => pure ⟨[], .int 0, [], .int 0⟩
  | m :: ms, .cons me mes, .cons st sts, nid, q => do
    let js ← shapeIdxs shs ds ⟨[m.key], .machine m.name m.key⟩ (L.effectsOf e)
    let sp := st.map (splitStart senv.dE (L.effectsOf e).length (L.ownsOf e).length senv.dopt)
    let rq := if (L.ownsOf e).isEmpty then st else sp.map (·.1)
    let oq := if (L.ownsOf e).isEmpty then [] else sp.map (·.2)
    let rest ← roundStarts shs ds senv ms mes sts nid q
    pure ⟨entrySlots senv.dE senv.dP me.dk senv.pdflt js (rq.map (onceStart senv.dopt nid)) ++ rest.news,
      .add (startCount senv.dopt rq) rest.newsCount, ownItems (oq.map (onceStart senv.dopt q)) ++ rest.owns,
      .add (startCount senv.dopt oq) rest.ownsCount⟩

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- A machine's own start slots where they start at most one effect: each flagged slot holds it at the queue place
`q0`. -/
theorem own_once (m : MachineV v.records v.event) {dopt nopt : Nat}
    (hopt : L.find? (Ty.option (.dsl .effect [v.event])) = some (dopt, nopt)) {ws : List StartSlot}
    {effs : List (Sender × EffectV v.event)} (h : StartSlots M L T m ws effs) (hone : effs.length ≤ 1) {q : Term}
    {q0 : Nat} (hq : q.denote M = .int (q0 : Int)) :
    (startCount dopt ws).denote M = .int effs.length ∧
      OwnRelE M L (ownItems (ws.map (onceStart dopt q))) (effs.map (·.2)) q0 := by
  obtain ⟨α, κ, F, E, items, svX, hX, hh, hEp, -, rfl⟩ := h
  have hcount := startCount_den m hopt κ F hX hh hEp
  obtain ⟨svS, ys, hS', hyp, hy⟩ := once_starts m hopt κ F hX hh hEp hone hq
  refine ⟨hcount, ?_⟩
  obtain ⟨sv', zs, h1, -, h3, h4, h5⟩ := mapView_den (M := M) (Q := fun (y : (Sender × EffectV v.event) × Nat) z =>
    z = (y.1.2, y.2)) (E' := EOwn L v.event) RankedStart.slot OwnSlot.slot (fun s => ⟨s.flag, s.id, s.effect⟩)
    (fun _ => rfl) (by
      rintro ⟨⟨snd, eff⟩, id⟩ ⟨f, a, b, c⟩ ⟨k, zk, zx, hvs, -, -, hzx⟩
      simp only [RankedStart.slot, Term.denotes, List.cons.injEq, and_true] at hvs
      exact ⟨(eff, id), ⟨zx, by simp [OwnSlot.slot, Term.denotes, hvs.1, hvs.2.2], hzx⟩, rfl⟩) hS' hy
  have key : ∀ (ys : List ((Sender × EffectV v.event) × Nat)) (zs : List (EffectV v.event × Nat)),
      Forall2 (fun y z => z = (y.1.2, y.2)) ys zs → zs = ys.map fun y => (y.1.2, y.2) := by
    intro ys zs h
    induction ys generalizing zs with
    | nil => cases zs <;> simp_all [Forall2]
    | cons y ys ih => match zs, h with
      | z :: zs, ⟨hz, h⟩ => simp [hz, ih zs h]
  refine ⟨sv', zs, by simpa [ownItems, List.map_map, Function.comp_def] using h1, h3, h4, ?_⟩
  rw [key ys zs h5, List.zipIdx_map]
  exact hyp.map _

/-- T2 for a round's start slots: where they start at most one effect in all, the pending slots hold, where flagged,
the request for it at the id `nid`, the own slots the own command or query at the place `q`, and the count terms
denote how many of each there are. -/
theorem roundStarts_rel {P : List AnySite} (hP : SitesUnique P) {shs : List (PendingShape v.event)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × ExternalDeclaredV)}
    (senv : StepEnv L shs) {nid q : Term} {n0 q0 : Nat}
    (hn : nid.denote M = .int n0) (hq : q.denote M = .int q0) :
    (ms : List (MachineV v.records v.event)) → (mes : PerMachine (MachineEnv L) ms) → (sts : PerMachine (fun _ => List StartSlot) ms) →
    (effss : PerMachine (fun _ => List (Sender × EffectV v.event)) ms) → StartsRel M L T ms sts effss →
    effss.toList.flatten.length ≤ 1 → (∀ x ∈ effss.toList.flatten, x.2.Reach P) →
    (∀ x ∈ effss.toList.flatten, ShapedFrom shs ds x.1 x.2) →
    {news : List PendingSlot} → {cnt : Term} → {owns : List OwnSlot} → {ocnt : Term} →
    roundStarts L shs ds senv ms mes sts nid q = .ok ⟨news, cnt, owns, ocnt⟩ →
    cnt.denote M = .int (Step.reqsOf effss.toList.flatten).length ∧
      NewsRel M L shs ds news (Step.reqsOf effss.toList.flatten) n0 ∧
      ocnt.denote M = .int (Step.queuedOf effss.toList.flatten).length ∧
      OwnRel M L owns (Step.queuedOf effss.toList.flatten) q0
  | [], .nil, .nil, .nil, _, _, _, _, news, cnt, owns, ocnt, henc => by
    simp only [roundStarts, pure, Except.pure, Except.ok.injEq, RoundStarts.mk.injEq] at henc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := henc
    exact ⟨rfl, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩, rfl, ownRel_nil q0⟩
  | m :: ms, .cons me mes, .cons st sts, .cons effs effss, ⟨hst, hrest⟩, hone, hreach, hshaped, news, cnt, owns, ocnt,
    henc => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dk, nk, h1⟩ := me
    obtain ⟨js, h2, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, k, orest, ko⟩, h3, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    rw [PerMachine.toList_cons, List.flatten_cons, List.length_append] at hone
    have hparts : StartSlots M L T m (if (L.ownsOf v.event).isEmpty then st else (st.map
          (splitStart senv.dE (L.effectsOf v.event).length (L.ownsOf v.event).length senv.dopt)).map (·.1)) (Step.reqsOf effs) ∧
        (startCount senv.dopt (if (L.ownsOf v.event).isEmpty then [] else (st.map
          (splitStart senv.dE (L.effectsOf v.event).length (L.ownsOf v.event).length senv.dopt)).map (·.2))).denote M =
          .int (Step.queuedOf effs).length ∧
        OwnRel M L (ownItems ((if (L.ownsOf v.event).isEmpty then [] else (st.map
          (splitStart senv.dE (L.effectsOf v.event).length (L.ownsOf v.event).length senv.dopt)).map (·.2)).map
          (onceStart senv.dopt q))) (Step.queuedOf effs) q0 := by
      by_cases ho : (L.ownsOf v.event).isEmpty
      · have hall := startSlots_requests (List.isEmpty_iff.1 ho) m hst
        have hr : Step.reqsOf effs = effs := List.filter_eq_self.2 hall
        have hq0 : Step.queuedOf effs = [] := Step.queuedOf_eq_nil hall
        simp only [ho, ↓reduceIte]
        rw [hr, hq0]
        exact ⟨hst, rfl, ownRel_nil q0⟩
      · simp only [ho, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hreq, hown⟩ := startSlots_split senv.hE senv.hopt m hst
        have hlen : (effs.filter (!·.2.isRequest)).length ≤ 1 :=
          Nat.le_trans (List.length_filter_le _ _) (by omega)
        obtain ⟨hcO, hO⟩ := own_once m senv.hopt (by simpa only [List.map_map, Function.comp_def] using hown) hlen hq
        refine ⟨by simpa only [List.map_map, Function.comp_def] using hreq, ?_, ?_⟩
        · simpa only [List.map_map, Function.comp_def, Step.length_queuedOf] using hcO
        · unfold OwnRel; rw [Step.queuedOf_effect]; simpa only [List.map_map, Function.comp_def] using hO
    obtain ⟨hR, hcO, hO⟩ := hparts
    obtain ⟨α, κ, F, E, items, svX, hX, hh, hEp, _, heffs⟩ := hR
    have hcount := startCount_den m senv.hopt κ F hX hh hEp
    have hreqlen : (Step.reqsOf effs).length ≤ 1 := Nat.le_trans (List.length_filter_le _ _) (by omega)
    obtain ⟨svS, ys, hS, hyp, hy⟩ := once_starts m senv.hopt κ F hX hh hEp (heffs ▸ hreqlen) hn
    rw [← heffs] at hyp hcount
    have hmem : ∀ x ∈ ys, x.1 ∈ Step.reqsOf effs := fun x hx => List.fst_mem_of_mem_zipIdx (hyp.mem_iff.1 hx)
    have hr : ∀ x ∈ ys, x.1.2.Reach P := fun x hx => hreach x.1 (by simp [(List.mem_filter.1 (hmem x hx)).1])
    have hrq : ∀ x ∈ ys, x.1.2.isRequest = true := fun x hx => (List.mem_filter.1 (hmem x hx)).2
    have hat : ∀ x ∈ ys, ShapedFrom shs ds x.1.1 x.1.2 :=
      fun x hx => hshaped x.1 (by simp [(List.mem_filter.1 (hmem x hx)).1])
    obtain ⟨sv1, zs1, hS1, -, hw1, hh1, hq1⟩ :=
      entrySlots_rel hP m hshs h2 senv.hE senv.hPE h1 senv.pdflt hS hy hr hat hrq
    obtain ⟨hk, hnews, hko, hown⟩ := roundStarts_rel hP hshs senv hn hq ms mes sts effss hrest (by omega)
      (fun x h => hreach x (by simp [h])) (fun x h => hshaped x (by simp [h])) h3
    have hor : effs.length = 0 ∨ effss.toList.flatten.length = 0 := by omega
    simp only [Step.reqsOf, Step.queuedOf, PerMachine.toList_cons, List.flatten_cons, List.filter_append,
      List.filterMap_append, List.length_append] at hk hnews hko hown ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Term.denote, hcount, hk, Val.toInt]; push_cast; rfl
    · have h1 : NewsRel M L shs ds _ (Step.reqsOf effs) n0 := ⟨sv1, zs1, hS1, hw1, hh1, ys, hyp, hq1⟩
      obtain ⟨a, b, c, d, e, f, g, h⟩ := hnews
      rcases hor with h0 | h0
      · rw [List.length_eq_zero_iff.1 h0] at h1 ⊢
        exact newsRel_append h1 ⟨a, b, c, d, e, f, g, h⟩
      · rw [List.length_eq_zero_iff.1 h0] at g ⊢
        exact newsRel_append h1 ⟨a, b, c, d, e, f, g, h⟩
    · simp only [Term.denote, hcO, hko, Val.toInt]; push_cast; rfl
    · rcases hor with h0 | h0
      · rw [List.length_eq_zero_iff.1 h0] at hO ⊢
        exact ownRel_append hO (by simpa using hown)
      · rw [List.length_eq_zero_iff.1 h0] at hown ⊢
        obtain ⟨a, b, c, d, e, f⟩ := hown
        exact ownRel_append hO ⟨a, b, c, d, e, by simpa using f⟩

end

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- Every machine's key term the clock line names: the machine at `j` the key term `k`, every other none. -/
def selTerms : {ms : List (MachineV r e)} → Option (Fin ms.length × Term) → PerMachine (fun _ => Option Term) ms
  | [], _ => .nil
  | _ :: _, none => .cons none (selTerms none)
  | _ :: _, some (⟨0, _⟩, k) => .cons (some k) (selTerms none)
  | _ :: _, some (⟨j + 1, h⟩, k) => .cons none (selTerms (some (⟨j, Nat.lt_of_succ_lt_succ h⟩, k)))

/-- The key code of the key term a clock line names of a machine, if any. -/
def keyCode (m : MachineV r e) : Option Term → Except Refusal (Option (Code m.key))
  | none => pure none
  | some k => some <$> Code.ofDataE m.key k

/-- Every machine's part of a clock line's firing, machines in order, with the key term the line names of it. -/
def encodeFires : (ms : List (MachineV r e)) → PerMachine (MachineEnv L) ms →
    PerMachine (fun _ => List (InstSlot × Term)) ms → PerMachine (fun _ => Option Term) ms → (records now : Term) →
    Except Refusal (PerMachine (fun _ => FireOut) ms × Term)
  | [], .nil, .nil, .nil, _, _ => pure (.nil, tt)
  | m :: ms, .cons me mes, .cons St tmss, .cons k? sels, records, now => do
    let (fx, c1) ← m.effect.code L
    let kc? ← keyCode m k?
    let (o, c) ← encodeFire L m me fx St kc? records now
    let (os, cs) ← encodeFires ms mes tmss sels records now
    pure (.cons o os, andT c1 (andT c cs))

/-- Whether the timer a clock line names is found: every machine it names fires an instance. -/
def foundT : (ms : List (MachineV r e)) → PerMachine (fun _ => FireOut) ms → PerMachine (fun _ => Option Term) ms → Term
  | [], .nil, .nil => tt
  | _ :: ms, .cons _ os, .cons none sels => foundT ms os sels
  | _ :: ms, .cons o os, .cons (some _) sels => .and o.hit (foundT ms os sels)

/-- What a clock line's step encodes: whether time moves forward, whether the line is timely, whether the timer it
names is found, and the step's end. -/
structure ClockOut (v : ServiceV) where
  forward : Term
  timely : Term
  found : Term
  finish : FinishOut v

/-- Whether the clock line takes place: time moves forward, the line is timely and its timer is found. -/
def ClockOut.taken {v : ServiceV} (o : ClockOut v) : Term := andT o.forward (andT o.timely o.found)

/-- A clock line's step from the state terms: the timer `tm` names, if any, fires at the line's time `time`, then the
step's end from the requests and own effects it starts. Each part's condition is asked only where the step reaches it;
the second term is the codes' condition. -/
def encodeClock (P : List AnySite) (live : Option (List SiteId)) (v : ServiceV) (shs : List (PendingShape v.event))
    (senv : ServiceEnv L v shs) (fin : ServiceCode v) (S : SymState v) (time : Term)
    (tm : Option (Fin v.machines.length × Term)) : Except Refusal (Encoded (ClockOut v)) := do
  let sels := selTerms tm
  let (tmss, ct) ← timersAll L v.machines senv.machines S.machines S.records
  let lates := lateAll L v.machines senv.machines tmss time
  let (os, cf) ← encodeFires L v.machines senv.machines tmss sels S.records time
  let ⟨news, n, owns, no⟩ ← roundStarts L shs v.declared senv.toStepEnv v.machines senv.machines (os.map (·.starts)) S.nextId (.int 0)
  let found := foundT v.machines os sels
  let ⟨fo, cfin, cfx⟩ ← encodeFinish L T P live v shs senv fin.apply fin.invariants time S.fresh S.pending
    ⟨S.records, os.map (·.table), .share (.add S.nextId n), news, owns, .share (.add (.int 0) no), []⟩
  let forward := Term.le S.now time
  pure ⟨⟨forward, timelyT S.now time lates, found, fo⟩, .ite forward (andT ct (andT cf (.ite found cfin tt))) tt, cfx⟩

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- What a clock line's firing leaves, in the form the step's end continues: the requests among the effects written
at the next ids and the own commands and queries queued, from the state at the line's time. -/
theorem fired_done {shs : List (PendingShape v.event)} (s : State v) (time : Int)
    {s' : State v} {effs : List (Sender × EffectV v.event)} (hs' : s' = { s with now := time, machines := s'.machines })
    {tables : PerMachine (fun _ => Term) v.machines} {nextId queued : Term} {news : List PendingSlot}
    {owns : List OwnSlot} {records fresh : Term}
    (hrec : RelV L v.records (Ty.up _ v.records_data s.records) (records.denote M))
    (hfresh : fresh.denote M = .int (Int.ofNat s.fresh)) (hms : MachinesRel M L T v.machines tables s'.machines)
    (hn : nextId.denote M = .int ((s.nextId + (Step.reqsOf effs).length : Nat) : Int))
    (hnews : NewsRel M L shs v.declared news (Step.reqsOf effs) s.nextId)
    (hq : queued.denote M = .int ((0 + (Step.queuedOf effs).length : Nat) : Int))
    (hown : OwnRel M L owns (Step.queuedOf effs) 0) :
    AccRel M L T shs { state := { s with now := time } } ⟨records, tables, nextId, news, owns, queued, []⟩
      fresh 0
      (Step.start { state := s' } effs) := by
  refine ⟨s.records, s'.machines, s.fresh, [], Step.reqsOf effs, Step.queuedOf effs, fun ps hps => ?_, hrec, hms,
    hfresh, hn, hnews, by simpa using hq, by simpa using hown, eventsRel_nil⟩
  have hn' : s'.nextId = s.nextId := by rw [hs']
  rw [Step.start_requests _ effs ps (by rw [hn']; exact hps)]
  have hl := forall2_zipIdx_length _ _ hps
  rw [hs']
  simp [Step.Acc.wrote, Step.Acc.queued, hl]

end

section
variable (S : Ty → Nat) {r e : Ty}

/-- Whether a clock line's `effect`s fit, machines in order: each machine's source, and applied at the state the
firing instance enters. -/
def firesFit (recs : r.den0) (now : Int) : {ms : List (MachineV r e)} → Step.Sel ms → Step.Machines ms → Prop
  | _, .nil, .nil => True
  | m :: _, .cons k? ks, .cons insts rest => (m.effect.fits S).1 ∧
      (∀ i ∈ insts, Step.firesOpt m recs now k? i = true → ∀ dl tg, Step.timerOf recs i = some (dl, tg) →
        m.effect.appFits S (.inl (i.key, tg, recs, now, ()), ())) ∧
      firesFit recs now ks rest

/-- Whether a clock line's functions fit: every `timer` at every instance, and the `effect` where the line's timer
fires. -/
def clockFit {v : ServiceV} (s : State v) (t : Option (TimerRef v)) : Prop :=
  timersFit S s.records s.machines ∧ firesFit S s.records s.now (Step.TimerRef.sel t) s.machines

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- Each machine's key term denotes the key the line names of it, and none where it names none. -/
def SelRel (M : Model) (L : Layout) {r e : Ty} : (ms : List (MachineV r e)) → PerMachine (fun _ => Option Term) ms →
    Step.Sel ms → Prop
  | [], .nil, .nil => True
  | _ :: ms, .cons none sels, .cons none ks => SelRel M L ms sels ks
  | m :: ms, .cons (some kt) sels, .cons (some k) ks =>
    RelV L m.key (Ty.up _ m.key_data k) (kt.denote M) ∧ SelRel M L ms sels ks
  | _ :: _, .cons _ _, .cons _ _ => False

theorem selRel_none {r e : Ty} : (ms : List (MachineV r e)) →
    SelRel M L ms (selTerms (ms := ms) none) (Step.Sel.none ms)
  | [] => trivial
  | _ :: ms => selRel_none ms

theorem selRel_at {r e : Ty} : (ms : List (MachineV r e)) → (j0 : Fin ms.length) → (k : (ms.get j0).key.den0) →
    (kt : Term) → RelV L (ms.get j0).key (Ty.up _ (ms.get j0).key_data k) (kt.denote M) →
    SelRel M L ms (selTerms (some (j0, kt))) (Step.Sel.at j0 k)
  | [], j0, _, _, _ => j0.elim0
  | _ :: ms, ⟨0, _⟩, _, _, hrel => ⟨hrel, selRel_none ms⟩
  | _ :: ms, ⟨j0 + 1, hj⟩, k, kt, hrel => selRel_at ms ⟨j0, Nat.lt_of_succ_lt_succ hj⟩ k kt hrel

/-- The timer term of a clock line relates to the timer it names. -/
theorem selRel_of_den {tm : Option (Fin v.machines.length × Term)} {t : Option (TimerRef v)}
    (h : TimerDen M L v tm t) : SelRel M L v.machines (selTerms tm) (Step.TimerRef.sel t) := by
  match tm, t, h with
  | none, none, _ => exact selRel_none v.machines
  | some (j, kt), some t, ⟨hj, hrel⟩ =>
    subst hj
    exact selRel_at v.machines _ t.key kt hrel

/-- Every machine's part of a clock line's firing: the condition holds exactly when its functions fit (`firesFit`), and
wherever it holds the found term says whether `Step.fireSel` finds the timer, and where it does the new tables
denote the machines after it and the start slots hold its effects, machine by machine. -/
theorem fires_encode (recs : v.records.den0) (tnow : Int) {records now : Term}
    (hrec : RelV L v.records (Ty.up _ v.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow) :
    (ms : List (MachineV v.records v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun _ => Term) ms) → (sms : Step.Machines ms) →
    MachinesRel M L T ms xs sms → (∀ m ∈ ms, m.key.ordered T = true) →
    {tmss : PerMachine (fun _ => List (InstSlot × Term)) ms} → TimersRel M L recs ms mes xs tmss →
    {sels : PerMachine (fun _ => Option Term) ms} → {sel : Step.Sel ms} → SelRel M L ms sels sel →
    {os : PerMachine (fun _ => FireOut) ms} → {c : Term} → encodeFires L ms mes tmss sels records now = .ok (os, c) →
    (Holds M c ↔ firesFit L.count recs tnow sel sms) ∧
    (Holds M c → ∃ fb, (foundT ms os sels).denote M = .bool fb ∧
      match Step.fireSel recs tnow sel sms with
      | none => fb = false
      | some (sms', effs) => fb = true ∧ MachinesRel M L T ms (os.map (·.table)) sms' ∧
          ∃ effss, StartsRel M L T ms (os.map (·.starts)) effss ∧ effss.toList.flatten = effs)
  | [], .nil, .nil, .nil, _, _, .nil, _, .nil, .nil, _, os, c, henc => by
    simp only [encodeFires, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    exact ⟨by simp [firesFit, holds_tt], fun _ => ⟨true, rfl, rfl, trivial, .nil, trivial, rfl⟩⟩
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, hord, .cons tms tmss, ⟨ht, htr⟩,
      .cons kt? sels, .cons k? ks, hsel, os, c, henc => by
    obtain ⟨⟨fx, c1⟩, h2, henc⟩ := bind_ok.1 henc
    obtain ⟨kc?, h2b, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c2⟩, h3, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨os', c3⟩, h4, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    subst hsm
    have hrec' : RelV L v.records (Ty.up _ m.records_data recs) (records.denote M) := hrec
    have hord' : ∀ m' ∈ ms, m'.key.ordered T = true := fun m' hm => hord m' (by simp [hm])
    have ho := hord m (by simp)
    have hparts : KcRel M L m kc? k? ∧ SelRel M L ms sels ks := by
      match kt?, k?, hsel with
      | none, none, hs => cases pure_ok.1 h2b; exact ⟨trivial, hs⟩
      | some kt, some k, ⟨hr, hs⟩ =>
        cases hx : Code.ofDataE m.key kt with
        | error => simp [keyCode, hx, Functor.map, Except.map] at h2b
        | ok kc =>
          simp only [keyCode, hx, Functor.map, Except.map, Except.ok.injEq] at h2b
          subst h2b
          exact ⟨(rel_ofTerm (need_ok.1 hx) _).2 hr, hs⟩
    have hsr := hparts.2
    have hkc := hparts.1
    have IH := fires_encode recs tnow hrec hnow ms mes xs sms hrest hord' htr hsr h4
    refine ⟨?_, fun hc => ?_⟩
    · have e1 := (m.effect.code_exact (M := M) h2).1
      simp only [firesFit]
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
      have hfound : (foundT (m :: ms) (.cons o os') (.cons kt? sels)).denote M =
          .bool ((k?.isNone || (instancesOf T m tbl).any (Step.firesOpt m recs tnow k?)) && fb') := by
        match kt?, k?, hsel with
        | none, none, _ => simpa [foundT] using hf'
        | some kt, some k, _ =>
          show (Term.and o.hit (foundT ms os' sels)).denote M = _
          rw [show (Term.and o.hit (foundT ms os' sels)).denote M =
            .bool ((o.hit.denote M).toBool && ((foundT ms os' sels).denote M).toBool) from rfl, hhit, hf']
          rfl
      refine ⟨_, hfound, ?_⟩
      simp only [Step.fireSel]
      rw [fireOne_cons (T := T) m ho recs tnow k? (instancesOf_ok (T := T) m tbl)]
      cases hb : (k?.isNone || (instancesOf T m tbl).any (Step.firesOpt m recs tnow k?)) with
      | false => simp
      | true =>
        simp only [ite_true, Option.bind_some, Bool.true_and]
        revert hm'
        cases Step.fireSel recs tnow ks sms with
        | none => intro hm'; simpa using hm'
        | some p =>
          obtain ⟨sms', effs⟩ := p
          rintro ⟨rfl, hrel, effss, hst, hfl⟩
          refine ⟨rfl, ⟨⟨tbl', ht', ?_⟩, hrel⟩, .cons ((instancesOf T m tbl).flatMap fun a => (sentBy m Step.Instance.key
            (fun i => firedOpt m recs tnow (Step.firesOpt m recs tnow k? i) i) a).toList) effss,
            ⟨⟨_, Step.Instance.key, _, E, _, svX, hX, hhX, hEp,
            instancesOk_lt (T := T) m ho (instancesOf_ok (T := T) m tbl), rfl⟩, hst⟩, ?_⟩
          · rw [hi']
          · rw [PerMachine.toList_cons, List.flatten_cons, hfl]

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- What a clock line's firing terms say, where the timers' and the firing's conditions hold: whether the line finds
its timer, and where it does, the step's end continues from what the firing leaves. -/
theorem clock_parts {P : List AnySite} {E : List AnyEffectSite} (chk : Checked P E T v)
    {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (s : State v) (hinv : Step.Inv P s) (time : Int) (t : Option (TimerRef v))
    {S : SymState v} (hR : StateRel M L T shs S s) {st : Term} (hst : st.denote M = .int time)
    {tm : Option (Fin v.machines.length × Term)} (htm : TimerDen M L v tm t) (senv : ServiceEnv L v shs)
    {tmss : PerMachine (fun _ => List (InstSlot × Term)) v.machines} {ct : Term}
    (h0 : timersAll L v.machines senv.machines S.machines S.records = .ok (tmss, ct))
    {os : PerMachine (fun _ => FireOut) v.machines} {cf : Term}
    (h1 : encodeFires L v.machines senv.machines tmss (selTerms tm) S.records st = .ok (os, cf))
    {news : List PendingSlot} {n : Term} {owns : List OwnSlot} {no : Term}
    (h2 : roundStarts L shs v.declared senv.toStepEnv v.machines senv.machines (os.map (·.starts)) S.nextId (.int 0) =
      .ok ⟨news, n, owns, no⟩)
    (hct : Holds M ct) (hcf : Holds M cf) :
    ∃ fb, (foundT v.machines os (selTerms tm)).denote M = .bool fb ∧
      match Step.fire { s with now := time } t with
      | none => fb = false
      | some (s', effs) => fb = true ∧
          AccRel M L T shs { state := { s with now := time } }
            ⟨S.records, os.map (·.table), .share (.add S.nextId n), news, owns, .share (.add (.int 0) no), []⟩
            S.fresh 0 (Step.start { state := s' } effs) ∧
          Step.Inv P s' ∧ Step.EffsReach P effs ∧ Step.EffsFrom v effs := by
  have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
  have ET := timersAll_encode (T := T) s.records hR.records v.machines senv.machines S.machines s.machines hR.machines h0
  obtain ⟨fb, hfb, hm⟩ := (fires_encode (T := T) s.records time hR.records hst v.machines senv.machines S.machines s.machines
    hR.machines hord (ET.2 hct) (selRel_of_den htm) h1).2 hcf
  refine ⟨fb, hfb, ?_⟩
  have hfire : Step.fire { s with now := time } t =
      (Step.fireSel s.records time (Step.TimerRef.sel t) s.machines).map fun x =>
        ({ s with now := time, machines := x.1 }, x.2) := rfl
  rw [hfire]
  revert hm
  cases hsel : Step.fireSel s.records time (Step.TimerRef.sel t) s.machines with
  | none => intro hm; exact hm
  | some p =>
    obtain ⟨sms', effs⟩ := p
    rintro ⟨rfl, hrel, effss, hst', hfl⟩
    have hf : Step.fire { s with now := time } t = some ({ s with now := time, machines := sms' }, effs) := by
      rw [hfire, hsel]; rfl
    have hinv0 : Step.Inv P ({ s with now := time } : State v) := hinv.congr rfl rfl
    obtain ⟨hinv', hreach, hfrom⟩ := Step.fire_inv chk.machines _ hinv0 t hf
    obtain ⟨hcnt, hnews, hcntO, hown⟩ := roundStarts_rel chk.sites hshs senv.toStepEnv hR.nextId (q0 := 0) rfl v.machines senv.machines _ effss
      hst' (hfl ▸ (Step.mem_fire_effs hf).1) (fun x hx => hreach x (hfl ▸ hx))
      (fun x hx => hshp x (hfrom x (hfl ▸ hx))) h2
    rw [hfl] at hcnt hnews hcntO hown
    have hnid : (Term.share (.add S.nextId n)).denote M =
        .int ((s.nextId + (Step.reqsOf effs).length : Nat) : Int) := by
      rw [Term.denote_share]; simp only [Term.denote, hR.nextId, hcnt, Val.toInt]; push_cast; rfl
    have hq : (Term.share (.add (.int 0) no)).denote M = .int ((0 + (Step.queuedOf effs).length : Nat) : Int) := by
      rw [Term.denote_share]; simp only [Term.denote, hcntO, Val.toInt]; push_cast; rfl
    exact ⟨rfl, fired_done (shs := shs) s time rfl hR.records hR.fresh hrel hnid hnews hq hown, hinv', hreach, hfrom⟩

/-- What a clock line's terms say of its result `r` from the state `s`, for the line to `time`. -/
def ClockOut.Rel (M : Model) (L : Layout) (T : List TypeDecl) {v : ServiceV} (shs : List (PendingShape v.event))
    (s : State v) (time : Int) (o : ClockOut v) (r : Result v) : Prop :=
  if (o.forward.denote M).toBool then
    if (o.timely.denote M).toBool then
      if (o.found.denote M).toBool then Finished M L T shs o.finish s { state := { s with now := time } } .accepted r
      else r = ⟨s, .refused .timerNotDue, [], []⟩
    else r = ⟨s, .refused .timerLate, [], []⟩
  else r = ⟨s, .refused .clockBackwards, [], []⟩

/-- A clock line: where the codes' conditions hold, the condition holds exactly when, for a time not before the
state's, the timers' and the firing's functions fit and, where the line's timer fires, the step's end fits; wherever
it holds, a time before the state's is Invalid, a timer the line names that no instance holds due is Invalid, and
otherwise time moves to the line's, the timer fires and the step ends as its end terms say (`Finished`), the cascade
it starts waiting only on own effects the own slots code. -/
theorem clock_encode {P : List AnySite} {E : List AnyEffectSite} (chk : Checked P E T v)
    {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (s : State v) (hinv : Step.Inv P s) (time : Int) (t : Option (TimerRef v))
    {fin : ServiceCode v} (hfin : ServiceCode.of L v = .ok fin) (hcf0 : Holds M fin.fits)
    {S : SymState v} (hR : StateRel M L T shs S s) {st : Term} (hst : st.denote M = .int time)
    {tm : Option (Fin v.machines.length × Term)} (htm : TimerDen M L v tm t)
    (senv : ServiceEnv L v shs)
    {o : ClockOut v} {cond cfx : Term}
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn T b o = .ok b' → J b')
    (hJ : ∀ s' effs a1, Step.fire { s with now := time } t = some (s', effs) →
      Step.start { state := s' } effs = .ok a1 → J a1)
    (henc : encodeClock L T P live v shs senv fin S st tm = .ok ⟨o, cond, cfx⟩)
    (hcfx : Holds M cfx) :
    let r := step T v s (.clock time t)
    (Holds M cond ↔ (s.now ≤ time →
      clockFit L.count { s with now := time } t ∧
      ∀ s' effs, Step.fire { s with now := time } t = some (s', effs) →
        finishFits L.count T shs (Step.start { state := s' } effs))) ∧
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
  obtain ⟨⟨fo, cfin, cfx'⟩, h3, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
  have ET := timersAll_encode (T := T) s.records hR.records v.machines senv.machines S.machines s.machines hR.machines h0
  have hfw : (Term.le S.now st).denote M = .bool (decide (s.now ≤ time)) := by
    simp only [Term.denote, hR.now, hst, Val.toInt]
  let s0 : State v := { s with now := time }
  have hinv0 : Step.Inv P s0 := hinv.congr rfl rfl
  have fin : ∀ s' effs, Step.fire s0 t = some (s', effs) → Step.Inv P s' → Step.EffsReach P effs →
      Step.EffsFrom v effs →
      AccRel M L T shs { state := s0 }
        ⟨S.records, os.map (·.table), .share (.add S.nextId n), news, owns, .share (.add (.int 0) no), []⟩
        S.fresh 0 (Step.start { state := s' } effs) → _ := fun s' effs hfire hinv' hreach hfrom hdone =>
    finish_encode chk hshs hshp happ hca hci hcinv senv s .accepted { state := s0 } rfl hinv0 hst hR.pending hdone
      (fun a1 h => ⟨Step.start_inv { state := s' } effs hinv' hreach hfrom h,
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
          hord (ET.2 (ET.1.2 htf)) (selRel_of_den htm) h1
        refine ⟨⟨htf, FE.1.1 hcf⟩, fun s' effs hfire => ?_⟩
        obtain ⟨fb, hfb, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 (ET.1.2 htf) hcf
        rw [hfire] at hm
        obtain ⟨rfl, hdone, hinv', hreach, hfrom⟩ := hm
        rw [holds_ite, hfb] at hrest
        simp only [toBool_bool, ite_true] at hrest
        exact ((fin s' effs hfire hinv' hreach hfrom hdone).1).1 hrest
      · rintro ⟨⟨htf, hff⟩, hfit⟩
        have FE := fires_encode (T := T) s.records time hR.records hst v.machines senv.machines S.machines s.machines hR.machines
          hord (ET.2 (ET.1.2 htf)) (selRel_of_den htm) h1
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
      show if ((timelyT S.now st lates).denote M).toBool then _ else _
      by_cases htl : Step.timely s time = true
      case neg =>
        have hf : ((timelyT S.now st lates).denote M).toBool = false := by
          cases h : ((timelyT S.now st lates).denote M).toBool
          · rfl
          · exact absurd (hT.1 h) htl
        have hcr : Step.clockRefusal s time = some .timerLate := by
          unfold Step.clockRefusal; simp [hlt, htl]
        simp only [hf, Bool.false_eq_true, ite_false, r, step, Step.begin, Step.Begun.finish_done, hcr]
      have hcr : Step.clockRefusal s time = none := Step.clockRefusal_none.2 ⟨hlt, htl⟩
      simp only [show ((timelyT S.now st lates).denote M).toBool = true from hT.2 htl, ite_true]
      obtain ⟨fb, hfb, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 hct hcf
      show if ((foundT v.machines os (selTerms tm)).denote M).toBool then _ else _
      rw [hfb]
      revert hm
      cases hfire : Step.fire { s with now := time } t with
      | none =>
        intro hm; subst hm
        simp only [toBool_bool, Bool.false_eq_true, ite_false, r, step, Step.begin, hcr]
        rw [show ({ s with now := time } : State v) = s0 from rfl, hfire]
        rfl
      | some p =>
        obtain ⟨s', effs⟩ := p
        rintro ⟨rfl, hdone, hinv', hreach, hfrom⟩
        simp only [toBool_bool, ite_true]
        rw [holds_ite, hfb] at hrest
        simp only [toBool_bool, ite_true] at hrest
        have hr : r = Step.finish T s (Step.start { state := s' } effs) .accepted := by
          simp only [r, step, Step.begin, hcr]
          rw [show ({ s with now := time } : State v) = s0 from rfl, hfire]
          rfl
        rw [hr]
        exact (fin s' effs hfire hinv' hreach hfrom hdone).2 hrest
    · have hlt : time < s.now := by omega
      have hcr : Step.clockRefusal s time = some .clockBackwards := by unfold Step.clockRefusal; simp [hlt]
      simp only [ht, decide_false, toBool_bool, Bool.false_eq_true, ite_false, r, step, Step.begin, Step.Begun.finish_done, hcr]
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
