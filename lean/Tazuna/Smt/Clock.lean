import Tazuna.Smt.Fire
import Tazuna.Smt.Finish

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def dueOf {d e : Ty} {m : MachineV T d e} (dat : d.den0 T) (now : Int) (i : Step.Instance m) : Option Int :=
  (Step.timerOf dat i).bind fun (due, _) => if due ≤ now then some due else none

def dueSlots {L : Layout} {d e : Ty} {m : MachineV T d e} (O : Found L (Ty.option (Ty.timer m.state))) (dtm : Nat)
    (St : List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) (now : Term .int) : List (Term .bool) :=
  St.map fun (⟨f, _, _⟩, tm) => .and f (dueT O.d dtm (O.view tm) now)

section
variable {M : SolverModel}

def DueRel (M : SolverModel) (t : Term .bool) (o : Option Int) : Prop := t.denote M = .bool o.isSome

theorem anyDue_den : {ts : List (Term .bool)} → {os : List (Option Int)} → Forall2 (DueRel M) ts os →
    (anyT ts).denote M = .bool !(os.filterMap id).isEmpty
  | [], [], _ => rfl
  | u :: ts, o :: os, ⟨hu, hs⟩ => by
    have h := anyDue_den hs
    show Val.bool ((u.denote M).toBool || ((anyT ts).denote M).toBool) = _
    rw [hu, h]
    cases o <;> simp [Val.toBool]

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {d e : Ty}

theorem dueSlots_rel (m : MachineV T d e) (O : Found L (Ty.option (Ty.timer m.state))) {dtm n2 : Nat}
    (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (dat : d.den0 T) {now : Term .int} {tnow : Int} (hnow : now.denote M = .int tnow) :
    {St : List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))} → {sv : List (Bool × List Val)} → {ys : List (m.key.den T × m.state.den T)} →
    SlotsDen M (St.map (·.1.slot)) sv → (∀ p ∈ St, TimerOk M L m dat p.1 p.2) →
    Holds2 (ETab L m.key m.state) ys sv →
    ∃ os, Forall2 (DueRel M) (dueSlots O dtm St now) os ∧
      os.filterMap id = (ys.map (instOfD m)).filterMap (dueOf dat tnow)
  | [], [], ys, _, _, hy => by
    cases ys with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons _ _ => exact hy.elim
  | (⟨f, tk, te⟩, tm) :: St, (b, vs) :: sv, ys, ⟨hf, hx, hS⟩, hT, hy => by
    have hand : ∀ a c : Term .bool, (Term.and a c).denote M = .bool ((a.denote M).toBool && (c.denote M).toBool) :=
      fun _ _ => rfl
    have hT' : ∀ p ∈ St, TimerOk M L m dat p.1 p.2 := fun p hp => hT p (by simp [hp])
    cases b with
    | false =>
      obtain ⟨os, h1', h2'⟩ := dueSlots_rel m O h2 dat hnow hS hT' (by simpa [Holds2, occupied] using hy)
      refine ⟨none :: os, ⟨?_, h1'⟩, by simpa using h2'⟩
      show (Term.and f _).denote M = _
      rw [hand, hf]; rfl
    | true =>
      match ys, hy with
      | y :: ys, ⟨hey, hy⟩ =>
        obtain ⟨os, h1', h2'⟩ := dueSlots_rel m O h2 dat hnow hS hT' hy
        have ht := hT (⟨f, tk, te⟩, tm) (by simp) hf y (hx ▸ hey)
        obtain ⟨his, hdl⟩ := timer_view m O.h h2 _ (tm := O.view tm) (by erw [Found.denote_view]; exact ht)
        refine ⟨dueOf dat tnow (instOfD m y) :: os, ⟨?_, h1'⟩, ?_⟩
        · show (Term.and f (Term.and (.is O.d 0 (O.view tm _)) (.le (.sel dtm 0 0 (.sel O.d 0 0 (O.view tm _))) now))).denote M = _
          rw [hand, hand, hf, his]
          unfold dueOf Step.timerOf MachineV.timerAt
          cases htm : Step.timerVal (m.timerFn (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()), ())) with
          | none => simp [Val.toBool]
          | some p =>
            obtain ⟨dl, tg⟩ := p
            have hX := (hdl dl tg htm).1
            generalize Term.sel (s := .int) dtm 0 0 (Term.sel (s := .dt dtm) O.d 0 0 (O.view tm)) = X at hX ⊢
            simp only [Term.denote, hX, hnow, Val.toBool, Val.toInt, Option.isSome_some, Bool.true_and, Option.bind_some]
            by_cases hle : dl ≤ tnow <;> simp [hle]
        · simp only [List.filterMap_cons, id, List.map_cons, h2']
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

end

section
variable (L : Layout) {P : List (AnySite T)} {d e : Ty}

def timersAll : (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => Term (L.sort m.table)) ms →
    (data : Term (L.sort d)) → PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms × Term .bool
  | [], .nil, .nil, _ => (.nil, tt)
  | m :: ms, .cons me mes, .cons x xs, data =>
    let td := me.code.timer.1
    let (tms, c) := encodeTimers L m me td x data
    let (rest, cs) := timersAll ms mes xs data
    (.cons tms rest, andT td.fits (andT c cs))

def lateAll : (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms →
    PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms → Term .int → List (Term .bool)
  | [], .nil, .nil, _ => []
  | m :: ms, .cons me mes, .cons St tmss, time => match m.bound with
    | none => lateAll ms mes tmss time
    | some b => dueSlots me.timerOption me.timer.d St (.sub time (.int (b + 1))) ++ lateAll ms mes tmss time

def timelyT (now time : Term .int) (lates : List (Term .bool)) : Term .bool := .or (.eq time now) (.not (anyT lates))

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

def TimersRel (M : SolverModel) (L : Layout) {d e : Ty} (dat : d.den0 T) : (ms : List (MachineV T d e)) →
    PerMachine (MachineEnv L) ms → PerMachine (fun m => Term (L.sort m.table)) ms → PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms →
      Prop
  | [], .nil, .nil, .nil => True
  | m :: ms, .cons me mes, .cons x xs, .cons St tmss =>
    (St.map (·.1) = instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x ∧ ∀ p ∈ St, TimerOk M L m dat p.1 p.2) ∧
      TimersRel M L dat ms mes xs tmss

def timersFit (S : Ty → Nat) {d e : Ty} (dat : d.den0 T) : {ms : List (MachineV T d e)} → Step.Machines ms → Prop
  | _, .nil => True
  | m :: _, .cons insts rest => m.timerFits S ∧
      (∀ i ∈ insts.1, m.timerAppFits S (.inl (dat, i.key, i.state, ()))) ∧ timersFit S dat rest

theorem timersAll_encode (dat : v.data.den0 T) {data : Term (L.sort v.data)}
    (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (data.denote M)) :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    MachinesRel M L ms xs sms → {tmss : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms} → {c : Term .bool} →
    timersAll L ms mes xs data = (tmss, c) →
    (Holds M c ↔ timersFit L.count dat sms) ∧ (Holds M c → TimersRel M L dat ms mes xs tmss)
  | [], .nil, .nil, .nil, _, tmss, c, henc => by
    simp only [timersAll, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    exact ⟨by simp [timersFit, holds_tt], fun _ => trivial⟩
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, tmss, c, henc => by
    simp only [timersAll] at henc
    generalize me.code.timer = Dx at henc
    obtain ⟨td, h1⟩ := Dx
    generalize h2 : encodeTimers L m me td x data = r1 at henc
    generalize h3 : timersAll L ms mes xs data = r2 at henc
    obtain ⟨tms, c1⟩ := r1
    obtain ⟨rest, c2⟩ := r2
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
    subst hsm
    have hdata' : RelV L v.data (Ty.up _ m.data_isStructureFree dat) (data.denote M) := hdata
    have e0 := m.timerDefine_exact (M := M) h1
    have ih := timersAll_encode dat hdata ms mes xs sms hrest h3
    refine ⟨?_, fun hc => ?_⟩
    · simp only [timersFit]
      rw [holds_andT, holds_andT, e0, ih.1]
      constructor
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (timers_encode m h1 (e0.2 p0) dat hdata' tbl htbl h2).1.1 p1, p2⟩
      · rintro ⟨p0, p1, p2⟩
        exact ⟨p0, (timers_encode m h1 (e0.2 p0) dat hdata' tbl htbl h2).1.2 p1, p2⟩
    · obtain ⟨hc0, hc1, hc2⟩ : Holds M td.fits ∧ Holds M c1 ∧ Holds M c2 := by
        rw [holds_andT, holds_andT] at hc; exact hc
      exact ⟨(timers_encode m h1 hc0 dat hdata' tbl htbl h2).2 hc1, ih.2 hc2⟩

theorem lateAll_rel (dat : v.data.den0 T) {time : Term .int} {t : Int} (htime : time.denote M = .int t) :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    MachinesRel M L ms xs sms → {tmss : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms} → TimersRel M L dat ms mes xs tmss →
    ∃ os, Forall2 (DueRel M) (lateAll L ms mes tmss time) os ∧ (os.filterMap id).Perm (Step.lates dat sms.toSigma t)
  | [], .nil, .nil, .nil, _, .nil, _ => ⟨[], trivial, by simp [Step.lates]⟩
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, .cons tms tmss, ⟨ht, htr⟩ => by
    have hsig : (PerMachine.cons insts sms : Step.Machines (m :: ms)).toSigma = ⟨m, insts⟩ :: sms.toSigma := rfl
    cases hfir : m.bound with
    | none =>
      obtain ⟨os, hf, he⟩ := lateAll_rel dat htime ms mes xs sms hrest htr
      refine ⟨os, by simpa only [lateAll, hfir] using hf, ?_⟩
      simp only [hsig, Step.lates, List.flatMap_cons, hfir, List.nil_append]
      exact he
    | some b =>
    simp only [lateAll, hfir]
    have hnow : (Term.sub time (.int (b + 1))).denote M = .int (t - (b + 1)) := by
      simp [Term.denote, htime, Val.toInt]
    subst hsm
    have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_isStructureFree tbl) x := htbl
    obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
    erw [← instSlotsOf_slot] at hS
    have hzs : tms.map (·.1.slot) = (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x).map InstanceSlot.slot := by
      rw [← show tms.map (·.1) = instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x from ht.1, List.map_map]; rfl
    rw [← hzs] at hS
    have hperm : (ys.map (instOfD m)).Perm (instancesOf m tbl) := instancesOf_perm m tbl hp
    obtain ⟨os1, hf1, he1⟩ := dueSlots_rel m me.timerOption me.timer.h dat hnow hS ht.2 hh
    obtain ⟨os2, hf2, he2⟩ := lateAll_rel dat htime ms mes xs sms hrest htr
    refine ⟨os1 ++ os2, forall2_append hf1 hf2, ?_⟩
    rw [List.filterMap_append, he1]
    simp only [hsig, Step.lates, List.flatMap_cons, hfir]
    exact (hperm.filterMap _).append he2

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

theorem holds_eq_of {a b : Term .int} {x y : Int} (ha : a.denote M = .int x) (hb : b.denote M = .int y) :
    Holds M (.eq a b) ↔ x = y := by
  show (Val.beq _ _ : Bool) = true ↔ _
  simp [ha, hb, Val.beq]

theorem timelyT_holds {lf : LayoutFacts v} {S : SymState L v} {s : State v}
    (hR : StateRel M L lf S s) {st : Term .int} {time : Int} (hst : st.denote M = .int time)
    {mes : PerMachine (MachineEnv L) v.machines} {tmss : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) v.machines} {ct : Term .bool}
    (h0 : timersAll L v.machines mes S.machines S.data = (tmss, ct)) (hct : Holds M ct) :
    Holds M (timelyT S.now st (lateAll L v.machines mes tmss st)) ↔ Step.timely s time = true := by
  have ET := timersAll_encode s.data hR.data v.machines mes S.machines s.machines hR.machines h0
  obtain ⟨os, hF, hP⟩ := lateAll_rel s.data (time := st) hst v.machines mes S.machines s.machines hR.machines (ET.2 hct)
  have hhas := anyDue_den hF
  have hE : (os.filterMap id).isEmpty = (Step.lates s.data s.machines.toSigma time).isEmpty := by
    cases h1 : os.filterMap id <;> cases h2 : Step.lates s.data s.machines.toSigma time <;>
      simp_all [List.Perm.eq_nil]
  have hor : ∀ a c : Term .bool, Holds M (.or a c) ↔ Holds M a ∨ Holds M c := fun _ _ => by
    simp [Holds, Term.denote, Val.toBool]
  have hnot : ∀ a : Term .bool, Holds M (.not a) ↔ ¬ Holds M a := fun _ => by simp [Holds, Term.denote, Val.toBool]
  rw [timelyT, hor, hnot, timely_iff_lates, holds_eq_of hst hR.now]
  simp only [Holds, hhas, hE, Val.toBool, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, Decidable.not_not]

end

section
variable (L : Layout) {P : List (AnySite T)} {d e : Ty}

structure RoundStarts {v : ServiceV T} (L : Layout) (lf : LayoutFacts v) where
  news : List (PendingSlot L T)
  newsCount : Term .int
  owns : List (OwnSlot L v.event)
  ownsCount : Term .int

def roundStarts {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds) (senv : StepEnv L lf) :
    (ms : List (MachineV T d v.event)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => List (StartSlot L m)) ms → (nid q : Term .int) →
    RoundStarts L lf
  | [], .nil, .nil, _, _ => ⟨[], .int 0, [], .int 0⟩
  | m :: ms, .cons me mes, .cons st sts, nid, q =>
    let SO := startParts L senv me (shapeIdxs lf.shapes os ⟨[m.key], .machine m.name m.key⟩) (fun _ => nid) (fun _ => q) st
    let rest := roundStarts lf os senv ms mes sts (Term.share (.add nid (reqCount L senv.requests me st)))
      (Term.share (.add q (ownCount L senv.requests me st)))
    ⟨SO.1 ++ rest.news, .add (reqCount L senv.requests me st) rest.newsCount, SO.2 ++ rest.owns,
      .add (ownCount L senv.requests me st) rest.ownsCount⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

theorem roundStarts_rel {v : ServiceV T} {P : List (AnySite T)} (hP : SitesUnique P) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) →
    (reqss : PerMachine (fun _ => List (Requester T × RequestV T v.event)) ms) → StartsRel M L true ms sts reqss →
    (∀ x ∈ reqss.toList.flatten, x.2.Reach P) → (∀ x ∈ reqss.toList.flatten, ShapedFrom lf.shapes ds x.1 x.2) →
    {nid q : Term .int} → {n0 q0 : Nat} → nid.denote M = .int n0 → q.denote M = .int q0 →
    {news : List (PendingSlot L T)} → {cnt : Term .int} → {owns : List (OwnSlot L v.event)} → {ocnt : Term .int} →
    roundStarts L lf os senv ms mes sts nid q = ⟨news, cnt, owns, ocnt⟩ →
    cnt.denote M = .int (Step.externalRequests reqss.toList.flatten).length ∧
      NewsRel M L lf ds news (Step.externalRequests reqss.toList.flatten) n0 ∧
      ocnt.denote M = .int (Step.queuedOf reqss.toList.flatten).length ∧
      OwnRel M L owns (Step.queuedOf reqss.toList.flatten) q0
  | [], .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, news, cnt, owns, ocnt, henc => by
    simp only [roundStarts, RoundStarts.mk.injEq] at henc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := henc
    exact ⟨rfl, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩, rfl, ownRel_nil _⟩
  | m :: ms, .cons me mes, .cons st sts, .cons reqs reqss, ⟨hst, hrest⟩, hreach, hshaped, nid, q, n0, q0, hn, hq, news,
    cnt, owns, ocnt, henc => by
    simp only [roundStarts] at henc
    generalize h3 : roundStarts L lf os senv ms mes sts _ _ = R at henc
    obtain ⟨rest, k, orest, ko⟩ := R
    cases henc
    obtain ⟨α, κ, F, E, items, svX, hX, hh, hEp, -, hone, rfl⟩ := hst
    have hsent : ∀ a ∈ E, ∀ x ∈ F a, x.Reach P ∧ ShapedFrom lf.shapes ds (.machine m.name ⟨m.key, κ a⟩) x := by
      intro a ha x hx
      have hmem : (Requester.machine m.name ⟨m.key, κ a⟩, x) ∈ items.flatMap (sentList m κ F) :=
        List.mem_flatMap.2 ⟨a, hEp.mem_iff.1 ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩
      exact ⟨hreach _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem),
        hshaped _ (by rw [PerMachine.toList_cons, List.flatten_cons]; exact List.mem_append_left _ hmem)⟩
    obtain ⟨hnews, hown⟩ := slots_parts hP hshs senv m rfl me κ F (fun _ => nid) (fun _ => q) (fun _ => n0) (fun _ => q0)
      st svX E hX hh hsent fun _ _ _ _ _ => ⟨hn, hq⟩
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
    obtain ⟨hsumR, hsumO⟩ := counts_den senv m me κ F hX hh
    have hlenR : (E.map fun a => (Step.externalRequests (sentList m κ F a)).length).sum =
        (Step.externalRequests (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, externalRequests_flatMap, length_flatMap']
    have hlenO : (E.map fun a => (Step.queuedOf (sentList m κ F a)).length).sum =
        (Step.queuedOf (items.flatMap (sentList m κ F))).length := by
      rw [(hEp.map _).sum_nat, ← List.length_map (f := RequestV.own), queuedOf_flatMap, length_flatMap']
      simp
    rw [hlenR] at hsumR; rw [hlenO] at hsumO
    have hn' : (Term.share (.add nid (reqCount L senv.requests me st))).denote M =
        .int ((n0 + (Step.externalRequests (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      simp only [Term.denote_share, Term.denote, hn, hsumR, Val.toInt]; push_cast; rfl
    have hq' : (Term.share (.add q (ownCount L senv.requests me st))).denote M =
        .int ((q0 + (Step.queuedOf (items.flatMap (sentList m κ F))).length : Nat) : Int) := by
      simp only [Term.denote_share, Term.denote, hq, hsumO, Val.toInt]; push_cast; rfl
    obtain ⟨hk, hnews2, hko, hown2⟩ := roundStarts_rel hP hshs os senv ms mes sts reqss hrest
      (fun x h => hreach x (by simp [h])) (fun x h => hshaped x (by simp [h])) hn' hq' h3
    have hfl : ∀ reqs reqs' : List (Requester T × RequestV T v.event),
        Step.externalRequests (reqs ++ reqs') = Step.externalRequests reqs ++ Step.externalRequests reqs' ∧
        Step.queuedOf (reqs ++ reqs') = Step.queuedOf reqs ++ Step.queuedOf reqs' := fun _ _ => by
      simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
    try rw [PerMachine.toList_cons, List.flatten_cons]
    rw [(hfl _ _).1, (hfl _ _).2]
    refine ⟨?_, newsRel_append hN hnews2, ?_, ownRel_append hO hown2⟩
    · simp only [Term.denote, hsumR, hk, Val.toInt, List.length_append]; push_cast; rfl
    · simp only [Term.denote, hsumO, hko, Val.toInt, List.length_append]; push_cast; rfl

end

section
variable (L : Layout) {P : List (AnySite T)} {d e : Ty}

variable {L} in
def splitTerm {m : MachineV T d e} {ms : List (MachineV T d e)} :
    Option ((j : Fin (m :: ms).length) × Term (L.sort ((m :: ms).get j).key)) →
      Option (Term (L.sort m.key)) × Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key))
  | none => (none, none)
  | some ⟨⟨0, _⟩, k⟩ => (some k, none)
  | some ⟨⟨j + 1, h⟩, k⟩ => (none, some ⟨⟨j, Nat.lt_of_succ_lt_succ h⟩, k⟩)

def encodeFires : (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms →
    PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms → Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key)) → (data : Term (L.sort d)) →
    (now : Term .int) → PerMachine (FireOut L) ms × Term .bool
  | [], .nil, .nil, _, _, _ => (.nil, tt)
  | m :: ms, .cons me mes, .cons St tmss, tm, data, now =>
    let fx := me.code.entry.1
    let (o, c) := encodeFire L m me fx St (splitTerm tm).1 data now
    let (os, cs) := encodeFires ms mes tmss (splitTerm tm).2 data now
    (.cons o os, andT fx.fits (andT c cs))

variable {L} in
def foundT : (ms : List (MachineV T d e)) → PerMachine (FireOut L) ms → Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key)) → Term .bool
  | [], .nil, _ => tt
  | _ :: ms, .cons o os, tm => match (splitTerm tm).1 with
    | none => foundT ms os (splitTerm tm).2
    | some _ => .and o.hit (foundT ms os (splitTerm tm).2)

structure ClockOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  timely : Term .bool
  found : Term .bool
  finish : FinishOut L v lf

def ClockOut.taken {v : ServiceV T} {lf : LayoutFacts v} (o : ClockOut L v lf) : Term .bool := andT o.timely o.found

def encodeClockWith (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) (finish : FinishFn L v lf) (S : SymState L v) (time : Term .int)
    (tm : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))) : Encoded (ClockOut L v lf) :=
  let (tmss, ct) := timersAll L v.machines senv.machines S.machines S.data
  let lates := lateAll L v.machines senv.machines tmss time
  let (os, cf) := encodeFires L v.machines senv.machines tmss tm S.data time
  let ⟨news, n, owns, no⟩ := roundStarts L lf senv.owners senv.toStepEnv v.machines senv.machines (os.map (·.starts))
    S.nextId (.int 0)
  let found := foundT v.machines os tm
  let ⟨fo, cfin⟩ := finish time S.fresh S.pending
    ⟨S.data, os.map (·.table), .share (.add S.nextId n), news, owns, .share no, []⟩
  ⟨⟨timelyT S.now time lates, found, fo⟩, andT ct (andT cf (.ite found cfin tt))⟩

def encodeClock (P : List (AnySite T)) (live : Option (List SiteId)) (v : ServiceV T) (lf : LayoutFacts v)
    (senv : ServiceEnv L P v lf) (fin : ServiceCode L v) (S : SymState L v) (time : Term .int)
    (tm : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))) : Encoded (ClockOut L v lf) :=
  encodeClockWith L P v lf senv (encodeFinish L P live v lf senv fin.apply fin.invariants) S time tm

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

theorem fired_done {v : ServiceV T} {lf : LayoutFacts v} (s : State v) (time : Int)
    {s' : State v} {reqs : List (Requester T × RequestV T v.event)} (hs' : s' = { s with now := time, machines := s'.machines })
    {tables : PerMachine (fun m => Term (L.sort m.table)) v.machines} {nextId queued : Term .int} {news : List (PendingSlot L T)}
    {owns : List (OwnSlot L v.event)} {data : Term (L.sort v.data)} {fresh : Term .int}
    (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (data.denote M))
    (hfresh : fresh.denote M = .int (Int.ofNat s.fresh)) (hms : MachinesRel M L v.machines tables s'.machines)
    (hn : nextId.denote M = .int ((s.nextId + (Step.externalRequests reqs).length : Nat) : Int))
    (hnews : NewsRel M L lf v.declared news (Step.externalRequests reqs) s.nextId)
    (hq : queued.denote M = .int ((0 + (Step.queuedOf reqs).length : Nat) : Int))
    (hown : OwnRel M L owns (Step.queuedOf reqs) 0) (hok : ∀ x ∈ reqs, ReqOk v x.2) :
    AccRel M L lf { state := { s with now := time } } ⟨data, tables, nextId, news, owns, queued, []⟩
      fresh 0
      (.ok (Step.start { state := s' } reqs hok)) := by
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

theorem timerDen_cons {d e : Ty} {m : MachineV T d e} {ms : List (MachineV T d e)} :
    {tm : Option ((j : Fin (m :: ms).length) × Term (L.sort ((m :: ms).get j).key))} → {t : Option (TimerAt (m :: ms))} → TimerDen M L (m :: ms) tm t →
    Option.Rel (fun kt k => RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (kt.denote M)) (splitTerm tm).1
      (Step.TimerAt.split t).1 ∧ TimerDen M L ms (splitTerm tm).2 (Step.TimerAt.split t).2
  | none, none, _ => ⟨.none, trivial⟩
  | some ⟨_, _⟩, some ⟨⟨0, _⟩, _⟩, ⟨rfl, hr⟩ => ⟨.some hr, trivial⟩
  | some ⟨_, _⟩, some ⟨⟨_ + 1, _⟩, _⟩, ⟨rfl, hr⟩ => ⟨.none, rfl, hr⟩

theorem fires_encode (dat : v.data.den0 T) (tnow : Int) {data : Term (L.sort v.data)} {now : Term .int}
    (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow) :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    MachinesRel M L ms xs sms → (∀ m ∈ ms, m.key.comparable T = true) →
    {tmss : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms} → TimersRel M L dat ms mes xs tmss →
    {tm : Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key))} → {t : Option (TimerAt ms)} → TimerDen M L ms tm t →
    {os : PerMachine (FireOut L) ms} → {c : Term .bool} → encodeFires L ms mes tmss tm data now = (os, c) →
    (Holds M c ↔ firesFit L.count dat tnow t sms) ∧
    (Holds M c → ∃ fb, (foundT ms os tm).denote M = .bool fb ∧
      match Step.fireOpt dat tnow t sms with
      | none => fb = false
      | some (sms', reqs) => fb = true ∧ MachinesRel M L ms (os.map (·.table)) sms' ∧
          ∃ reqss, StartsRel M L true ms (os.map (·.starts)) reqss ∧ reqss.toList.flatten = reqs)
  | [], .nil, .nil, .nil, _, _, .nil, _, _, none, _, os, c, henc => by
    simp only [encodeFires, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    exact ⟨by simp [firesFit, holds_tt], fun _ => ⟨true, rfl, rfl, trivial, .nil, trivial, rfl⟩⟩
  | [], _, _, _, _, _, _, _, _, some t, _, _, _, _ => t.machine.elim0
  | m :: ms, .cons me mes, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, hord, .cons tms tmss, ⟨ht, htr⟩,
      tm, t, hsel, os, c, henc => by
    simp only [encodeFires] at henc
    generalize me.code.entry = Dx at henc
    obtain ⟨fx, h2⟩ := Dx
    generalize h3 : encodeFire L m me fx tms (splitTerm tm).1 data now = r1 at henc
    generalize h4 : encodeFires L ms mes tmss (splitTerm tm).2 data now = r2 at henc
    obtain ⟨o, c2⟩ := r1
    obtain ⟨os', c3⟩ := r2
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
    subst hsm
    have hdata' : RelV L v.data (Ty.up _ m.data_isStructureFree dat) (data.denote M) := hdata
    have hord' : ∀ m' ∈ ms, m'.key.comparable T = true := fun m' hm => hord m' (by simp [hm])
    have ho := hord m (by simp)
    obtain ⟨hk1, hsr⟩ := timerDen_cons hsel
    have IH := fires_encode dat tnow hdata hnow ms mes xs sms hrest hord' htr hsr h4
    simp only [firesFit, foundT]
    rw [Step.fireOpt_cons]
    generalize (splitTerm tm).1 = kt? at hk1 h3 ⊢
    generalize (Step.TimerAt.split t).1 = k? at hk1 ⊢
    have hkc : KeyCodeRel M L m kt? k? := by
      cases hk1 with
      | none => trivial
      | some hr => exact hr
    refine ⟨?_, fun hc => ?_⟩
    · have e1 := (m.entry.code_exact (M := M) h2).1
      rw [holds_andT, holds_andT, e1, IH.1]
      constructor
      · rintro ⟨p1, p2, p3⟩
        exact ⟨p1, (fire_encode m ho h2 (e1.2 p1) dat tnow hdata' hnow tbl htbl ht.1 ht.2 hkc h3).1.1 p2, p3⟩
      · rintro ⟨p1, p2, p3⟩
        exact ⟨p1, (fire_encode m ho h2 (e1.2 p1) dat tnow hdata' hnow tbl htbl ht.1 ht.2 hkc h3).1.2 p2, p3⟩
    · obtain ⟨hc1, hc23⟩ := (holds_andT _ _).1 hc
      obtain ⟨hc2, hc3⟩ := (holds_andT _ _).1 hc23
      obtain ⟨⟨tbl', ht', hi'⟩, hhit, svX, E, hX, hhX, hEp⟩ :=
        (fire_encode m ho h2 hc1 dat tnow hdata' hnow tbl htbl ht.1 ht.2 hkc h3).2 hc2
      obtain ⟨fb', hf', hm'⟩ := IH.2 hc3
      refine ⟨(k?.isNone || (instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) && fb', ?_, ?_⟩
      · cases hk1 with
        | none => simpa using hf'
        | some _ =>
          show (Term.and o.hit (foundT ms os' (splitTerm tm).2)).denote M = _
          rw [show (Term.and o.hit (foundT ms os' (splitTerm tm).2)).denote M =
            .bool ((o.hit.denote M).toBool && ((foundT ms os' (splitTerm tm).2).denote M).toBool) from rfl, hhit, hf']
          rfl
      rw [fireOne_cons m ho dat tnow k? (instancesIn m tbl)]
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
          rintro ⟨rfl, hrel, reqss, hst, hfl⟩
          refine ⟨rfl, ⟨⟨tbl', ht', ?_⟩, hrel⟩, .cons ((instancesOf m tbl).flatMap (sentList m Step.Instance.key
            fun i => firedList m dat tnow (Step.firesOpt m dat tnow k? i) i)) reqss,
            ⟨⟨_, Step.Instance.key, _, E, _, svX, hX, hhX, hEp,
            instancesOk_lt (insts := instancesIn m tbl) m ho (instancesOf_ok m tbl),
            fun _ => fired_once m ho dat tnow k? (instancesIn m tbl), rfl⟩, hst⟩, ?_⟩
          · exact Subtype.ext hi'.symm
          · rw [PerMachine.toList_cons, List.flatten_cons, hfl]; rfl

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

theorem clock_parts {v : ServiceV T} {P : List (AnySite T)} (chk : Checked P v)
    {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared)
    (s : State v) (hinv : Step.PendingInv P s) (time : Int) (t : Option (TimerRef v))
    {S : SymState L v} (hR : StateRel M L lf S s) {st : Term .int} (hst : st.denote M = .int time)
    {tm : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))} (htm : TimerDen M L v.machines tm t) (senv : ServiceEnv L P v lf)
    {tmss : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) v.machines} {ct : Term .bool}
    (h0 : timersAll L v.machines senv.machines S.machines S.data = (tmss, ct))
    {os : PerMachine (FireOut L) v.machines} {cf : Term .bool}
    (h1 : encodeFires L v.machines senv.machines tmss tm S.data st = (os, cf))
    {news : List (PendingSlot L T)} {n : Term .int} {owns : List (OwnSlot L v.event)} {no : Term .int}
    (h2 : roundStarts L lf senv.owners senv.toStepEnv v.machines senv.machines (os.map (·.starts)) S.nextId (.int 0) =
      ⟨news, n, owns, no⟩)
    (hct : Holds M ct) (hcf : Holds M cf) :
    ∃ fb, (foundT v.machines os tm).denote M = .bool fb ∧
      match Step.fire { s with now := time } t with
      | none => fb = false
      | some (s', reqs) => fb = true ∧
          (∀ hok, AccRel M L lf { state := { s with now := time } }
            ⟨S.data, os.map (·.table), .share (.add S.nextId n), news, owns, .share no, []⟩
            S.fresh 0 (.ok (Step.start { state := s' } reqs hok))) ∧
          Step.PendingInv P s' ∧ Step.RequestsReach P reqs ∧ Step.RequestsFrom v reqs := by
  have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
  have ET := timersAll_encode s.data hR.data v.machines senv.machines S.machines s.machines hR.machines h0
  obtain ⟨fb, hfb, hm⟩ := (fires_encode s.data time hR.data hst v.machines senv.machines S.machines s.machines
    hR.machines hord (ET.2 hct) htm h1).2 hcf
  refine ⟨fb, hfb, ?_⟩
  have hfire : Step.fire { s with now := time } t =
      (Step.fireOpt s.data time t s.machines).map fun x =>
        ({ s with now := time, machines := x.1 }, x.2) := Step.fire_eq _ t
  rw [hfire]
  revert hm
  cases hsel : Step.fireOpt s.data time t s.machines with
  | none => intro hm; exact hm
  | some p =>
    obtain ⟨sms', reqs⟩ := p
    rintro ⟨rfl, hrel, reqss, hst', hfl⟩
    have hf : Step.fire { s with now := time } t = some ({ s with now := time, machines := sms' }, reqs) := by
      rw [hfire, hsel]; rfl
    have hinv0 : Step.PendingInv P ({ s with now := time } : State v) := hinv.congr rfl
    obtain ⟨hinv', hreach, hfrom⟩ := Step.fire_inv chk.machines _ hinv0 t hf
    obtain ⟨hcnt, hnews, hcntO, hown⟩ := roundStarts_rel chk.sites hshs senv.owners senv.toStepEnv v.machines senv.machines _ reqss
      hst' (fun x hx => hreach x (hfl ▸ hx)) (fun x hx => hshp x (hfrom x (hfl ▸ hx))) hR.nextId (q0 := 0) rfl h2
    rw [hfl] at hcnt hnews hcntO hown
    have hnid : (Term.share (.add S.nextId n)).denote M =
        .int ((s.nextId + (Step.externalRequests reqs).length : Nat) : Int) := by
      simp only [Term.denote_share, Term.denote, hR.nextId, hcnt, Val.toInt]; push_cast; rfl
    have hq : (Term.share no).denote M = .int ((0 + (Step.queuedOf reqs).length : Nat) : Int) := by
      simp only [Term.denote_share, hcntO]; simp
    exact ⟨rfl, fun hok => fired_done (lf := lf) s time rfl hR.data hR.fresh hrel hnid hnews hq hown hok, hinv', hreach,
      hfrom⟩

def ClockOut.Rel (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v)
    (s : State v) (time : Int) (o : ClockOut L v lf) (r : Stepped v) : Prop :=
  if (o.timely.denote M).toBool then
    if (o.found.denote M).toBool then Finished M L lf o.finish s { state := { s with now := time } } r
    else r = ⟨s, .halted (.notEnabled .timerNotDue), [], []⟩
  else r = ⟨s, .halted (.notEnabled .timerLate), [], []⟩

theorem clock_encode {v : ServiceV T} [Runnable v] {P : List (AnySite T)} (chk : Checked P v)
    {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared)
    (s : State v) (hinv : Step.PendingInv P s) (time : Int) (t : Option (TimerRef v))
    {fin : ServiceCode L v} {hdc : v.data.termCoded = true} {hec : v.event.termCoded = true} (hfin : ServiceCode.of L v hdc hec = .ok fin) (hcf0 : Holds M fin.fits)
    {S : SymState L v} (hR : StateRel M L lf S s) {st : Term .int} (hst : st.denote M = .int time)
    {tm : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))} (htm : TimerDen M L v.machines tm t)
    (senv : ServiceEnv L P v lf)
    {o : ClockOut L v lf} {cond : Term .bool}
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b')
    (hJ : ∀ s' reqs hok, Step.fire { s with now := time } t = some (s', reqs) → J (Step.start { state := s' } reqs hok))
    (henc : encodeClock L P live v lf senv fin S st tm = ⟨o, cond⟩)
    (hcfx : SitesFit L P v) :
    let r := (Step.tick s time t).finish s
    (Holds M cond ↔
      clockFit L.count { s with now := time } t ∧
      ∀ s' reqs, Step.fire { s with now := time } t = some (s', reqs) →
        ∀ hok, finishFits L.count L.written (Step.start { state := s' } reqs hok)) ∧
    (Holds M cond → o.Rel M L lf s time r) ∧
    (Holds M cond → ∀ s' reqs,
      Step.fire { s with now := time } t = some (s', reqs) →
      ∀ hok, QueueCoded L (Step.start { state := s' } reqs hok)) := by
  intro r
  obtain ⟨apply, inv, ci'⟩ := fin
  obtain ⟨happ, hci⟩ := ServiceCode.of_ok hfin
  obtain ⟨hca, hcinv⟩ := (holds_andT _ _).1 hcf0
  unfold encodeClock encodeClockWith at henc
  dsimp only at henc
  generalize h0 : timersAll L v.machines senv.machines S.machines S.data = rt at henc
  obtain ⟨tmss, ct⟩ := rt
  dsimp only at henc
  let lates := lateAll L v.machines senv.machines tmss st
  generalize h1 : encodeFires L v.machines senv.machines tmss tm S.data st = rf at henc
  obtain ⟨os, cf⟩ := rf
  dsimp only at henc
  generalize h2 : roundStarts L lf senv.owners senv.toStepEnv v.machines senv.machines (os.map (·.starts)) S.nextId
    (.int 0) = R at henc
  obtain ⟨news, n, owns, no⟩ := R
  dsimp only at henc
  generalize h3 : encodeFinish L P live v lf senv apply inv st S.fresh S.pending _ = fr at henc
  obtain ⟨fo, cfin⟩ := fr
  cases henc
  have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
  have ET := timersAll_encode s.data hR.data v.machines senv.machines S.machines s.machines hR.machines h0
  let s0 : State v := { s with now := time }
  have hinv0 : Step.PendingInv P s0 := hinv.congr rfl
  have fin : ∀ s' reqs hok, Step.fire s0 t = some (s', reqs) → Step.PendingInv P s' → Step.RequestsReach P reqs →
      Step.RequestsFrom v reqs →
      AccRel M L lf { state := s0 }
        ⟨S.data, os.map (·.table), .share (.add S.nextId n), news, owns, .share no, []⟩
        S.fresh 0 (.ok (Step.start { state := s' } reqs hok)) → _ := fun s' reqs hok hfire hinv' hreach hfrom hdone =>
    finish_encode chk hshs hshp happ hca hci hcinv senv s { state := s0 } rfl hst hR.pending hdone
      ⟨Step.start_inv chk.sites chk.reach { state := s' } reqs hok hinv' hreach hfrom,
        Step.start_queue { state := s' } reqs hok (by simp [Step.QueueOk]) hreach⟩ J hJl hJr
      (hJ s' reqs hok hfire) h3 hcfx
  refine ⟨?_, fun hc => ?_, fun hc s' reqs hfire hok => ?_⟩
  · rw [holds_andT, ET.1, holds_andT]
    unfold clockFit
    constructor
    · rintro ⟨htf, hcf, hrest⟩
      have FE := fires_encode s.data time hR.data hst v.machines senv.machines S.machines s.machines hR.machines
        hord (ET.2 (ET.1.2 htf)) htm h1
      refine ⟨⟨htf, FE.1.1 hcf⟩, fun s' reqs hfire hok => ?_⟩
      obtain ⟨fb, hfb, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 (ET.1.2 htf) hcf
      rw [hfire] at hm
      obtain ⟨rfl, hdone, hinv', hreach, hfrom⟩ := hm
      rw [holds_ite, hfb] at hrest
      simp only [toBool_bool, ite_true] at hrest
      exact ((fin s' reqs hok hfire hinv' hreach hfrom (hdone hok)).1).1 hrest
    · rintro ⟨⟨htf, hff⟩, hfit⟩
      have FE := fires_encode s.data time hR.data hst v.machines senv.machines S.machines s.machines hR.machines
        hord (ET.2 (ET.1.2 htf)) htm h1
      have hcf := FE.1.2 hff
      refine ⟨htf, hcf, ?_⟩
      obtain ⟨fb, hfb, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 (ET.1.2 htf) hcf
      rw [holds_ite, hfb]
      revert hm
      cases hfire : Step.fire { s with now := time } t with
      | none => intro hm; subst hm; simp only [toBool_bool, Bool.false_eq_true, ite_false]; exact holds_tt
      | some p =>
        obtain ⟨s', reqs⟩ := p
        rintro ⟨rfl, hdone, hinv', hreach, hfrom⟩
        simp only [toBool_bool, ite_true]
        exact ((fin s' reqs (Runnable.fire _ _ _ hfire) hfire hinv' hreach hfrom (hdone _)).1).2
          (hfit s' reqs hfire _)
  · simp only [ClockOut.Rel]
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
      simp only [hf, Bool.false_eq_true, ite_false, r, Step.tick_late t (Bool.eq_false_iff.2 htl), Step.Begun.finish_done, Step.haltState]
    simp only [show ((timelyT S.now st lates).denote M).toBool = true from hT.2 htl, ite_true]
    obtain ⟨fb, hfb, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 hct hcf
    show if ((foundT v.machines os tm).denote M).toBool then _ else _
    rw [hfb]
    revert hm
    cases hfire : Step.fire { s with now := time } t with
    | none =>
      intro hm; subst hm
      simp only [toBool_bool, Bool.false_eq_true, ite_false, r, Step.tick_notDue htl hfire, Step.Begun.finish_done, Step.haltState]
    | some p =>
      obtain ⟨s', reqs⟩ := p
      rintro ⟨rfl, hdone, hinv', hreach, hfrom⟩
      simp only [toBool_bool, ite_true]
      rw [holds_ite, hfb] at hrest
      simp only [toBool_bool, ite_true] at hrest
      have hr : r = Step.finish s (Step.start { state := s' } reqs (Runnable.fire _ _ _ hfire)) := by
        simp only [r, Step.tick, htl, ite_true]
        split
        · rename_i h'; rw [h'] at hfire; cases hfire
        · rename_i h'
          rw [h'] at hfire
          cases hfire
          rfl
      rw [hr]
      exact (fin s' reqs _ hfire hinv' hreach hfrom (hdone _)).2 hrest
  · obtain ⟨hct, hc'⟩ := (holds_andT _ _).1 hc
    obtain ⟨hcf, -⟩ := (holds_andT _ _).1 hc'
    obtain ⟨fb, -, hm⟩ := clock_parts chk hshs hshp s hinv time t hR hst htm senv h0 h1 h2 hct hcf
    rw [show ({ s with now := time } : State v) = s0 from rfl] at hfire
    rw [hfire] at hm
    obtain ⟨-, hdone, -⟩ := hm
    exact (hdone hok).queueCoded rfl _ rfl

end

end Tazuna.Smt
