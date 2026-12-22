import Tazuna.Smt.EventMachines
import Tazuna.Semantics.Fire

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

def _root_.Tazuna.Ir.MachineV.timerFits (S : Ty → Nat) (m : MachineV T d e) : Prop :=
  match m.timers with
  | some t => (t.due.fits S).1
  | none => True

def _root_.Tazuna.Ir.MachineV.timerAppFits (S : Ty → Nat) (m : MachineV T d e)
    (x : (Ty.timerContext d m.key m.state).den0 T) : Prop :=
  match m.timers with
  | some t => t.due.appFits S (x, ())
  | none => True

/-- A machine instance's timer, read once through the constructors its handler builds: whether one is set, and its
time and the state it enters where it is. -/
structure TimerRead (s : SmtSort) where
  isSet : Tm .bool
  due : Tm .int
  target : Tm s

def TimerRead.Valid {s : SmtSort} (X : TermTable) (r : TimerRead s) : Prop :=
  r.isSet.Valid X ∧ r.due.Valid X ∧ r.target.Valid X

theorem TimerRead.Valid.le {s : SmtSort} {X X' : TermTable} {r : TimerRead s} (h : r.Valid X) (hle : X.Le X') :
    r.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩

instance {s : SmtSort} : Stays (α := TimerRead s) TimerRead.Valid := ⟨fun h hle => h.le hle⟩

def timerRead {s : SmtSort} (dopt dtm : Nat) {t : TermTable} (tm : TmIn t (.dt dopt)) :
    Grown t (In (TimerRead.Valid (s := s))) :=
  (G.caseK (s := .dt dtm) dopt 0 0 tm).bind fun _ g =>
  (G.selK (s := .int) dtm 0 0 g.2).bind fun h2 du =>
  (G.selK (s := s) dtm 0 1 (g.2.lift h2)).bind fun h3 tg =>
  .pure ⟨⟨g.1.tm, du.tm, tg.tm⟩, g.1.valid.le (h2.trans h3), du.valid.le h3, tg.valid⟩

/-- Whether the timer read is due at `now`. -/
def dueT {s : SmtSort} {t : TermTable} (r : In (TimerRead.Valid (s := s)) t) (now : TmIn t .int) : Grown t (TmIn · .bool) :=
  (G.le ⟨r.val.due.id, r.valid.2.1⟩ now).bind fun h1 l => G.andK ⟨r.val.isSet.id, r.valid.1.le h1⟩ l

/-- What a timer read says of the instance's timer `a`. -/
def TimerRel (X : TermTable) (M : SolverModel) (L : Layout) (m : MachineV T d e) (a : (Ty.option (Ty.timer m.state)).den0 T)
    (r : TimerRead (L.sort m.state)) : Prop :=
  X.den M r.isSet.id = .bool (Step.timerVal a).isSome ∧
    ∀ dl tg, Step.timerVal a = some (dl, tg) →
      X.den M r.due.id = .int dl ∧ RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree tg) (X.den M r.target.id)

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}
open TermTable

/-- A related timer option's value: set exactly where the timer is, and then its time and target state. -/
theorem timer_view (m : MachineV T d e) {dopt n1 dtm n2 : Nat}
    (h1 : L.find? (Ty.option (Ty.timer m.state)) = some (dopt, n1)) (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (a : (Ty.option (Ty.timer m.state)).den0 T) {v : Val}
    (ha : RelV (T := T) L _ (Ty.up _ m.timer_isStructureFree a) v) :
    v.is dopt 0 = (Step.timerVal a).isSome ∧
      ∀ dl tg, Step.timerVal a = some (dl, tg) →
        M.sel dtm 0 0 (M.sel dopt 0 0 v) = .int dl ∧
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree tg) (M.sel dtm 0 1 (M.sel dopt 0 0 v)) := by
  have hs := m.state_isStructureFree
  have htm1 : (Ty.tuple [Ty.timer m.state]).isStructureFree T = true := by simp [Ty.timer, hs]
  have hpair : (Ty.tuple [.point .ms, m.state]).isStructureFree T = true := by simp [hs]
  obtain ⟨d', n', hf', hra⟩ := (RelWith_adt L).1 ha
  obtain rfl := find_det hf' h1
  erw [Ty.up_adt, Adt.toAlts_ofAlts] at hra
  match a with
  | .inl (.inl (dl, target, ()), ()) =>
    erw [Ty.upAlts_inl ⟨"Some", [⟨none, Ty.timer m.state⟩]⟩ [⟨"None", []⟩] _ htm1] at hra
    obtain ⟨vals, hv, hvals⟩ := hra
    erw [Ty.up_tuple _ _ _ (by simp [Ty.timer, hs]) rfl] at hvals
    obtain ⟨v0, _, rfl, hv0, rfl⟩ := hvals
    obtain ⟨d7, n7, hf7, hr7⟩ := (RelWith_adt L).1 hv0
    obtain rfl := find_det hf7 h2
    erw [Ty.up_adt, Adt.toAlts_ofAlts,
      Ty.upAlts_inl ⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", m.state⟩]⟩ [] _ hpair] at hr7
    obtain ⟨vals7, hv7, hvals7⟩ := hr7
    erw [Ty.up_tuple _ _ _ rfl (by simp [hs])] at hvals7
    obtain ⟨vd, vs7, rfl, hvd, hvals7⟩ := hvals7
    erw [Ty.up_tuple _ _ _ hs rfl] at hvals7
    obtain ⟨vt, _, rfl, hvt, rfl⟩ := hvals7
    have hvd : vd = .int dl := (RelWith_point (D := Dsl.val T) (u := .ms) L).1 hvd
    subst hvd
    refine ⟨by simp [Val.is, hv, Step.timerVal], fun dl' tg' h => ?_⟩
    simp only [Step.timerVal, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [SolverModel.sel, hv, hv7], by simp [SolverModel.sel, hv, hv7]; exact hvt⟩
  | .inr (.inl ()) =>
    erw [Ty.upAlts_inr ⟨"Some", [⟨none, Ty.timer m.state⟩]⟩ [⟨"None", []⟩] _ (by simp),
      Ty.upAlts_inl ⟨"None", []⟩ [] _ rfl] at hra
    obtain ⟨vals, hv, -⟩ := hra
    exact ⟨by simp [Val.is, hv, Step.timerVal], fun _ _ h => nomatch h⟩
  | .inr (.inr x) => nomatch x

/-- Whether a machine's timer handler fits. -/
def TimerDef.fitsIn {m : MachineV T d e} {X0 : TermTable} : {td : TimerDef L m} → td.Ok X0 → {t : TermTable} → X0.Le t →
    Grown t (TmIn · .bool)
  | .due h, htd, _, hX => .pure ⟨h.fits.id, htd.due.1.2.1.le hX⟩
  | .none _, _, _, _ => G.lit true

/-- A machine's timer handler's condition: exact for its timers' fitting (true without timers). -/
theorem TimerDef.fitsIn_keeps {m : MachineV T d e} {X0 : TermTable} {td : TimerDef L m} (htd : td.Ok X0)
    {t : TermTable} (hX : X0.Le t) :
    (TimerDef.fitsIn htd hX).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ m.timerFits L.count) := by
  cases td with
  | due h =>
    obtain ⟨t, ht, hd⟩ := id htd
    intro X hX' M
    unfold MachineV.timerFits; rw [ht]
    exact ((hd.le (hX.trans hX')).2 M).1
  | none F =>
    refine (G.lit_holds true).mono fun X _ hc M => (hc M).trans ?_
    unfold MachineV.timerFits; rw [show m.timers = Option.none from htd]
    simp

/-- A machine's timer handler applied to an instance's context: its timer, none without a handler, and the
application's fitting condition. -/
def TimerDef.callOpenIn {m : MachineV T d e} {X0 : TermTable} : {td : TimerDef L m} → td.Ok X0 → {t : TermTable} →
    X0.Le t → TmIn t (L.sort (Ty.timerContext d m.key m.state)) →
    Grown t fun u => TmIn u (L.sort (Ty.option (Ty.timer m.state))) × TmIn u .bool
  | .due _, htd, _, hX, cx => HandlerDef.callOpenIn htd.due hX ⟨(cx.tm, ()), cx.valid, trivial⟩
  | .none F, _, _, _, _ => (G.ctor F.d 1 .nil).bind fun _ c => (G.lit true).bind fun h2 t => .pure ((F.termIn c).lift h2, t)

/-- A machine's timer handler applied to an instance's context: where the timers fit, its condition is exact for
their fitting at the context, and where it holds, its result is the instance's timer. -/
theorem TimerDef.callOpenIn_keeps {m : MachineV T d e} {X0 : TermTable} {td : TimerDef L m} (htd : td.Ok X0)
    {t : TermTable} (hX : X0.Le t) (cx : TmIn t (L.sort (Ty.timerContext d m.key m.state))) :
    (TimerDef.callOpenIn htd hX cx).Keeps fun X oc => ∀ M, m.timerFits L.count →
      ∀ x, RelV (T := T) L _ (Ty.up _ m.tctx_isStructureFree x) (X.den M cx.id) →
      (X.Holds M oc.2.tm ↔ m.timerAppFits L.count x) ∧
      (X.Holds M oc.2.tm → RelV (T := T) L _ (Ty.up _ m.timer_isStructureFree (m.timerFn (x, ()))) (X.den M oc.1.id)) := by
  cases td with
  | due h =>
    refine (HandlerDef.callOpenIn_keeps htd.due m.timer_isStructureFree hX _).mono fun X oc hc M hf x hx => ?_
    have ht := (Option.some_get htd.isSome).symm
    unfold MachineV.timerFits at hf; rw [ht] at hf
    have e1 : m.timerAppFits L.count x = (m.timers.get htd.isSome).due.appFits L.count (x, ()) := by
      unfold MachineV.timerAppFits; split
      · next h => simp only [h, Option.get_some]
      · next h => exact absurd (ht.symm.trans h) nofun
    have e2 : m.timerFn (x, ()) = (m.timers.get htd.isSome).due.fn (x, ()) := by
      show (match m.timers with | some t => t.due.fn | Option.none => _) (x, ()) = _
      generalize m.timers.get htd.isSome = t' at ht
      simp only [ht]
    rw [e1, e2]
    exact hc M ((htd.due.2 M).1.2 hf) (x, ()) ⟨_, _, rfl, relV_up _ _ _ _ hx, rfl⟩
  | none F =>
    unfold TimerDef.callOpenIn
    refine .bind (Q' := fun {u} X (c : TmIn u (.dt F.d)) => ∀ M, X.den M c.id = .ctor F.d 1 []) (fun X hX' M => by
      rw [TmIn.den_at _ hX', Grown.val_den, G.ctor_den]; rfl) fun h1 c hc =>
      .bind (G.lit_holds true) fun h2 tt htt X hX' M _ x _ => ?_
    unfold MachineV.timerAppFits MachineV.timerFn; rw [show m.timers = Option.none from htd]
    refine ⟨(htt X hX' M).trans (by simp), fun _ => (RelWith_adt L).2 ⟨F.d, F.n, F.h, ?_⟩⟩
    erw [Ty.up_adt, Adt.toAlts_ofAlts,
      Ty.upAlts_inr ⟨"Some", [⟨Option.none, Ty.timer m.state⟩]⟩ [⟨"None", []⟩] _ (by simp),
      Ty.upAlts_inl ⟨"None", []⟩ [] _ rfl]
    exact ⟨[], hc X (h2.trans hX') M, rfl⟩

/-- A timer read built on a timer option: what it reads of every timer related to the option. -/
theorem timerRead_keeps (m : MachineV T d e) {dopt n1 dtm n2 : Nat}
    (h1 : L.find? (Ty.option (Ty.timer m.state)) = some (dopt, n1)) (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    {t : TermTable} (tm : TmIn t (.dt dopt)) :
    (timerRead (s := L.sort m.state) dopt dtm tm).Keeps fun X r => ∀ M a,
      RelV (T := T) L _ (Ty.up _ m.timer_isStructureFree a) (X.den M tm.id) → TimerRel X M L m a r.val := by
  unfold timerRead
  refine .bind (G.caseK_keeps _) fun h1' g hg => .bind (G.selK_keeps _) fun h2' du hdu =>
    .bind (G.selK_keeps _) fun h3' tg htg X hX M a ha => ?_
  have hc := hg X (h2'.trans (h3'.trans hX)) M
  obtain ⟨his, hsel⟩ := timer_view (M := M) m h1 h2 a ha
  refine ⟨hc.1.trans (congrArg _ his), fun dl tg' h => ?_⟩
  have ht := hc.2 (hc.1.trans (congrArg _ (his.trans (by rw [h]; rfl))))
  obtain ⟨hdl, htg'⟩ := hsel dl tg' h
  exact ⟨((hdu X (h3'.trans hX) M).trans (congrArg _ ht)).trans hdl,
    ((htg X hX M).trans (congrArg _ ht)).symm ▸ htg'⟩

theorem dueT_keeps {s : SmtSort} {t : TermTable} (r : In (TimerRead.Valid (s := s)) t) (now : TmIn t .int) :
    (dueT r now).Keeps fun X u => ∀ M, X.den M u.id =
      .bool ((X.den M r.val.isSet.id).toBool && decide ((X.den M r.val.due.id).toInt ≤ (X.den M now.id).toInt)) :=
  .bind (G.le_keeps _ _) fun _ _ hl => (G.andK_keeps _ _).mono fun X hX hu M => (hu M).trans (by
    rw [hl X ((Grown.le _).trans hX) M]; rfl)

/-- A timer read related to an instance's timer: its due flag is whether the timer is due at `tnow`, and its target is
the timer's state. -/
theorem timer_terms {X : TermTable} (m : MachineV T d e) (dat : d.den0 T) (i : Step.Instance m)
    {r : TimerRead (L.sort m.state)} {now : Tm .int} {tnow : Int} (hnow : X.den M now.id = .int tnow) {u : Tm .bool}
    (hu : X.den M u.id = .bool ((X.den M r.isSet.id).toBool && decide ((X.den M r.due.id).toInt ≤ (X.den M now.id).toInt)))
    (ht : TimerRel X M L m (m.timerFn (.inl (dat, i.key, i.state, ()), ())) r) :
    X.den M u.id = .bool (Step.dueAt dat tnow i) ∧
      ∀ dl tg, Step.timerOf dat i = some (dl, tg) →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree tg) (X.den M r.target.id) := by
  obtain ⟨his, hsel⟩ := ht
  refine ⟨?_, fun dl tg h => (hsel dl tg h).2⟩
  rw [hu, his]
  unfold Step.dueAt Step.timerOf MachineV.timerAt
  cases hv : Step.timerVal (m.timerFn (.inl (dat, i.key, i.state, ()), ())) with
  | none => simp [Val.toBool]
  | some p =>
    obtain ⟨dl, tg⟩ := p
    have hX := (hsel dl tg hv).1
    simp [hX, hnow, Val.toBool, Val.toInt]

end

section
variable (L : Layout) {d e : Ty}

/-- A machine's instance slots, each with its timer's read, in one table. -/
abbrev TimersIn (L : Layout) (m : MachineV T d e) :=
  In (AllIn (BothIn (SlotOf (InstanceSlot.slot (L := L) (m := m))) (TimerRead.Valid (s := L.sort m.state))))

variable {L} in
theorem TimersIn.slots {m : MachineV T d e} {t : TermTable} (St : TimersIn L m t) : SlotsValid t (St.val.map (·.1.slot)) :=
  List.forall_mem_map.2 fun p hp => (St.valid p hp).1

structure FireSlot (L : Layout) {d e : Ty} (m : MachineV T d e) where
  entry : Tm (L.sort m.state)
  requests : Tm (L.sort (.list (.dsl .request [e])))
  cond : Tm .bool
  fires : Tm .bool

structure FireOut (L : Layout) {d e : Ty} (m : MachineV T d e) where
  table : Tm (L.sort m.table)
  hit : Tm .bool
  starts : List (StartSlot L m)

def FireSlot.Valid {L : Layout} {m : MachineV T d e} (X : TermTable) (o : FireSlot L m) : Prop :=
  o.entry.Valid X ∧ o.requests.Valid X ∧ o.cond.Valid X ∧ o.fires.Valid X

instance {L : Layout} {m : MachineV T d e} : Stays (α := FireSlot L m) FireSlot.Valid :=
  ⟨fun h hle => ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.le hle⟩⟩

def FireOut.Valid {L : Layout} {m : MachineV T d e} (X : TermTable) (o : FireOut L m) : Prop :=
  o.table.Valid X ∧ o.hit.Valid X ∧ SlotsValid X (o.starts.map StartSlot.slot)

instance {L : Layout} {m : MachineV T d e} : Stays (α := FireOut L m) FireOut.Valid :=
  ⟨fun h hle => ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩⟩

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

def instOfD (m : MachineV T d e) (y : m.key.den T × m.state.den T) : Step.Instance m :=
  instOf m (Ty.down _ m.key_isStructureFree y.1) (Ty.down _ m.state_isStructureFree y.2)

theorem instancesOf_perm (m : MachineV T d e) (tbl : m.table.den0 T) {ys : List (m.key.den T × m.state.den T)}
    (hp : ys.Perm (Ty.up _ m.table_isStructureFree tbl).1) : (ys.map (instOfD m)).Perm (instancesOf m tbl) := by
  have hup : (Ty.up (T := T) _ m.table_isStructureFree tbl).1 = tbl.1.map fun p => (Ty.up _ m.key_isStructureFree p.1, Ty.up _ m.state_isStructureFree p.2) :=
    Ty.up_table (T := T) m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree tbl
  rw [hup] at hp
  refine ((hp.map (instOfD m)).trans ?_).trans (List.mergeSort_perm _ _).symm
  rw [List.map_map]
  exact .of_eq (List.map_congr_left fun p _ => by simp [instOfD, Ty.down_up])

theorem instancesOf_ok (m : MachineV T d e) (tbl : m.table.den0 T) : InstancesOk m (instancesOf m tbl) := by
  have trans : ∀ a b c : Step.Instance m, keyLE m a b = true → keyLE m b c = true → keyLE m a c = true :=
    fun _ _ _ h1 h2 => Std.TransCmp.isLE_trans (cmp := Ty.cmp m.key) h1 h2
  have total : ∀ a b : Step.Instance m, (keyLE m a b || keyLE m b a) = true := by
    intro a b
    simp only [keyLE]
    rw [Std.OrientedCmp.eq_swap (cmp := Ty.cmp m.key) (a := a.key) (b := b.key)]
    cases Ty.cmp m.key b.key a.key <;> rfl
  exact List.pairwise_mergeSort trans total _

theorem instancesOk_map (m : MachineV T d e) {l : List (Step.Instance m)} (h : InstancesOk m l)
    (F : Step.Instance m → Step.Instance m) (hF : ∀ i, (F i).key = i.key) : InstancesOk m (l.map F) := by
  rw [InstancesOk, List.pairwise_map]; exact h.imp fun {a b} hab => by simpa [keyLE, hF] using hab

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem perm_any {α : Type} {l l' : List α} (h : l.Perm l') (p : α → Bool) : l.any p = l'.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨x, hx, h'⟩ => ⟨x, h.mem_iff.1 hx, h'⟩, fun ⟨x, hx, h'⟩ => ⟨x, h.mem_iff.2 hx, h'⟩⟩

theorem keyEq_comm {t : Ty} (ho : t.comparable T = true) (a b : t.den0 T) :
    (Ty.semWith Dsl.base T t).2 a b = (Ty.semWith Dsl.base T t).2 b a := by
  rw [Bool.eq_iff_iff, Ty.erl_iff t ho, Ty.erl_iff t ho]; exact eq_comm

def firedList (m : MachineV T d e) (dat : d.den0 T) (tnow : Int) (fires : Bool) (i : Step.Instance m) : List (RequestV T e) :=
  match fires, Step.timerOf dat i with
  | true, some (_, tg) => m.entry.apply (.inl (dat, i.key, tg, tnow, ()), ())
  | _, _ => []

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}
open TermTable

/-- A timer read of an occupied instance slot: the timer of the instance the slot holds. -/
def TimerOk (X : TermTable) (M : SolverModel) (L : Layout) (m : MachineV T d e) (dat : d.den0 T)
    (sl : InstanceSlot L m) (r : TimerRead (L.sort m.state)) : Prop :=
  X.den M sl.flag.id = .bool true → ∀ y, ETab L m.key m.state y (sl.slot.2.dens X M) →
    TimerRel X M L m (m.timerFn (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()), ())) r

theorem etab_inst (m : MachineV T d e) {X : TermTable} {sl : InstanceSlot L m} {y : m.key.den T × m.state.den T}
    (h : ETab L m.key m.state y (sl.slot.2.dens X M)) :
    RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree (instOfD m y).key) (X.den M sl.key.id) ∧
      RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree (instOfD m y).state) (X.den M sl.entry.id) := by
  obtain ⟨zk, zv, hvs, hk, hv⟩ := h
  obtain ⟨f, xk, xe⟩ := sl
  simp only [InstanceSlot.slot, SlotItems.dens, List.cons.injEq, and_true] at hvs
  obtain ⟨hxk, hxe⟩ := hvs
  have hku : Ty.up _ m.key_isStructureFree (instOfD m y).key = y.1 := Ty.up_down _ _ _
  have hsu : Ty.up _ m.state_isStructureFree (instOfD m y).state = y.2 := Ty.up_down _ _ _
  exact ⟨hku ▸ hxk ▸ hk, hsu ▸ hxe ▸ hv⟩

/-- One instance slot with its timer's read, and its timer handler's condition, which a free slot's always meets. -/
def timerSlot {m : MachineV T d e} {X0 : TermTable} {td : TimerDef L m} (htd : td.Ok X0)
    (F : Found L (Ty.timerContext d m.key m.state)) (O : Found L (Ty.option (Ty.timer m.state))) (dtm : Nat)
    {t : TermTable} (h0 : X0.Le t) (data : TmIn t (L.sort d)) (sl : InstIn L m t) :
    Grown t (In (BothIn (BothIn (SlotOf (InstanceSlot.slot (L := L) (m := m))) (TimerRead.Valid (s := L.sort m.state)))
      (@Tm.Valid .bool))) :=
  (timerContextT F sl.key sl.entry data).bind fun h1 cx =>
  (TimerDef.callOpenIn htd (h0.trans h1) cx).bind fun h2 a =>
  (timerRead (s := L.sort m.state) O.d dtm (O.viewIn a.1)).bind fun h3 r =>
  (G.lit true).bind fun h4 tt =>
  (G.ite (sl.flag.lift (h1.trans (h2.trans (h3.trans h4)))) (a.2.lift (h3.trans h4)) tt).bind fun h5 c =>
  .pure ⟨((sl.val, r.val), c.tm), ⟨Stays.le sl.valid (h1.trans (h2.trans (h3.trans (h4.trans h5)))),
    r.valid.le (h4.trans h5)⟩, c.valid⟩

/-- One instance slot's timer: where the timers fit, a free slot's condition holds, and an occupied slot's is exact
for its instance's timer fitting and, where it holds, the read is that instance's timer. -/
theorem timerSlot_keeps {m : MachineV T d e} {X0 : TermTable} {td : TimerDef L m} (htd : td.Ok X0)
    (F : Found L (Ty.timerContext d m.key m.state)) (O : Found L (Ty.option (Ty.timer m.state))) {dtm n2 : Nat}
    (h2 : L.find? (Ty.timer m.state) = some (dtm, n2)) {t : TermTable} (h0 : X0.Le t) (data : TmIn t (L.sort d))
    (sl : InstIn L m t) :
    (timerSlot htd F O dtm h0 data sl).Keeps fun X o => o.val.1.1 = sl.val ∧
      ∀ M, m.timerFits L.count → ∀ dat, RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
        (X.den M sl.val.flag.id = .bool false → X.Holds M o.val.2) ∧
        ∀ y, X.den M sl.val.flag.id = .bool true → ETab L m.key m.state y (sl.val.slot.2.dens X M) →
          (X.Holds M o.val.2 ↔ m.timerAppFits L.count (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()))) ∧
          (X.Holds M o.val.2 → TimerRel X M L m
            (m.timerFn (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()), ())) o.val.1.2) := by
  unfold timerSlot
  refine .bind (timerContextT_keeps F _ _ _) fun h1 cx hcx => ?_
  refine .bind (TimerDef.callOpenIn_keeps htd _ _) fun h2' a ha => ?_
  refine .bind (timerRead_keeps m O.h h2 _) fun h3 r hr => ?_
  refine .bind (G.lit_holds true) fun h4 t ht => ?_
  refine .bind (G.ite_holds _ _ _) fun h5 g hg X hX => ⟨rfl, fun M hfit dat hdat => ?_⟩
  have l4 := h5.trans hX
  have l3 := h4.trans l4
  have hgM : X.Holds M g.tm ↔ (X.Holds M sl.val.flag → X.Holds M a.2.tm) :=
    (hg X hX M).trans ⟨fun h => h.1, fun h => ⟨h, fun _ => (ht X l4 M).2 rfl⟩⟩
  refine ⟨fun hff => hgM.2 fun h => by simp [TermTable.Holds, hff, Val.toBool] at h, fun y hft hy => ?_⟩
  have hcH : X.Holds M g.tm ↔ X.Holds M a.2.tm := by
    rw [hgM]; simp [TermTable.Holds, hft, Val.toBool]
  obtain ⟨hki, hsi⟩ := etab_inst m hy
  obtain ⟨e1, e2⟩ := ha X (h3.trans l3) M hfit _ (hcx X (h2'.trans (h3.trans l3)) M dat _ _ hdat hki hsi)
  exact ⟨hcH.trans e1, fun hgh => hr X l3 M _ (e2 (hcH.1 hgh))⟩

/-- The timers of a machine's table, and their handler's condition. -/
def encodeTimers {m : MachineV T d e} (me : MachineEnv L m) {X0 : TermTable} {td : TimerDef L m} (htd : td.Ok X0)
    {t : TermTable} (h0 : X0.Le t) (tbl : TmIn t (L.sort m.table)) (data : TmIn t (L.sort d)) :
    Grown t fun u => TimersIn L m u × TmIn u .bool :=
  (instSlotsOf me tbl).bind fun h1 S =>
  (G.mapT (fun o => o) S.val fun h _ hsl => timerSlot htd me.checks.timerContext.1 me.timerOption me.timer.d
    (h0.trans (h1.trans h)) (data.lift (h1.trans h)) (slotMem S h hsl)).bind fun _ outs =>
  (G.allT (outs.val.map (·.2)) (List.forall_mem_map.2 fun o ho => (outs.valid o ho).2)).bind fun h3 c =>
  .pure (⟨outs.val.map (·.1), List.forall_mem_map.2 fun o ho => Stays.le (outs.valid o ho).1 h3⟩, c)

/-- The timers of a machine's table: the reads follow the table's slots; where the timers fit, the condition is exact
for every instance's timer fitting and, where it holds, each occupied slot's read is its instance's timer. -/
theorem encodeTimers_keeps {m : MachineV T d e} (me : MachineEnv L m) {X0 : TermTable} {td : TimerDef L m}
    (htd : td.Ok X0) {t : TermTable} (h0 : X0.Le t) (tbl : TmIn t (L.sort m.table)) (data : TmIn t (L.sort d)) :
    (encodeTimers me htd h0 tbl data).Keeps fun X r =>
      ∀ M (tblv : m.table.den0 T), RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tblv) (X.den M tbl.id) →
        (∃ sv ys, SlotsDen X M (r.1.val.map (·.1.slot)) sv ∧ sv.length = me.table.n ∧ (∀ p ∈ sv, p.2.length = 2) ∧
          ys.Perm (Ty.up _ m.table_isStructureFree tblv).1 ∧ Holds2 (ETab L m.key m.state) ys sv) ∧
        (m.timerFits L.count → ∀ dat, RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
          (X.Holds M r.2.tm ↔ ∀ i ∈ instancesOf m tblv, m.timerAppFits L.count (.inl (dat, i.key, i.state, ()))) ∧
          (X.Holds M r.2.tm → ∀ p ∈ r.1.val, TimerOk X M L m dat p.1 p.2)) := by
  unfold encodeTimers
  refine .bind (instSlotsOf_keeps me tbl) fun h1 So hSo => ?_
  refine .bind (G.mapT_keeps (R := fun (sl : InstanceSlot L m) X o => o.1.1 = sl ∧
      ∀ M, m.timerFits L.count → ∀ dat, RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
        (X.den M sl.flag.id = .bool false → X.Holds M o.2) ∧
        ∀ y, X.den M sl.flag.id = .bool true → ETab L m.key m.state y (sl.slot.2.dens X M) →
          (X.Holds M o.2 ↔ m.timerAppFits L.count (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()))) ∧
          (X.Holds M o.2 → TimerRel X M L m
            (m.timerFn (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()), ())) o.1.2)) _ _
    fun _ hsl _ h => timerSlot_keeps htd _ _ me.timer.h _ _ (slotMem So h hsl)) fun h2 outs houts => ?_
  refine .bind (G.allT_holds _ _) fun h3 c hc X hX => ?_
  intro M tblv htb
  have hR := houts X (h3.trans hX)
  obtain ⟨sv, ys, hS, hl, hw, hp, hh⟩ := hSo X (h2.trans (h3.trans hX)) M tblv htb
  have hmap : (outs.val.map (·.1)).map (·.1.slot) = So.val.map InstanceSlot.slot := by
    rw [List.map_map]
    have := forall2_map_eq (fun sl => sl.slot) (fun o : (InstanceSlot L m × TimerRead (L.sort m.state)) × Tm .bool => o.1.1.slot)
      (fun sl o h => by rw [h.1]) hR
    exact this.symm
  refine ⟨⟨sv, ys, hmap.symm ▸ hS, hl, hw, hp, hh⟩, fun hfit dat hdat => ?_⟩
  have hperm : (ys.map (instOfD m)).Perm (instancesOf m tblv) := instancesOf_perm m tblv hp
  have hall : X.Holds M c.tm ↔ ∀ a ∈ outs.val.map (·.2), X.Holds M a := hc X hX M
  refine ⟨?_, fun hcH p hp => ?_⟩
  · have hex := slots_holds2 (E := ETab L m.key m.state)
      (P := fun y => m.timerAppFits L.count (.inl (dat, (instOfD m y).key, (instOfD m y).state, ())))
      (So.val.map InstanceSlot.slot) sv hS ys hh (outs.val.map (·.2))
      (forall2_map2 (fun sl o h => ⟨(h.2 M hfit dat hdat).1, fun y hf hy => ((h.2 M hfit dat hdat).2 y hf hy).1⟩) hR)
    refine hall.trans (hex.trans ?_)
    constructor
    · intro H i hi
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hi)
      exact H y hy
    · intro H y hy
      exact H (instOfD m y) (hperm.mem_iff.1 (List.mem_map.2 ⟨y, hy, rfl⟩))
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
    obtain ⟨sl, -, hRo⟩ := forall2_mem_right hR o ho
    obtain ⟨⟨sl', r⟩, c'⟩ := o
    obtain rfl : sl' = sl := hRo.1
    intro hf y hy
    exact ((hRo.2 M hfit dat hdat).2 y hf hy).2 (hall.1 hcH c' (List.mem_map.2 ⟨_, ho, rfl⟩))

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}
open TermTable

def KeyCodeRel (X : TermTable) (M : SolverModel) (L : Layout) (m : MachineV T d e) :
    Option (Tm (L.sort m.key)) → Option (m.key.den0 T) → Prop
  | none, none => True
  | some kt, some k => RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (X.den M kt.id)
  | _, _ => False

/-- The key a clock step fires, if it fires one, in `t`. -/
abbrev FireKeyIn (L : Layout) (m : MachineV T d e) := In (OptIn (@Tm.Valid (L.sort m.key)))

/-- Whether an instance's timer fires: a key is asked and the instance has it, and the timer is due. -/
def firesT {m : MachineV T d e} {t : TermTable} (eq : EqIn (L.sort m.key) t) (key : TmIn t (L.sort m.key))
    (r : In (TimerRead.Valid (s := L.sort m.state)) t) (now : TmIn t .int) : FireKeyIn L m t → Grown t (TmIn · .bool)
  | ⟨none, _⟩ => G.lit false
  | ⟨some kt, h⟩ =>
    (eq.app (key, ⟨kt.id, h kt rfl⟩)).bind fun h1 q =>
    (dueT (r.lift h1) (now.lift h1)).bind fun h2 u => G.and (q.lift h2) u

theorem firesT_keeps {m : MachineV T d e} (ho : m.key.comparable T = true) {t : TermTable} {eq : EqIn (L.sort m.key) t}
    (heq : ∀ M, EqMeans (T := T) M L m.key eq.val) (key : TmIn t (L.sort m.key))
    (r : In (TimerRead.Valid (s := L.sort m.state)) t) (now : TmIn t .int) : (kt? : FireKeyIn L m t) →
    (firesT eq key r now kt?).Keeps fun X f => ∀ M (dat : d.den0 T) (tnow : Int) k? (i : Step.Instance m),
      KeyCodeRel X M L m kt?.val k? →
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree i.key) (X.den M key.id) → X.den M now.id = .int tnow →
      TimerRel X M L m (m.timerFn (.inl (dat, i.key, i.state, ()), ())) r.val →
      X.den M f.id = .bool (Step.firesOpt m dat tnow k? i)
  | ⟨none, _⟩ => (G.lit_keeps false).mono fun X _ hf M dat tnow k? i hkc _ _ _ => by
    match k?, hkc with
    | none, _ => exact hf M
  | ⟨some kt, h⟩ => by
    unfold firesT
    refine .bind (Q' := fun {u} X (q : TmIn u .bool) => ∀ M (x y : m.key.den T), RelV L m.key x (X.den M key.id) →
      RelV L m.key y (X.den M kt.id) → X.den M q.id = .bool (Ty.deq T m.key x y)) (fun X hX M => heq M _ _ _ X hX)
      fun h1 q hq => .bind (dueT_keeps _ _) fun h2 u hu => (G.and_keeps _ _).mono
        fun X hX hf M dat tnow k? i hkc hki hnow htr => ?_
    match k?, hkc with
    | some k, hkc =>
    have l2X := (Grown.le _).trans hX
    have hkc' : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (X.den M kt.id) := hkc
    have hqv := hq X (h2.trans l2X) M _ _ hki hkc'
    have hd : Ty.deq T m.key (Ty.up _ m.key_isStructureFree i.key) (Ty.up _ m.key_isStructureFree k) =
        (Ty.semWith Dsl.base T m.key).2 k i.key := by
      show (Ty.semWith (Dsl.val T) T m.key).2 _ _ = _; rw [Ty.deq_up, keyEq_comm ho]
    have hdue : X.den M u.id = _ := (timer_terms (now := now.tm) (u := u.tm) m dat i hnow (hu X l2X M) htr).1
    refine (hf M).trans ?_
    rw [TmIn.lift_id, hqv, hdue, hd]
    simp only [Val.toBool, Step.firesOpt, Step.hitsKey, Ty.eqWith_eq]

/-- What one instance slot's firing claims of the slot `p` and its built parts `o`. -/
def FireAtOk (L : Layout) (m : MachineV T d e) (kt? : Option (Tm (L.sort m.key))) (data : Tm (L.sort d))
    (now : Tm .int) (nilT : Tm (L.sort (.list (.dsl .request [e])))) (p : InstanceSlot L m × TimerRead (L.sort m.state))
    (X : TermTable) (o : FireSlot L m) : Prop :=
  ∀ M, (m.entry.toClosure.fits L.count).1 → ∀ (dat : d.den0 T) (tnow : Int) k? y,
    RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
    RelV (T := T) L (.list (.dsl .request [e])) [] (X.den M nilT.id) → KeyCodeRel X M L m kt? k? →
    X.den M p.1.flag.id = .bool true → ETab L m.key m.state y (p.1.slot.2.dens X M) → TimerOk X M L m dat p.1 p.2 →
    X.den M o.fires.id = .bool (Step.firesOpt m dat tnow k? (instOfD m y)) ∧
    (X.Holds M o.cond ↔ (Step.firesOpt m dat tnow k? (instOfD m y) = true → ∀ dl tg,
      Step.timerOf dat (instOfD m y) = some (dl, tg) →
        m.entry.appFits L.count (.inl (dat, (instOfD m y).key, tg, tnow, ()), ()))) ∧
    (X.Holds M o.cond →
      RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree
        (if Step.firesOpt m dat tnow k? (instOfD m y) then (Step.fired m dat tnow (instOfD m y)).1
          else instOfD m y).state) (X.den M o.entry.id) ∧
      RelV L (.list (.dsl .request [e])) (firedList m dat tnow (Step.firesOpt m dat tnow k? (instOfD m y)) (instOfD m y))
        (X.den M o.requests.id))

/-- One instance slot's firing: whether it fires, its state and started requests after it, and their condition. -/
def fireAt {m : MachineV T d e} {t : TermTable} (eq : EqIn (L.sort m.key) t)
    (F : Found L (Ty.machineContext d m.key m.state)) {X0 : TermTable}
    {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))}
    (hfx : fx.Ok X0 m.entry.toClosure) (h0 : X0.Le t) (kt? : FireKeyIn L m t) (data : TmIn t (L.sort d))
    (now : TmIn t .int) (nilT : TmIn t (L.sort (.list (.dsl .request [e])))) (sl : InstIn L m t)
    (r : In (TimerRead.Valid (s := L.sort m.state)) t) : Grown t (In (FireSlot.Valid (L := L) (m := m))) :=
  have tg : TmIn t (L.sort m.state) := ⟨r.val.target.id, r.valid.2.2⟩
  (firesT eq sl.key r now kt?).bind fun h1 f =>
  (instContextT F (sl.key.lift h1) (tg.lift h1) (data.lift h1) (now.lift h1)).bind fun h2 cx =>
  (HandlerDef.callOpenIn hfx (h0.trans (h1.trans h2)) ⟨(cx.tm, ()), cx.valid, trivial⟩).bind fun h3 x =>
  have l3 := h1.trans (h2.trans h3)
  (G.ite (f.lift (h2.trans h3)) (tg.lift l3) (sl.entry.lift l3)).bind fun h4 q =>
  (G.ite (f.lift (h2.trans (h3.trans h4))) (x.1.lift h4) (nilT.lift (l3.trans h4))).bind fun h5 xq =>
  (G.lit true).bind fun h6 tt =>
  have l6 := h4.trans (h5.trans h6)
  (G.ite (f.lift (h2.trans (h3.trans l6))) (x.2.lift l6) tt).bind fun h7 c =>
  .pure ⟨⟨q.tm, xq.tm, c.tm, f.tm⟩, q.valid.le (h5.trans (h6.trans h7)), xq.valid.le (h6.trans h7), c.valid,
    f.valid.le (h2.trans (h3.trans (l6.trans h7)))⟩

theorem fireAt_keeps {m : MachineV T d e} (ho : m.key.comparable T = true) {t : TermTable} {eq : EqIn (L.sort m.key) t}
    (heq : ∀ M, EqMeans (T := T) M L m.key eq.val) (F : Found L (Ty.machineContext d m.key m.state)) {X0 : TermTable}
    {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))}
    (hfx : fx.Ok X0 m.entry.toClosure) (h0 : X0.Le t) (kt? : FireKeyIn L m t) (data : TmIn t (L.sort d))
    (now : TmIn t .int) (nilT : TmIn t (L.sort (.list (.dsl .request [e])))) (sl : InstIn L m t)
    (r : In (TimerRead.Valid (s := L.sort m.state)) t) : (fireAt eq F hfx h0 kt? data now nilT sl r).Keeps
      fun X o => FireAtOk L m kt?.val data.tm now.tm nilT.tm (sl.val, r.val) X o.val := by
  unfold fireAt
  refine .bind (firesT_keeps ho heq _ _ _ _) fun h1 fi hfi => ?_
  refine .bind (instContextT_keeps F _ _ _ _) fun h2 cx hcx => ?_
  refine .bind (HandlerDef.callOpenIn_apply hfx _ _) fun h3 x hx => ?_
  refine .bind (G.ite_keeps _ _ _) fun h4 q hq => ?_
  refine .bind (G.ite_keeps _ _ _) fun h5 xq hxq => ?_
  refine .bind (G.lit_keeps true) fun h6 t ht => ?_
  refine .bind (G.ite_keeps _ _ _) fun h7 cq hcq X hX => ?_
  intro M hfit dat tnow k? y hdat hnow hnilR hkc hflag hy htok
  have l6X := h7.trans hX
  have l5X := h6.trans l6X
  have l4X := h5.trans l5X
  have l3X := h4.trans l4X
  have l2X := h3.trans l3X
  have l1X := h2.trans l2X
  have htr := htok hflag y hy
  obtain ⟨hki, hsi⟩ := etab_inst m hy
  have hfd : X.den M fi.id = .bool (Step.firesOpt m dat tnow k? (instOfD m y)) :=
    hfi X l1X M dat tnow k? (instOfD m y) hkc hki hnow htr
  have hqX : X.den M q.id = if (X.den M fi.id).toBool then X.den M r.val.target.id else X.den M sl.val.entry.id :=
    hq X l4X M
  have hxqX : X.den M xq.id = if (X.den M fi.id).toBool then X.den M x.1.id else X.den M nilT.id := hxq X l5X M
  have hcqX : X.den M cq.id = if (X.den M fi.id).toBool then X.den M x.2.id else X.den M t.id := hcq X hX M
  refine ⟨hfd, ?_⟩
  show (X.Holds M cq.tm ↔ _) ∧ (X.Holds M cq.tm → RelV L m.state _ (X.den M q.id) ∧ RelV L _ _ (X.den M xq.id))
  cases hfb : Step.firesOpt m dat tnow k? (instOfD m y) with
  | false =>
    rw [hfb] at hfd
    have hcH : X.Holds M cq.tm := by
      show (X.den M cq.id).toBool = true
      rw [hcqX, hfd, ht X l6X M]; rfl
    refine ⟨by simp [hcH], fun _ => ⟨?_, ?_⟩⟩
    · rw [hqX, hfd]; exact hsi
    · rw [hxqX, hfd]; exact hnilR
  | true =>
    rw [hfb] at hfd
    have hdue := Step.firesOpt_due hfb
    unfold Step.dueAt at hdue
    split at hdue
    · next dl tg htm =>
      have htg := (htr.2 dl tg htm).2
      obtain ⟨e1, e2⟩ := hx X l3X M ((hfx.2 M).1.2 hfit) (.inl (dat, (instOfD m y).key, tg, tnow, ()), ())
        ⟨_, _, rfl, relV_up _ _ _ _ (hcx X l2X M dat (instOfD m y).key tg tnow hdat hki htg hnow), rfl⟩
      have hcH : X.Holds M cq.tm ↔ X.Holds M x.2.tm := by
        show (X.den M cq.id).toBool = true ↔ _
        rw [hcqX, hfd]; rfl
      refine ⟨?_, fun hc => ⟨?_, ?_⟩⟩
      · rw [hcH, e1]
        constructor
        · intro h _ dl' tg' ht'
          rw [htm] at ht'
          simp only [Option.some.injEq, Prod.mk.injEq] at ht'
          obtain ⟨rfl, rfl⟩ := ht'
          exact h
        · intro h; exact h rfl dl tg htm
      · have es : (Step.fired m dat tnow (instOfD m y)).1.state = tg := by unfold Step.fired; rw [htm]; rfl
        rw [hqX, hfd]; simp only [↓reduceIte]; rw [es]; exact htg
      · have ef : firedList m dat tnow true (instOfD m y) = m.entry.apply (.inl (dat, (instOfD m y).key, tg, tnow, ()), ()) := by
          unfold firedList; rw [htm]
        rw [hxqX, hfd, ef]
        exact e2 (hcH.1 hc)
    · cases hdue

theorem zipSlots_valid {X : TermTable} {m : MachineV T d e} {ss : List SmtSort} {s : SmtSort} {β : Type}
    {St : List (InstanceSlot L m × TimerRead (L.sort m.state))} {qs : List (Tm s)}
    (N : InstanceSlot L m × TimerRead (L.sort m.state) → Tm s → β) (view : β → Slot ss)
    (hS : SlotsValid X (St.map (·.1.slot))) (hq : ∀ q ∈ qs, q.Valid X)
    (hN : ∀ p q, (p.1.flag.Valid X ∧ p.1.key.Valid X) → q.Valid X → (view (N p q)).1.Valid X ∧ (view (N p q)).2.Valid X) :
    SlotsValid X ((List.zipWith N St qs).map view) := by
  intro sl hsl
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hsl
  obtain ⟨p, hp, q, hq', rfl⟩ := mem_zipWith_of hz
  have h1 := hS _ (List.mem_map_of_mem hp)
  exact hN p q ⟨h1.1, h1.2.1⟩ (hq q hq')

/-- A machine's timers firing: its table and started requests after it, whether any instance fires, and its condition. -/
def encodeFire {m : MachineV T d e} {X0 : TermTable} {me : MachineEnv L m} (hme : me.Ok X0)
    {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))}
    (hfx : fx.Ok X0 m.entry.toClosure) {t : TermTable} (h0 : X0.Le t) (St : TimersIn L m t) (kt? : FireKeyIn L m t)
    (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    Grown t fun u => In (FireOut.Valid (L := L) (m := m)) u × TmIn u .bool :=
  (G.mapT (fun o => o) St.val fun h p hp =>
    have hv := St.valid p hp
    fireAt ((MachineChecks.eqIn hme.2.1).lift (h0.trans h)) me.checks.context.1 hfx (h0.trans h) (kt?.lift h) (data.lift h)
      (now.lift h) ⟨me.checks.nil.1.id, hme.2.1.2.1.le (h0.trans h)⟩ ⟨p.1, Stays.le (V := SlotOf _) hv.1 h⟩
      ⟨p.2, hv.2.le h⟩).bind fun h1 outs =>
  (G.slotsTerm (L.dtOf m.table) me.table.dt
    ⟨(List.zipWith (fun s q => ({ s.1 with entry := q } : InstanceSlot L m)) St.val (outs.val.map (·.entry))).map
      InstanceSlot.slot, zipSlots_valid (fun s q => ({ s.1 with entry := q } : InstanceSlot L m)) InstanceSlot.slot (St.slots.le h1) (List.forall_mem_map.2 fun o ho => (outs.valid o ho).1)
        fun _ _ h hq => ⟨h.1, h.2, hq, trivial⟩⟩).bind fun h2 tb =>
  (G.anySlotT ⟨St.val.map (·.1.slot), St.slots.le (h1.trans h2)⟩ ⟨outs.val.map (·.fires),
    List.forall_mem_map.2 fun o ho => (outs.valid o ho).2.2.2.le h2⟩).bind fun h3 hit =>
  (G.guardsT ⟨St.val.map (·.1.slot), St.slots.le (h1.trans (h2.trans h3))⟩ ⟨outs.val.map (·.cond),
    List.forall_mem_map.2 fun o ho => (outs.valid o ho).2.2.1.le (h2.trans h3)⟩).bind fun h4 c =>
  .pure (⟨⟨tb.tm, hit.tm, List.zipWith (fun s q => ⟨s.1.flag, s.1.key, q⟩) St.val (outs.val.map (·.requests))⟩,
    tb.valid.le (h3.trans h4), hit.valid.le h4, zipSlots_valid (fun s q => (⟨s.1.flag, s.1.key, q⟩ : StartSlot L m)) StartSlot.slot (St.slots.le (h1.trans (h2.trans (h3.trans h4))))
      (List.forall_mem_map.2 fun o ho => (outs.valid o ho).2.1.le (h2.trans (h3.trans h4)))
      fun _ _ h hq => ⟨h.1, h.2, hq, trivial⟩⟩, c)

/-- A machine's timers firing: the hit flag says whether any instance fires; the condition is exact for the entry
fittings of the fired instances and, where it holds, the new table fires them and the started requests are each fired
instance's. -/
theorem encodeFire_keeps {m : MachineV T d e} (ho : m.key.comparable T = true) {X0 : TermTable} {me : MachineEnv L m}
    (hme : me.Ok X0) {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))}
    (hfx : fx.Ok X0 m.entry.toClosure) {t : TermTable} (h0 : X0.Le t) (St : TimersIn L m t) (kt? : FireKeyIn L m t)
    (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    (encodeFire hme hfx h0 St kt? data now).Keeps fun X r =>
      ∀ M, (m.entry.toClosure.fits L.count).1 → ∀ (dat : d.den0 T) (tnow : Int) k? (tbl : m.table.den0 T) sv ys,
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        KeyCodeRel X M L m kt?.val k? → SlotsDen X M (St.val.map (·.1.slot)) sv → sv.length = me.table.n →
        (∀ p ∈ sv, p.2.length = 2) → ys.Perm (Ty.up _ m.table_isStructureFree tbl).1 →
        Holds2 (ETab L m.key m.state) ys sv → (∀ p ∈ St.val, TimerOk X M L m dat p.1 p.2) →
        X.den M r.1.val.hit.id = .bool ((instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) ∧
        (X.Holds M r.2.tm ↔ ∀ i ∈ instancesOf m tbl, Step.firesOpt m dat tnow k? i = true →
          ∀ dl tg, Step.timerOf dat i = some (dl, tg) → m.entry.appFits L.count (.inl (dat, i.key, tg, tnow, ()), ())) ∧
        (X.Holds M r.2.tm →
          (∃ tbl', RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl') (X.den M r.1.val.table.id) ∧
            instancesOf m tbl' = (instancesOf m tbl).map fun i =>
              if Step.firesOpt m dat tnow k? i then (Step.fired m dat tnow i).1 else i) ∧
          ∃ svX E, SlotsDen X M (r.1.val.starts.map StartSlot.slot) svX ∧
            Holds2 (EList (L := L) m Step.Instance.key
              (fun i => firedList m dat tnow (Step.firesOpt m dat tnow k? i) i)) E svX ∧
            E.Perm (instancesOf m tbl)) := by
  unfold encodeFire
  refine .bind (G.mapT_keeps (R := fun p X o => FireAtOk L m kt?.val data.tm now.tm me.checks.nil.1 p X o) _ _
    fun p hp _ h => fireAt_keeps (eq := In.lift _ _) ho (eqIn_means hme.2.1.1) me.checks.context.1 hfx _ _ _ _ _ _ _)
    fun h1 outs houts => ?_
  refine .bind (G.slotsTerm_keeps _) fun h2 tb htb => ?_
  refine .bind (G.anySlotT_keeps _) fun h3 hit hhit => ?_
  refine .bind (G.guardsT_keeps _ _) fun h4 g hg X hX => ?_
  have l3X := h4.trans hX
  have l2X := h3.trans l3X
  have l1X := h2.trans l2X
  have l0X := h1.trans l1X
  have hOX := houts X l1X
  intro M hfit dat tnow k? tbl sv ys hdat hnow hkc hSd hl hw hp hh hT
  obtain ⟨St, hSt⟩ := St
  obtain ⟨outs, houtv⟩ := outs
  obtain ⟨kt?, hktv⟩ := kt?
  replace hSd : SlotsDen X M (St.map (·.1.slot)) sv := hSd
  have hnilR : RelV (T := T) L (.list (.dsl .request [e])) [] (X.den M me.checks.nil.1.id) :=
    ((hme.2.1.2.2.1 M).le (h0.trans l0X)).2
  have hF := forall2_and_left hOX hT
  have hperm : (ys.map (instOfD m)).Perm (instancesOf m tbl) := instancesOf_perm m tbl hp
  have hslot := fun (p : InstanceSlot L m × TimerRead (L.sort m.state)) (o : FireSlot L m) y
      (ht : TimerOk X M L m dat p.1 p.2) (hf : FireAtOk L m kt? data.tm now.tm me.checks.nil.1 p X o)
      (hfl : X.den M p.1.flag.id = .bool true) (hy : ETab L m.key m.state y (p.1.slot.2.dens X M)) =>
    hf M hfit dat tnow k? y hdat hnow hnilR hkc hfl hy ht
  have hFG : ∀ {s : SmtSort} (π : FireSlot L m → Tm s), Forall2 (fun sl rc => ∃ p o, sl = p.1.slot ∧
      rc = (π o, o.cond) ∧ TimerOk X M L m dat p.1 p.2 ∧ FireAtOk L m kt? data.tm now.tm me.checks.nil.1 p X o)
      (St.map (·.1.slot)) (outs.map fun o => (π o, o.cond)) :=
    fun π => forall2_map2 (fun p o h => ⟨p, o, rfl, rfl, h.1, h.2⟩) hF
  have hal_f : Aligned X M (ETab L m.key m.state) (fun y => Step.firesOpt m dat tnow k? (instOfD m y))
      (St.map (·.1.slot)) (outs.map (·.fires)) sv ys :=
    aligned_forall2 (fun sl q => ∃ p o, sl = p.1.slot ∧ q = o.fires ∧ TimerOk X M L m dat p.1 p.2 ∧
        FireAtOk L m kt? data.tm now.tm me.checks.nil.1 p X o)
      (fun sl q y ⟨p, o, hsl, hq, ht, hf⟩ hfl hy => by
        subst hsl hq; exact (hslot p o y ht hf hfl hy).1) hSd hh
      (forall2_map2 (fun p o h => ⟨p, o, rfl, rfl, h.1, h.2⟩) hF)
  have hhitX : X.den M hit.id = .bool ((instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) := by
    rw [hhit X l3X M sv ys hal_f, ← perm_any hperm, List.any_map]; rfl
  have hgX : X.Holds M g.tm ↔ GuardsHold X M (St.map (·.1.slot)) (outs.map (·.cond)) := hg X hX M
  have hcm : ∀ {s : SmtSort} (π : FireSlot L m → Tm s),
      (outs.map fun o => (π o, o.cond)).map (·.2) = outs.map (·.cond) := fun _ => by rw [List.map_map]; rfl
  refine ⟨hhitX, ?_, fun hc => ?_⟩
  · have hex := guards_exact (P := fun y => Step.firesOpt m dat tnow k? (instOfD m y) = true → ∀ dl tg,
        Step.timerOf dat (instOfD m y) = some (dl, tg) →
          m.entry.appFits L.count (.inl (dat, (instOfD m y).key, tg, tnow, ()), ()))
      _ (fun sl rc y ⟨p, o, hsl, hrc, ht, hf⟩ hfl hy => by
        subst hsl hrc; exact (hslot p o y ht hf hfl hy).2.1) hSd hh (hFG (·.fires))
    rw [hcm] at hex
    refine (hgX.trans hex).trans ?_
    constructor
    · intro H i hi; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hi); exact H y hy
    · intro H y hy; exact H _ (hperm.mem_iff.1 (List.mem_map.2 ⟨y, hy, rfl⟩))
  have hgh := hgX.1 hc
  have hal : ∀ {s : SmtSort} (π : FireSlot L m → Tm s) (V : m.key.den T × m.state.den T → Val → Prop),
      (∀ p o y, TimerOk X M L m dat p.1 p.2 → FireAtOk L m kt? data.tm now.tm me.checks.nil.1 p X o →
        X.den M p.1.flag.id = .bool true → ETab L m.key m.state y (p.1.slot.2.dens X M) → X.Holds M o.cond →
        V y (X.den M (π o).id)) →
      AlignedV X M (ETab L m.key m.state) V (St.map (·.1.slot)) (outs.map π) sv ys := fun π V hV => by
    have := aligned_of (fun sl rc => ∃ p o, sl = p.1.slot ∧ rc = (π o, o.cond) ∧ TimerOk X M L m dat p.1 p.2 ∧
        FireAtOk L m kt? data.tm now.tm me.checks.nil.1 p X o) (V := V)
      (fun sl rc y ⟨p, o, hsl, hrc, ht, hf⟩ hfl hy hcq => by subst hsl hrc; exact hV p o y ht hf hfl hy hcq)
      hSd hh (hFG π) (by rw [hcm]; exact hgh)
    rwa [List.map_map] at this
  have hal_e := hal (·.entry) (fun y v => RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree
      (if Step.firesOpt m dat tnow k? (instOfD m y) then (Step.fired m dat tnow (instOfD m y)).1
        else instOfD m y).state) v)
    fun p o y ht hf hfl hy hcq => ((hslot p o y ht hf hfl hy).2.2 hcq).1
  have hal_x := hal (·.requests) (fun y v => RelV L (.list (.dsl .request [e]))
      (firedList m dat tnow (Step.firesOpt m dat tnow k? (instOfD m y)) (instOfD m y)) v)
    fun p o y ht hf hfl hy hcq => ((hslot p o y ht hf hfl hy).2.2 hcq).2
  have hkeyrel : ∀ y (s : InstanceSlot L m × TimerRead (L.sort m.state)),
      ETab (T := T) L m.key m.state y (s.1.slot.2.dens X M) → RelV (T := T) L m.key y.1 (X.den M s.1.key.id) := by
    rintro y ⟨⟨f, xk, xe⟩, tmi⟩ ⟨zk, zv, hvs, hk, -⟩
    simp only [InstanceSlot.slot, SlotItems.dens, List.cons.injEq, and_true] at hvs
    exact hvs.1 ▸ hk
  refine ⟨?_, ?_⟩
  · let Ff : Step.Instance m → Step.Instance m := fun i =>
      if Step.firesOpt m dat tnow k? i then (Step.fired m dat tnow i).1 else i
    let g : m.key.den T × m.state.den T → m.key.den T × m.state.den T :=
      fun y => (y.1, Ty.up _ m.state_isStructureFree (Ff (instOfD m y)).state)
    obtain ⟨sv', hS', hl', hw', hh'⟩ := zipView_den (E' := ETab L m.key m.state) g (·.1.slot)
      InstanceSlot.slot (fun s q => { s.1 with entry := q }) (fun _ _ => rfl)
      (fun y s q h hq => ⟨_, _, rfl, hkeyrel y s h, hq⟩) hal_e
    have hkey : ∀ i, (Ff i).key = i.key := fun i => by
      simp only [Ff]; split
      · exact Step.fired_key m dat tnow i
      · rfl
    have hOk := instancesOk_map m (instancesOf_ok m tbl) Ff hkey
    let S : Step.Instances m := ⟨(instancesOf m tbl).map Ff,
      Step.keysUnique_of_keys (by simp [Function.comp_def, hkey]) (instancesOf_unique m tbl)⟩
    refine ⟨m.tableOf S, ?_, congrArg Subtype.val (instancesOf_entries m S hOk)⟩
    refine (table_mk me.table.h (tb.valid.le l2X : Tm.Valid X tb.tm) (htb X l2X M sv' hS') (hl'.trans hl) hw' ?_ hh').2
    have hup : (Ty.up (T := T) _ m.table_isStructureFree (m.tableOf S)).1 =
        (instEntries m ((instancesOf m tbl).map Ff)).map
          fun p => (Ty.up (T := T) _ m.key_isStructureFree p.1, Ty.up _ m.state_isStructureFree p.2) :=
      Ty.up_table (T := T) m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree _
    rw [hup]
    have hg : ys.map g = (ys.map (instOfD m)).map fun i =>
        (Ty.up _ m.key_isStructureFree (Ff i).key, Ty.up _ m.state_isStructureFree (Ff i).state) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      simp only [Function.comp_apply, g, hkey]
      rw [show (instOfD m y).key = Ty.down _ m.key_isStructureFree y.1 from rfl, Ty.up_down]
    rw [hg]
    refine (hperm.map _).trans (.of_eq ?_)
    simp only [instEntries, List.map_map]
    rfl
  · obtain ⟨svX, hSX, -, -, hhX⟩ := zipView_den
      (E' := EList (L := L) m Step.Instance.key fun i => firedList m dat tnow (Step.firesOpt m dat tnow k? i) i)
      (instOfD m) (·.1.slot) StartSlot.slot (fun s q => (⟨s.1.flag, s.1.key, q⟩ : StartSlot L m)) (fun _ _ => rfl)
      (fun y s q h hq => ⟨_, _, rfl, (Ty.up_down _ m.key_isStructureFree y.1).symm ▸ hkeyrel y s h, hq⟩) hal_x
    exact ⟨svX, ys.map (instOfD m), hSX, hhX, hperm⟩

end

section
variable {d e : Ty}

theorem instancesOk_lt (m : MachineV T d e) (ho : m.key.comparable T = true) {insts : Step.Instances m}
    (h : InstancesOk m insts.1) : insts.1.Pairwise fun a b => Ty.cmp m.key a.key b.key = .lt := by
  refine (h.and insts.distinct).imp fun ⟨h1, h2⟩ => ?_
  cases e : Ty.cmp m.key _ _ with
  | lt => rfl
  | eq => rw [(Ty.cmp_eq_iff ho _ _).1 e] at h2; cases h2
  | gt => simp [keyLE, e] at h1

theorem firedList_false (m : MachineV T d e) (dat : d.den0 T) (now : Int) (i : Step.Instance m) :
    firedList m dat now false i = [] := rfl

theorem fired_once (m : MachineV T d e) (ho : m.key.comparable T = true) (dat : d.den0 T) (now : Int)
    (k? : Option (m.key.den0 T)) (insts : Step.Instances m) :
    insts.1.Pairwise fun a b => firedList m dat now (Step.firesOpt m dat now k? a) a = [] ∨
      firedList m dat now (Step.firesOpt m dat now k? b) b = [] := by
  refine insts.distinct.imp fun {a b} hab => ?_
  cases ha : Step.firesOpt m dat now k? a with
  | false => exact .inl rfl
  | true =>
    cases hb : Step.firesOpt m dat now k? b with
    | false => exact .inr rfl
    | true =>
      cases k? with
      | none => cases ha
      | some k =>
        simp only [Step.firesOpt, Step.hitsKey, Ty.eqWith_eq, Bool.and_eq_true] at ha hb
        have := Step.keyEq_trans ho ha.1 hab
        rw [this] at hb; cases hb.1

theorem fireOne_val (m : MachineV T d e) (ho : m.key.comparable T = true) (dat : d.den0 T) (now : Int)
    (k? : Option (m.key.den0 T)) (insts : Step.Instances m) :
    (Step.fireOne m dat now k? insts).map (fun x => (x.1.1, x.2)) =
      if k?.isNone || insts.1.any (Step.firesOpt m dat now k?) then
        some (insts.1.map fun i => if Step.firesOpt m dat now k? i then (Step.fired m dat now i).1 else i,
          insts.1.flatMap (sentList m Step.Instance.key fun i => firedList m dat now (Step.firesOpt m dat now k? i) i))
      else none := by
  rw [Step.fireOne_eq m ho dat now k? insts insts.distinct]
  split
  · congr 2
    congr 1; funext i
    cases hf : Step.firesOpt m dat now k? i with
    | false => simp [sentList, hf, firedList_false]
    | true =>
      have hd := Step.firesOpt_due hf
      unfold Step.dueAt at hd
      cases ht : Step.timerOf dat i with
      | none => rw [ht] at hd; cases hd
      | some p =>
        obtain ⟨dl, tg⟩ := p
        have h1 : (Step.fired m dat now i).2 =
            (m.entryAt i.key tg dat now).map (.machine m.name ⟨m.key, i.key⟩, ·) := by
          unfold Step.fired; rw [ht]; rfl
        have h2 : firedList m dat now true i = m.entry.apply (.inl (dat, i.key, tg, now, ()), ()) := by
          unfold firedList; rw [ht]
        simp only [↓reduceIte, sentList, hf]
        rw [h1, h2]
        rfl
  · rfl

theorem fireMap_keys (m : MachineV T d e) (dat : d.den0 T) (now : Int) (k? : Option (m.key.den0 T))
    (insts : List (Step.Instance m)) :
    (insts.map fun i => if Step.firesOpt m dat now k? i then (Step.fired m dat now i).1 else i).map (·.key) =
      insts.map (·.key) := by
  simp only [List.map_map]
  exact List.map_congr_left fun i _ => by simp only [Function.comp_apply]; split <;> simp [Step.fired_key]

theorem fireOne_cons (m : MachineV T d e) (ho : m.key.comparable T = true) (dat : d.den0 T) (now : Int)
    (k? : Option (m.key.den0 T)) (insts : Step.Instances m) :
    Step.fireOne m dat now k? insts =
      if k?.isNone || insts.1.any (Step.firesOpt m dat now k?) then
        some (⟨insts.1.map fun i => if Step.firesOpt m dat now k? i then (Step.fired m dat now i).1 else i,
            Step.keysUnique_of_keys (fireMap_keys m dat now k? insts.1) insts.2⟩,
          insts.1.flatMap (sentList m Step.Instance.key fun i => firedList m dat now (Step.firesOpt m dat now k? i) i))
      else none := by
  have h := fireOne_val m ho dat now k? insts
  revert h
  cases Step.fireOne m dat now k? insts with
  | none => split <;> simp
  | some x =>
    split
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨h1, h2⟩
      obtain ⟨⟨l, hl⟩, reqs⟩ := x
      simp only at h1 h2
      subst h1 h2
      rfl
    · simp

end

end Tazuna.Smt
