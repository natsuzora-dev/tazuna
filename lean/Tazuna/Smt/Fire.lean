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

def timerRead {s : SmtSort} (dopt dtm : Nat) (tm : Tm (.dt dopt)) : B (TimerRead s) := do
  let (g, t) ← B.caseK (s := .dt dtm) dopt 0 0 tm
  pure ⟨g, ← B.selK dtm 0 0 t, ← B.selK dtm 0 1 t⟩

def dueT {s : SmtSort} (r : TimerRead s) (now : Tm .int) : B (Tm .bool) := do B.andK r.isSet (← B.le r.due now)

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

/-- A machine's timer handler's condition: exact for its timers' fitting (true without timers). -/
theorem TimerDef.fits_made {m : MachineV T d e} {X0 : TermTable} {td : TimerDef L m} (htd : td.Ok X0)
    {st : Interning} (hX : X0.Le st.tab) :
    Made st (td.fits st) fun X c => c.Valid X ∧ ∀ M, (X.Holds M c ↔ m.timerFits L.count) := by
  cases td with
  | due h =>
    obtain ⟨t, ht, hd⟩ := htd
    simp only [TimerDef.fits]
    refine Made.pure' fun X hX' => ⟨hd.1.2.1.le (hX.trans hX'), fun M => ?_⟩
    unfold MachineV.timerFits; rw [ht]
    exact ((hd.le (hX.trans hX')).2 M).1
  | none F =>
    simp only [TimerDef.fits]
    refine tt_made.mono fun X c _ hc => ⟨hc.1, fun M => ?_⟩
    unfold MachineV.timerFits; rw [htd]
    simp [TermTable.Holds, hc.2 M, Val.toBool]

/-- A machine's timer handler applied to an instance's context: where the timers fit, its condition is exact for
their fitting at the context, and where it holds, its result is the instance's timer. -/
theorem TimerDef.callOpen_made {m : MachineV T d e} {X0 : TermTable} {td : TimerDef L m} (htd : td.Ok X0)
    {st : Interning} (hX : X0.Le st.tab) {cx : Code L (Ty.timerContext d m.key m.state)}
    (hcx : Code.Valid st.tab _ cx) :
    Made st (td.callOpen (cx, ()) st) fun X oc => Code.Valid X _ oc.1 ∧ oc.2.Valid X ∧ ∀ M, m.timerFits L.count →
      ∀ x, Smt.Rel (T := T) M L st.tab _ (Ty.up _ m.tctx_isStructureFree x) cx →
      (X.Holds M oc.2 ↔ m.timerAppFits L.count x) ∧
      (X.Holds M oc.2 → Smt.Rel (T := T) M L X _ (Ty.up _ m.timer_isStructureFree (m.timerFn (x, ()))) oc.1) := by
  cases td with
  | due h =>
    obtain ⟨t, ht, hd⟩ := htd
    simp only [TimerDef.callOpen]
    refine (HandlerDef.callOpen_exact hd hX (cs := (cx, ())) ⟨hcx, trivial⟩).mono
      fun X oc _ hc => ⟨hc.1, hc.2.1, fun M hf x hx => ?_⟩
    unfold MachineV.timerFits at hf; rw [ht] at hf
    have hargs : (Ty.tuple [Ty.timerContext d m.key m.state]).isStructureFree T = true := t.due.args_isStructureFree
    obtain ⟨e1, e2⟩ := hc.2.2 M (((hd.2 M).1).2 hf) _ (rels1 m.tctx_isStructureFree hargs hx)
    unfold MachineV.timerAppFits MachineV.timerFn; rw [ht]
    refine ⟨e1, fun hc' => ?_⟩
    have hr := e2 hc'
    have e0 : t.due.eval = Ty.up _ t.due.ht t.due.fn := by unfold Fun.fn; rw [Ty.up_down]
    erw [e0, Ty.up_fn _ _ _ hargs m.timer_isStructureFree] at hr
    exact hr
  | none F =>
    simp only [TimerDef.callOpen]
    refine Made.bind' (B.ctor_made (d := F.d) (k := 1) (args := []) (by simp [TermTable.AllValid]))
      fun c st1 h1 hc => Made.bind' tt_made fun t st2 h2 ht => Made.pure' fun X hX' => ?_
    have hcX := hc X (h2.trans hX')
    have hv : (F.term c).Valid X := by simp only [Found.term, Tm.ofFound]; exact hcX.1.cast _
    refine ⟨Code.Valid.ofSorted (t := Ty.option (Ty.timer m.state)) rfl hv, (ht X hX').1, fun M _ x _ => ?_⟩
    unfold MachineV.timerAppFits MachineV.timerFn; rw [htd]
    refine ⟨by simp [TermTable.Holds, (ht X hX').2 M, Val.toBool], fun _ => ?_⟩
    refine (rel_ofSorted? (t := Ty.option (Ty.timer m.state)) (x := F.term c) rfl _).2 ⟨hv, ?_⟩
    refine (RelWith_adt L).2 ⟨F.d, F.n, F.h, ?_⟩
    erw [Ty.up_adt, Adt.toAlts_ofAlts,
      Ty.upAlts_inr ⟨"Some", [⟨Option.none, Ty.timer m.state⟩]⟩ [⟨"None", []⟩] _ (by simp),
      Ty.upAlts_inl ⟨"None", []⟩ [] _ rfl]
    exact ⟨[], by simp only [Found.term, Tm.ofFound, Tm.cast_id]; rw [hcX.2 M]; rfl, rfl⟩

/-- A timer read built on a timer option: what it reads of every timer related to the option. -/
theorem timerRead_made (m : MachineV T d e) {dopt n1 dtm n2 : Nat}
    (h1 : L.find? (Ty.option (Ty.timer m.state)) = some (dopt, n1)) (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    {tm : Tm (.dt dopt)} {st : Interning} (htm : tm.Valid st.tab) :
    Made st (timerRead (s := L.sort m.state) dopt dtm tm st) fun X r =>
      r.isSet.Valid X ∧ r.due.Valid X ∧ r.target.Valid X ∧
      ∀ M a, RelV (T := T) L _ (Ty.up _ m.timer_isStructureFree a) (X.den M tm.id) → TimerRel X M L m a r := by
  simp only [timerRead]
  refine Made.bind' (B.caseK_made (s := .dt dtm) (k := 0) (j := 0) tm htm) fun gt st1 h1' hgt => ?_
  obtain ⟨g, t⟩ := gt
  have hg1 := (hgt _ (Le.refl _)).1
  refine Made.bind' (B.selK_made (s := .int) (d := dtm) (k := 0) (j := 0) t hg1.2) fun du st2 h2' hdu => ?_
  refine Made.bind' (B.selK_made (s := L.sort m.state) (d := dtm) (k := 0) (j := 1) t (hg1.2.le h2'))
    fun tg st3 h3' htg => Made.pure' fun X hX => ?_
  refine ⟨hg1.1.le (by le_chain), (hdu X (by le_chain)).1, (htg X hX).1, fun M a ha => ?_⟩
  have hc := (hgt X (by le_chain)).2 M
  obtain ⟨his, hsel⟩ := timer_view (M := M) m h1 h2 a ha
  refine ⟨by rw [hc.1, his], fun dl tg' h => ?_⟩
  have hgT : X.den M g.id = .bool true := by rw [hc.1, his, h]; rfl
  have ht := hc.2 hgT
  obtain ⟨hdl, htg'⟩ := hsel dl tg' h
  exact ⟨by rw [(hdu X (by le_chain)).2 M, ht]; exact hdl, by rw [(htg X hX).2 M, ht]; exact htg'⟩

theorem dueT_made {s : SmtSort} {r : TimerRead s} {now : Tm .int} {st : Interning} (hi : r.isSet.Valid st.tab)
    (hd : r.due.Valid st.tab) (hn : now.Valid st.tab) :
    Made st (dueT r now st) fun X u => u.Valid X ∧ ∀ M, X.den M u.id =
      .bool ((X.den M r.isSet.id).toBool && decide ((X.den M r.due.id).toInt ≤ (X.den M now.id).toInt)) := by
  simp only [dueT]
  refine Made.bind' (B.le_made hd hn) fun l st1 h1 hl => ?_
  have ha := B.andK_made (hi.le h1) (hl _ (Le.refl _)).1
  refine ha.mono fun X u hX hu => ⟨hu.1, fun M => ?_⟩
  rw [hu.2 M, (hl X (ha.le.trans hX)).2 M]
  rfl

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

def timerSlot (m : MachineV T d e) (F : Found L (Ty.timerContext d m.key m.state))
    (O : Found L (Ty.option (Ty.timer m.state))) (dtm : Nat) (td : TimerDef L m)
    (data : Tm (L.sort d)) : InstanceSlot L m → B ((InstanceSlot L m × TimerRead (L.sort m.state)) × Tm .bool)
  | ⟨f, key, st⟩ => do
    let (a, c) ← td.callOpen (← timerContextT L m F key st data, ())
    pure ((⟨f, key, st⟩, ← timerRead O.d dtm (O.view a)), ← B.ite f c (← tt))

def encodeTimers (m : MachineV T d e) (me : MachineEnv L m)
    (td : TimerDef L m) (tbl : Tm (L.sort m.table)) (data : Tm (L.sort d)) :
    B (List (InstanceSlot L m × TimerRead (L.sort m.state)) × Tm .bool) := do
  let outs ← (← instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl).mapM
    (timerSlot L m me.checks.timerContext.1 me.timerOption me.timer.d td data)
  pure (outs.map (·.1), ← B.allT (outs.map (·.2)))

def firesT (m : MachineV T d e) (eq : EqT (L.sort m.key)) (kt? : Option (Tm (L.sort m.key)))
    (key : Tm (L.sort m.key)) (r : TimerRead (L.sort m.state)) (now : Tm .int) : B (Tm .bool) :=
  match kt? with
  | none => B.lit false
  | some kt => do B.and (← eq key kt) (← dueT r now)

structure FireSlot (L : Layout) {d e : Ty} (m : MachineV T d e) where
  entry : Tm (L.sort m.state)
  requests : Tm (L.sort (.list (.dsl .request [e])))
  cond : Tm .bool
  fires : Tm .bool

def fireAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (F : Found L (Ty.machineContext d m.key m.state))
    (fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e])))
    (kt? : Option (Tm (L.sort m.key))) (data : Tm (L.sort d))
    (now : Tm .int) (nilT : Tm (L.sort (.list (.dsl .request [e])))) :
    InstanceSlot L m × TimerRead (L.sort m.state) → B (FireSlot L m)
  | (⟨_, key, entry⟩, r) => do
    let fires ← firesT L m eq kt? key r now
    let tg := r.target
    let (x, cx) ← fx.callOpen (← instContextT L m F key tg data now, ())
    pure ⟨← B.ite fires tg entry, ← B.ite fires x nilT, ← B.ite fires cx (← tt), fires⟩

structure FireOut (L : Layout) {d e : Ty} (m : MachineV T d e) where
  table : Tm (L.sort m.table)
  hit : Tm .bool
  starts : List (StartSlot L m)

def encodeFire (m : MachineV T d e) (me : MachineEnv L m)
    (fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e])))
    (St : List (InstanceSlot L m × TimerRead (L.sort m.state))) (kt? : Option (Tm (L.sort m.key)))
    (data : Tm (L.sort d)) (now : Tm .int) : B (FireOut L m × Tm .bool) := do
  let outs ← St.mapM (fireAt L m me.checks.keyEq me.checks.context.1 fx kt? data now me.checks.nil.1)
  pure (⟨← slotsTerm (L.dtOf m.table) me.table.dt
        ((List.zipWith (fun s q => { s.1 with entry := q }) St (outs.map (·.entry))).map InstanceSlot.slot),
      ← anySlotT (St.map (·.1.slot)) (outs.map (·.fires)),
      List.zipWith (fun s q => ⟨s.1.flag, s.1.key, q⟩) St (outs.map (·.requests))⟩,
    ← guardsT (St.map (·.1.slot)) (outs.map (·.cond)))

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

def TimerRead.Valid {s : SmtSort} (X : TermTable) (r : TimerRead s) : Prop :=
  r.isSet.Valid X ∧ r.due.Valid X ∧ r.target.Valid X

theorem TimerRead.Valid.le {s : SmtSort} {X X' : TermTable} {r : TimerRead s} (h : r.Valid X) (hle : X.Le X') :
    r.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩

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

/-- One instance slot's timer: where the timers fit, a free slot's condition holds, and an occupied slot's is exact
for its instance's timer fitting and, where it holds, the read is that instance's timer. -/
theorem timerSlot_made (m : MachineV T d e) {X0 : TermTable} {td : TimerDef L m} (htd : td.Ok X0)
    (F : Found L (Ty.timerContext d m.key m.state)) (O : Found L (Ty.option (Ty.timer m.state))) {dtm n2 : Nat}
    (h2 : L.find? (Ty.timer m.state) = some (dtm, n2)) {data : Tm (L.sort d)} {st : Interning}
    (h0 : X0.Le st.tab) (hdv : data.Valid st.tab) (sl : InstanceSlot L m) (hsl : SlotsValid st.tab [sl.slot]) :
    Made st (timerSlot L m F O dtm td data sl st) fun X o => o.1.1 = sl ∧ o.1.2.Valid X ∧ o.2.Valid X ∧
      ∀ M, m.timerFits L.count → ∀ dat, RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
        (X.den M sl.flag.id = .bool false → X.Holds M o.2) ∧
        ∀ y, X.den M sl.flag.id = .bool true → ETab L m.key m.state y (sl.slot.2.dens X M) →
          (X.Holds M o.2 ↔ m.timerAppFits L.count (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()))) ∧
          (X.Holds M o.2 → TimerRel X M L m (m.timerFn (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()), ()))
            o.1.2) := by
  have hv := (slotsValid_cons.1 hsl).1
  obtain ⟨f, key, ent⟩ := sl
  have hf : f.Valid st.tab := hv.1
  have hk : key.Valid st.tab := hv.2.1
  have he : ent.Valid st.tab := hv.2.2.1
  simp only [timerSlot]
  refine Made.bind' (timerContextT_made m F (st := st) (key := key) (state := ent) (data := data) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> assumption)) fun cx st1 h1 hcx => ?_
  have hcx1 := hcx _ (Le.refl _)
  refine Made.bind' (TimerDef.callOpen_made htd (h0.trans h1) hcx1.1) fun ac st2 h2' hac => ?_
  obtain ⟨a, c⟩ := ac
  have hac2 := hac _ (Le.refl _)
  have hav := hac2.1.sorted (Code.sorted?_eq (h := rfl))
  refine Made.bind' (timerRead_made m O.h h2 (found_view_valid O hav)) fun r st3 h3 hr => ?_
  refine Made.bind' tt_made fun t st4 h4 ht => ?_
  have hi := B.ite_made (hf.le (h1.trans (h2'.trans (h3.trans h4)))) (hac2.2.1.le (h3.trans h4)) (ht _ (Le.refl _)).1
  refine Made.bind' hi fun g st5 h5 hg' => Made.pure' fun X hX => ?_
  have hg := hg' X hX
  have l4X : st4.tab.Le X := h5.trans hX
  have l3X : st3.tab.Le X := h4.trans l4X
  have l2X : st2.tab.Le X := h3.trans l3X
  have l1X : st1.tab.Le X := h2'.trans l2X
  have l0X : st.tab.Le X := h1.trans l1X
  have hrX := hr X l3X
  refine ⟨rfl, ⟨hrX.1, hrX.2.1, hrX.2.2.1⟩, hg.1, fun M hfit dat hdat => ?_⟩
  have hgM : X.Holds M g ↔ (X.Holds M f → X.Holds M c) := by
    rw [holds_ite (hg.2 M)]
    have : X.Holds M t := by simp [TermTable.Holds, (ht X l4X).2 M, Val.toBool]
    simp [this]
  refine ⟨fun hff => hgM.2 fun h => by simp [TermTable.Holds, hff, Val.toBool] at h, fun y hft hy => ?_⟩
  have hfH : X.Holds M f := by simp [TermTable.Holds, hft, Val.toBool]
  have hcH : X.Holds M g ↔ st2.tab.Holds M c := by
    rw [hgM, Holds.le l2X hac2.2.1.1]; simp [hfH]
  obtain ⟨hki, hsi⟩ := etab_inst m hy
  have hdat1 : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (st1.tab.den M data.id) := by
    rw [← den_le l1X M (hdv.le h1).1]; exact hdat
  have hctx := hcx1.2 M dat _ _ hdat1 (by rw [← den_le l1X M (hk.le h1).1]; exact hki)
    (by rw [← den_le l1X M (he.le h1).1]; exact hsi)
  obtain ⟨e1, e2⟩ := hac2.2.2 M hfit _ hctx
  refine ⟨hcH.trans e1, fun hgh => ?_⟩
  have hrel := ((rel_sorted (h := rfl) _).1 ((e2 (hcH.1 hgh)).le l2X)).2
  exact hrX.2.2.2 M _ hrel

/-- The timers of a machine's table: the reads follow the table's slots; where the timers fit, the condition is exact
for every instance's timer fitting and, where it holds, each occupied slot's read is its instance's timer. -/
theorem encodeTimers_made (m : MachineV T d e) {X0 : TermTable} (me : MachineEnv L m) {td : TimerDef L m}
    (htd : td.Ok X0) {tbl : Tm (L.sort m.table)} {data : Tm (L.sort d)} {st : Interning} (h0 : X0.Le st.tab)
    (htv : tbl.Valid st.tab) (hdv : data.Valid st.tab) :
    Made st (encodeTimers L m me td tbl data st) fun X r =>
      SlotsValid X (r.1.map (·.1.slot)) ∧ (∀ p ∈ r.1, p.2.Valid X) ∧ r.2.Valid X ∧
      ∀ M (tblv : m.table.den0 T), RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tblv) (X.den M tbl.id) →
        (∃ sv ys, SlotsDen X M (r.1.map (·.1.slot)) sv ∧ sv.length = me.table.n ∧ (∀ p ∈ sv, p.2.length = 2) ∧
          ys.Perm (Ty.up _ m.table_isStructureFree tblv).1 ∧ Holds2 (ETab L m.key m.state) ys sv) ∧
        (m.timerFits L.count → ∀ dat, RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
          (X.Holds M r.2 ↔ ∀ i ∈ instancesOf m tblv, m.timerAppFits L.count (.inl (dat, i.key, i.state, ()))) ∧
          (X.Holds M r.2 → ∀ p ∈ r.1, TimerOk X M L m dat p.1 p.2)) := by
  simp only [encodeTimers]
  refine Made.bind' (instSlotsOf_made (L := L) m (dt := me.table.dt) (n := me.table.n) htv) fun So st1 h1 hSo => ?_
  have hSo1 := hSo _ (Le.refl _)
  refine Made.bind' (Made.mapM So fun sl hsl st' h' =>
    timerSlot_made m htd me.checks.timerContext.1 me.timerOption me.timer.h (h0.trans (h1.trans h'))
      (hdv.le (h1.trans h')) sl (fun s hs => by
        simp only [List.mem_singleton] at hs; subst hs
        have := hSo1.1 _ (List.mem_map_of_mem hsl)
        exact ⟨this.1.le h', this.2.le h'⟩)) fun outs st2 h2 houts => ?_
  have houts2 := houts _ (Le.refl _)
  refine Made.bind' (B.allT_made (as := outs.map (·.2)) fun a ha => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, _, hR⟩ := forall2_mem_right houts2 o ho
    exact hR.2.2.1) fun c st3 h3 hc => Made.pure' fun X hX => ?_
  have hR := houts X (h3.trans hX)
  have hmap : (outs.map (·.1)).map (·.1.slot) = So.map InstanceSlot.slot := by
    rw [List.map_map]
    have := forall2_map_eq (fun sl => sl.slot) (fun o : (InstanceSlot L m × TimerRead (L.sort m.state)) × Tm .bool => o.1.1.slot)
      (fun sl o h => by rw [h.1]) hR
    exact this.symm
  have hcX := hc X hX
  refine ⟨by rw [hmap]; exact hSo1.1.le (h2.trans (h3.trans hX)), fun p hp => ?_, hcX.1, fun M tblv htb => ?_⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
    obtain ⟨_, _, hRo⟩ := forall2_mem_right hR o ho
    exact hRo.2.1
  have htR : Smt.Rel (T := T) M L X (.table m.key m.state) (Ty.up _ m.table_isStructureFree tblv) tbl :=
    ⟨htv.le (h1.trans (h2.trans (h3.trans hX))), htb⟩
  obtain ⟨sv, ys, hv, hl, hw, hp, hh⟩ := table_view htR me.table.h
  have hS : SlotsDen X M (So.map InstanceSlot.slot) sv := (hSo X (h2.trans (h3.trans hX))).2.2 M sv hv hl hw
  refine ⟨⟨sv, ys, by rw [hmap]; exact hS, hl, hw, hp, hh⟩, fun hfit dat hdat => ?_⟩
  have hperm : (ys.map (instOfD m)).Perm (instancesOf m tblv) := instancesOf_perm m tblv hp
  have hall : X.Holds M c ↔ ∀ a ∈ outs.map (·.2), X.Holds M a := hcX.2 M
  refine ⟨?_, fun hcH p hp => ?_⟩
  · have hex := slots_holds2 (E := ETab L m.key m.state)
      (P := fun y => m.timerAppFits L.count (.inl (dat, (instOfD m y).key, (instOfD m y).state, ())))
      (So.map InstanceSlot.slot) sv hS ys hh (outs.map (·.2))
      (forall2_map2 (fun sl o h => ⟨(h.2.2.2 M hfit dat hdat).1, fun y hf hy => ((h.2.2.2 M hfit dat hdat).2 y hf hy).1⟩) hR)
    rw [hall, hex]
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
    exact ((hRo.2.2.2 M hfit dat hdat).2 y hf hy).2 (hall.1 hcH c' (List.mem_map.2 ⟨_, ho, rfl⟩))

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}
open TermTable

def KeyCodeRel (X : TermTable) (M : SolverModel) (L : Layout) (m : MachineV T d e) :
    Option (Tm (L.sort m.key)) → Option (m.key.den0 T) → Prop
  | none, none => True
  | some kt, some k => RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (X.den M kt.id)
  | _, _ => False

/-- Whether an instance's timer fires: a key is asked and the instance has it, and the timer is due. -/
theorem firesT_made (m : MachineV T d e) (ho : m.key.comparable T = true) {X0 : TermTable} {eq : EqT (L.sort m.key)}
    (heq : ∀ M, EqOk T M L X0 m.key eq) {kt? : Option (Tm (L.sort m.key))} {key : Tm (L.sort m.key)}
    {r : TimerRead (L.sort m.state)} {now : Tm .int} {st : Interning} (h0 : X0.Le st.tab)
    (hkt : ∀ kt ∈ kt?, kt.Valid st.tab) (hk : key.Valid st.tab) (hr : r.Valid st.tab) (hn : now.Valid st.tab) :
    Made st (firesT L m eq kt? key r now st) fun X f => f.Valid X ∧ ∀ M (dat : d.den0 T) (tnow : Int) k?
      (i : Step.Instance m), KeyCodeRel X M L m kt? k? →
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree i.key) (X.den M key.id) → X.den M now.id = .int tnow →
      TimerRel X M L m (m.timerFn (.inl (dat, i.key, i.state, ()), ())) r →
      X.den M f.id = .bool (Step.firesOpt m dat tnow k? i) := by
  match kt? with
  | none =>
    refine (B.lit_made false).mono fun X f _ hf => ⟨hf.1, fun M dat tnow k? i hkc _ _ _ => ?_⟩
    match k?, hkc with
    | none, _ => rw [hf.2 M]; rfl
  | some kt =>
    have hktv : kt.Valid st.tab := hkt kt rfl
    simp only [firesT]
    refine Made.bind' (Made.forall_models fun M => heq M st key kt h0 hk hktv) fun q st1 h1 hq => ?_
    refine Made.bind' (dueT_made (hr.1.le h1) (hr.2.1.le h1) (hn.le h1)) fun u st2 h2 hu => ?_
    have ha := B.and_made ((hq _ (Le.refl _) SolverModel.arbitrary).1.le h2) (hu _ (Le.refl _)).1
    refine ha.mono fun X f hX hf => ⟨hf.1, fun M dat tnow k? i hkc hki hnow htr => ?_⟩
    match k?, hkc with
    | some k, hkc =>
    have l2X : st2.tab.Le X := ha.le.trans hX
    have l1X : st1.tab.Le X := h2.trans l2X
    have hkc' : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (X.den M kt.id) := hkc
    have hqv := (hq X l1X M).2 _ _ hki hkc'
    have hd : Ty.deq T m.key (Ty.up _ m.key_isStructureFree i.key) (Ty.up _ m.key_isStructureFree k) =
        (Ty.semWith Dsl.base T m.key).2 k i.key := by
      show (Ty.semWith (Dsl.val T) T m.key).2 _ _ = _; rw [Ty.deq_up, keyEq_comm ho]
    have hdue := (timer_terms m dat i hnow ((hu X l2X).2 M) htr).1
    rw [hf.2 M, hqv, hdue, hd]
    simp only [Val.toBool, Step.firesOpt, Step.hitsKey, Ty.eqWith_eq]

/-- What one instance slot's firing claims of the slot `p` and its built parts `o`. -/
def FireAtOk (L : Layout) (m : MachineV T d e) (kt? : Option (Tm (L.sort m.key))) (data : Tm (L.sort d))
    (now : Tm .int) (nilT : Tm (L.sort (.list (.dsl .request [e])))) (p : InstanceSlot L m × TimerRead (L.sort m.state))
    (X : TermTable) (o : FireSlot L m) : Prop :=
  o.entry.Valid X ∧ o.requests.Valid X ∧ o.cond.Valid X ∧ o.fires.Valid X ∧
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

theorem fireAt_made (m : MachineV T d e) (ho : m.key.comparable T = true) {X0 : TermTable} {eq : EqT (L.sort m.key)}
    (heq : ∀ M, EqOk T M L X0 m.key eq) (F : Found L (Ty.machineContext d m.key m.state))
    {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))}
    (hfx : fx.Ok X0 m.entry.toClosure) {kt? : Option (Tm (L.sort m.key))} {data : Tm (L.sort d)} {now : Tm .int}
    {nilT : Tm (L.sort (.list (.dsl .request [e])))} {st : Interning} (h0 : X0.Le st.tab)
    (hkt : ∀ kt ∈ kt?, kt.Valid st.tab) (hdv : data.Valid st.tab) (hnv : now.Valid st.tab) (hnil : nilT.Valid st.tab)
    (p : InstanceSlot L m × TimerRead (L.sort m.state)) (hsl : SlotsValid st.tab [p.1.slot]) (hr : p.2.Valid st.tab) :
    Made st (fireAt L m eq F fx kt? data now nilT p st) (FireAtOk L m kt? data now nilT p) := by
  have hv := (slotsValid_cons.1 hsl).1
  obtain ⟨⟨fl, key, ent⟩, r⟩ := p
  have hk : key.Valid st.tab := hv.2.1
  have he : ent.Valid st.tab := hv.2.2.1
  simp only [fireAt]
  refine Made.bind' (firesT_made m ho heq h0 hkt hk hr hnv) fun fi st1 h1 hfi => ?_
  have hfi1 := (hfi _ (Le.refl _)).1
  refine Made.bind' (instContextT_made m F (allValid4 (hdv.le h1) (hk.le h1) (hr.2.2.le h1) (hnv.le h1)))
    fun cx st2 h2 hcx => ?_
  have hcx2 := hcx _ (Le.refl _)
  refine Made.bind' (entry_exact m hfx (h0.trans (h1.trans h2)) hcx2.1) fun xc st3 h3 hxc => ?_
  obtain ⟨x, cx'⟩ := xc
  have hx3 := hxc _ (Le.refl _)
  have hxv := hx3.1.sorted (Code.sorted?_eq (h := rfl))
  have l13 : st1.tab.Le st3.tab := h2.trans h3
  have l03 : st.tab.Le st3.tab := h1.trans l13
  refine Made.bind' (B.ite_made (hfi1.le l13) (hr.2.2.le l03) (he.le l03)) fun q st4 h4 hq => ?_
  refine Made.bind' (B.ite_made (hfi1.le (l13.trans h4)) (hxv.le h4) (hnil.le (l03.trans h4))) fun xq st5 h5 hxq => ?_
  refine Made.bind' tt_made fun t st6 h6 ht => ?_
  refine Made.bind' (B.ite_made (hfi1.le (l13.trans (h4.trans (h5.trans h6)))) (hx3.2.1.le (h4.trans (h5.trans h6)))
    (ht _ (Le.refl _)).1) fun cq st7 h7 hcq => Made.pure' fun X hX => ?_
  have l7X : st7.tab.Le X := hX
  have l6X : st6.tab.Le X := h7.trans l7X
  have l5X : st5.tab.Le X := h6.trans l6X
  have l4X : st4.tab.Le X := h5.trans l5X
  have l3X : st3.tab.Le X := h4.trans l4X
  have l2X : st2.tab.Le X := h3.trans l3X
  have l1X : st1.tab.Le X := h2.trans l2X
  have l0X : st.tab.Le X := h1.trans l1X
  have hqX := hq X l4X
  have hxqX := hxq X l5X
  have hcqX := hcq X l7X
  refine ⟨hqX.1, hxqX.1, hcqX.1, hfi1.le l1X, fun M hfit dat tnow k? y hdat hnow hnilR hkc hflag hy htok => ?_⟩
  have htr := htok hflag y hy
  obtain ⟨hki, hsi⟩ := etab_inst m hy
  have hfd := (hfi X l1X).2 M dat tnow k? (instOfD m y) hkc hki hnow htr
  refine ⟨hfd, ?_⟩
  cases hfb : Step.firesOpt m dat tnow k? (instOfD m y) with
  | false =>
    rw [hfb] at hfd
    have hc0 : X.den M cq.id = X.den M t.id := by rw [hcqX.2 M, hfd]; rfl
    have hcH : X.Holds M cq := by simp [TermTable.Holds, hc0, (ht X l6X).2 M, Val.toBool]
    refine ⟨by simp [hcH], fun _ => ⟨?_, ?_⟩⟩
    · have e : X.den M q.id = X.den M ent.id := by rw [hqX.2 M, hfd]; rfl
      rw [e]; exact hsi
    · have e : X.den M xq.id = X.den M nilT.id := by rw [hxqX.2 M, hfd]; rfl
      rw [e]; exact hnilR
  | true =>
    rw [hfb] at hfd
    have hc0 : X.den M cq.id = X.den M cx'.id := by rw [hcqX.2 M, hfd]; rfl
    have hdue := Step.firesOpt_due hfb
    unfold Step.dueAt at hdue
    split at hdue
    · next dl tg htm =>
      have htg := (htr.2 dl tg htm).2
      have tr : ∀ {s : SmtSort} {a : Tm s} {X' : TermTable}, a.Valid X' → X'.Le X → X.den M a.id = X'.den M a.id :=
        fun ha hle => TermTable.den_le hle M ha.1
      have hctx := hcx2.2 M dat (instOfD m y).key tg tnow (by rw [← tr (hdv.le (h1.trans h2)) l2X]; exact hdat)
        (by rw [← tr (hk.le (h1.trans h2)) l2X]; exact hki)
        (by rw [← tr (hr.2.2.le (h1.trans h2)) l2X]; exact htg)
        (by rw [← tr (hnv.le (h1.trans h2)) l2X]; exact hnow)
      obtain ⟨e1, e2⟩ := hx3.2.2 M hfit _ hctx
      have hcH : X.Holds M cq ↔ st3.tab.Holds M cx' := by
        rw [← Holds.le l3X hx3.2.1.1]; simp only [TermTable.Holds, hc0]
      refine ⟨?_, fun hc => ⟨?_, ?_⟩⟩
      · rw [hcH, e1]
        constructor
        · intro h _ dl' tg' ht'
          rw [htm] at ht'
          simp only [Option.some.injEq, Prod.mk.injEq] at ht'
          obtain ⟨rfl, rfl⟩ := ht'
          exact h
        · intro h; exact h rfl dl tg htm
      · have e : X.den M q.id = X.den M r.target.id := by rw [hqX.2 M, hfd]; rfl
        have es : (Step.fired m dat tnow (instOfD m y)).1.state = tg := by unfold Step.fired; rw [htm]; rfl
        rw [e]; simp only [↓reduceIte]; rw [es]; exact htg
      · have e : X.den M xq.id = X.den M x.id := by rw [hxqX.2 M, hfd]; rfl
        have ef : firedList m dat tnow true (instOfD m y) = m.entry.apply (.inl (dat, (instOfD m y).key, tg, tnow, ()), ()) := by
          unfold firedList; rw [htm]
        rw [e, ef]
        exact ((rel_sorted (h := rfl) _).1 ((e2 (hcH.1 hc)).le l3X)).2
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

/-- A machine's timers firing: the hit flag says whether any instance fires; the condition is exact for the entry
fittings of the fired instances and, where it holds, the new table fires them and the started requests are each fired
instance's. -/
theorem encodeFire_made (m : MachineV T d e) (ho : m.key.comparable T = true) {X0 : TermTable} {me : MachineEnv L m}
    (hme : me.Ok X0) {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))}
    (hfx : fx.Ok X0 m.entry.toClosure) {St : List (InstanceSlot L m × TimerRead (L.sort m.state))}
    {kt? : Option (Tm (L.sort m.key))} {data : Tm (L.sort d)} {now : Tm .int} {st : Interning} (h0 : X0.Le st.tab)
    (hS : SlotsValid st.tab (St.map (·.1.slot))) (hSr : ∀ p ∈ St, p.2.Valid st.tab)
    (hkt : ∀ kt ∈ kt?, kt.Valid st.tab) (hdv : data.Valid st.tab) (hnv : now.Valid st.tab) :
    Made st (encodeFire L m me fx St kt? data now st) fun X r =>
      r.1.table.Valid X ∧ r.1.hit.Valid X ∧ SlotsValid X (r.1.starts.map StartSlot.slot) ∧ r.2.Valid X ∧
      ∀ M, (m.entry.toClosure.fits L.count).1 → ∀ (dat : d.den0 T) (tnow : Int) k? (tbl : m.table.den0 T) sv ys,
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        KeyCodeRel X M L m kt? k? → SlotsDen X M (St.map (·.1.slot)) sv → sv.length = me.table.n →
        (∀ p ∈ sv, p.2.length = 2) → ys.Perm (Ty.up _ m.table_isStructureFree tbl).1 →
        Holds2 (ETab L m.key m.state) ys sv → (∀ p ∈ St, TimerOk X M L m dat p.1 p.2) →
        X.den M r.1.hit.id = .bool ((instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) ∧
        (X.Holds M r.2 ↔ ∀ i ∈ instancesOf m tbl, Step.firesOpt m dat tnow k? i = true →
          ∀ dl tg, Step.timerOf dat i = some (dl, tg) → m.entry.appFits L.count (.inl (dat, i.key, tg, tnow, ()), ())) ∧
        (X.Holds M r.2 →
          (∃ tbl', RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl') (X.den M r.1.table.id) ∧
            instancesOf m tbl' = (instancesOf m tbl).map fun i =>
              if Step.firesOpt m dat tnow k? i then (Step.fired m dat tnow i).1 else i) ∧
          ∃ svX E, SlotsDen X M (r.1.starts.map StartSlot.slot) svX ∧
            Holds2 (EList (L := L) m Step.Instance.key
              (fun i => firedList m dat tnow (Step.firesOpt m dat tnow k? i) i)) E svX ∧
            E.Perm (instancesOf m tbl)) := by
  have hnil : me.checks.nil.1.Valid st.tab := hme.2.1.2.1.le h0
  simp only [encodeFire]
  refine Made.bind' (Made.mapM (R := FireAtOk L m kt? data now me.checks.nil.1)
    St fun p hp st' h' =>
    fireAt_made m ho hme.2.1.1 me.checks.context.1 hfx (h0.trans h') (fun kt h => (hkt kt h).le h') (hdv.le h')
      (hnv.le h') (hnil.le h') p (fun s hs => by
        simp only [List.mem_singleton] at hs; subst hs
        have := hS _ (List.mem_map_of_mem hp)
        exact ⟨this.1.le h', this.2.le h'⟩) ((hSr p hp).le h')) fun outs st1 h1 houts => ?_
  have hO1 := houts _ (Le.refl _)
  have hval : ∀ o ∈ outs, o.entry.Valid st1.tab ∧ o.requests.Valid st1.tab ∧ o.cond.Valid st1.tab ∧
      o.fires.Valid st1.tab := fun o ho => by
    obtain ⟨_, _, h⟩ := forall2_mem_right hO1 o ho
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hS1 := hS.le h1
  have hZv := zipSlots_valid (fun (s : InstanceSlot L m × TimerRead (L.sort m.state)) (q : Tm (L.sort m.state)) =>
      ({ s.1 with entry := q } : InstanceSlot L m)) InstanceSlot.slot hS1
    (qs := outs.map (·.entry)) (fun q hq => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq; exact (hval o ho).1)
    (fun p q h hq => ⟨h.1, h.2, hq, trivial⟩)
  refine Made.bind' (slotsTerm_made (d := L.dtOf m.table) (dt := me.table.dt) hZv) fun tb st2 h2 htb => ?_
  have hfv : ∀ q ∈ outs.map (·.fires), q.Valid st2.tab := fun q hq => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq; exact (hval o ho).2.2.2.le h2
  have hany := Made.forall (anySlotT_made (E := ETab (T := T) L m.key m.state) (P := fun _ => true) (hS1.le h2) hfv)
    fun (i : d.den0 T × Int × Option (m.key.den0 T)) => anySlotT_made (E := ETab L m.key m.state)
      (P := fun y => Step.firesOpt m i.1 i.2.1 i.2.2 (instOfD m y)) (hS1.le h2) hfv
  refine Made.bind' hany fun hit st3 h3 hhit => ?_
  refine Made.bind' (guardsT_made (hS1.le (h2.trans h3)) fun q hq => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq; exact (hval o ho).2.2.1.le (h2.trans h3)) fun g st4 h4 hg =>
    Made.pure' fun X hX => ?_
  have l3X : st3.tab.Le X := h4.trans hX
  have l2X : st2.tab.Le X := h3.trans l3X
  have l1X : st1.tab.Le X := h2.trans l2X
  have l0X : st.tab.Le X := h1.trans l1X
  have hOX := houts X l1X
  refine ⟨(htb X l2X).1, (hhit X l3X).1.1,
    zipSlots_valid (fun s q => (⟨s.1.flag, s.1.key, q⟩ : StartSlot L m)) StartSlot.slot (hS1.le l1X)
      (qs := outs.map (·.requests)) (fun q hq => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq; exact (hval o ho).2.1.le l1X)
      (fun p q h hq => ⟨h.1, h.2, hq, trivial⟩),
    (hg X hX).1, fun M hfit dat tnow k? tbl sv ys hdat hnow hkc hSd hl hw hp hh hT => ?_⟩
  have hnilR : RelV (T := T) L (.list (.dsl .request [e])) [] (X.den M me.checks.nil.1.id) :=
    ((hme.2.1.2.2.1 M).le (h0.trans l0X)).2
  have hF := forall2_and_left hOX hT
  have hperm : (ys.map (instOfD m)).Perm (instancesOf m tbl) := instancesOf_perm m tbl hp
  have hslot := fun (p : InstanceSlot L m × TimerRead (L.sort m.state)) (o : FireSlot L m) y
      (ht : TimerOk X M L m dat p.1 p.2) (hf : FireAtOk L m kt? data now me.checks.nil.1 p X o)
      (hfl : X.den M p.1.flag.id = .bool true) (hy : ETab L m.key m.state y (p.1.slot.2.dens X M)) =>
    hf.2.2.2.2 M hfit dat tnow k? y hdat hnow hnilR hkc hfl hy ht
  have hFG : ∀ {s : SmtSort} (π : FireSlot L m → Tm s), Forall2 (fun sl rc => ∃ p o, sl = p.1.slot ∧
      rc = (π o, o.cond) ∧ TimerOk X M L m dat p.1 p.2 ∧ FireAtOk L m kt? data now me.checks.nil.1 p X o)
      (St.map (·.1.slot)) (outs.map fun o => (π o, o.cond)) :=
    fun π => forall2_map2 (fun p o h => ⟨p, o, rfl, rfl, h.1, h.2⟩) hF
  have hal_f : Aligned X M (ETab L m.key m.state) (fun y => Step.firesOpt m dat tnow k? (instOfD m y))
      (St.map (·.1.slot)) (outs.map (·.fires)) sv ys :=
    aligned_forall2 (fun sl q => ∃ p o, sl = p.1.slot ∧ q = o.fires ∧ TimerOk X M L m dat p.1 p.2 ∧
        FireAtOk L m kt? data now me.checks.nil.1 p X o)
      (fun sl q y ⟨p, o, hsl, hq, ht, hf⟩ hfl hy => by
        subst hsl hq; exact (hslot p o y ht hf hfl hy).1) hSd hh
      (forall2_map2 (fun p o h => ⟨p, o, rfl, rfl, h.1, h.2⟩) hF)
  have hhitX : X.den M hit.id = .bool ((instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) := by
    rw [((hhit X l3X).2 (dat, tnow, k?)).2 M sv ys hal_f, ← perm_any hperm, List.any_map]; rfl
  have hgX : X.Holds M g ↔ GuardsHold X M (St.map (·.1.slot)) (outs.map (·.cond)) := (hg X hX).2 M
  have hcm : ∀ {s : SmtSort} (π : FireSlot L m → Tm s),
      (outs.map fun o => (π o, o.cond)).map (·.2) = outs.map (·.cond) := fun _ => by rw [List.map_map]; rfl
  refine ⟨hhitX, ?_, fun hc => ?_⟩
  · have hex := guards_exact (P := fun y => Step.firesOpt m dat tnow k? (instOfD m y) = true → ∀ dl tg,
        Step.timerOf dat (instOfD m y) = some (dl, tg) →
          m.entry.appFits L.count (.inl (dat, (instOfD m y).key, tg, tnow, ()), ()))
      _ (fun sl rc y ⟨p, o, hsl, hrc, ht, hf⟩ hfl hy => by
        subst hsl hrc; exact (hslot p o y ht hf hfl hy).2.1) hSd hh (hFG (·.fires))
    rw [hcm] at hex
    rw [hgX, hex]
    constructor
    · intro H i hi; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hi); exact H y hy
    · intro H y hy; exact H _ (hperm.mem_iff.1 (List.mem_map.2 ⟨y, hy, rfl⟩))
  have hgh := hgX.1 hc
  have hal : ∀ {s : SmtSort} (π : FireSlot L m → Tm s) (V : m.key.den T × m.state.den T → Val → Prop),
      (∀ p o y, TimerOk X M L m dat p.1 p.2 → FireAtOk L m kt? data now me.checks.nil.1 p X o →
        X.den M p.1.flag.id = .bool true → ETab L m.key m.state y (p.1.slot.2.dens X M) → X.Holds M o.cond →
        V y (X.den M (π o).id)) →
      AlignedV X M (ETab L m.key m.state) V (St.map (·.1.slot)) (outs.map π) sv ys := fun π V hV => by
    have := aligned_of (fun sl rc => ∃ p o, sl = p.1.slot ∧ rc = (π o, o.cond) ∧ TimerOk X M L m dat p.1 p.2 ∧
        FireAtOk L m kt? data now me.checks.nil.1 p X o) (V := V)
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
    refine (table_mk me.table.h (htb X l2X).1 ((htb X l2X).2 M sv' hS') (hl'.trans hl) hw' ?_ hh').2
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
