import Tazuna.Smt.EventMachines
import Tazuna.Smt.MachineReactExact
import Tazuna.Semantics.Fire

/-! A clock line's firing on a machine's instance table. A slot's timer is the `due` code at its key, its state and
the records (`encodeTimers`), read by the firing and by the timely-clock term. Each slot is encoded alone
(`Step.fireOne_eq`): it fires where the line names this machine, the slot's key equals the key the line names, and its
timer is due at the line's time; keys are distinct, so at most one slot fires. A slot that fires holds the state its
timer enters. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {M : Model} {r e : Ty}

/-- A machine's timer code: its `due`'s, or for a machine without timers one that gives no timer at any context. -/
def _root_.Tazuna.Ir.MachineV.timerCode (L : Layout) (m : MachineV r e) :
    Enc (Code L (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state)))) :=
  match m.timers with
  | some t => t.due.code L
  | none => do
    let F ← Found.of L (Ty.option (Ty.timer m.state))
    pure (fun _ => pure (F.term (.ctor F.d 1 []), tt), tt)

/-- Whether the machine's `due` source evaluation fits; a machine without timers has none to fit. -/
def _root_.Tazuna.Ir.MachineV.timerFits (S : Ty → Nat) (m : MachineV r e) : Prop :=
  match m.timers with
  | some t => (t.due.fits S).1
  | none => True

/-- Whether the machine's `due` fits at a timer context; a machine without timers applies none. -/
def _root_.Tazuna.Ir.MachineV.timerAppFits (S : Ty → Nat) (m : MachineV r e)
    (x : (Ty.timerContext r m.key m.state).den0) : Prop :=
  match m.timers with
  | some t => t.due.appFits S (x, ())
  | none => True

theorem _root_.Tazuna.Ir.MachineV.timerCode_exact (m : MachineV r e)
    {tc : Code L (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state)))} {c0 : TTerm .bool}
    (h : m.timerCode L = .ok (tc, c0)) : Holds M c0 ↔ m.timerFits L.count := by
  unfold MachineV.timerCode at h
  unfold MachineV.timerFits
  split at h
  · rename_i t ht
    exact (t.due.code_exact h).1
  · rename_i ht
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact ⟨fun _ => trivial, fun _ => holds_tt⟩

theorem _root_.Tazuna.Ir.MachineV.timerCode_app (m : MachineV r e)
    {tc : Code L (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state)))} {c0 : TTerm .bool}
    (h : m.timerCode L = .ok (tc, c0)) (hc0 : Holds M c0) (x : (Ty.timerContext r m.key m.state).den0) {cx : Code L _}
    (hcx : Smt.Rel M L _ (Ty.up _ m.tctx_data x) cx) {a : Code L _} {c : TTerm .bool} (ho : tc (cx, ()) = .ok (a, c)) :
    Holds M c ↔ m.timerAppFits L.count x := by
  unfold MachineV.timerCode at h
  unfold MachineV.timerAppFits
  split at h
  · rename_i t ht
    have hctx : ∀ t ∈ [Ty.timerContext r m.key m.state], t.isFn = false := by simp [Ty.timerContext, Ty.isFn]
    exact t.due.app_exact h hc0 hctx _ _ (tctx_rels m hcx _) ho
  · rename_i ht
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    cases pure_ok.1 ho
    exact ⟨fun _ => trivial, fun _ => holds_tt⟩

/-- The timer code applied to an instance's timer context codes the timer the instance waits for. -/
theorem timer_app (m : MachineV r e)
    {tc : Code L (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state)))} {c0 : TTerm .bool}
    (htc : m.timerCode L = .ok (tc, c0)) (hc0 : Holds M c0) {x : (Ty.timerContext r m.key m.state).den0}
    {cx : Code L _} (hcx : Smt.Rel M L _ (Ty.up _ m.tctx_data x) cx) {a : Code L _} {c : TTerm .bool}
    (h : tc (cx, ()) = .ok (a, c)) (hc : Holds M c) : Smt.Rel M L _ (Ty.up _ m.timer_data (m.timerFn (x, ()))) a := by
  unfold MachineV.timerCode at htc
  unfold MachineV.timerFn
  split at htc
  · rename_i t ht
    rw [ht]
    exact due_app m t (t.due.code_fn htc hc0) hcx h hc
  · rename_i ht
    rw [ht]
    obtain ⟨⟨dopt, nopt, hf⟩, -, htc⟩ := bind_ok.1 htc
    cases pure_ok.1 htc
    cases pure_ok.1 h
    have hnone : (Ty.adt 3 [Ty.timer m.state] [[]]).isData = true := by simp [Ty.isData, Ty.isDatass, Ty.isDatas]
    have htm1 : (Ty.tuple [Ty.timer m.state]).isData = true := by
      simp [Ty.timer, Ty.isData, Ty.isDatas, Ty.isDatass, m.state_data]
    show RelV L _ (Ty.up _ m.timer_data (.inr (.inl ()))) (Term.denote M (TTerm.raw _))
    erw [Found.raw_term]
    show RelV L _ (Ty.up _ m.timer_data (.inr (.inl ()))) ((Term.ctor dopt 1 []).denote M)
    erw [Ty.up_inr 3 _ [Ty.timer m.state] [[]] m.timer_data hnone, Ty.up_inl 3 _ [] [] hnone rfl]
    exact ⟨dopt, nopt, hf, [], rfl, by simp [RelWiths]⟩

/-- The terms a timer value is read by: whether it is due at `now`, and the state it enters. -/
def dueT (dopt dtm : Nat) (tm : TTerm (.dt dopt)) (now : TTerm .int) : TTerm .bool :=
  .and (.is dopt 0 tm) (.le (.sel dtm 0 0 (.sel (s := .dt dtm) dopt 0 0 tm)) now)
def targetT {s : SmtSort} (dopt dtm : Nat) (tm : TTerm (.dt dopt)) : TTerm s := .sel dtm 0 1 (.sel (s := .dt dtm) dopt 0 0 tm)

theorem timer_terms (m : MachineV r e) {dopt n1 dtm n2 : Nat}
    (h1 : L.find? (Ty.option (Ty.timer m.state)) = some (dopt, n1)) (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (recs : r.den0) (i : Step.Instance m) {tm : TTerm (.dt dopt)} {now : TTerm .int} {tnow : Int}
    (hnow : now.raw.denote M = .int tnow)
    (ht : RelV L _ (Ty.up _ m.timer_data (m.timerFn (.inl (recs, i.key, i.state, ()), ()))) (tm.raw.denote M)) :
    (dueT dopt dtm tm now).raw.denote M = .bool (Step.dueAt recs tnow i) ∧
      ∀ dl tg, Step.timerOf recs i = some (dl, tg) →
        RelV L m.state (Ty.up _ m.state_data tg) ((targetT (s := L.sort m.state) dopt dtm tm).raw.denote M) := by
  obtain ⟨his, hsel⟩ := timer_view m h1 h2 _ ht
  refine ⟨?_, fun dl tg h => (hsel dl tg h).2⟩
  have hden : (dueT dopt dtm tm now).raw.denote M = .bool (((Term.is dopt 0 tm.raw).denote M).toBool &&
      ((Term.le (.sel dtm 0 0 (.sel dopt 0 0 tm.raw)) now.raw).denote M).toBool) := rfl
  rw [hden, his]
  unfold Step.dueAt Step.timerOf MachineV.timerAt
  cases hv : Step.timerVal (m.timerFn (.inl (recs, i.key, i.state, ()), ())) with
  | none => simp [Val.toBool]
  | some p =>
    obtain ⟨dl, tg⟩ := p
    have hX := (hsel dl tg hv).1
    generalize Term.sel dtm 0 0 (Term.sel dopt 0 0 tm.raw) = X at hX ⊢
    simp only [Term.denote, hX, hnow, Val.toBool, Val.toInt, Option.isSome_some, Bool.true_and]

end

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- A slot with its timer: the `due` code at the slot's key, its state and the records, and its condition, asked
where the slot holds an instance. -/
def timerSlot (m : MachineV r e) (tc : Code L (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state))))
    (records : TTerm (L.sort r)) : InstSlot L m → Except EncodeGap ((InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state)))) × TTerm .bool)
  | ⟨f, key, st⟩ => do
    let cx ← timerContextT L m key st records
    let (a, c) ← tc (cx, ())
    pure ((⟨f, key, st⟩, TTerm.share a), .ite f c tt)

/-- Every slot of the instance table `tbl` with its timer at the records, and the condition that `due` fits at each
instance. -/
def encodeTimers (m : MachineV r e) (me : MachineEnv L m)
    (tc : Code L (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state)))) (tbl : TTerm (L.sort m.table)) (records : TTerm (L.sort r)) :
    Except EncodeGap (List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state)))) × TTerm .bool) := do
  let outs ← (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl).mapM (timerSlot L m tc records)
  pure (outs.map (·.1), allT (outs.map (·.2)))

/-- Whether a slot fires: the line names this machine with the key `kc?`, the slot's key equals it, and its timer is
due at `now`; false where the line names no key of this machine. -/
def firesT (m : MachineV r e) (hk : m.key.termCoded = true) (dopt dtm : Nat) (kc? : Option (Code L m.key))
    (key : TTerm (L.sort m.key)) (tm : TTerm (.dt dopt)) (now : TTerm .int) : Except EncodeGap (TTerm .bool) :=
  match kc? with
  | none => pure (.bool false)
  | some kc => do
    let eq ← eqCode L m.key (Code.ofSorted m.key key hk) kc
    pure (TTerm.share (.and eq (dueT dopt dtm tm now)))

/-- One slot's part of a clock line's firing: its new entry, the effects it starts, the condition of `effect`
where the slot fires, and whether it fires (`firesT`). -/
structure FireSlot (L : Layout) {r e : Ty} (m : MachineV r e) where
  entry : TTerm (L.sort m.state)
  effects : TTerm (L.sort (.list (.dsl .effect [e])))
  cond : TTerm .bool
  fires : TTerm .bool

/-- One slot's part of a clock line's firing, from the slot and its timer term. -/
def fireAt (m : MachineV r e) (hk : m.key.termCoded = true)
    (fx : Code L (Ty.fn [Ty.machineContext r m.key m.state] (.list (.dsl .effect [e]))))
    (O : Found L (Ty.option (Ty.timer m.state))) (dtm : Nat) (kc? : Option (Code L m.key)) (records : TTerm (L.sort r))
    (now : TTerm .int) (nilT : TTerm (L.sort (.list (.dsl .effect [e])))) :
    InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))) → Except EncodeGap (FireSlot L m)
  | (⟨_, key, entry⟩, tm) => do
    let fires ← firesT L m hk O.d dtm kc? key (O.view tm) now
    let tg : TTerm (L.sort m.state) := targetT O.d dtm (O.view tm)
    let nctx ← instContextT L m key tg records now
    let (x, cx) ← fx (nctx, ())
    pure ⟨.ite fires tg entry, .ite fires x nilT, .ite fires cx tt, fires⟩

/-- What a clock line's firing encodes on one machine: the new instance table, whether some slot fires, and per slot
its flag, key and the effects it starts. -/
structure FireOut (L : Layout) {r e : Ty} (m : MachineV r e) where
  table : TTerm (L.sort m.table)
  hit : TTerm .bool
  starts : List (StartSlot L m)

/-- A clock line's firing on the instance table whose slots with their timers are `St` (`encodeTimers`)
(`Step.fireOne`), where `kc?` is the key the line names of this machine, if any, and its condition. -/
def encodeFire (m : MachineV r e) (me : MachineEnv L m)
    (fx : Code L (Ty.fn [Ty.machineContext r m.key m.state] (.list (.dsl .effect [e]))))
    (St : List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))) (kc? : Option (Code L m.key))
    (records : TTerm (L.sort r)) (now : TTerm .int) : Except EncodeGap (FireOut L m × TTerm .bool) := do
  let (nilT, _) ← listOf L (.dsl .effect [e]) []
  let outs ← St.mapM (fireAt L m me.key fx me.timerOption me.timer.d kc? records now nilT)
  pure (⟨(slotsTerm (L.dtOf m.table) me.table.dt
        ((List.zipWith (fun s q => { s.1 with entry := q }) St (outs.map (·.entry))).map InstSlot.slot)),
      anySlotT (St.map (·.1.slot)) (outs.map (·.fires)),
      List.zipWith (fun s q => ⟨s.1.flag, s.1.key, q⟩) St (outs.map (·.effects))⟩,
    guardsT (St.map (·.1.slot)) (outs.map (·.cond)))

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

/-- The instance a table entry's values code. -/
def instOfD (m : MachineV r e) (y : m.key.den × m.state.den) : Step.Instance m :=
  instOf m (Ty.down _ m.key_data y.1) (Ty.down _ m.state_data y.2)

/-- A slot's timer term denotes the timer that the instance it holds waits for at the records. -/
def TimerOk (M : Model) (L : Layout) (m : MachineV r e) (recs : r.den0) (sl : InstSlot L m) (tm : TTerm (L.sort (Ty.option (Ty.timer m.state)))) : Prop :=
  sl.flag.raw.denote M = .bool true → ∀ y, ETab L m.key m.state y (Term.denotes M sl.slot.2.raws) →
    RelV L _ (Ty.up _ m.timer_data (m.timerFn (.inl (recs, (instOfD m y).key, (instOfD m y).state, ()), ())))
      (tm.raw.denote M)

theorem instancesOf_perm (m : MachineV r e) (tbl : m.table.den0) {ys : List (m.key.den × m.state.den)}
    (hp : ys.Perm (Ty.up _ m.table_data tbl).1) : (ys.map (instOfD m)).Perm (instancesOf T m tbl) := by
  have hup : (Ty.up _ m.table_data tbl).1 = tbl.1.map fun p => (Ty.up _ m.key_data p.1, Ty.up _ m.state_data p.2) :=
    Ty.up_table m.key m.state m.table_data m.key_data m.state_data tbl
  rw [hup] at hp
  refine ((hp.map (instOfD m)).trans ?_).trans (List.mergeSort_perm _ _).symm
  rw [List.map_map]
  exact .of_eq (List.map_congr_left fun p _ => by simp [instOfD, Ty.down_up])

theorem instancesOf_ok (m : MachineV r e) (tbl : m.table.den0) : InstancesOk T m (instancesOf T m tbl) := by
  have trans : ∀ a b c : Step.Instance m, keyLE T m a b = true → keyLE T m b c = true → keyLE T m a c = true :=
    fun _ _ _ h1 h2 => Std.TransCmp.isLE_trans (cmp := Ty.cmp T m.key) h1 h2
  have total : ∀ a b : Step.Instance m, (keyLE T m a b || keyLE T m b a) = true := by
    intro a b
    simp only [keyLE]
    rw [Std.OrientedCmp.eq_swap (cmp := Ty.cmp T m.key) (a := a.key) (b := b.key)]
    cases Ty.cmp T m.key b.key a.key <;> rfl
  exact List.pairwise_mergeSort trans total _

theorem instancesOk_map (m : MachineV r e) {l : List (Step.Instance m)} (h : InstancesOk T m l)
    (F : Step.Instance m → Step.Instance m) (hF : ∀ i, (F i).key = i.key) : InstancesOk T m (l.map F) := by
  rw [InstancesOk, List.pairwise_map]; exact h.imp fun {a b} hab => by simpa [keyLE, hF] using hab

/-- What a slot's terms read of the instance it holds: the key, whether its timer is due, its state, and the state
its timer enters. -/
theorem fire_item (m : MachineV r e) (O : Found L (Ty.option (Ty.timer m.state))) {dtm n2 : Nat}
    (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (recs : r.den0) {now : TTerm .int} {tnow : Int} (hnow : now.raw.denote M = .int tnow) (y : m.key.den × m.state.den)
    (sl : InstSlot L m) (tm : TTerm (L.sort (Ty.option (Ty.timer m.state)))) (hfl : sl.flag.raw.denote M = .bool true) (h : ETab L m.key m.state y (Term.denotes M sl.slot.2.raws))
    (ht : TimerOk M L m recs sl tm) :
    RelV L m.key (Ty.up _ m.key_data (instOfD m y).key) (sl.key.raw.denote M) ∧
      (dueT O.d dtm (O.view tm) now).raw.denote M = .bool (Step.dueAt recs tnow (instOfD m y)) ∧
      RelV L m.state (Ty.up _ m.state_data (instOfD m y).state) (sl.entry.raw.denote M) ∧
      ∀ dl tg, Step.timerOf recs (instOfD m y) = some (dl, tg) →
        RelV L m.state (Ty.up _ m.state_data tg) ((targetT (s := L.sort m.state) O.d dtm (O.view tm)).raw.denote M) := by
  have htm := ht hfl y h
  obtain ⟨zk, zv, hvs, hk, hv⟩ := h
  obtain ⟨f, xk, xe⟩ := sl
  simp only [InstSlot.slot, SlotItems.raws, Term.denotes, List.cons.injEq, and_true] at hvs
  obtain ⟨hxk, hxe⟩ := hvs
  have hku : Ty.up _ m.key_data (instOfD m y).key = y.1 := Ty.up_down _ _ _
  have hsu : Ty.up _ m.state_data (instOfD m y).state = y.2 := Ty.up_down _ _ _
  obtain ⟨hdue, htg⟩ := timer_terms m O.h h2 recs (instOfD m y) (tm := O.view tm) hnow (by erw [Found.raw_view]; exact htm)
  exact ⟨hku ▸ hxk ▸ hk, hdue, hsu ▸ hxe ▸ hv, htg⟩
end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

theorem perm_any {α : Type} {l l' : List α} (h : l.Perm l') (p : α → Bool) : l.any p = l'.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨x, hx, h'⟩ => ⟨x, h.mem_iff.1 hx, h'⟩, fun ⟨x, hx, h'⟩ => ⟨x, h.mem_iff.2 hx, h'⟩⟩

theorem keyEq_comm {t : Ty} (ho : t.ordered T = true) (a b : t.den0) :
    (Ty.semWith Dsl.base t).2 a b = (Ty.semWith Dsl.base t).2 b a := by
  rw [Bool.eq_iff_iff, Ty.erl_iff T t ho, Ty.erl_iff T t ho]; exact eq_comm

/-- How the key code a machine is given relates to the key: none for none, else the key's code. -/
def KcRel (M : Model) (L : Layout) (m : MachineV r e) : Option (Code L m.key) → Option m.key.den0 → Prop
  | none, none => True
  | some kc, some k => Smt.Rel M L m.key (Ty.up _ m.key_data k) kc
  | _, _ => False

/-- A slot's fires term denotes whether its instance fires: the line names this machine and the instance's key, and
its timer is due (`Step.firesOpt`). -/
theorem firesT_den (m : MachineV r e) (ho : m.key.ordered T = true) {dopt dtm : Nat} (recs : r.den0)
    {now : TTerm .int} {tnow : Int} {kc? : Option (Code L m.key)} {k? : Option m.key.den0} (hkc : KcRel M L m kc? k?)
    {i : Step.Instance m} {key : TTerm (L.sort m.key)} {tm : TTerm (.dt dopt)}
    (hki : RelV L m.key (Ty.up _ m.key_data i.key) (key.raw.denote M))
    (hdue : (dueT dopt dtm tm now).raw.denote M = .bool (Step.dueAt recs tnow i)) {f : TTerm .bool}
    {hkT : m.key.termCoded = true} (hf : firesT L m hkT dopt dtm kc? key tm now = .ok f) :
    f.raw.denote M = .bool (Step.firesOpt m recs tnow k? i) := by
  match kc?, k?, hkc with
  | none, none, _ => cases pure_ok.1 hf; rfl
  | some kc, some k, hk =>
    obtain ⟨eq, g1, hf⟩ := bind_ok.1 hf
    cases pure_ok.1 hf
    have hkt : Smt.Rel M L m.key (Ty.up _ m.key_data i.key) (Code.ofSorted m.key key hkT) := by
      exact (rel_ofSorted _).2 hki
    have heq := eqCode_rel hkt hk g1
    have hd : Ty.deq m.key (Ty.up _ m.key_data i.key) (Ty.up _ m.key_data k) =
        (Ty.semWith Dsl.base m.key).2 k i.key := by
      show (Ty.semWith Dsl.val m.key).2 _ _ = _; rw [Ty.deq_up, keyEq_comm ho]
    show ((Term.and eq.raw (dueT dopt dtm tm now).raw).share .bool).denote M = _
    rw [Term.denote_share]
    simp only [Term.denote, heq, hdue, hd, Val.toBool]
    rfl

theorem fires_den (m : MachineV r e) (ho : m.key.ordered T = true) (O : Found L (Ty.option (Ty.timer m.state)))
    {dtm n2 : Nat} (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (recs : r.den0) {now : TTerm .int} {tnow : Int} (hnow : now.raw.denote M = .int tnow) {kc? : Option (Code L m.key)}
    {k? : Option m.key.den0} (hkc : KcRel M L m kc? k?)
    {fx : Code L (Ty.fn [Ty.machineContext r m.key m.state] (.list (.dsl .effect [e])))} {records : TTerm (L.sort r)}
    {nilT : TTerm (L.sort (.list (.dsl .effect [e])))}
    {y : m.key.den × m.state.den} {sl : InstSlot L m} {tm : TTerm (L.sort (Ty.option (Ty.timer m.state)))} (ht : TimerOk M L m recs sl tm)
    (hfl : sl.flag.raw.denote M = .bool true) (hE : ETab L m.key m.state y (Term.denotes M sl.slot.2.raws))
    {q : TTerm (L.sort m.state)} {x : TTerm (L.sort (.list (.dsl .effect [e])))} {c : TTerm .bool} {f : TTerm .bool} {hkT : m.key.termCoded = true}
    (hg : fireAt L m hkT fx O dtm kc? records now nilT (sl, tm) = .ok ⟨q, x, c, f⟩) :
    f.raw.denote M = .bool (Step.firesOpt m recs tnow k? (instOfD m y)) := by
  obtain ⟨fires, gf, hg⟩ := bind_ok.1 hg
  obtain ⟨ctxT, -, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨xo, cx⟩, -, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  obtain ⟨hki, hdue, -, -⟩ := fire_item m O h2 recs hnow y sl tm hfl hE ht
  exact firesT_den (T := T) m ho recs hkc hki hdue gf

/-- The effects an instance starts in a firing round: where it fires, `effect` at the state its timer enters. -/
def firedList (m : MachineV r e) (recs : r.den0) (tnow : Int) (fires : Bool) (i : Step.Instance m) : List (EffectV e) :=
  match fires, Step.timerOf recs i with
  | true, some (_, tg) => m.effect.apply (.inl (recs, i.key, tg, tnow, ()), ())
  | _, _ => []

/-- One slot's terms of a clock line's firing, where its condition holds: the new state is the instance's after the
firing (entering its timer's state where it fires) and the effect list is the one it starts. -/
theorem fireAt_rel (m : MachineV r e)
    {fx : Code L (Ty.fn [Ty.machineContext r m.key m.state] (.list (.dsl .effect [e])))}
    (hfx : EffectCodeRel (M := M) (L := L) m fx)
    (recs : r.den0) (tnow : Int) {records : TTerm (L.sort r)} {now : TTerm .int}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.raw.denote M)) (hnow : now.raw.denote M = .int tnow)
    (O : Found L (Ty.option (Ty.timer m.state)))
    {dtm n2 : Nat} (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    {nilT : TTerm (L.sort (.list (.dsl .effect [e])))} (hnil : RelV L (.list (.dsl .effect [e])) [] (nilT.raw.denote M))
    {kc? : Option (Code L m.key)} {fb : Bool}
    {sl : InstSlot L m} {tm : TTerm (L.sort (Ty.option (Ty.timer m.state)))} (htm : TimerOk M L m recs sl tm) (y : m.key.den × m.state.den)
    (hfl : sl.flag.raw.denote M = .bool true) (hE : ETab L m.key m.state y (Term.denotes M sl.slot.2.raws))
    (hhit : fb = true → Step.dueAt recs tnow (instOfD m y) = true)
    {q : TTerm (L.sort m.state)} {x : TTerm (L.sort (.list (.dsl .effect [e])))} {c : TTerm .bool} {f : TTerm .bool} {hkT : m.key.termCoded = true}
    (hg : fireAt L m hkT fx O dtm kc? records now nilT (sl, tm) = .ok ⟨q, x, c, f⟩)
    (hfy : f.raw.denote M = .bool fb) (hc : Holds M c) :
    RelV L m.state
      (Ty.up _ m.state_data (if fb then (Step.fired m recs tnow (instOfD m y)).1 else instOfD m y).state) (q.raw.denote M) ∧
    RelV L (.list (.dsl .effect [e])) (firedList m recs tnow fb (instOfD m y)) (x.raw.denote M) := by
  obtain ⟨fires, -, hg⟩ := bind_ok.1 hg
  obtain ⟨ctxT, g1, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨xo, cx⟩, g5, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  obtain ⟨hk, -, hent, htg⟩ := fire_item m O h2 recs hnow y sl tm hfl hE htm
  have hite : ∀ c a b : Term, (Term.ite c a b).denote M = if (c.denote M).toBool then a.denote M else b.denote M :=
    fun _ _ _ => rfl
  simp only [Holds, TTerm.raw] at hc
  rw [hite, hfy] at hc
  simp only [TTerm.raw]
  rw [hite, hite, hfy]
  cases fb with
  | false =>
    simp only [Val.toBool, ite_false, Bool.false_eq_true]
    exact ⟨hent, hnil⟩
  | true =>
    simp only [Val.toBool, ite_true] at hc ⊢
    have hh := hhit rfl
    unfold Step.fired firedList
    unfold Step.dueAt at hh
    split at hh
    · next dl tg ht =>
      rw [ht]
      have htgr := htg dl tg ht
      have hcx' := ctx_rel m hk htgr hrec hnow g1
      exact ⟨htgr, (rel_term (Code.term?_eq (h := rfl)) _).1 (hfx _ _ hcx' _ _ g5 hc)⟩
    · cases hh

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

theorem forall2_guards {γ : Type} {ss : List SmtSort} (π : γ → TTerm .bool) {G : Slot ss → γ → Prop} : {S : List (Slot ss)} →
    {os : List γ} →
    Forall2 G S os → Forall2 (fun sl c' => ∃ q, G sl q ∧ c' = .or (.not sl.1) (π q)) S
      (List.zipWith (fun (f, _) c => TTerm.or (.not f) c) S (os.map π))
  | [], [], _ => trivial
  | _ :: _, q :: _, ⟨h, hs⟩ => ⟨⟨q, h, rfl⟩, forall2_guards π hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- A clock line's firing on a machine's table, with timer terms that denote each slot's timer: where the effect code's
own condition holds, the condition holds exactly when `effect` fits at the state the firing instance enters, and
wherever it holds the new table term denotes the instances with the one `Step.firesOpt` picks entering its timer's
state, the hit term says whether one fires, and the start slots hold each instance's effects (`firedList`). -/
theorem fire_encode (m : MachineV r e) (ho : m.key.ordered T = true)
    {fx : Code L (Ty.fn [Ty.machineContext r m.key m.state] (.list (.dsl .effect [e])))}
    {c1 : TTerm .bool} (hfxc : m.effect.code L = .ok (fx, c1)) (hc1 : Holds M c1) (recs : r.den0) (tnow : Int)
    {records : TTerm (L.sort r)} {now : TTerm .int}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.raw.denote M)) (hnow : now.raw.denote M = .int tnow)
    (tbl : m.table.den0) {x : TTerm (L.sort m.table)} (htbl : RelV L m.table (Ty.up _ m.table_data tbl) (x.raw.denote M))
    {me : MachineEnv L m} {St : List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))} (hslots : St.map (·.1) = instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x)
    (hT : ∀ p ∈ St, TimerOk M L m recs p.1 p.2)
    {kc? : Option (Code L m.key)} {k? : Option m.key.den0} (hkc : KcRel M L m kc? k?)
    {o : FireOut L m} {c : TTerm .bool} (henc : encodeFire L m me fx St kc? records now = .ok (o, c)) :
    (Holds M c ↔ ∀ i ∈ instancesOf T m tbl, Step.firesOpt m recs tnow k? i = true →
      ∀ dl tg, Step.timerOf recs i = some (dl, tg) → m.effect.appFits L.count (.inl (recs, i.key, tg, tnow, ()), ())) ∧
    (Holds M c →
      (∃ tbl', RelV L m.table (Ty.up _ m.table_data tbl') (o.table.raw.denote M) ∧
        instancesOf T m tbl' = (instancesOf T m tbl).map fun i =>
          if Step.firesOpt m recs tnow k? i then (Step.fired m recs tnow i).1 else i) ∧
      o.hit.raw.denote M = .bool ((instancesOf T m tbl).any (Step.firesOpt m recs tnow k?)) ∧
      ∃ svX E, SlotsDen M (o.starts.map StartSlot.slot) svX ∧
        Holds2 (EList (L := L) m Step.Instance.key
          (fun i => firedList m recs tnow (Step.firesOpt m recs tnow k? i) i)) E svX ∧
        E.Perm (instancesOf T m tbl)) := by
  obtain ⟨⟨nilT, cnil⟩, h5, henc⟩ := bind_ok.1 henc
  obtain ⟨outs, h7, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  replace h5 := nil_rel (M := M) h5
  let So := instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_data tbl) x := htbl
  obtain ⟨sv, ys, hS0, hl, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS0
  have hzs : St.map (·.1.slot) = So.map InstSlot.slot := by
    rw [← show St.map (·.1) = So from hslots, List.map_map]; rfl
  have hS : SlotsDen M (St.map (·.1.slot)) sv := by rw [hzs]; exact hS0
  have hperm : (ys.map (instOfD m)).Perm (instancesOf T m tbl) := instancesOf_perm m tbl hp
  have hF7 : Forall2 (fun p q => TimerOk M L m recs p.1 p.2 ∧
      fireAt L m me.key fx me.timerOption me.timer.d kc? records now nilT p = .ok q) St outs :=
    forall2_and_left (mapM_ok _ _ _ h7) hT
  refine ⟨?_, fun hc => ?_⟩
  · let P : Step.Instance m → Prop := fun i => Step.firesOpt m recs tnow k? i = true →
      ∀ dl tg, Step.timerOf recs i = some (dl, tg) → m.effect.appFits L.count (.inl (recs, i.key, tg, tnow, ()), ())
    have hex := allT_slots_exact (E := ETab L m.key m.state) (P := fun y => P (instOfD m y))
      (fun sl c' => ∃ q, (∃ s : InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))), TimerOk M L m recs s.1 s.2 ∧ s.1.slot = sl ∧
        fireAt L m me.key fx me.timerOption me.timer.d kc? records now nilT s = .ok q) ∧ c' = .or (.not sl.1) q.cond)
        ?_ hS hh
        (cs := List.zipWith (fun (f, _) c => TTerm.or (.not f) c) (St.map (·.1.slot)) (outs.map (·.cond))) ?_
    · show Holds M (guardsT _ _) ↔ _
      rw [show guardsT (St.map (·.1.slot)) (outs.map (·.cond)) =
        allT (List.zipWith (fun (f, _) c => TTerm.or (.not f) c) (St.map (·.1.slot)) (outs.map (·.cond))) from rfl, hex]
      constructor
      · intro H i hi; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hi); exact H y hy
      · intro H y hy; exact H _ (hperm.mem_iff.1 (List.mem_map.2 ⟨y, hy, rfl⟩))
    · rintro _ c' ⟨⟨q, xo, cq, fq⟩, ⟨⟨⟨f, tk, te⟩, tmi⟩, hti, rfl, hq⟩, rfl⟩
      have hfd : ∀ y, f.raw.denote M = .bool true → ETab L m.key m.state y (Term.denotes M (InstSlot.slot ⟨f, tk, te⟩).2.raws) →
          fq.raw.denote M = .bool (Step.firesOpt m recs tnow k? (instOfD m y)) :=
        fun y hf hE => fires_den m ho me.timerOption me.timer.h recs hnow hkc hti hf hE hq
      obtain ⟨fires, -, hq⟩ := bind_ok.1 hq
      obtain ⟨ctxT, g1, hq⟩ := bind_ok.1 hq
      obtain ⟨⟨xr, cx⟩, g5, hq⟩ := bind_ok.1 hq
      cases pure_ok.1 hq
      refine ⟨fun hf => by simp [Holds, Term.denote, hf, Val.toBool], fun y hf hE => ?_⟩
      have hite : ∀ c a b : Term, (Term.ite c a b).denote M = if (c.denote M).toBool then a.denote M else b.denote M :=
        fun _ _ _ => rfl
      have hor : ∀ a b : Term, (Term.or a b).denote M = .bool ((a.denote M).toBool || (b.denote M).toBool) :=
        fun _ _ => rfl
      have hnot : ∀ a : Term, (Term.not a).denote M = .bool !(a.denote M).toBool := fun _ => rfl
      simp only [Holds, TTerm.raw]
      rw [hor, hnot, hite, hfd y hf hE, hf]
      simp only [Val.toBool, Bool.not_true, Bool.false_or]
      obtain ⟨hk, hhy, -, htg⟩ := fire_item m me.timerOption me.timer.h recs hnow y ⟨f, tk, te⟩ tmi hf hE hti
      cases hfb : Step.firesOpt m recs tnow k? (instOfD m y) with
      | false =>
        constructor
        · intro _ h; rw [hfb] at h; cases h
        · intro _; simp [tt, Term.denote]
      | true =>
        have hhit : Step.dueAt recs tnow (instOfD m y) = true := Step.firesOpt_due hfb
        simp only [ite_true, P, hfb, true_implies]
        unfold Step.dueAt at hhit
        split at hhit
        · next dl tg ht =>
          have hctx : ∀ t ∈ [Ty.machineContext r m.key m.state], t.isFn = false := by simp [Ty.machineContext, Ty.isFn]
          have hcx := ctx_rel m hk (htg dl tg ht) hrec hnow g1
          have happx := m.effect.app_exact hfxc hc1 hctx _ _ (ctx_rels m hcx m.effect.hps) g5
          constructor
          · intro h dl' tg' ht'
            rw [ht] at ht'
            simp only [Option.some.injEq, Prod.mk.injEq] at ht'
            obtain ⟨rfl, rfl⟩ := ht'
            exact happx.1 h
          · intro h; exact happx.2 (h dl tg ht)
        · cases hhit
    · exact forall2_guards (·.cond) (forall2_map (·.1.slot)
        (R' := fun sl q => ∃ s : InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))), TimerOk M L m recs s.1 s.2 ∧ s.1.slot = sl ∧
          fireAt L m me.key fx me.timerOption me.timer.d kc? records now nilT s = .ok q)
        (fun s q h => ⟨s, h.1, rfl, h.2⟩) hF7)
  · have hfx := effect_codeRel (M := M) m hfxc hc1
    let F : Step.Instance m → Step.Instance m := fun i =>
      if Step.firesOpt m recs tnow k? i then (Step.fired m recs tnow i).1 else i
    let Fo : Step.Instance m → List (EffectV e) := fun i =>
      firedList m recs tnow (Step.firesOpt m recs tnow k? i) i
    have hguard : ∀ {s : SmtSort} (p : FireSlot L m → TTerm s),
        ((guardsT (St.map (·.1.slot)) ((outs.map fun o => (p o, o.cond)).map (·.2))).raw.denote M).toBool = true := by
      intro _ p; rw [List.map_map]; exact hc
    have hslot : ∀ (sl : InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state)))) (r : FireSlot L m) (y : m.key.den × m.state.den),
        TimerOk M L m recs sl.1 sl.2 →
        fireAt L m me.key fx me.timerOption me.timer.d kc? records now nilT sl = .ok r →
        sl.1.flag.raw.denote M = .bool true →
        ETab L m.key m.state y (Term.denotes M sl.1.slot.2.raws) → Holds M r.cond →
        RelV L m.state (Ty.up _ m.state_data (F (instOfD m y)).state) (r.entry.raw.denote M) ∧
        RelV L (.list (.dsl .effect [e])) (Fo (instOfD m y)) (r.effects.raw.denote M) := by
      rintro ⟨sl, tmi⟩ ⟨q, xo, cq, fq⟩ y hti hG hfl hE hcq
      exact fireAt_rel m hfx recs tnow hrec hnow me.timerOption me.timer.h h5 hti y hfl hE Step.firesOpt_due hG
        (fires_den m ho me.timerOption me.timer.h recs hnow hkc hti hfl hE hG) hcq
    have hhits : AlignedV M (ETab L m.key m.state) (fun y v => v = .bool (Step.firesOpt m recs tnow k? (instOfD m y)))
        (St.map (·.1.slot)) (outs.map (·.fires)) sv ys := by
      have := aligned_of (fun sl r => ∃ s : InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))), TimerOk M L m recs s.1 s.2 ∧
        s.1.slot = sl ∧ ∃ o,
        fireAt L m me.key fx me.timerOption me.timer.d kc? records now nilT s = .ok o ∧ r = (o.fires, o.cond))
        (V := fun y v => v = .bool (Step.firesOpt m recs tnow k? (instOfD m y)))
        (fun sl r y hG hfl hE _ => by
          obtain ⟨s, hti, rfl, o', hG, rfl⟩ := hG
          exact fires_den m ho me.timerOption me.timer.h recs hnow hkc hti hfl hE hG) hS hh
        (forall2_map (·.1.slot) (fun s r h => ⟨s, h.1, rfl, h.2⟩)
          (forall2_and_left (forall2_mapM_map _ _ h7) hT)) (hguard _)
      rwa [List.map_map] at this
    have hany : (anySlotT (St.map (·.1.slot)) (outs.map (·.fires))).raw.denote M =
        .bool ((instancesOf T m tbl).any (Step.firesOpt m recs tnow k?)) := by
      rw [anySlotT_den hhits, ← perm_any hperm, List.any_map]; rfl
    have hal : AlignedV M (ETab L m.key m.state)
        (fun y v => RelV L m.state (Ty.up _ m.state_data (F (instOfD m y)).state) v) (St.map (·.1.slot))
        (outs.map (·.entry)) sv ys := by
      have := aligned_of (fun sl r => ∃ s : InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))), TimerOk M L m recs s.1 s.2 ∧ s.1.slot = sl ∧ ∃ o,
        fireAt L m me.key fx me.timerOption me.timer.d kc? records now nilT s = .ok o ∧ r = (o.entry, o.cond))
        (V := fun y v => RelV L m.state (Ty.up _ m.state_data (F (instOfD m y)).state) v)
        (fun sl r y hG hfl hE hcq => by
          obtain ⟨s, hti, rfl, o', hG, rfl⟩ := hG
          exact (hslot s o' y hti hG hfl hE hcq).1) hS hh
        (forall2_map (·.1.slot) (fun s r h => ⟨s, h.1, rfl, h.2⟩)
          (forall2_and_left (forall2_mapM_map _ _ h7) hT)) (hguard _)
      rwa [List.map_map] at this
    have halx : AlignedV M (ETab L m.key m.state)
        (fun y v => RelV L (.list (.dsl .effect [e])) (Fo (instOfD m y)) v) (St.map (·.1.slot))
        (outs.map (·.effects)) sv ys := by
      have := aligned_of (fun sl r => ∃ s : InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))), TimerOk M L m recs s.1 s.2 ∧ s.1.slot = sl ∧ ∃ o,
        fireAt L m me.key fx me.timerOption me.timer.d kc? records now nilT s = .ok o ∧ r = (o.effects, o.cond))
        (V := fun y v => RelV L (.list (.dsl .effect [e])) (Fo (instOfD m y)) v)
        (fun sl r y hG hfl hE hcq => by
          obtain ⟨s, hti, rfl, o', hG, rfl⟩ := hG
          exact (hslot s o' y hti hG hfl hE hcq).2) hS hh
        (forall2_map (·.1.slot) (fun s r h => ⟨s, h.1, rfl, h.2⟩)
          (forall2_and_left (forall2_mapM_map _ _ h7) hT)) (hguard _)
      rwa [List.map_map] at this
    have hkeyrel : ∀ y (s : InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state)))), ETab L m.key m.state y (Term.denotes M s.1.slot.2.raws) →
        RelV L m.key y.1 (s.1.key.raw.denote M) := by
      rintro y ⟨⟨f, xk, xe⟩, tmi⟩ ⟨zk, zv, hvs, hk, -⟩
      simp only [InstSlot.slot, SlotItems.raws, Term.denotes, List.cons.injEq, and_true] at hvs
      exact hvs.1 ▸ hk
    refine ⟨?_, hany, ?_⟩
    · let g : m.key.den × m.state.den → m.key.den × m.state.den :=
        fun y => (y.1, Ty.up _ m.state_data (F (instOfD m y)).state)
      obtain ⟨sv', hS', hl', hw', hh'⟩ := zipView_den (E' := ETab L m.key m.state) g (·.1.slot)
        InstSlot.slot (fun s q => { s.1 with entry := q }) (fun _ _ => rfl)
        (fun y s q h hq => ⟨_, _, rfl, hkeyrel y s h, hq⟩) hal
      have hkey : ∀ i, (F i).key = i.key := fun i => by
        simp only [F]; split
        · exact Step.fired_key m recs tnow i
        · rfl
      have hOk := instancesOk_map m (instancesOf_ok (T := T) m tbl) F hkey
      let S : Step.Instances m := ⟨(instancesOf T m tbl).map F,
        Step.keysUnique_of_keys (by simp [Function.comp_def, hkey]) (instancesOf_unique T m tbl)⟩
      refine ⟨m.tableOf S, ?_, congrArg Subtype.val (instancesOf_entries T m S hOk)⟩
      refine table_mk me.table.h hS' (hl'.trans hl) hw' ?_ hh'
      · have hup : (Ty.up _ m.table_data (m.tableOf S)).1 =
            (instEntries m ((instancesOf T m tbl).map F)).map
              fun p => (Ty.up _ m.key_data p.1, Ty.up _ m.state_data p.2) :=
          Ty.up_table m.key m.state m.table_data m.key_data m.state_data _
        rw [hup]
        have hg : ys.map g = (ys.map (instOfD m)).map fun i =>
            (Ty.up _ m.key_data (F i).key, Ty.up _ m.state_data (F i).state) := by
          rw [List.map_map]
          refine List.map_congr_left fun y _ => ?_
          simp only [Function.comp_apply, g, hkey]
          rw [show (instOfD m y).key = Ty.down _ m.key_data y.1 from rfl, Ty.up_down]
        rw [hg]
        refine (hperm.map _).trans (.of_eq ?_)
        simp only [instEntries, List.map_map]
        rfl
    · obtain ⟨svX, hSX, -, -, hhX⟩ := zipView_den (E' := EList (L := L) m Step.Instance.key Fo) (instOfD m)
        (·.1.slot) StartSlot.slot (fun s q => (⟨s.1.flag, s.1.key, q⟩ : StartSlot L m)) (fun _ _ => rfl)
        (fun y s q h hq => ⟨_, _, rfl, (Ty.up_down _ m.key_data y.1).symm ▸ hkeyrel y s h, hq⟩) halx
      exact ⟨svX, ys.map (instOfD m), hSX, hhX, hperm⟩
end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

/-- A table's timers: the condition holds exactly when `due` fits at every instance, and wherever it holds the slots
are the table's, each with a timer term that denotes, where the slot is occupied, the timer its instance waits for at
the records. -/
theorem timers_encode (m : MachineV r e)
    {tc : Code L (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state)))} {c0 : TTerm .bool}
    (htc : m.timerCode L = .ok (tc, c0)) (hc0 : Holds M c0) (recs : r.den0) {records : TTerm (L.sort r)}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.raw.denote M))
    (tbl : m.table.den0) {x : TTerm (L.sort m.table)} (htbl : RelV L m.table (Ty.up _ m.table_data tbl) (x.raw.denote M))
    {me : MachineEnv L m} {St : List (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state))))} {c : TTerm .bool}
    (henc : encodeTimers L m me tc x records = .ok (St, c)) :
    (Holds M c ↔ ∀ i ∈ instancesOf T m tbl, m.timerAppFits L.count (.inl (recs, i.key, i.state, ()))) ∧
    (Holds M c → St.map (·.1) = instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x ∧ ∀ p ∈ St, TimerOk M L m recs p.1 p.2) := by
  obtain ⟨outs, h2, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_data tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS
  have hperm : (ys.map (instOfD m)).Perm (instancesOf T m tbl) := instancesOf_perm m tbl hp
  have hctx : ∀ t ∈ [Ty.timerContext r m.key m.state], t.isFn = false := by simp [Ty.timerContext, Ty.isFn]
  have hrec' : RelV L r (Ty.up _ m.records_data recs) (records.raw.denote M) := hrec
  have hsl : ∀ (sl : InstSlot L m) (q : (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state)))) × TTerm .bool), timerSlot L m tc records sl = .ok q → q.1.1 = sl := by
    rintro ⟨f, key, st⟩ q hq
    obtain ⟨_, _, hq⟩ := bind_ok.1 hq
    obtain ⟨_, _, hq⟩ := bind_ok.1 hq
    cases pure_ok.1 hq
    rfl
  have hslot : ∀ (sl : InstSlot L m) (q : (InstSlot L m × TTerm (L.sort (Ty.option (Ty.timer m.state)))) × TTerm .bool) (y : m.key.den × m.state.den),
      timerSlot L m tc records sl = .ok q → ETab L m.key m.state y (Term.denotes M sl.slot.2.raws) →
      ∃ (cx : Code L _) (a : Code L (Ty.option (Ty.timer m.state))) (c1 : TTerm .bool) (at_ : Term), Smt.Rel M L _ (Ty.up _ m.tctx_data (.inl (recs, (instOfD m y).key, (instOfD m y).state, ())))
        cx ∧ tc (cx, ()) = .ok (a, c1) ∧ Code.term? (Ty.option (Ty.timer m.state)) a = some at_ ∧
        q = ((sl, TTerm.share a), TTerm.ite sl.flag c1 tt) := by
    rintro ⟨f, key, st⟩ q y hq ⟨zk, zv, hvs, hk, hv⟩
    simp only [InstSlot.slot, SlotItems.raws, Term.denotes, List.cons.injEq, and_true] at hvs
    obtain ⟨hxk, hxs⟩ := hvs
    obtain ⟨ctxT, g1, hq⟩ := bind_ok.1 hq
    obtain ⟨⟨a, c1⟩, g3, hq⟩ := bind_ok.1 hq
    cases pure_ok.1 hq
    refine ⟨_, a, c1, _, ?_, g3, Code.term?_eq (h := rfl), rfl⟩
    have hku : Ty.up _ m.key_data (instOfD m y).key = y.1 := Ty.up_down _ _ _
    have hsu : Ty.up _ m.state_data (instOfD m y).state = y.2 := Ty.up_down _ _ _
    exact tctx_rel m (hku ▸ hxk ▸ hk) (hsu ▸ hxs ▸ hv) hrec' g1
  refine ⟨?_, fun hc => ?_⟩
  · have hF : Forall2 (fun sl c' => ∃ s, s.slot = sl ∧ ∃ q1, timerSlot L m tc records s = .ok (q1, c'))
        ((instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x).map InstSlot.slot) (outs.map (·.2)) :=
      forall2_map _ (fun s c h => ⟨s, rfl, h⟩) (forall2_snd (mapM_ok _ _ _ h2))
    rw [allT_slots_exact (P := fun y => m.timerAppFits L.count
      (.inl (recs, (instOfD m y).key, (instOfD m y).state, ()))) _ ?_ hS hh hF]
    · constructor
      · intro h i hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hi)
        exact h y hy
      · intro h y hy
        exact h (instOfD m y) (hperm.mem_iff.1 (List.mem_map.2 ⟨y, hy, rfl⟩))
    · rintro _ cj ⟨sl, rfl, q1, hg⟩
      refine ⟨fun hf => ?_, fun y hf hey => ?_⟩
      · obtain ⟨f, key, st⟩ := sl
        obtain ⟨_, _, hg⟩ := bind_ok.1 hg
        obtain ⟨_, _, hg⟩ := bind_ok.1 hg
        cases pure_ok.1 hg
        simp only [InstSlot.slot] at hf
        simp [holds_ite, hf, Val.toBool, holds_tt]
      · obtain ⟨cx, a, c1, at_, hcx, g3, -, hq⟩ := hslot sl _ y hg hey
        simp only [Prod.mk.injEq] at hq
        rw [hq.2]
        have hf' : sl.flag.raw.denote M = .bool true := hf
        rw [show Holds M (TTerm.ite sl.flag c1 tt) ↔ Holds M c1 by simp [holds_ite, hf', Val.toBool]]
        exact m.timerCode_app htc hc0 _ hcx g3
  · have hall : ∀ q ∈ outs, Holds M q.2 := fun q hq => (holds_allT _).1 hc q.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
    have hF := forall2_flip (forall2_and_left (forall2_flip (mapM_ok _ _ _ h2)) hall)
    refine ⟨?_, fun p hp => ?_⟩
    · have := forall2_map_eq (fun sl => sl) (fun q => q.1.1) (fun sl q h => (hsl sl q h.2).symm) hF
      rw [List.map_id'] at this
      rw [this, List.map_map]
      rfl
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨sl, -, hcq, hg⟩ := forall2_mem_right hF q hq
    show TimerOk M L m recs q.1.1 q.1.2
    rw [hsl sl q hg]
    intro hfl y hey
    obtain ⟨cx, a, c1, at_, hcx, g3, g4, hq⟩ := hslot sl q y hg hey
    subst hq
    have hc1 : Holds M c1 := by
      have := hcq; simp only at this; simpa [holds_ite, hfl, Val.toBool] using this
    have ha := timer_app m htc hc0 hcx g3 hc1
    dsimp only; erw [TTerm.raw_share]
    rw [Term.denote_share, show TTerm.raw a = at_ from Option.some.inj g4]
    exact (rel_term g4 _).1 ha

end

section
variable {T : List TypeDecl} {r e : Ty}

/-- Instances in the step's order strictly increase by key. -/
theorem instancesOk_lt (m : MachineV r e) (ho : m.key.ordered T = true) {insts : Step.Instances m}
    (h : InstancesOk T m insts.1) : insts.1.Pairwise fun a b => Ty.cmp T m.key a.key b.key = .lt := by
  refine (h.and insts.distinct).imp fun ⟨h1, h2⟩ => ?_
  cases e : Ty.cmp T m.key _ _ with
  | lt => rfl
  | eq => rw [(Ty.cmp_eq_iff T ho _ _).1 e] at h2; cases h2
  | gt => simp [keyLE, e] at h1

theorem firedList_false (m : MachineV r e) (recs : r.den0) (now : Int) (i : Step.Instance m) :
    firedList m recs now false i = [] := rfl

/-- A machine fires at most one of its instances, which have distinct keys: no two both start effects. -/
theorem fired_once (m : MachineV r e) (ho : m.key.ordered T = true) (recs : r.den0) (now : Int)
    (k? : Option m.key.den0) (insts : Step.Instances m) :
    insts.1.Pairwise fun a b => firedList m recs now (Step.firesOpt m recs now k? a) a = [] ∨
      firedList m recs now (Step.firesOpt m recs now k? b) b = [] := by
  refine insts.distinct.imp fun {a b} hab => ?_
  cases ha : Step.firesOpt m recs now k? a with
  | false => exact .inl rfl
  | true =>
    cases hb : Step.firesOpt m recs now k? b with
    | false => exact .inr rfl
    | true =>
      cases k? with
      | none => cases ha
      | some k =>
        simp only [Step.firesOpt, Step.hitsKey, Bool.and_eq_true] at ha hb
        have := Step.keyEq_trans T ho ha.1 hab
        rw [this] at hb; cases hb.1

/-- One machine's part of a clock line's firing, slot by slot: some where it is given no key or an instance fires,
and then the instance `Step.firesOpt` picks enters its timer's state and starts its effects (`firedList`). -/
theorem fireOne_val (m : MachineV r e) (ho : m.key.ordered T = true) (recs : r.den0) (now : Int)
    (k? : Option m.key.den0) (insts : Step.Instances m) :
    (Step.fireOne m recs now k? insts).map (fun x => (x.1.1, x.2)) =
      if k?.isNone || insts.1.any (Step.firesOpt m recs now k?) then
        some (insts.1.map fun i => if Step.firesOpt m recs now k? i then (Step.fired m recs now i).1 else i,
          insts.1.flatMap (sentList m Step.Instance.key fun i => firedList m recs now (Step.firesOpt m recs now k? i) i))
      else none := by
  rw [Step.fireOne_eq T m ho recs now k? insts insts.distinct]
  split
  · congr 2
    congr 1; funext i
    cases hf : Step.firesOpt m recs now k? i with
    | false => simp [sentList, hf, firedList_false]
    | true =>
      have hd := Step.firesOpt_due hf
      unfold Step.dueAt at hd
      cases ht : Step.timerOf recs i with
      | none => rw [ht] at hd; cases hd
      | some p =>
        obtain ⟨dl, tg⟩ := p
        have h1 : (Step.fired m recs now i).2 =
            (m.effectAt i.key tg recs now).map (.machine m.name ⟨m.key, i.key⟩, ·) := by
          unfold Step.fired; rw [ht]; rfl
        have h2 : firedList m recs now true i = m.effect.apply (.inl (recs, i.key, tg, now, ()), ()) := by
          unfold firedList; rw [ht]
        simp only [↓reduceIte, sentList, hf]
        rw [h1, h2]
        rfl
  · rfl

/-- Firing keeps every instance's key. -/
theorem fireMap_keys (m : MachineV r e) (recs : r.den0) (now : Int) (k? : Option m.key.den0)
    (insts : List (Step.Instance m)) :
    (insts.map fun i => if Step.firesOpt m recs now k? i then (Step.fired m recs now i).1 else i).map (·.key) =
      insts.map (·.key) := by
  simp only [List.map_map]
  exact List.map_congr_left fun i _ => by simp only [Function.comp_apply]; split <;> simp [Step.fired_key]

/-- One machine's part of a clock line's firing, slot by slot (`fireOne_val`), as instances. -/
theorem fireOne_cons (m : MachineV r e) (ho : m.key.ordered T = true) (recs : r.den0) (now : Int)
    (k? : Option m.key.den0) (insts : Step.Instances m) :
    Step.fireOne m recs now k? insts =
      if k?.isNone || insts.1.any (Step.firesOpt m recs now k?) then
        some (⟨insts.1.map fun i => if Step.firesOpt m recs now k? i then (Step.fired m recs now i).1 else i,
            Step.keysUnique_of_keys (fireMap_keys m recs now k? insts.1) insts.2⟩,
          insts.1.flatMap (sentList m Step.Instance.key fun i => firedList m recs now (Step.firesOpt m recs now k? i) i))
      else none := by
  have h := fireOne_val m ho recs now k? insts
  revert h
  cases Step.fireOne m recs now k? insts with
  | none => split <;> simp
  | some x =>
    split
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨h1, h2⟩
      obtain ⟨⟨l, hl⟩, effs⟩ := x
      simp only at h1 h2
      subst h1 h2
      rfl
    · simp

end

end Tazuna.Smt
