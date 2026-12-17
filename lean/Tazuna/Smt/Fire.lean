import Tazuna.Smt.EventMachines
import Tazuna.Smt.MachineReactExact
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

theorem _root_.Tazuna.Ir.MachineV.timerDefine_exact (m : MachineV T d e) {td : TimerDef L m}
    (h : m.timerDefine L = .ok td) : Holds M td.fits ↔ m.timerFits L.count := by
  unfold MachineV.timerDefine at h
  unfold MachineV.timerFits
  split at h
  · rename_i t ht
    rw [ht]
    obtain ⟨t', hd, rfl⟩ := map_ok.1 h
    exact (t.due.code_exact hd).1
  · rename_i ht
    rw [ht]
    obtain ⟨_, _, rfl⟩ := map_ok.1 h
    exact ⟨fun _ => trivial, fun _ => holds_tt⟩

theorem _root_.Tazuna.Ir.MachineV.timerDefine_app (m : MachineV T d e) {td : TimerDef L m}
    (h : m.timerDefine L = .ok td) (hc0 : Holds M td.fits) (x : (Ty.timerContext d m.key m.state).den0 T) {cx : Code L _}
    (hcx : Smt.Rel (T := T) M L _ (Ty.up _ m.tctx_isStructureFree x) cx) {a : Code L _} {c : Term .bool} (ho : td.code (cx, ()) = .ok (a, c)) :
    Holds M c ↔ m.timerAppFits L.count x := by
  unfold MachineV.timerDefine at h
  unfold MachineV.timerAppFits
  split at h
  · rename_i t ht
    rw [ht]
    obtain ⟨t', hd, rfl⟩ := map_ok.1 h
    have hctx : ∀ t ∈ [Ty.timerContext d m.key m.state], t.isFn = false := by simp [Ty.timerContext, Ty.isFn]
    exact t.due.app_exact hd hc0 hctx _ _ (tctx_rels m hcx _) ho
  · rename_i ht
    rw [ht]
    obtain ⟨_, _, rfl⟩ := map_ok.1 h
    simp only [TimerDef.code, TimerDef.call, Except.ok.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨fun _ => trivial, fun _ => holds_tt⟩

theorem timer_app (m : MachineV T d e)
    {td : TimerDef L m} (htd : m.timerDefine L = .ok td) (hc0 : Holds M td.fits) {x : (Ty.timerContext d m.key m.state).den0 T}
    {cx : Code L _} (hcx : Smt.Rel (T := T) M L _ (Ty.up _ m.tctx_isStructureFree x) cx) {a : Code L _} {c : Term .bool}
    (h : td.code (cx, ()) = .ok (a, c)) (hc : Holds M c) : Smt.Rel (T := T) M L _ (Ty.up _ m.timer_isStructureFree (m.timerFn (x, ()))) a := by
  unfold MachineV.timerDefine at htd
  unfold MachineV.timerFn
  split at htd
  · rename_i t ht
    rw [ht]
    obtain ⟨t', hd, rfl⟩ := map_ok.1 htd
    exact due_app m t (t.due.code_fn hd hc0) hcx h hc
  · rename_i ht
    rw [ht]
    obtain ⟨⟨dopt, nopt, hf⟩, -, rfl⟩ := map_ok.1 htd
    simp only [TimerDef.code, TimerDef.call, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    show RelV L _ (Ty.up _ m.timer_isStructureFree (.inr (.inl (() : (Ty.semsWith Dsl.base T ([].map Field.ty)).1)))) (Term.denote M _)
    erw [Found.denote_term]
    refine (RelWith_adt L).2 ⟨dopt, nopt, hf, ?_⟩
    erw [Ty.up_adt, Adt.toAlts_ofAlts, Ty.upAlts_inr ⟨"Some", [⟨none, Ty.timer m.state⟩]⟩ [⟨"None", []⟩] _ (by simp),
      Ty.upAlts_inl ⟨"None", []⟩ [] _ rfl]
    exact ⟨[], rfl, rfl⟩

/-- A machine instance's timer, read once through the constructors its handler builds: whether one is set, and its
time and the state it enters where it is. -/
structure TimerRead (s : SmtSort) where
  isSet : Term .bool
  due : Term .int
  target : Term s

def timerRead {s : SmtSort} (dopt dtm : Nat) (tm : Term (.dt dopt)) : TimerRead s :=
  let (g, t) := Term.caseK (s := .dt dtm) dopt 0 0 tm
  let t := Term.share t
  ⟨Term.share g, Term.share (Term.selK dtm 0 0 t), Term.share (Term.selK dtm 0 1 t)⟩

def dueT {s : SmtSort} (r : TimerRead s) (now : Term .int) : Term .bool := Term.andK r.isSet (.le r.due now)

/-- What a timer read says of the instance's timer `a`. -/
def TimerRel (M : SolverModel) (L : Layout) (m : MachineV T d e) (a : (Ty.option (Ty.timer m.state)).den0 T)
    (r : TimerRead (L.sort m.state)) : Prop :=
  r.isSet.denote M = .bool (Step.timerVal a).isSome ∧
    ∀ dl tg, Step.timerVal a = some (dl, tg) →
      r.due.denote M = .int dl ∧ RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree tg) (r.target.denote M)

theorem timerRead_rel (m : MachineV T d e) {dopt n1 dtm n2 : Nat}
    (h1 : L.find? (Ty.option (Ty.timer m.state)) = some (dopt, n1)) (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (a : (Ty.option (Ty.timer m.state)).den0 T) {tm : Term (.dt dopt)}
    (ha : RelV (T := T) L _ (Ty.up _ m.timer_isStructureFree a) (tm.denote M)) :
    TimerRel M L m a (timerRead dopt dtm tm) := by
  obtain ⟨his, hsel⟩ := timer_view m h1 h2 a ha
  have hk := Term.caseK_ok (M := M) (s := .dt dtm) dopt 0 0 tm
  unfold timerRead
  rcases hr : Term.caseK (s := .dt dtm) dopt 0 0 tm with ⟨g, t⟩
  rw [hr] at hk
  obtain ⟨hk1, hk2⟩ := hk
  refine ⟨by simp only [Term.denote_share]; rw [hk1, his], fun dl tg h => ?_⟩
  have hg : g.denote M = .bool true := by rw [hk1, his, h]; rfl
  have ht := hk2 hg
  obtain ⟨hdl, htg⟩ := hsel dl tg h
  refine ⟨?_, ?_⟩
  · simp only [Term.denote_share, Term.selK_denote]
    rw [← hdl]; simp only [Term.denote, Term.denote_share, ht]
  · simp only [Term.denote_share, Term.selK_denote]
    have : (Term.sel (s := L.sort m.state) dtm 0 1 (Term.share t)).denote M =
        (Term.sel (s := L.sort m.state) dtm 0 1 (Term.sel (s := .dt dtm) dopt 0 0 tm)).denote M := by
      simp only [Term.denote, Term.denote_share, ht]
    rw [this]; exact htg

theorem timer_terms (m : MachineV T d e) (dat : d.den0 T) (i : Step.Instance m) {r : TimerRead (L.sort m.state)}
    {now : Term .int} {tnow : Int} (hnow : now.denote M = .int tnow)
    (ht : TimerRel M L m (m.timerFn (.inl (dat, i.key, i.state, ()), ())) r) :
    (dueT r now).denote M = .bool (Step.dueAt dat tnow i) ∧
      ∀ dl tg, Step.timerOf dat i = some (dl, tg) →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree tg) (r.target.denote M) := by
  obtain ⟨his, hsel⟩ := ht
  refine ⟨?_, fun dl tg h => (hsel dl tg h).2⟩
  unfold dueT
  rw [Term.denote_andK, his]
  unfold Step.dueAt Step.timerOf MachineV.timerAt
  cases hv : Step.timerVal (m.timerFn (.inl (dat, i.key, i.state, ()), ())) with
  | none => simp [Val.toBool]
  | some p =>
    obtain ⟨dl, tg⟩ := p
    have hX := (hsel dl tg hv).1
    simp only [Term.denote, hX, hnow, Val.toBool, Val.toInt, Option.isSome_some, Bool.true_and]

end

section
variable (L : Layout) {d e : Ty}

def timerSlot (m : MachineV T d e) (F : Found L (Ty.timerContext d m.key m.state))
    (O : Found L (Ty.option (Ty.timer m.state))) (dtm : Nat) (td : TimerDef L m)
    (data : Term (L.sort d)) : InstanceSlot L m → (InstanceSlot L m × TimerRead (L.sort m.state)) × Term .bool
  | ⟨f, key, st⟩ =>
    let (a, c) := td.callOpen (timerContextT L m F key st data, ())
    ((⟨f, key, st⟩, timerRead O.d dtm (O.view a)), .ite f c tt)

def encodeTimers (m : MachineV T d e) (me : MachineEnv L m)
    (td : TimerDef L m) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) :
    List (InstanceSlot L m × TimerRead (L.sort m.state)) × Term .bool :=
  let outs := (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl).map
    (timerSlot L m me.checks.timerContext.1 me.timerOption me.timer.d td data)
  (outs.map (·.1), allT (outs.map (·.2)))

def firesT (m : MachineV T d e) (eq : EqT (L.sort m.key)) (kt? : Option (Term (L.sort m.key)))
    (key : Term (L.sort m.key)) (r : TimerRead (L.sort m.state)) (now : Term .int) : Term .bool :=
  match kt? with
  | none => .bool false
  | some kt => Term.share (.and (eq key kt) (dueT r now))

structure FireSlot (L : Layout) {d e : Ty} (m : MachineV T d e) where
  entry : Term (L.sort m.state)
  requests : Term (L.sort (.list (.dsl .request [e])))
  cond : Term .bool
  fires : Term .bool

def fireAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (F : Found L (Ty.machineContext d m.key m.state))
    (fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e])))
    (kt? : Option (Term (L.sort m.key))) (data : Term (L.sort d))
    (now : Term .int) (nilT : Term (L.sort (.list (.dsl .request [e])))) :
    InstanceSlot L m × TimerRead (L.sort m.state) → FireSlot L m
  | (⟨_, key, entry⟩, r) =>
    let fires := firesT L m eq kt? key r now
    let tg := r.target
    let (x, cx) := fx.callOpen (instContextT L m F key tg data now, ())
    ⟨.ite fires tg entry, .ite fires x nilT, .ite fires cx tt, fires⟩

structure FireOut (L : Layout) {d e : Ty} (m : MachineV T d e) where
  table : Term (L.sort m.table)
  hit : Term .bool
  starts : List (StartSlot L m)

def encodeFire (m : MachineV T d e) (me : MachineEnv L m)
    (fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e])))
    (St : List (InstanceSlot L m × TimerRead (L.sort m.state))) (kt? : Option (Term (L.sort m.key)))
    (data : Term (L.sort d)) (now : Term .int) : FireOut L m × Term .bool :=
  let outs := St.map (fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now me.checks.nil.1.1)
  (⟨(slotsTerm (L.dtOf m.table) me.table.dt
        ((List.zipWith (fun s q => { s.1 with entry := q }) St (outs.map (·.entry))).map InstanceSlot.slot)),
      anySlotT (St.map (·.1.slot)) (outs.map (·.fires)),
      List.zipWith (fun s q => ⟨s.1.flag, s.1.key, q⟩) St (outs.map (·.requests))⟩,
    guardsT (St.map (·.1.slot)) (outs.map (·.cond)))

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

def instOfD (m : MachineV T d e) (y : m.key.den T × m.state.den T) : Step.Instance m :=
  instOf m (Ty.down _ m.key_isStructureFree y.1) (Ty.down _ m.state_isStructureFree y.2)

def TimerOk (M : SolverModel) (L : Layout) (m : MachineV T d e) (dat : d.den0 T) (sl : InstanceSlot L m) (r : TimerRead (L.sort m.state)) : Prop :=
  sl.flag.denote M = .bool true → ∀ y, ETab L m.key m.state y (SlotItems.denotes M sl.slot.2) →
    TimerRel M L m (m.timerFn (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()), ())) r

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

theorem fire_item (m : MachineV T d e)
    (dat : d.den0 T) {now : Term .int} {tnow : Int} (hnow : now.denote M = .int tnow) (y : m.key.den T × m.state.den T)
    (sl : InstanceSlot L m) (tm : TimerRead (L.sort m.state)) (hfl : sl.flag.denote M = .bool true) (h : ETab L m.key m.state y (SlotItems.denotes M sl.slot.2))
    (ht : TimerOk M L m dat sl tm) :
    RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree (instOfD m y).key) (sl.key.denote M) ∧
      (dueT tm now).denote M = .bool (Step.dueAt dat tnow (instOfD m y)) ∧
      RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree (instOfD m y).state) (sl.entry.denote M) ∧
      ∀ dl tg, Step.timerOf dat (instOfD m y) = some (dl, tg) →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree tg) (tm.target.denote M) := by
  have htm := ht hfl y h
  obtain ⟨zk, zv, hvs, hk, hv⟩ := h
  obtain ⟨f, xk, xe⟩ := sl
  simp only [InstanceSlot.slot, SlotItems.denotes, List.cons.injEq, and_true] at hvs
  obtain ⟨hxk, hxe⟩ := hvs
  have hku : Ty.up _ m.key_isStructureFree (instOfD m y).key = y.1 := Ty.up_down _ _ _
  have hsu : Ty.up _ m.state_isStructureFree (instOfD m y).state = y.2 := Ty.up_down _ _ _
  obtain ⟨hdue, htg⟩ := timer_terms m dat (instOfD m y) hnow htm
  exact ⟨hku ▸ hxk ▸ hk, hdue, hsu ▸ hxe ▸ hv, htg⟩
end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem perm_any {α : Type} {l l' : List α} (h : l.Perm l') (p : α → Bool) : l.any p = l'.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨x, hx, h'⟩ => ⟨x, h.mem_iff.1 hx, h'⟩, fun ⟨x, hx, h'⟩ => ⟨x, h.mem_iff.2 hx, h'⟩⟩

theorem keyEq_comm {t : Ty} (ho : t.comparable T = true) (a b : t.den0 T) :
    (Ty.semWith Dsl.base T t).2 a b = (Ty.semWith Dsl.base T t).2 b a := by
  rw [Bool.eq_iff_iff, Ty.erl_iff t ho, Ty.erl_iff t ho]; exact eq_comm

def KeyCodeRel (M : SolverModel) (L : Layout) (m : MachineV T d e) : Option (Term (L.sort m.key)) → Option (m.key.den0 T) → Prop
  | none, none => True
  | some kt, some k => RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (kt.denote M)
  | _, _ => False

theorem firesT_den (m : MachineV T d e) (ho : m.key.comparable T = true) (dat : d.den0 T)
    {now : Term .int} {tnow : Int} {kt? : Option (Term (L.sort m.key))} {k? : Option (m.key.den0 T)} (hkc : KeyCodeRel M L m kt? k?)
    {i : Step.Instance m} {key : Term (L.sort m.key)} {tm : TimerRead (L.sort m.state)}
    (hki : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree i.key) (key.denote M))
    (hdue : (dueT tm now).denote M = .bool (Step.dueAt dat tnow i)) {f : Term .bool}
    (hkT : m.key.termCoded = true) {eq : EqT (L.sort m.key)} (heqf : eqFn L T m.key = .ok eq)
    (hf : firesT L m eq kt? key tm now = f) :
    f.denote M = .bool (Step.firesOpt m dat tnow k? i) := by
  match kt?, k?, hkc with
  | none, none, _ => subst hf; rfl
  | some kt, some k, hk =>
    subst hf
    have hkt : Smt.Rel (T := T) M L m.key (Ty.up _ m.key_isStructureFree i.key) (Code.ofSorted m.key key hkT) := by
      exact (rel_ofSorted _).2 hki
    have hk' : Smt.Rel (T := T) M L m.key (Ty.up _ m.key_isStructureFree k) (Code.ofSorted m.key kt hkT) := (rel_ofSorted _).2 hk
    have heq := eqCode_rel hkt hk' (eqCode_ofSorted L heqf hkT key kt)
    have hd : Ty.deq T m.key (Ty.up _ m.key_isStructureFree i.key) (Ty.up _ m.key_isStructureFree k) =
        (Ty.semWith Dsl.base T m.key).2 k i.key := by
      show (Ty.semWith (Dsl.val T) T m.key).2 _ _ = _; rw [Ty.deq_up, keyEq_comm ho]
    show (Term.and (eq key kt) (dueT tm now)).share.denote M = _
    rw [Term.denote_share]
    simp only [Term.denote, heq, hdue, hd, Val.toBool, Step.firesOpt, Step.hitsKey, Ty.eqWith_eq]

theorem fires_den (m : MachineV T d e) (ho : m.key.comparable T = true)
    (dat : d.den0 T) {now : Term .int} {tnow : Int} (hnow : now.denote M = .int tnow) {kt? : Option (Term (L.sort m.key))}
    {k? : Option (m.key.den0 T)} (hkc : KeyCodeRel M L m kt? k?)
    {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))} {data : Term (L.sort d)}
    {nilT : Term (L.sort (.list (.dsl .request [e])))}
    {y : m.key.den T × m.state.den T} {sl : InstanceSlot L m} {tm : TimerRead (L.sort m.state)} (ht : TimerOk M L m dat sl tm)
    (hfl : sl.flag.denote M = .bool true) (hE : ETab L m.key m.state y (SlotItems.denotes M sl.slot.2))
    {q : Term (L.sort m.state)} {x : Term (L.sort (.list (.dsl .request [e])))} {c : Term .bool} {f : Term .bool}
    (hkT : m.key.termCoded = true) {eq : EqT (L.sort m.key)} (heqf : eqFn L T m.key = .ok eq)
    {F : Found L (Ty.machineContext d m.key m.state)}
    (hg : fireAt L m eq F fx kt? data now nilT (sl, tm) = ⟨q, x, c, f⟩) :
    f.denote M = .bool (Step.firesOpt m dat tnow k? (instOfD m y)) := by
  obtain ⟨hki, hdue, -, -⟩ := fire_item m dat hnow y sl tm hfl hE ht
  obtain ⟨fl, key, entry⟩ := sl
  exact firesT_den m ho dat hkc hki hdue hkT heqf (congrArg FireSlot.fires hg)

def firedList (m : MachineV T d e) (dat : d.den0 T) (tnow : Int) (fires : Bool) (i : Step.Instance m) : List (RequestV T e) :=
  match fires, Step.timerOf dat i with
  | true, some (_, tg) => m.entry.apply (.inl (dat, i.key, tg, tnow, ()), ())
  | _, _ => []

theorem fireAt_rel (m : MachineV T d e)
    {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))}
    (hfx : EntryCodeRel (M := M) (L := L) m fx.code)
    (dat : d.den0 T) (tnow : Int) {data : Term (L.sort d)} {now : Term .int}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    {nilT : Term (L.sort (.list (.dsl .request [e])))} (hnil : RelV (T := T) L (.list (.dsl .request [e])) [] (nilT.denote M))
    {kt? : Option (Term (L.sort m.key))} {fb : Bool}
    {sl : InstanceSlot L m} {tm : TimerRead (L.sort m.state)} (htm : TimerOk M L m dat sl tm) (y : m.key.den T × m.state.den T)
    (hfl : sl.flag.denote M = .bool true) (hE : ETab L m.key m.state y (SlotItems.denotes M sl.slot.2))
    (hhit : fb = true → Step.dueAt dat tnow (instOfD m y) = true)
    {q : Term (L.sort m.state)} {x : Term (L.sort (.list (.dsl .request [e])))} {c : Term .bool} {f : Term .bool}
    {eq : EqT (L.sort m.key)} (F : Found L (Ty.machineContext d m.key m.state))
    (hg : fireAt L m eq F fx kt? data now nilT (sl, tm) = ⟨q, x, c, f⟩)
    (hfy : f.denote M = .bool fb) (hc : Holds M c) :
    RelV (T := T) L m.state
      (Ty.up (T := T) _ m.state_isStructureFree (if fb then (Step.fired m dat tnow (instOfD m y)).1 else instOfD m y).state) (q.denote M) ∧
    RelV L (.list (.dsl .request [e])) (firedList m dat tnow fb (instOfD m y)) (x.denote M) := by
  obtain ⟨hk, -, hent, htg⟩ := fire_item m dat hnow y sl tm hfl hE htm
  obtain ⟨fl, key, entry⟩ := sl
  unfold fireAt at hg
  dsimp only at hg
  have hO := HandlerDef.callOpen_denote (M := M) fx (instContextT L m F key tm.target data now, ())
  have hF := HandlerDef.callOpen_fits fx (instContextT L m F key tm.target data now, ())
  generalize hb : fx.call (instContextT L m F key tm.target data now, ()) = p at hO hF
  obtain ⟨xo, cx⟩ := p
  have g5 : fx.code _ = .ok (xo, cx) := congrArg Except.ok hb
  generalize fx.callOpen (instContextT L m F key tm.target data now, ()) = bo at hg hO hF
  obtain ⟨xoo, cx'⟩ := bo
  obtain rfl : cx = cx' := hF.symm
  dsimp only at hg
  cases hg
  have hite : ∀ {s : SmtSort} (c : Term .bool) (a b : Term s),
      (Term.ite c a b).denote M = if (c.denote M).toBool then a.denote M else b.denote M :=
    fun _ _ _ => rfl
  simp only [Holds] at hc
  rw [hite, hfy] at hc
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
      have hcx' := ctx_rel m hk htgr hdata hnow F
      exact ⟨htgr, (rel_sorted (h := rfl) _).1 (rel_of_denote hO (hfx _ _ hcx' _ _ g5 hc))⟩
    · cases hh

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem forall2_guards {γ : Type} {ss : List SmtSort} (π : γ → Term .bool) {G : Slot ss → γ → Prop} : {S : List (Slot ss)} →
    {os : List γ} →
    Forall2 G S os → Forall2 (fun sl c' => ∃ q, G sl q ∧ c' = .or (.not sl.1) (π q)) S
      (List.zipWith (fun (f, _) c => Term.or (.not f) c) S (os.map π))
  | [], [], _ => trivial
  | _ :: _, q :: _, ⟨h, hs⟩ => ⟨⟨q, h, rfl⟩, forall2_guards π hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem fire_encode (m : MachineV T d e) (ho : m.key.comparable T = true)
    {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))} (hfxc : m.entry.define L fx.hps fx.hr = .ok fx) (hc1 : Holds M fx.fits) (dat : d.den0 T) (tnow : Int)
    {data : Term (L.sort d)} {now : Term .int}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    (tbl : m.table.den0 T) {x : Term (L.sort m.table)} (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    {me : MachineEnv L m} {St : List (InstanceSlot L m × TimerRead (L.sort m.state))} (hslots : St.map (·.1) = instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x)
    (hT : ∀ p ∈ St, TimerOk M L m dat p.1 p.2)
    {kt? : Option (Term (L.sort m.key))} {k? : Option (m.key.den0 T)} (hkc : KeyCodeRel M L m kt? k?)
    {o : FireOut L m} {c : Term .bool} (henc : encodeFire L m me fx St kt? data now = (o, c)) :
    (Holds M c ↔ ∀ i ∈ instancesOf m tbl, Step.firesOpt m dat tnow k? i = true →
      ∀ dl tg, Step.timerOf dat i = some (dl, tg) → m.entry.appFits L.count (.inl (dat, i.key, tg, tnow, ()), ())) ∧
    (Holds M c →
      (∃ tbl', RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl') (o.table.denote M) ∧
        instancesOf m tbl' = (instancesOf m tbl).map fun i =>
          if Step.firesOpt m dat tnow k? i then (Step.fired m dat tnow i).1 else i) ∧
      o.hit.denote M = .bool ((instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) ∧
      ∃ svX E, SlotsDen M (o.starts.map StartSlot.slot) svX ∧
        Holds2 (EList (L := L) m Step.Instance.key
          (fun i => firedList m dat tnow (Step.firesOpt m dat tnow k? i) i)) E svX ∧
        E.Perm (instancesOf m tbl)) := by
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
  dsimp only [encodeFire]
  have h5 := me.checks.nil.2
  generalize me.checks.nil.1 = nn at h5 ⊢
  obtain ⟨nilT, cnil⟩ := nn
  replace h5 := nil_rel (T := T) (M := M) h5
  have h7 := forall2_map_self (fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT) St
  have h7m := fun {δ : Type} (p : FireSlot L m → δ) =>
    forall2_map_map (fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT) p St
  generalize St.map (fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT) = outs at h7 h7m ⊢
  let So := instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_isStructureFree tbl) x := htbl
  obtain ⟨sv, ys, hS0, hl, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS0
  have hzs : St.map (·.1.slot) = So.map InstanceSlot.slot := by
    rw [← show St.map (·.1) = So from hslots, List.map_map]; rfl
  have hS : SlotsDen M (St.map (·.1.slot)) sv := by rw [hzs]; exact hS0
  have hperm : (ys.map (instOfD m)).Perm (instancesOf m tbl) := instancesOf_perm m tbl hp
  have hF7 : Forall2 (fun p q => TimerOk M L m dat p.1 p.2 ∧
      fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT p = q) St outs :=
    forall2_and_left h7 hT
  refine ⟨?_, fun hc => ?_⟩
  · let P : Step.Instance m → Prop := fun i => Step.firesOpt m dat tnow k? i = true →
      ∀ dl tg, Step.timerOf dat i = some (dl, tg) → m.entry.appFits L.count (.inl (dat, i.key, tg, tnow, ()), ())
    have hex := allT_slots_exact (E := ETab L m.key m.state) (P := fun y => P (instOfD m y))
      (fun sl c' => ∃ q, (∃ s : InstanceSlot L m × TimerRead (L.sort m.state), TimerOk M L m dat s.1 s.2 ∧ s.1.slot = sl ∧
        fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT s = q) ∧ c' = .or (.not sl.1) q.cond)
        ?_ hS hh
        (cs := List.zipWith (fun (f, _) c => Term.or (.not f) c) (St.map (·.1.slot)) (outs.map (·.cond))) ?_
    · show Holds M (guardsT _ _) ↔ _
      rw [show guardsT (St.map (·.1.slot)) (outs.map (·.cond)) =
        allT (List.zipWith (fun (f, _) c => Term.or (.not f) c) (St.map (·.1.slot)) (outs.map (·.cond))) from rfl, hex]
      constructor
      · intro H i hi; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hi); exact H y hy
      · intro H y hy; exact H _ (hperm.mem_iff.1 (List.mem_map.2 ⟨y, hy, rfl⟩))
    · rintro _ c' ⟨⟨q, xo, cq, fq⟩, ⟨⟨⟨f, tk, te⟩, tmi⟩, hti, rfl, hq⟩, rfl⟩
      have hfd : ∀ y, f.denote M = .bool true → ETab L m.key m.state y (SlotItems.denotes M (InstanceSlot.slot ⟨f, tk, te⟩).2) →
          fq.denote M = .bool (Step.firesOpt m dat tnow k? (instOfD m y)) :=
        fun y hf hE => fires_den m ho dat hnow hkc hti hf hE me.key me.checks.keyEq.2 hq
      unfold fireAt at hq
      dsimp only at hq
      have hF := HandlerDef.callOpen_fits fx (instContextT L m me.checks.context.1 tk tmi.target data now, ())
      generalize hb : fx.call (instContextT L m me.checks.context.1 tk tmi.target data now, ()) = p at hF
      obtain ⟨xr, cx⟩ := p
      have g5 : fx.code _ = .ok (xr, cx) := congrArg Except.ok hb
      generalize fx.callOpen (instContextT L m me.checks.context.1 tk tmi.target data now, ()) = bo at hq hF
      obtain ⟨xro, cx'⟩ := bo
      obtain rfl : cx = cx' := hF.symm
      dsimp only at hq
      cases hq
      refine ⟨fun hf => by simp [Holds, Term.denote, hf, Val.toBool], fun y hf hE => ?_⟩
      have hite : ∀ {s : SmtSort} (c : Term .bool) (a b : Term s),
          (Term.ite c a b).denote M = if (c.denote M).toBool then a.denote M else b.denote M :=
        fun _ _ _ => rfl
      have hor : ∀ a b : Term .bool, (Term.or a b).denote M = .bool ((a.denote M).toBool || (b.denote M).toBool) :=
        fun _ _ => rfl
      have hnot : ∀ a : Term .bool, (Term.not a).denote M = .bool !(a.denote M).toBool := fun _ => rfl
      simp only [Holds]
      rw [hor, hnot, hite, hfd y hf hE, hf]
      simp only [Val.toBool, Bool.not_true, Bool.false_or]
      obtain ⟨hk, hhy, -, htg⟩ := fire_item m dat hnow y ⟨f, tk, te⟩ tmi hf hE hti
      cases hfb : Step.firesOpt m dat tnow k? (instOfD m y) with
      | false =>
        constructor
        · intro _ h; rw [hfb] at h; cases h
        · intro _; simp [tt, Term.denote]
      | true =>
        have hhit : Step.dueAt dat tnow (instOfD m y) = true := Step.firesOpt_due hfb
        simp only [ite_true, P, hfb, true_implies]
        unfold Step.dueAt at hhit
        split at hhit
        · next dl tg ht =>
          have hctx : ∀ t ∈ [Ty.machineContext d m.key m.state], t.isFn = false := by simp [Ty.machineContext, Ty.isFn]
          have hcx := ctx_rel m hk (htg dl tg ht) hdata hnow me.checks.context.1
          have happx := m.entry.app_exact hfxc hc1 hctx _ _ (ctx_rels m hcx m.entry.hps) g5
          constructor
          · intro h dl' tg' ht'
            rw [ht] at ht'
            simp only [Option.some.injEq, Prod.mk.injEq] at ht'
            obtain ⟨rfl, rfl⟩ := ht'
            exact happx.1 h
          · intro h; exact happx.2 (h dl tg ht)
        · cases hhit
    · exact forall2_guards (·.cond) (forall2_map (·.1.slot)
        (R' := fun sl q => ∃ s : InstanceSlot L m × TimerRead (L.sort m.state), TimerOk M L m dat s.1 s.2 ∧ s.1.slot = sl ∧
          fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT s = q)
        (fun s q h => ⟨s, h.1, rfl, h.2⟩) hF7)
  · have hfx := entry_codeRel (M := M) m hfxc hc1
    let F : Step.Instance m → Step.Instance m := fun i =>
      if Step.firesOpt m dat tnow k? i then (Step.fired m dat tnow i).1 else i
    let Fo : Step.Instance m → List (RequestV T e) := fun i =>
      firedList m dat tnow (Step.firesOpt m dat tnow k? i) i
    have hguard : ∀ {s : SmtSort} (p : FireSlot L m → Term s),
        ((guardsT (St.map (·.1.slot)) ((outs.map fun o => (p o, o.cond)).map (·.2))).denote M).toBool = true := by
      intro _ p; rw [List.map_map]; exact hc
    have hslot : ∀ (sl : InstanceSlot L m × TimerRead (L.sort m.state)) (fs : FireSlot L m) (y : m.key.den T × m.state.den T),
        TimerOk M L m dat sl.1 sl.2 →
        fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT sl = fs →
        sl.1.flag.denote M = .bool true →
        ETab L m.key m.state y (SlotItems.denotes M sl.1.slot.2) → Holds M fs.cond →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree (F (instOfD m y)).state) (fs.entry.denote M) ∧
        RelV L (.list (.dsl .request [e])) (Fo (instOfD m y)) (fs.requests.denote M) := by
      rintro ⟨sl, tmi⟩ ⟨q, xo, cq, fq⟩ y hti hG hfl hE hcq
      exact fireAt_rel m hfx dat tnow hdata hnow h5 hti y hfl hE Step.firesOpt_due _ hG
        (fires_den m ho dat hnow hkc hti hfl hE me.key me.checks.keyEq.2 hG) hcq
    have hhits : AlignedV M (ETab L m.key m.state) (fun y v => v = .bool (Step.firesOpt m dat tnow k? (instOfD m y)))
        (St.map (·.1.slot)) (outs.map (·.fires)) sv ys := by
      have := aligned_of (fun sl fs => ∃ s : InstanceSlot L m × TimerRead (L.sort m.state), TimerOk M L m dat s.1 s.2 ∧
        s.1.slot = sl ∧ ∃ o,
        fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT s = o ∧ fs = (o.fires, o.cond))
        (V := fun y v => v = .bool (Step.firesOpt m dat tnow k? (instOfD m y)))
        (fun sl fs y hG hfl hE _ => by
          obtain ⟨s, hti, rfl, o', hG, rfl⟩ := hG
          exact fires_den m ho dat hnow hkc hti hfl hE me.key me.checks.keyEq.2 hG) hS hh
        (forall2_map (·.1.slot) (fun s fs h => ⟨s, h.1, rfl, h.2⟩)
          (forall2_and_left (h7m _) hT)) (hguard _)
      rwa [List.map_map] at this
    have hany : (anySlotT (St.map (·.1.slot)) (outs.map (·.fires))).denote M =
        .bool ((instancesOf m tbl).any (Step.firesOpt m dat tnow k?)) := by
      rw [anySlotT_den hhits, ← perm_any hperm, List.any_map]; rfl
    have hal : AlignedV M (ETab L m.key m.state)
        (fun y v => RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree (F (instOfD m y)).state) v) (St.map (·.1.slot))
        (outs.map (·.entry)) sv ys := by
      have := aligned_of (fun sl fs => ∃ s : InstanceSlot L m × TimerRead (L.sort m.state), TimerOk M L m dat s.1 s.2 ∧ s.1.slot = sl ∧ ∃ o,
        fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT s = o ∧ fs = (o.entry, o.cond))
        (V := fun y v => RelV L m.state (Ty.up _ m.state_isStructureFree (F (instOfD m y)).state) v)
        (fun sl fs y hG hfl hE hcq => by
          obtain ⟨s, hti, rfl, o', hG, rfl⟩ := hG
          exact (hslot s o' y hti hG hfl hE hcq).1) hS hh
        (forall2_map (·.1.slot) (fun s fs h => ⟨s, h.1, rfl, h.2⟩)
          (forall2_and_left (h7m _) hT)) (hguard _)
      rwa [List.map_map] at this
    have halx : AlignedV M (ETab L m.key m.state)
        (fun y v => RelV L (.list (.dsl .request [e])) (Fo (instOfD m y)) v) (St.map (·.1.slot))
        (outs.map (·.requests)) sv ys := by
      have := aligned_of (fun sl fs => ∃ s : InstanceSlot L m × TimerRead (L.sort m.state), TimerOk M L m dat s.1 s.2 ∧ s.1.slot = sl ∧ ∃ o,
        fireAt L m me.checks.keyEq.1 me.checks.context.1 fx kt? data now nilT s = o ∧ fs = (o.requests, o.cond))
        (V := fun y v => RelV L (.list (.dsl .request [e])) (Fo (instOfD m y)) v)
        (fun sl fs y hG hfl hE hcq => by
          obtain ⟨s, hti, rfl, o', hG, rfl⟩ := hG
          exact (hslot s o' y hti hG hfl hE hcq).2) hS hh
        (forall2_map (·.1.slot) (fun s fs h => ⟨s, h.1, rfl, h.2⟩)
          (forall2_and_left (h7m _) hT)) (hguard _)
      rwa [List.map_map] at this
    have hkeyrel : ∀ y (s : InstanceSlot L m × TimerRead (L.sort m.state)), ETab (T := T) L m.key m.state y (SlotItems.denotes M s.1.slot.2) →
        RelV (T := T) L m.key y.1 (s.1.key.denote M) := by
      rintro y ⟨⟨f, xk, xe⟩, tmi⟩ ⟨zk, zv, hvs, hk, -⟩
      simp only [InstanceSlot.slot, SlotItems.denotes, List.cons.injEq, and_true] at hvs
      exact hvs.1 ▸ hk
    refine ⟨?_, hany, ?_⟩
    · let g : m.key.den T × m.state.den T → m.key.den T × m.state.den T :=
        fun y => (y.1, Ty.up _ m.state_isStructureFree (F (instOfD m y)).state)
      obtain ⟨sv', hS', hl', hw', hh'⟩ := zipView_den (E' := ETab L m.key m.state) g (·.1.slot)
        InstanceSlot.slot (fun s q => { s.1 with entry := q }) (fun _ _ => rfl)
        (fun y s q h hq => ⟨_, _, rfl, hkeyrel y s h, hq⟩) hal
      have hkey : ∀ i, (F i).key = i.key := fun i => by
        simp only [F]; split
        · exact Step.fired_key m dat tnow i
        · rfl
      have hOk := instancesOk_map m (instancesOf_ok m tbl) F hkey
      let S : Step.Instances m := ⟨(instancesOf m tbl).map F,
        Step.keysUnique_of_keys (by simp [Function.comp_def, hkey]) (instancesOf_unique m tbl)⟩
      refine ⟨m.tableOf S, ?_, congrArg Subtype.val (instancesOf_entries m S hOk)⟩
      refine table_mk me.table.h hS' (hl'.trans hl) hw' ?_ hh'
      · have hup : (Ty.up (T := T) _ m.table_isStructureFree (m.tableOf S)).1 =
            (instEntries m ((instancesOf m tbl).map F)).map
              fun p => (Ty.up (T := T) _ m.key_isStructureFree p.1, Ty.up _ m.state_isStructureFree p.2) :=
          Ty.up_table (T := T) m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree _
        rw [hup]
        have hg : ys.map g = (ys.map (instOfD m)).map fun i =>
            (Ty.up _ m.key_isStructureFree (F i).key, Ty.up _ m.state_isStructureFree (F i).state) := by
          rw [List.map_map]
          refine List.map_congr_left fun y _ => ?_
          simp only [Function.comp_apply, g, hkey]
          rw [show (instOfD m y).key = Ty.down _ m.key_isStructureFree y.1 from rfl, Ty.up_down]
        rw [hg]
        refine (hperm.map _).trans (.of_eq ?_)
        simp only [instEntries, List.map_map]
        rfl
    · obtain ⟨svX, hSX, -, -, hhX⟩ := zipView_den (E' := EList (L := L) m Step.Instance.key Fo) (instOfD m)
        (·.1.slot) StartSlot.slot (fun s q => (⟨s.1.flag, s.1.key, q⟩ : StartSlot L m)) (fun _ _ => rfl)
        (fun y s q h hq => ⟨_, _, rfl, (Ty.up_down _ m.key_isStructureFree y.1).symm ▸ hkeyrel y s h, hq⟩) halx
      exact ⟨svX, ys.map (instOfD m), hSX, hhX, hperm⟩
end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem timers_encode (m : MachineV T d e)
    {td : TimerDef L m} (htd : m.timerDefine L = .ok td) (hc0 : Holds M td.fits) (dat : d.den0 T) {data : Term (L.sort d)}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M))
    (tbl : m.table.den0 T) {x : Term (L.sort m.table)} (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    {me : MachineEnv L m} {St : List (InstanceSlot L m × TimerRead (L.sort m.state))} {c : Term .bool}
    (henc : encodeTimers L m me td x data = (St, c)) :
    (Holds M c ↔ ∀ i ∈ instancesOf m tbl, m.timerAppFits L.count (.inl (dat, i.key, i.state, ()))) ∧
    (Holds M c → St.map (·.1) = instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x ∧ ∀ p ∈ St, TimerOk M L m dat p.1 p.2) := by
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
  dsimp only [encodeTimers]
  have h2 := forall2_map_self (timerSlot L m me.checks.timerContext.1 me.timerOption me.timer.d td data)
    (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x)
  generalize (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x).map
    (timerSlot L m me.checks.timerContext.1 me.timerOption me.timer.d td data) = outs at h2 ⊢
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_isStructureFree tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS
  have hperm : (ys.map (instOfD m)).Perm (instancesOf m tbl) := instancesOf_perm m tbl hp
  have hctx : ∀ t ∈ [Ty.timerContext d m.key m.state], t.isFn = false := by simp [Ty.timerContext, Ty.isFn]
  have hdata' : RelV L d (Ty.up _ m.data_isStructureFree dat) (data.denote M) := hdata
  have hsl : ∀ (sl : InstanceSlot L m) (q : (InstanceSlot L m × TimerRead (L.sort m.state)) × Term .bool),
      timerSlot L m me.checks.timerContext.1 me.timerOption me.timer.d td data sl = q → q.1.1 = sl := by
    rintro ⟨f, key, st⟩ q hq
    subst hq
    rfl
  have hslot : ∀ (sl : InstanceSlot L m) (q : (InstanceSlot L m × TimerRead (L.sort m.state)) × Term .bool) (y : m.key.den T × m.state.den T),
      timerSlot L m me.checks.timerContext.1 me.timerOption me.timer.d td data sl = q → ETab L m.key m.state y (SlotItems.denotes M sl.slot.2) →
      ∃ (cx : Code L _) (a ao : Code L (Ty.option (Ty.timer m.state))) (c1 : Term .bool), Smt.Rel (T := T) M L _ (Ty.up _ m.tctx_isStructureFree (.inl (dat, (instOfD m y).key, (instOfD m y).state, ())))
        cx ∧ td.code (cx, ()) = .ok (a, c1) ∧
        (Code.sorted _ ao rfl).denote M = (Code.sorted _ a rfl).denote M ∧
        q = ((sl, timerRead me.timerOption.d me.timer.d (me.timerOption.view ao)), Term.ite sl.flag c1 tt) := by
    rintro ⟨f, key, st⟩ q y hq ⟨zk, zv, hvs, hk, hv⟩
    simp only [InstanceSlot.slot, SlotItems.denotes, List.cons.injEq, and_true] at hvs
    obtain ⟨hxk, hxs⟩ := hvs
    unfold timerSlot at hq
    dsimp only at hq
    have hO := TimerDef.callOpen_denote (M := M) (h := rfl) td (timerContextT L m me.checks.timerContext.1 key st data, ())
    have hF := TimerDef.callOpen_fits td (timerContextT L m me.checks.timerContext.1 key st data, ())
    generalize g3 : td.call (timerContextT L m me.checks.timerContext.1 key st data, ()) = p at hO hF
    obtain ⟨a, c1⟩ := p
    generalize td.callOpen (timerContextT L m me.checks.timerContext.1 key st data, ()) = po at hq hO hF
    obtain ⟨ao, c1'⟩ := po
    obtain rfl : c1 = c1' := hF.symm
    dsimp only at hq
    subst hq
    refine ⟨_, a, ao, c1, ?_, congrArg Except.ok g3, hO, rfl⟩
    have hku : Ty.up _ m.key_isStructureFree (instOfD m y).key = y.1 := Ty.up_down _ _ _
    have hsu : Ty.up _ m.state_isStructureFree (instOfD m y).state = y.2 := Ty.up_down _ _ _
    exact tctx_rel m (hku ▸ hxk ▸ hk) (hsu ▸ hxs ▸ hv) hdata' _
  refine ⟨?_, fun hc => ?_⟩
  · have hF : Forall2 (fun sl c' => ∃ s, s.slot = sl ∧ ∃ q1, timerSlot L m me.checks.timerContext.1 me.timerOption me.timer.d td data s = (q1, c'))
        ((instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x).map InstanceSlot.slot) (outs.map (·.2)) :=
      forall2_map _ (fun s c h => ⟨s, rfl, h⟩) (forall2_snd h2)
    rw [allT_slots_exact (P := fun y => m.timerAppFits L.count
      (.inl (dat, (instOfD m y).key, (instOfD m y).state, ()))) _ ?_ hS hh hF]
    · constructor
      · intro h i hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hi)
        exact h y hy
      · intro h y hy
        exact h (instOfD m y) (hperm.mem_iff.1 (List.mem_map.2 ⟨y, hy, rfl⟩))
    · rintro _ cj ⟨sl, rfl, q1, hg⟩
      refine ⟨fun hf => ?_, fun y hf hey => ?_⟩
      · obtain ⟨f, key, st⟩ := sl
        have hg2 := congrArg Prod.snd hg
        simp only [timerSlot] at hg2
        subst hg2
        simp only [InstanceSlot.slot] at hf
        simp [holds_ite, hf, Val.toBool, holds_tt]
      · obtain ⟨cx, a, ao, c1, hcx, g3, -, hq⟩ := hslot sl _ y hg hey
        simp only [Prod.mk.injEq] at hq
        rw [hq.2]
        have hf' : sl.flag.denote M = .bool true := hf
        rw [show Holds M (Term.ite sl.flag c1 tt) ↔ Holds M c1 by simp [holds_ite, hf', Val.toBool]]
        exact m.timerDefine_app htd hc0 _ hcx g3
  · have hall : ∀ q ∈ outs, Holds M q.2 := fun q hq => (holds_allT _).1 hc q.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
    have hF := forall2_flip (forall2_and_left (forall2_flip h2) hall)
    refine ⟨?_, fun p hp => ?_⟩
    · have := forall2_map_eq (fun sl => sl) (fun q => q.1.1) (fun sl q h => (hsl sl q h.2).symm) hF
      rw [List.map_id'] at this
      rw [this, List.map_map]
      rfl
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨sl, -, hcq, hg⟩ := forall2_mem_right hF q hq
    show TimerOk M L m dat q.1.1 q.1.2
    rw [hsl sl q hg]
    intro hfl y hey
    obtain ⟨cx, a, ao, c1, hcx, g3, hO, hq⟩ := hslot sl q y hg hey
    subst hq
    have hc1 : Holds M c1 := by
      have := hcq; simp only at this; simpa [holds_ite, hfl, Val.toBool] using this
    have ha := timer_app m htd hc0 hcx g3 hc1
    exact timerRead_rel m me.timerOption.h me.timer.h _ (by erw [Found.denote_view]; exact (rel_sorted (h := rfl) _).1 (rel_of_denote hO ha))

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
