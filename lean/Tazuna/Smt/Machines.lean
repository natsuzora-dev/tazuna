import Tazuna.Smt.Admit
import Tazuna.Smt.Order
import Tazuna.Smt.EncodeExact
import Tazuna.Smt.HandlerCall
import Tazuna.Smt.Errors

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure InstanceCheck (s : SmtSort) where
  occupied : Tm .bool
  key : Tm s
  rules : List (String × Tm .bool)

/-- An instance's checks are in `X`. -/
def InstanceCheck.Valid {s : SmtSort} (X : TermTable) (c : InstanceCheck s) : Prop :=
  c.occupied.Valid X ∧ c.key.Valid X ∧ ∀ q ∈ c.rules, q.2.Valid X

instance {s : SmtSort} : Stays (α := InstanceCheck s) InstanceCheck.Valid :=
  ⟨fun h hle => ⟨h.1.le hle, h.2.1.le hle, fun q hq => (h.2.2 q hq).le hle⟩⟩

structure InstanceChecks where
  {s : SmtSort}
  order : OrdT s
  slots : List (InstanceCheck s)

structure InstanceSlot (L : Layout) {d e : Ty} (m : MachineV T d e) where
  flag : Tm .bool
  key : Tm (L.sort m.key)
  entry : Tm (L.sort m.state)

def InstanceSlot.slot {L : Layout} {d e : Ty} {m : MachineV T d e} (s : InstanceSlot L m) : Slot [L.sort m.key, L.sort m.state] :=
  (s.flag, s.key, s.entry, ())

/-- An instance slot in `t`. -/
abbrev InstIn (L : Layout) {d e : Ty} (m : MachineV T d e) := In (SlotOf (InstanceSlot.slot (L := L) (m := m)))

/-- A machine's instance slots in `t`. -/
abbrev InstsIn (L : Layout) {d e : Ty} (m : MachineV T d e) := SlotsBy (InstanceSlot.slot (L := L) (m := m))

namespace InstIn
variable {L : Layout} {d e : Ty} {m : MachineV T d e} {t : TermTable}

@[inline] def flag (x : InstIn L m t) : TmIn t .bool := ⟨x.val.flag.id, x.valid.1⟩
@[inline] def key (x : InstIn L m t) : TmIn t (L.sort m.key) := ⟨x.val.key.id, x.valid.2.1⟩
@[inline] def entry (x : InstIn L m t) : TmIn t (L.sort m.state) := ⟨x.val.entry.id, x.valid.2.2.1⟩

/-- The slot of `flag`, `key` and `entry`. -/
@[inline] def of (flag : TmIn t .bool) (key : TmIn t (L.sort m.key)) (entry : TmIn t (L.sort m.state)) : InstIn L m t :=
  ⟨⟨flag.tm, key.tm, entry.tm⟩, flag.valid, key.valid, entry.valid, trivial⟩

end InstIn

section
variable {d e : Ty}

structure ReactCode (L : Layout) (m : MachineV T d e) where
  instances : HandlerDef L [d] (.bag m.key)
  on : HandlerDef L [Ty.machineContext d m.key m.state, e] (Ty.next m.state)
  entry : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))

theorem instances_termCoded (hd : d.termCoded = true) : [d].all Ty.termCoded = true := by simp [hd]

theorem on_termCoded (m : MachineV T d e) (he : e.termCoded = true) :
    [Ty.machineContext d m.key m.state, e].all Ty.termCoded = true := by
  simp only [List.all_cons, List.all_nil, he, Bool.and_true]; rfl

/-- A machine's timer handler: its timers' `due`, or, with no timers, the constant that no timer is due. -/
inductive TimerDef (L : Layout) (m : MachineV T d e) where
  | due (d : HandlerDef L [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state)))
  | none (F : Found L (Ty.option (Ty.timer m.state)))

def _root_.Tazuna.Ir.MachineV.timerDefine (L : Layout) (m : MachineV T d e) : EncM (TimerDef L m) :=
  match m.timers with
  | some t => .due <$> t.due.define L rfl rfl
  | none => do pure (.none (← Found.of L T (Ty.option (Ty.timer m.state))))

/-- The machine's handlers, each defined once: what a step reads of their code. -/
structure MachineCode (L : Layout) (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) where
  instances : DefOf (m.instances.define L (instances_termCoded hd) rfl)
  on : DefOf (m.on.define L (on_termCoded m he) rfl)
  entry : DefOf (m.entry.define L rfl rfl)
  timer : DefOf (m.timerDefine L)
  invariants : DefOf (RuleV.codes L rfl m.invariants)

/-- Each of the machine's handlers defined, or the gap of each one whose body has no terms. -/
def MachineCode.of (L : Layout) (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) :
    B (Except (List EncodeGaps) (MachineCode L hd he m)) := do
  let r ← bothAll (bothAll (bothAll (bothAll (singleB (m.instances.define L (instances_termCoded hd) rfl))
      (singleB (m.on.define L (on_termCoded m he) rfl))) (singleB (m.entry.define L rfl rfl)))
      (singleB (m.timerDefine L))) (singleB (RuleV.codes L rfl m.invariants))
  pure ((fun ((((i, o), x), t), r) => ⟨i, o, x, t, r⟩) <$> r)

/-- The handlers a machine reacts to an event with: its `instances`, `on` and `entry`. -/
def MachineCode.react {L : Layout} {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    (mc : MachineCode L hd he m) : ReactCode L m := ⟨mc.instances, mc.on, mc.entry⟩

/-- What a step builds of a machine besides its handlers, each from its types alone: checked once per service. -/
structure MachineChecks (L : Layout) (m : MachineV T d e) where
  keyEq : DefOf (eqFn L T m.key)
  order : Defined (need (lacks T m.key) (ordOf? L T m.key))
  nil : DefOf (listOf L T (.dsl .request [e]) [])
  init : Tm (L.sort m.state)
  context : Defined (Found.of L T (Ty.machineContext d m.key m.state))
  timerContext : Defined (Found.of L T (Ty.timerContext d m.key m.state))

/-- The machine's initial state, built. -/
def MachineV.initT (L : Layout) (m : MachineV T d e) : EncM (Tm (L.sort m.state)) := do
  ((← needB (.unencodable (.slots m.state)) (embedT (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial))) : B _)

/-- Each of the machine's checks, or the gap of each that fails. -/
def MachineChecks.of (L : Layout) (m : MachineV T d e) : B (Except (List EncodeGaps) (MachineChecks L m)) := do
  let r ← bothAll (bothAll (bothAll (bothAll (bothAll (singleB (eqFn L T m.key))
      (pure (Defined.of (need (lacks T m.key) (ordOf? L T m.key)))))
      (singleB (listOf L T (.dsl .request [e]) [])))
      (singleB (MachineV.initT L m)))
      (pure (Defined.of (Found.of L T (Ty.machineContext d m.key m.state)))))
      (pure (Defined.of (Found.of L T (Ty.timerContext d m.key m.state))))
  pure ((fun (((((k, o), n), i), c), t) => ⟨k, o, n, i, c, t⟩) <$> r)

end

section
variable {d e : Ty} {L : Layout}
open TermTable

/-- What a machine's reaction handlers built in `X` mean: its `instances`, `on` and `entry`. -/
def ReactCode.Ok (X : TermTable) {m : MachineV T d e} (rc : ReactCode L m) : Prop :=
  rc.instances.Ok X m.instances.toClosure ∧ rc.on.Ok X m.on.toClosure ∧ rc.entry.Ok X m.entry.toClosure

theorem ReactCode.Ok.le {X X' : TermTable} {m : MachineV T d e} {rc : ReactCode L m} (h : rc.Ok X) (hle : X.Le X') :
    rc.Ok X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩

/-- What a machine's timer handler built in `X` means: its timers' `due`, or that it has no timers. -/
def TimerDef.Ok (X : TermTable) {m : MachineV T d e} : TimerDef L m → Prop
  | .due h => ∃ t, m.timers = some t ∧ h.Ok X t.due.toClosure
  | .none _ => m.timers = Option.none

theorem TimerDef.Ok.le {X X' : TermTable} {m : MachineV T d e} {td : TimerDef L m} (h : td.Ok X) (hle : X.Le X') :
    td.Ok X' := by
  cases td with
  | due h' => obtain ⟨t, ht, hd⟩ := h; exact ⟨t, ht, hd.le hle⟩
  | none _ => exact h

theorem TimerDef.Ok.isSome {X : TermTable} {m : MachineV T d e}
    {h : HandlerDef L [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state))} (hd : (TimerDef.due h).Ok X) :
    m.timers.isSome = true := by
  obtain ⟨t, ht, -⟩ := hd; rw [ht]; rfl

theorem TimerDef.Ok.due {X : TermTable} {m : MachineV T d e}
    {h : HandlerDef L [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state))} (hd : (TimerDef.due h).Ok X) :
    h.Ok X (m.timers.get hd.isSome).due.toClosure := by
  obtain ⟨t, ht, h⟩ := id hd
  rw [Option.get_of_eq_some _ ht]; exact h

theorem timerDefine_made (m : MachineV T d e) (st : TermTable) :
    MadeOk st ((m.timerDefine L).run st) fun X td => td.Ok X := by
  unfold MachineV.timerDefine
  split
  · rename_i t ht
    exact MadeOk.map (f := TimerDef.due) (P := fun X td => td.Ok X)
      ((t.due.toClosure.define_made _ rfl st).mono fun X h _ hd => ⟨t, ht, hd⟩)
  · rename_i ht
    exact MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun F st1 h1 _ =>
      MadeOk.pure fun _ _ => ht

/-- What a machine's handlers built in `X` mean: its reaction handlers', its timer's, and its invariants'. -/
def MachineCode.Ok (X : TermTable) {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    (mc : MachineCode L hd he m) : Prop :=
  mc.react.Ok X ∧ mc.timer.Ok X ∧
    RulesCode.Ok X m.invariants mc.invariants.1 ∧ mc.invariants.2.Valid X ∧
    ∀ M, (X.Holds M mc.invariants.2 ↔ RuleV.fits L.count m.invariants)

theorem MachineCode.Ok.le {X X' : TermTable} {hd : d.termCoded = true} {he : e.termCoded = true}
    {m : MachineV T d e} {mc : MachineCode L hd he m} (h : mc.Ok X) (hle : X.Le X') : mc.Ok X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.1.le hle, fun M => by
    rw [Holds.le hle (h.2.2.2.1).1]; exact h.2.2.2.2 M⟩

theorem MachineCode.of_made (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e)
    (st : TermTable) : MadeAll st (MachineCode.of L hd he m st) fun X mc => mc.Ok X := by
  simp only [MachineCode.of]
  refine MadeAll.map ((MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll
    (MadeAll.singleB (m.instances.toClosure.define_made _ rfl st))
    fun st' _ => MadeAll.singleB (m.on.toClosure.define_made _ rfl st'))
    fun st' _ => MadeAll.singleB (m.entry.toClosure.define_made _ rfl st'))
    fun st' _ => MadeAll.singleB (timerDefine_made m st'))
    fun st' _ => MadeAll.singleB (RuleV.codes_made rfl m.invariants st')).mono fun X a _ h => ?_)
  exact ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩

end

structure MachineEnv (L : Layout) {d e : Ty} (m : MachineV T d e) where
  table : FoundColl L T m.table [m.key, m.state]
  next : Found L (Ty.next m.state)
  instances : FoundColl L T (.bag m.key) [m.key]
  hslots : instances.n ≤ table.n
  stateDefault : FoundDefault L T m.state
  keyDefault : FoundDefault L T m.key
  timerOption : Found L (Ty.option (Ty.timer m.state))
  timer : Found L (Ty.timer m.state)
  keyTuple : Found L (.tuple [m.key])
  requests : FoundColl L T (.list (.dsl .request [e])) [.dsl .request [e]]
  key : m.key.termCoded = true
  data : d.termCoded = true
  event : e.termCoded = true
  code : MachineCode L data event m
  checks : MachineChecks L m

def MachineEnv.of (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e)
    (hk : m.key.termCoded = true) (code : MachineCode L hd he m) (checks : MachineChecks L m) :
    EncM (MachineEnv L m) := do
  let table ← FoundColl.of L T m.table [m.key, m.state]
  let next ← Found.of L T (Ty.next m.state)
  let instances ← FoundColl.of L T (.bag m.key) [m.key]
  let stateDefault ← FoundDefault.of L T m.state
  let keyDefault ← FoundDefault.of L T m.key
  let timerOption ← Found.of L T (Ty.option (Ty.timer m.state))
  let timer ← Found.of L T (Ty.timer m.state)
  let keyTuple ← Found.of L T (.tuple [m.key])
  let requests ← FoundColl.of L T (.list (.dsl .request [e])) [.dsl .request [e]]
  if hslots : instances.n ≤ table.n then
    pure ⟨table, next, instances, hslots, stateDefault, keyDefault, timerOption, timer, keyTuple, requests, hk, hd, he,
      code, checks⟩
  else gap (.layout (.instanceSlots m.table))

section
variable {d e : Ty} {L : Layout}
open TermTable

/-- Whether a machine's reaction handlers fit. -/
def ReactCode.fitsIn {m : MachineV T d e} {rc : ReactCode L m} {X0 : TermTable} (h : rc.Ok X0) {t : TermTable}
    (h0 : X0.Le t) : Grown t (TmIn · .bool) :=
  (G.andT ⟨rc.on.fits.id, h.2.1.1.2.1.le h0⟩ ⟨rc.entry.fits.id, h.2.2.1.2.1.le h0⟩).bind fun h1 a =>
  G.andT ⟨rc.instances.fits.id, h.1.1.2.1.le (h0.trans h1)⟩ a

theorem ReactCode.fitsIn_keeps {m : MachineV T d e} {rc : ReactCode L m} {X0 : TermTable} (h : rc.Ok X0)
    {t : TermTable} (h0 : X0.Le t) : (ReactCode.fitsIn h h0).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔
      (m.instances.fits L.count).1 ∧ (m.on.fits L.count).1 ∧ (m.entry.fits L.count).1) := by
  refine Grown.Keeps.bind (G.andT_holds _ _) fun h1 a ha => (G.andT_holds _ _).mono fun X hX hc M => ?_
  have l := (Grown.le _).trans hX
  have hl := h0.trans (h1.trans l)
  rw [hc M, ha X l M]
  exact and_congr ((h.1.le hl).2 M).1 (and_congr ((h.2.1.le hl).2 M).1 ((h.2.2.le hl).2 M).1)

/-- What a machine's checks built in `X` mean: its key's equality, the empty request list, and its initial state. -/
def MachineChecks.Ok (X : TermTable) {m : MachineV T d e} (mc : MachineChecks L m) : Prop :=
  (∀ M, EqOk T M L X m.key mc.keyEq) ∧ mc.nil.1.Valid X ∧
    (∀ M, Smt.Rel (T := T) M L X (.list (.dsl .request [e])) [] mc.nil.1) ∧ mc.init.Valid X ∧
    ∀ M, RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (X.den M mc.init.id)

theorem MachineChecks.Ok.le {X X' : TermTable} {m : MachineV T d e} {mc : MachineChecks L m} (h : mc.Ok X)
    (hle : X.Le X') : mc.Ok X' :=
  ⟨fun M => (h.1 M).le hle, h.2.1.le hle, fun M => (h.2.2.1 M).le hle, h.2.2.2.1.le hle, fun M => by
    rw [den_le hle M h.2.2.2.1.1]; exact h.2.2.2.2 M⟩

/-- The machine's key equality. -/
def MachineChecks.eqIn {X : TermTable} {m : MachineV T d e} {mc : MachineChecks L m} (h : mc.Ok X) : EqIn (L.sort m.key) X :=
  Smt.eqIn h.1

theorem MachineChecks.order_ok {m : MachineV T d e} (mc : MachineChecks L m) : OrdOk T L m.key mc.order.1 :=
  ordOf_keeps L m.key _ (need_ok.1 mc.order.2)

/-- Whether the key `a` is below the key `b`. -/
def MachineChecks.keyLt {m : MachineV T d e} (mc : MachineChecks L m) {t : TermTable} (a b : TmIn t (L.sort m.key)) :
    Grown t (TmIn · .bool) :=
  (mc.order.1 t a b).bind fun _ r => .pure r.1

theorem MachineChecks.keyLt_keeps {m : MachineV T d e} (mc : MachineChecks L m) {t : TermTable}
    (a b : TmIn t (L.sort m.key)) : (mc.keyLt a b).Keeps fun X r => ∀ M (x y : m.key.den0 T),
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree x) (X.den M a.id) →
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree y) (X.den M b.id) →
      X.den M r.id = .bool (Ty.cmp m.key x y == .lt) :=
  .bind (mc.order_ok t a b) fun _ _ hr X hX M x y hx hy => (hr X hX M m.key_isStructureFree x y hx hy).1

theorem initT_made (m : MachineV T d e) (st : TermTable) :
    MadeOk st ((MachineV.initT L m).run st) fun X x => x.Valid X ∧
      ∀ M, RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (X.den M x.id) := by
  simp only [MachineV.initT]
  refine MadeOk.bind (MadeOk.needB (P := fun _ b => embedT (T := T) L m.state
    (Ty.up _ m.state_isStructureFree m.initial) = some b) fun b hb _ _ => hb) fun b st1 h1 hb => ?_
  obtain ⟨w, hw, hmade⟩ := embedT_made (st := st1) (hb _ (Le.refl _))
  exact MadeOk.ofB (hmade.mono fun X x _ hx => ⟨hx.1, fun M => by rw [hx.2 M]; exact embed_rel _ _ _ hw⟩)

theorem MachineChecks.of_made (m : MachineV T d e) (st : TermTable) :
    MadeAll st (MachineChecks.of L m st) fun X mc => mc.Ok X := by
  simp only [MachineChecks.of]
  refine MadeAll.map ((MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll
    (MadeAll.singleB (MadeOk.forall_models fun M => eqFn_made (M := M) m.key st))
    fun st' _ => MadeAll.pure (P := fun _ _ => True) fun _ _ _ _ => trivial)
    fun st' _ => MadeAll.singleB (MadeOk.forall_models fun M => listOf_made (M := M) (t := .dsl .request [e])
      (items := []) (st := st') fun _ h => (nomatch h)))
    fun st' _ => MadeAll.singleB (initT_made m st'))
    fun st' _ => MadeAll.pure (P := fun _ _ => True) fun _ _ _ _ => trivial)
    fun st' _ => MadeAll.pure (P := fun _ _ => True) fun _ _ _ _ => trivial).mono fun X a _ h => ?_)
  obtain ⟨⟨⟨⟨⟨hk, -⟩, hn⟩, hi⟩, -⟩, -⟩ := h
  exact ⟨fun M => (hk M).2, (hn SolverModel.arbitrary).1, fun M => (hn M).2.2.1 [] trivial
    ((hn M).2.2.2.2 (Nat.zero_le _)), hi.1, hi.2⟩

/-- What a machine's once-built values mean in `X`: its handlers', its checks', and its defaults built there. -/
def MachineEnv.Ok (X : TermTable) {m : MachineV T d e} (me : MachineEnv L m) : Prop :=
  me.code.Ok X ∧ me.checks.Ok X ∧ me.stateDefault.term.Valid X ∧ me.keyDefault.term.Valid X

theorem FoundDefault.of_made (t : Ty) (st : TermTable) :
    MadeOk st ((FoundDefault.of L T t).run st) fun X x => x.term.Valid X := by
  simp only [FoundDefault.of]
  exact MadeOk.bind (MadeOk.needO fun b hb => defaultT_made t b hb st) fun x _ _ hx => MadeOk.pure hx

theorem MachineEnv.of_made (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e)
    (hk : m.key.termCoded = true) {code : MachineCode L hd he m} {checks : MachineChecks L m} {X0 : TermTable}
    (hc : code.Ok X0) (hch : checks.Ok X0) {st : TermTable} (hX : X0.Le st) :
    MadeOk st ((MachineEnv.of L hd he m hk code checks).run st) fun X me => me.Ok X := by
  simp only [MachineEnv.of]
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun _ st1 h1 _ => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun _ st2 h2 _ => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun _ st3 h3 _ => ?_
  refine MadeOk.bind (FoundDefault.of_made m.state st3) fun sd st4 h4 hsd => ?_
  refine MadeOk.bind (FoundDefault.of_made m.key st4) fun kd st5 h5 hkd => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun _ st6 h6 _ => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun _ st7 h7 _ => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun _ st8 h8 _ => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun _ st9 h9 _ => ?_
  split
  · exact MadeOk.pure fun X hX => ⟨hc.le (by le_chain), hch.le (by le_chain), hsd X (by le_chain), hkd X (by le_chain)⟩
  · exact MadeOk.throw

end

section
variable (L : Layout) {d e : Ty}

structure StartSlot (L : Layout) {d e : Ty} (m : MachineV T d e) where
  flag : Tm .bool
  key : Tm (L.sort m.key)
  requests : Tm (L.sort (.list (.dsl .request [e])))

def StartSlot.slot {L : Layout} {d e : Ty} {m : MachineV T d e} (s : StartSlot L m) :
    Slot [L.sort m.key, L.sort (.list (.dsl .request [e]))] :=
  (s.flag, s.key, s.requests, ())

structure ReactOut (L : Layout) (m : MachineV T d e) where
  table : Tm (L.sort m.table)
  starts : List (StartSlot L m)

/-- A reaction's out lines are in `X`. -/
def ReactOut.Valid {L : Layout} {m : MachineV T d e} (X : TermTable) (o : ReactOut L m) : Prop :=
  o.table.Valid X ∧ SlotsValid X (o.starts.map StartSlot.slot)

instance {L : Layout} {m : MachineV T d e} : Stays (α := ReactOut L m) ReactOut.Valid :=
  ⟨fun h hle => ⟨h.1.le hle, h.2.le hle⟩⟩

open Classical in
/-- Whether `a`'s key is at most `b`'s in the model: the order built in a table after `X`, then read. -/
noncomputable def keyLEIn {s : SmtSort} (X : TermTable) (M : SolverModel) (order : OrdT s) (a b : InstanceCheck s) : Bool :=
  if h : a.key.Valid X ∧ b.key.Valid X then
    let r := order X ⟨a.key.id, h.1⟩ ⟨b.key.id, h.2⟩
    (r.tab.den M r.val.2.id).toBool
  else false

noncomputable def instBroken (X : TermTable) (M : SolverModel) (checks : InstanceChecks) : List String :=
  ((checks.slots.filter fun c => (X.den M c.occupied.id).toBool).mergeSort (keyLEIn X M checks.order)).flatMap
    (brokenIn X M ·.rules)

end

end Tazuna.Smt
