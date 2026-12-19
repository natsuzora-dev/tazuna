import Tazuna.Smt.Admit
import Tazuna.Smt.Order
import Tazuna.Smt.EncodeExact
import Tazuna.Smt.RuleCode
import Tazuna.Smt.Memo

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure InstanceCheck (s : SmtSort) where
  occupied : Tm .bool
  key : Tm s
  rules : List (String × Tm .bool)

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

def instSlotsOf (L : Layout) {d e : Ty} (m : MachineV T d e) (dx dt n : Nat) (s : Tm (.dt dx)) : B (List (InstanceSlot L m)) := do
  pure ((← slotsOf dx dt n [L.sort m.key, L.sort m.state] s).map fun (f, k, x, ()) => ⟨f, k, x⟩)

theorem instSlotsOf_slot (L : Layout) {d e : Ty} (m : MachineV T d e) (dx dt n : Nat) (s : Tm (.dt dx))
    (st : Interning) :
    ((instSlotsOf L m dx dt n s st).1.map InstanceSlot.slot, (instSlotsOf L m dx dt n s st).2) =
      slotsOf dx dt n [L.sort m.key, L.sort m.state] s st := by
  show (((slotsOf dx dt n _ s st).1.map _).map InstanceSlot.slot, (slotsOf dx dt n _ s st).2) = _
  rw [List.map_map]
  exact Prod.ext (List.map_id'' (fun ⟨_, _, _, ()⟩ => rfl) _) rfl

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

def ReactCode.of (L : Layout) (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) :
    EncM (ReactCode L m × Tm .bool) := do
  let i ← m.instances.define L (instances_termCoded hd) rfl
  let o ← m.on.define L (on_termCoded m he) rfl
  let x ← m.entry.define L rfl rfl
  pure (⟨i, o, x⟩, ← B.andT i.fits (← B.andT o.fits x.fits))

/-- A machine's timer handler: its timers' `due`, or, with no timers, the constant that no timer is due. -/
inductive TimerDef (L : Layout) (m : MachineV T d e) where
  | due (d : HandlerDef L [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state)))
  | none (F : Found L (Ty.option (Ty.timer m.state)))

def TimerDef.call {L : Layout} {m : MachineV T d e} :
    TimerDef L m → Codes L [Ty.timerContext d m.key m.state] → B (Code L (Ty.option (Ty.timer m.state)) × Tm .bool)
  | .due t, xs => t.call xs
  | .none F, _ => do pure (F.term (← B.ctor F.d 1 []), ← tt)

def TimerDef.fits {L : Layout} {m : MachineV T d e} : TimerDef L m → B (Tm .bool)
  | .due t => pure t.fits
  | .none _ => tt

def TimerDef.code {L : Layout} {m : MachineV T d e} (t : TimerDef L m) :
    Code L (Ty.fn [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state))) :=
  fun xs => (t.call xs : B _)

def TimerDef.callOpen {L : Layout} {m : MachineV T d e} :
    TimerDef L m → Codes L [Ty.timerContext d m.key m.state] → B (Code L (Ty.option (Ty.timer m.state)) × Tm .bool)
  | .due t, xs => t.callOpen xs
  | .none F, _ => do pure (F.term (← B.ctor F.d 1 []), ← tt)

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
    (mc : MachineCode L hd he m) : B (ReactCode L m × Tm .bool) := do
  pure (⟨mc.instances, mc.on, mc.entry⟩, ← B.andT mc.instances.fits (← B.andT mc.on.fits mc.entry.fits))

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

theorem timerDefine_made (m : MachineV T d e) (st : Interning) :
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
  ReactCode.Ok X (⟨mc.instances, mc.on, mc.entry⟩ : ReactCode L m) ∧ mc.timer.Ok X ∧
    RulesCode.Ok X m.invariants mc.invariants.1 ∧ mc.invariants.2.Valid X ∧
    ∀ M, (X.Holds M mc.invariants.2 ↔ RuleV.fits L.count m.invariants)

theorem MachineCode.Ok.le {X X' : TermTable} {hd : d.termCoded = true} {he : e.termCoded = true}
    {m : MachineV T d e} {mc : MachineCode L hd he m} (h : mc.Ok X) (hle : X.Le X') : mc.Ok X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.1.le hle, fun M => by
    rw [Holds.le hle (h.2.2.2.1).1]; exact h.2.2.2.2 M⟩

theorem MachineCode.of_made (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e)
    (st : Interning) : MadeAll st (MachineCode.of L hd he m st) fun X mc => mc.Ok X := by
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

theorem MachineCode.react_made {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    {mc : MachineCode L hd he m} {X0 : TermTable} (h : mc.Ok X0) {st : Interning} (hX : X0.Le st.tab) :
    Made st (mc.react st) fun X rc => rc.1.Ok X ∧ rc.2.Valid X ∧ ∀ M, (X.Holds M rc.2 ↔
      (m.instances.fits L.count).1 ∧ (m.on.fits L.count).1 ∧ (m.entry.fits L.count).1) := by
  have hr := h.1.le hX
  simp only [MachineCode.react]
  refine Made.bind' (B.andT_holds hr.2.1.1.2.1 hr.2.2.1.2.1) fun c1 st1 h1 hc1 => ?_
  refine Made.bind' (B.andT_holds (hr.1.1.2.1.le h1) (hc1 _ (Le.refl _)).1) fun c2 st2 h2 hc2 =>
    Made.pure' fun X hX' => ⟨h.1.le (hX.trans (h1.trans (h2.trans hX'))), (hc2 X hX').1, fun M => ?_⟩
  have l := hX.trans (h1.trans (h2.trans hX'))
  rw [(hc2 X hX').2 M, (hc1 X (h2.trans hX')).2 M, ((h.1.1.le l).2 M).1, ((h.1.2.1.le l).2 M).1,
    ((h.1.2.2.le l).2 M).1]

/-- What a machine's checks built in `X` mean: its key's equality, the empty request list, and its initial state. -/
def MachineChecks.Ok (X : TermTable) {m : MachineV T d e} (mc : MachineChecks L m) : Prop :=
  (∀ M, EqOk T M L X m.key mc.keyEq) ∧ mc.nil.1.Valid X ∧
    (∀ M, Smt.Rel (T := T) M L X (.list (.dsl .request [e])) [] mc.nil.1) ∧ mc.init.Valid X ∧
    ∀ M, RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (X.den M mc.init.id)

theorem MachineChecks.Ok.le {X X' : TermTable} {m : MachineV T d e} {mc : MachineChecks L m} (h : mc.Ok X)
    (hle : X.Le X') : mc.Ok X' :=
  ⟨fun M => (h.1 M).le hle, h.2.1.le hle, fun M => (h.2.2.1 M).le hle, h.2.2.2.1.le hle, fun M => by
    rw [den_le hle M h.2.2.2.1.1]; exact h.2.2.2.2 M⟩

theorem MachineChecks.order_ok {m : MachineV T d e} (mc : MachineChecks L m) : OrdOk T L m.key mc.order.1 :=
  ordOf_made L m.key _ (need_ok.1 mc.order.2)

theorem initT_made (m : MachineV T d e) (st : Interning) :
    MadeOk st ((MachineV.initT L m).run st) fun X x => x.Valid X ∧
      ∀ M, RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (X.den M x.id) := by
  simp only [MachineV.initT]
  refine MadeOk.bind (MadeOk.needB (P := fun _ b => embedT (T := T) L m.state
    (Ty.up _ m.state_isStructureFree m.initial) = some b) fun b hb _ _ => hb) fun b st1 h1 hb => ?_
  obtain ⟨w, hw, hmade⟩ := embedT_made (st := st1) (hb _ (Le.refl _))
  exact MadeOk.ofB (hmade.mono fun X x _ hx => ⟨hx.1, fun M => by rw [hx.2 M]; exact embed_rel _ _ _ hw⟩)

theorem MachineChecks.of_made (m : MachineV T d e) (st : Interning) :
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

theorem MachineEnv.Ok.le {X X' : TermTable} {m : MachineV T d e} {me : MachineEnv L m} (h : me.Ok X)
    (hle : X.Le X') : me.Ok X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.le hle⟩

theorem FoundDefault.of_made (t : Ty) (st : Interning) :
    MadeOk st ((FoundDefault.of L T t).run st) fun X x => x.term.Valid X := by
  simp only [FoundDefault.of]
  exact MadeOk.bind (MadeOk.needO (defaultS_made t st)) fun x _ _ hx => MadeOk.pure hx

theorem MachineEnv.of_made (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e)
    (hk : m.key.termCoded = true) {code : MachineCode L hd he m} {checks : MachineChecks L m} {X0 : TermTable}
    (hc : code.Ok X0) (hch : checks.Ok X0) {st : Interning} (hX : X0.Le st.tab) :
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

def instContextT (m : MachineV T d e) (F : Found L (Ty.machineContext d m.key m.state)) (key : Tm (L.sort m.key))
    (state : Tm (L.sort m.state)) (data : Tm (L.sort d)) (now : Tm .int) : B (Code L (Ty.machineContext d m.key m.state)) := do
  pure (F.term (← B.ctor F.d 0 [⟨_, data⟩, ⟨_, key⟩, ⟨_, state⟩, ⟨_, now⟩]))

def timerContextT (m : MachineV T d e) (F : Found L (Ty.timerContext d m.key m.state)) (key : Tm (L.sort m.key))
    (state : Tm (L.sort m.state)) (data : Tm (L.sort d)) : B (Code L (Ty.timerContext d m.key m.state)) := do
  pure (F.term (← B.ctor F.d 0 [⟨_, data⟩, ⟨_, key⟩, ⟨_, state⟩]))

def instCheckAt (m : MachineV T d e) (F : Found L (Ty.machineContext d m.key m.state))
    (inv : RulesCode L (Ty.machineContext d m.key m.state)) (data : Tm (L.sort d)) (now : Tm .int) :
    InstanceSlot L m → B (InstanceCheck (L.sort m.key) × Tm .bool)
  | ⟨f, key, entry⟩ => do
    let (rs, c) ← inv.apply (← instContextT L m F key entry data now)
    pure (⟨f, key, rs⟩, ← B.ite f c (← tt))

def encodeInstInvariants (m : MachineV T d e) (me : MachineEnv L m)
    (inv : RulesCode L (Ty.machineContext d m.key m.state)) (tbl : Tm (L.sort m.table)) (data : Tm (L.sort d)) (now : Tm .int) :
    B (InstanceChecks × Tm .bool) := do
  let checks ← (← instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl).mapM
    (instCheckAt L m me.checks.context.1 inv data now)
  pure (⟨me.checks.order.1, checks.map (·.1)⟩, ← B.allT (checks.map (·.2)))

/-- For each slot of `prev`, whether it is occupied by `x`. -/
def prevEqs {s : SmtSort} (eq : EqT s) (prev : List (Slot [s])) (x : Tm s) : B (List (Tm .bool)) :=
  prev.mapM fun (f', x', ()) => do B.and f' (← eq x' x)

def firstSlots {s : SmtSort} (eq : EqT s) : List (Slot [s]) → List (Slot [s]) → B (List (Tm .bool))
  | _, [] => pure []
  | prev, (f, x, ()) :: rest => do
    let ns ← (← prevEqs eq prev x).mapM B.not
    let a ← B.and f (← B.allT ns)
    pure (a :: (← firstSlots eq (prev ++ [(f, x, ())]) rest))

def hitAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (kt : Tm (L.sort m.key)) :
    InstanceSlot L m → B (Tm .bool × Tm .bool × Tm (L.sort m.state))
  | ⟨g, key, entry⟩ => do pure (g, ← eq key kt, entry)

def reactAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (F : Found L (Ty.machineContext d m.key m.state))
    (rc : ReactCode L m) (N : Found L (Ty.next m.state))
    (So : List (InstanceSlot L m)) (init dflt : Tm (L.sort m.state))
    (nilT : Tm (L.sort (.list (.dsl .request [e])))) (data : Tm (L.sort d)) (now : Tm .int) (evc : Code L e) :
    Slot [L.sort m.key] × Tm .bool → B ((InstanceSlot L m × Tm (L.sort (.list (.dsl .request [e])))) × Tm .bool)
  | ((f, key, ()), first) => do
    let hits ← So.mapM (hitAt L m eq key)
    let found ← B.anyT (← hits.mapM fun (g, h, _) => B.and g h)
    let old ← pickT dflt hits
    let (o, c1) ← rc.on.callOpen (← instContextT L m F key old data now, evc, ())
    let (g, nx) ← B.caseK (s := L.sort m.state) N.d 1 0 (N.view o)
    let st ← B.ite found (← B.ite g nx old) init
    let entered ← B.or (← B.not found) g
    let (x, c2) ← rc.entry.callOpen (← instContextT L m F key st data now, ())
    let t ← tt
    pure ((⟨first, key, st⟩, ← B.ite entered x nilT),
      ← B.ite f (← B.andT (← B.ite found c1 t) (← B.ite entered c2 t)) t)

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

def encodeReact (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) (me : MachineEnv L m)
    (rc : ReactCode L m) (tbl : Tm (L.sort m.table)) (data : Tm (L.sort d)) (now : Tm .int) (ev : Tm (L.sort e)) :
    B (ReactOut L m × Tm .bool) := do
  let nilT := me.checks.nil.1
  let dcd := Code.ofSorted d data hd
  let evc := Code.ofSorted e ev he
  let (bag, c0) ← rc.instances.callOpen (dcd, ())
  let SB ← knownSlotsAll (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bag
  let So ← instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl
  let firsts ← firstSlots me.checks.keyEq [] SB
  let slots ← (SB.zip firsts).mapM (reactAt L m me.checks.keyEq me.checks.context.1 rc me.next So me.checks.init
    me.stateDefault.term nilT data now evc)
  let ff ← B.lit false
  let pad := List.replicate (me.table.n - me.instances.n) (⟨ff, me.keyDefault.term, me.stateDefault.term⟩ : InstanceSlot ..)
  pure (⟨← slotsTerm (L.dtOf m.table) me.table.dt ((slots.map (·.1.1) ++ pad).map InstanceSlot.slot),
      slots.map fun ((sl, x), _) => ⟨sl.flag, sl.key, x⟩⟩,
    ← B.andT c0 (← B.allT (slots.map (·.2))))

/-- Whether `a`'s key is at most `b`'s in the model: the order built in a table after `X`, then read. -/
noncomputable def keyLEIn {s : SmtSort} (X : TermTable) (M : SolverModel) (order : OrdT s) (a b : InstanceCheck s) : Bool :=
  match order a.key b.key (Interning.on X) with
  | (p, st) => (st.tab.den M p.2.id).toBool

noncomputable def instBroken (X : TermTable) (M : SolverModel) (checks : InstanceChecks) : List String :=
  ((checks.slots.filter fun c => (X.den M c.occupied.id).toBool).mergeSort (keyLEIn X M checks.order)).flatMap
    (brokenIn X M ·.rules)

end

end Tazuna.Smt
