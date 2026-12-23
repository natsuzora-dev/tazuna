import Tazuna.Smt.Admit
import Tazuna.Smt.Order
import Tazuna.Smt.HandlerCall
import Tazuna.Smt.Errors

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir BuildE

structure InstanceCheck (s : SmtSort) where
  occupied : Tm .bool
  key : Tm s
  rules : List (String × Tm .bool)

/-- An instance's checks are in `X`. -/
structure InstanceCheck.Valid {s : SmtSort} (X : TermTable) (c : InstanceCheck s) : Prop where
  occupied : c.occupied.Valid X
  key : c.key.Valid X
  rules : ∀ q ∈ c.rules, q.2.Valid X

instance {s : SmtSort} : Stays (α := InstanceCheck s) InstanceCheck.Valid :=
  ⟨fun h hle => ⟨h.occupied.le hle, h.key.le hle, fun q hq => (h.rules q hq).le hle⟩⟩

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

/-- The machine's handlers, each defined once: what a step reads of their code. -/
structure MachineCode (L : Layout) (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) where
  instances : HandlerDef L [d] (.bag m.key)
  on : HandlerDef L [Ty.machineContext d m.key m.state, e] (Ty.next m.state)
  entry : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))
  timer : TimerDef L m
  invariants : RulesCode L (Ty.machineContext d m.key m.state) × Tm .bool

/-- The handlers a machine reacts to an event with: its `instances`, `on` and `entry`. -/
def MachineCode.react {L : Layout} {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    (mc : MachineCode L hd he m) : ReactCode L m := ⟨mc.instances, mc.on, mc.entry⟩

/-- What a step builds of a machine besides its handlers, each from its types alone: checked once per service. -/
structure MachineChecks (L : Layout) (m : MachineV T d e) where
  keyEq : EqT (L.sort m.key)
  order : Defined (need (lacks T m.key) (ordOf? L T m.key))
  nil : Tm (L.sort (.list (.dsl .request [e])))
  init : Tm (L.sort m.state)
  context : Defined (Found.of L T (Ty.machineContext d m.key m.state))
  timerContext : Defined (Found.of L T (Ty.timerContext d m.key m.state))

end

section
variable {d e : Ty} {L : Layout}
open TermTable

/-- What a machine's reaction handlers built in `X` mean: its `instances`, `on` and `entry`. -/
structure ReactCode.Ok (X : TermTable) {m : MachineV T d e} (rc : ReactCode L m) : Prop where
  instances : rc.instances.Ok X m.instances.toClosure
  on : rc.on.Ok X m.on.toClosure
  entry : rc.entry.Ok X m.entry.toClosure

theorem ReactCode.Ok.le {X X' : TermTable} {m : MachineV T d e} {rc : ReactCode L m} (h : rc.Ok X) (hle : X.Le X') :
    rc.Ok X' :=
  ⟨h.instances.le hle, h.on.le hle, h.entry.le hle⟩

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

instance {m : MachineV T d e} : Stays fun X (td : TimerDef L m) => td.Ok X := ⟨.le⟩

def _root_.Tazuna.Ir.MachineV.timerDefine {t : TermTable} (gs : GlobalTable L T t) (m : MachineV T d e) :
    BuildE t (In fun X (td : TimerDef L m) => td.Ok X) :=
  match h : m.timers with
  | some x => bindE (x.due.define gs rfl rfl) fun _ d => .pure (.ok ⟨.due d.val, x, h, d.valid⟩)
  | none => look (Found.of L T (Ty.option (Ty.timer m.state))) fun F _ => .pure (.ok ⟨.none F, h⟩)

/-- What a machine's handlers built in `X` mean: its reaction handlers', its timer's, and its invariants'. -/
structure MachineCode.Ok (X : TermTable) {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    (mc : MachineCode L hd he m) : Prop where
  react : mc.react.Ok X
  timer : mc.timer.Ok X
  invariants : RulesCode.Ok X m.invariants mc.invariants.1
  fits : Decides (RuleV.fits L.count m.invariants) X mc.invariants.2

theorem MachineCode.Ok.le {X X' : TermTable} {hd : d.termCoded = true} {he : e.termCoded = true}
    {m : MachineV T d e} {mc : MachineCode L hd he m} (h : mc.Ok X) (hle : X.Le X') : mc.Ok X' :=
  ⟨h.react.le hle, h.timer.le hle, h.invariants.le hle, h.fits.le hle⟩

instance {m : MachineV T d e} {hd : d.termCoded = true} {he : e.termCoded = true} : Stays fun X (mc : MachineCode L hd he m) => mc.Ok X := ⟨.le⟩

/-- Each of the machine's handlers defined, or the gap of each one whose body has no terms. -/
def MachineCode.of {t : TermTable} (gs : GlobalTable L T t) (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) :
    Report t (In fun X (mc : MachineCode L hd he m) => mc.Ok X) :=
  ((((Report.one (m.instances.define gs (instances_termCoded hd) rfl)).both fun h => .one (m.on.define (gs.lift h) (on_termCoded m he) rfl)).both
    fun h => .one (m.entry.define (gs.lift h) rfl rfl)).both fun h => .one (m.timerDefine (gs.lift h))).both
        (fun h => .one (RuleV.codes (gs.lift h) rfl m.invariants))
  |>.map (fun ((((i, o), x), t), r) => ⟨i, o, x, t, r⟩) fun h => ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩, h.1.2, h.2.1, h.2.2⟩

end

structure MachineEnv (L : Layout) {d e : Ty} (m : MachineV T d e) where
  table : FoundColl L T m.table [m.key, m.state]
  next : Found L (Ty.next m.state)
  instances : FoundColl L T (.bag m.key) [m.key]
  hslots : instances.n ≤ table.n
  stateDefault : FoundDefault L m.state
  keyDefault : FoundDefault L m.key
  timerOption : Found L (Ty.option (Ty.timer m.state))
  timer : Found L (Ty.timer m.state)
  keyTuple : Found L (.tuple [m.key])
  requests : FoundColl L T (.list (.dsl .request [e])) [.dsl .request [e]]
  key : m.key.termCoded = true
  data : d.termCoded = true
  event : e.termCoded = true
  code : MachineCode L data event m
  checks : MachineChecks L m

section
variable {d e : Ty} {L : Layout}
open TermTable

/-- Whether a machine's reaction handlers fit. -/
def ReactCode.fitsIn {m : MachineV T d e} {rc : ReactCode L m} {X0 : TermTable} (h : rc.Ok X0) {t : TermTable}
    (h0 : X0.Le t) : Build t (TmIn · .bool) :=
  (G.andT ⟨rc.on.fits.id, h.on.built.fits.le h0⟩ ⟨rc.entry.fits.id, h.entry.built.fits.le h0⟩).bind fun h1 a =>
  G.andT ⟨rc.instances.fits.id, h.instances.built.fits.le (by le_chain)⟩ a

theorem ReactCode.fitsIn_keeps {m : MachineV T d e} {rc : ReactCode L m} {X0 : TermTable} (h : rc.Ok X0)
    {t : TermTable} (h0 : X0.Le t) : (ReactCode.fitsIn h h0).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔
      (m.instances.fits L.count).1 ∧ (m.on.fits L.count).1 ∧ (m.entry.fits L.count).1) := by
  refine Build.Keeps.bind (G.andT_holds _ _) fun h1 a ha => (G.andT_holds _ _).mono fun X hX hc M => ?_
  have l := (Build.le _).trans hX
  have hl := h0.trans (h1.trans l)
  rw [hc M, ha X l M]
  exact and_congr ((h.instances.le hl).means M).1 (and_congr ((h.on.le hl).means M).1 ((h.entry.le hl).means M).1)

structure TermOf {T : Ir.Signatures} (L : Layout) (a : Ty) (x : a.den T) (X : TermTable) (k : Tm (L.sort a)) : Prop where
  valid : k.Valid X
  means : ∀ M, RelV L a x (X.den M k.id)

theorem TermOf.stays {T : Ir.Signatures} {a : Ty} {x : a.den T} : Stays (TermOf L a x) :=
  ⟨fun h hle => ⟨h.valid.le hle, fun M => by rw [den_le hle M h.valid.1]; exact h.means M⟩⟩

instance {T : Ir.Signatures} {a : Ty} : Stays (TermOf (T := T) L (.list a) []) := TermOf.stays

instance {T : Ir.Signatures} {a : Ty} {x : a.den T} : Stays (TermOf L a x) := TermOf.stays

/-- What a machine's checks built in `X` mean: its key's equality, the empty request list, and its initial state. -/
structure MachineChecks.Ok (X : TermTable) {m : MachineV T d e} (mc : MachineChecks L m) : Prop where
  keyEq : mc.keyEq.ok X ∧ ∀ M, EqMeans (T := T) M L m.key mc.keyEq
  nil : TermOf (T := T) L (.list (.dsl .request [e])) [] X mc.nil
  init : TermOf L m.state (Ty.up _ m.state_isStructureFree m.initial) X mc.init

theorem MachineChecks.Ok.le {X X' : TermTable} {m : MachineV T d e} {mc : MachineChecks L m} (h : mc.Ok X)
    (hle : X.Le X') : mc.Ok X' :=
  ⟨⟨mc.keyEq.keep h.keyEq.1 hle, h.keyEq.2⟩, TermOf.stays.le h.nil hle, TermOf.stays.le h.init hle⟩

/-- The machine's key equality. -/
def MachineChecks.eqIn {X : TermTable} {m : MachineV T d e} {mc : MachineChecks L m} (h : mc.Ok X) : EqIn (L.sort m.key) X :=
  ⟨mc.keyEq, h.keyEq.1⟩

theorem MachineChecks.order_ok {m : MachineV T d e} (mc : MachineChecks L m) : OrdOk T L m.key mc.order.1 :=
  ordOf_keeps L m.key _ (need_ok.1 mc.order.2)

/-- Whether the key `a` is below the key `b`. -/
def MachineChecks.keyLt {m : MachineV T d e} (mc : MachineChecks L m) {t : TermTable} (a b : TmIn t (L.sort m.key)) :
    Build t (TmIn · .bool) :=
  (mc.order.1 t a b).bind fun _ r => .pure r.1

theorem MachineChecks.keyLt_keeps {m : MachineV T d e} (mc : MachineChecks L m) {t : TermTable}
    (a b : TmIn t (L.sort m.key)) : (mc.keyLt a b).Keeps fun X r => ∀ M (x y : m.key.den0 T),
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree x) (X.den M a.id) →
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree y) (X.den M b.id) →
      X.den M r.id = .bool (Ty.cmp m.key x y == .lt) :=
  .bind (mc.order_ok t a b) fun _ _ hr X hX M x y hx hy => (hr X hX M m.key_isStructureFree x y hx hy).1

/-- The type's equality with what it means. -/
def eqOf (L : Layout) (T : Signatures) (a : Ty) {t : TermTable} :
    BuildE t (In fun X (eq : EqT (L.sort a)) => eq.ok X ∧ ∀ M, EqMeans (T := T) M L a eq) :=
  sure (bindE (G.eqFn L T a) fun _ eq => .pure (.ok eq.val)) (.bind (KeepsOk.forall fun M => G.eqFn_keeps (M := M) a) fun _ eq h X hX _ e => by
    cases e; exact ⟨eq.val.keep eq.valid hX, fun M => (h _ (.refl _) M).2⟩)

/-- The empty list of a type's values. -/
def nilOf (L : Layout) (T : Signatures) (a : Ty) {t : TermTable} :
    BuildE t (In (TermOf (T := T) L (.list a) [])) :=
  sure (bindE (G.listOf L T a ⟨[], fun _ h => nomatch h⟩) fun _ r => .pure (.ok r.1.tm))
    (.bind (KeepsOk.forall fun M => G.listOf_keeps (M := M) _) fun _ r h X hX _ e => by
      cases e; exact ⟨r.1.valid.le hX, fun M => (h X hX M).1 [] trivial ((h X hX M).2.2 (Nat.zero_le _))⟩)

/-- The machine's initial state. -/
def MachineV.initT (L : Layout) (m : MachineV T d e) {t : TermTable} : BuildE t (In (TermOf (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial))) :=
  bindE (orGap (.unencodable (.slots m.state)) (embedT (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial))) fun _ x =>
    .pure (.ok ⟨x.1.tm, x.1.valid, x.2⟩)

instance {a : Ty} : Stays fun X (eq : EqT (L.sort a)) => eq.ok X ∧ ∀ M, EqMeans (T := T) M L a eq :=
  ⟨fun h hle => ⟨Fn.keep _ h.1 hle, h.2⟩⟩

/-- Each of the machine's checks, or the gap of each that fails. -/
def MachineChecks.of (L : Layout) (m : MachineV T d e) {t : TermTable} : Report t (In fun X (mc : MachineChecks L m) => mc.Ok X) :=
  (((((Report.one (eqOf L T m.key)).both fun _ => .check (Defined.of (need (lacks T m.key) (ordOf? L T m.key)))).both
    fun _ => .one (nilOf L T (.dsl .request [e]))).both fun _ => .one (MachineV.initT L m)).both
    fun _ => .check (Defined.of (Found.of L T (Ty.machineContext d m.key m.state)))).both
    (fun _ => .check (Defined.of (Found.of L T (Ty.timerContext d m.key m.state))))
  |>.map (fun (((((k, o), n), i), c), t) => ⟨k, o, n, i, c, t⟩) fun h => ⟨h.1.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

/-- What a machine's once-built values mean in `X`: its handlers', its checks', and its defaults built there. -/
structure MachineEnv.Ok (X : TermTable) {m : MachineV T d e} (me : MachineEnv L m) : Prop where
  code : me.code.Ok X
  checks : me.checks.Ok X
  stateDefault : me.stateDefault.term.Valid X
  keyDefault : me.keyDefault.term.Valid X

/-- A machine's once-built values from its definitions and checks, or the first gap. -/
def MachineEnv.of (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) (hk : m.key.termCoded = true) {t : TermTable}
    (code : In (fun X (mc : MachineCode L hd he m) => mc.Ok X) t) (checks : In (fun X (mc : MachineChecks L m) => mc.Ok X) t) :
    BuildE t (In fun X (me : MachineEnv L m) => me.Ok X) :=
  look (FoundColl.of L T m.table [m.key, m.state]) fun table _ =>
  look (Found.of L T (Ty.next m.state)) fun next _ =>
  look (FoundColl.of L T (.bag m.key) [m.key]) fun instances _ =>
  bindE (FoundDefault.of L T m.state) fun h1 stateDefault =>
  bindE (FoundDefault.of L T m.key) fun h2 keyDefault =>
  look (Found.of L T (Ty.option (Ty.timer m.state))) fun timerOption _ =>
  look (Found.of L T (Ty.timer m.state)) fun timer _ =>
  look (Found.of L T (.tuple [m.key])) fun keyTuple _ =>
  look (FoundColl.of L T (.list (.dsl .request [e])) [.dsl .request [e]]) fun requests _ =>
  if hslots : instances.n ≤ table.n then
    .pure (.ok ⟨⟨table, next, instances, hslots, stateDefault.val, keyDefault.val, timerOption, timer, keyTuple, requests, hk, hd, he,
      code.val, checks.val⟩, code.valid.le (by le_chain), checks.valid.le (by le_chain), stateDefault.valid.le h2, keyDefault.valid⟩)
  else .pure (.error (EncodeGap.layout (.instanceSlots m.table)))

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
structure ReactOut.Valid {L : Layout} {m : MachineV T d e} (X : TermTable) (o : ReactOut L m) : Prop where
  table : o.table.Valid X
  starts : AllIn (SlotOf StartSlot.slot) X o.starts

instance {L : Layout} {m : MachineV T d e} : Stays (α := ReactOut L m) ReactOut.Valid :=
  ⟨fun h hle => ⟨h.table.le hle, h.starts.le hle⟩⟩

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
