import Tazuna.Smt.Admit
import Tazuna.Smt.Order
import Tazuna.Smt.EncodeExact
import Tazuna.Smt.RuleCode
import Tazuna.Smt.Memo

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure InstanceCheck (s : SmtSort) where
  occupied : Term .bool
  key : Term s
  rules : List (String × Term .bool)

structure InstanceChecks where
  {s : SmtSort}
  order : Term s → Term s → Term .bool × Term .bool
  slots : List (InstanceCheck s)

structure InstanceSlot (L : Layout) {d e : Ty} (m : MachineV T d e) where
  flag : Term .bool
  key : Term (L.sort m.key)
  entry : Term (L.sort m.state)

def InstanceSlot.slot {L : Layout} {d e : Ty} {m : MachineV T d e} (s : InstanceSlot L m) : Slot [L.sort m.key, L.sort m.state] :=
  (s.flag, s.key, s.entry, ())

def instSlotsOf (L : Layout) {d e : Ty} (m : MachineV T d e) (dx dt n : Nat) (s : Term (.dt dx)) : List (InstanceSlot L m) :=
  (slotsOf dx dt n [L.sort m.key, L.sort m.state] s).map fun (f, k, x, ()) => ⟨f, k, x⟩

theorem instSlotsOf_slot (L : Layout) {d e : Ty} (m : MachineV T d e) (dx dt n : Nat) (s : Term (.dt dx)) :
    (instSlotsOf L m dx dt n s).map InstanceSlot.slot = slotsOf dx dt n [L.sort m.key, L.sort m.state] s := by
  simp only [instSlotsOf, List.map_map]
  exact List.map_id'' (fun _ => rfl) _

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
    Except EncodeGaps (ReactCode L m × Term .bool) := do
  let i ← m.instances.define L (instances_termCoded hd) rfl
  let o ← m.on.define L (on_termCoded m he) rfl
  let x ← m.entry.define L rfl rfl
  pure (⟨i, o, x⟩, andT i.fits (andT o.fits x.fits))

/-- A machine's timer handler: its timers' `due`, or, with no timers, the constant that no timer is due. -/
inductive TimerDef (L : Layout) (m : MachineV T d e) where
  | due (d : HandlerDef L [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state)))
  | none (F : Found L (Ty.option (Ty.timer m.state)))

def TimerDef.call {L : Layout} {m : MachineV T d e} :
    TimerDef L m → Codes L [Ty.timerContext d m.key m.state] → Code L (Ty.option (Ty.timer m.state)) × Term .bool
  | .due t, xs => t.call xs
  | .none F, _ => (F.term (.ctor F.d 1 []), tt)

def TimerDef.fits {L : Layout} {m : MachineV T d e} : TimerDef L m → Term .bool
  | .due t => t.fits
  | .none _ => tt

def TimerDef.code {L : Layout} {m : MachineV T d e} (t : TimerDef L m) :
    Code L (Ty.fn [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state))) :=
  fun xs => .ok (t.call xs)

def TimerDef.callOpen {L : Layout} {m : MachineV T d e} :
    TimerDef L m → Codes L [Ty.timerContext d m.key m.state] → Code L (Ty.option (Ty.timer m.state)) × Term .bool
  | .due t, xs => t.callOpen xs
  | .none F, _ => (F.term (.ctor F.d 1 []), tt)

theorem TimerDef.callOpen_denote {L : Layout} {m : MachineV T d e} {M : SolverModel} (t : TimerDef L m)
    (xs : Codes L [Ty.timerContext d m.key m.state]) {h : (Ty.option (Ty.timer m.state)).termCoded = true} :
    (Code.sorted _ (t.callOpen xs).1 h).denote M = (Code.sorted _ (t.call xs).1 h).denote M := by
  cases t with
  | due t => exact t.callOpen_denote xs
  | none F => rfl

theorem TimerDef.callOpen_fits {L : Layout} {m : MachineV T d e} (t : TimerDef L m)
    (xs : Codes L [Ty.timerContext d m.key m.state]) : (t.callOpen xs).2 = (t.call xs).2 := by
  cases t <;> rfl

def _root_.Tazuna.Ir.MachineV.timerDefine (L : Layout) (m : MachineV T d e) : Except EncodeGaps (TimerDef L m) :=
  match m.timers with
  | some t => .due <$> t.due.define L rfl rfl
  | none => .none <$> Found.of L T (Ty.option (Ty.timer m.state))

/-- The machine's handlers, each defined once: what a step reads of their code. -/
structure MachineCode (L : Layout) (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) where
  instances : Defined (m.instances.define L (instances_termCoded hd) rfl)
  on : Defined (m.on.define L (on_termCoded m he) rfl)
  entry : Defined (m.entry.define L rfl rfl)
  timer : Defined (m.timerDefine L)
  invariants : Defined (RuleV.codes L rfl m.invariants)

/-- Each of the machine's handlers defined, or the gap of each one whose body has no terms. -/
def MachineCode.of (L : Layout) (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) :
    Except (List EncodeGaps) (MachineCode L hd he m) :=
  (fun ((((i, o), x), t), r) => ⟨i, o, x, t, r⟩) <$>
    both (both (both (both (Defined.of (m.instances.define L (instances_termCoded hd) rfl))
      (Defined.of (m.on.define L (on_termCoded m he) rfl))) (Defined.of (m.entry.define L rfl rfl)))
      (Defined.of (m.timerDefine L))) (Defined.of (RuleV.codes L rfl m.invariants))

/-- The handlers a machine reacts to an event with: its `instances`, `on` and `entry`. -/
def MachineCode.react {L : Layout} {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    (mc : MachineCode L hd he m) : ReactCode L m × Term .bool :=
  (⟨mc.instances.1, mc.on.1, mc.entry.1⟩, andT mc.instances.1.fits (andT mc.on.1.fits mc.entry.1.fits))

/-- What a step builds of a machine besides its handlers, each from its types alone: checked once per service. -/
structure MachineChecks (L : Layout) (m : MachineV T d e) where
  keyEq : Defined (eqFn L T m.key)
  order : Defined (need (lacks T m.key) (ordOf? L T m.key))
  nil : Defined (listOf L T (.dsl .request [e]) [])
  init : Defined (need (.unencodable (.slots m.state)) (embedT (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial)))
  context : Defined (Found.of L T (Ty.machineContext d m.key m.state))
  timerContext : Defined (Found.of L T (Ty.timerContext d m.key m.state))

/-- Each of the machine's checks, or the gap of each that fails. -/
def MachineChecks.of (L : Layout) (m : MachineV T d e) : Except (List EncodeGaps) (MachineChecks L m) :=
  (fun (((((k, o), n), i), c), t) => ⟨k, o, n, i, c, t⟩) <$>
    both (both (both (both (both (Defined.of (eqFn L T m.key)) (Defined.of (need (lacks T m.key) (ordOf? L T m.key))))
      (Defined.of (listOf L T (.dsl .request [e]) [])))
      (Defined.of (need (.unencodable (.slots m.state)) (embedT (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial)))))
      (Defined.of (Found.of L T (Ty.machineContext d m.key m.state))))
      (Defined.of (Found.of L T (Ty.timerContext d m.key m.state)))

theorem MachineCode.react_eq {L : Layout} {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    (mc : MachineCode L hd he m) : ReactCode.of L hd he m = .ok mc.react := by
  rw [ReactCode.of, mc.instances.2, mc.on.2, mc.entry.2]; rfl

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
    Except EncodeGaps (MachineEnv L m) := do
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
  else .error (EncodeGap.layout (.instanceSlots m.table))

section
variable (L : Layout) {d e : Ty}

def instContextT (m : MachineV T d e) (F : Found L (Ty.machineContext d m.key m.state)) (key : Term (L.sort m.key))
    (state : Term (L.sort m.state)) (data : Term (L.sort d)) (now : Term .int) : Code L (Ty.machineContext d m.key m.state) :=
  F.term (.ctor F.d 0 [⟨_, data⟩, ⟨_, key⟩, ⟨_, state⟩, ⟨_, now⟩])

def timerContextT (m : MachineV T d e) (F : Found L (Ty.timerContext d m.key m.state)) (key : Term (L.sort m.key))
    (state : Term (L.sort m.state)) (data : Term (L.sort d)) : Code L (Ty.timerContext d m.key m.state) :=
  F.term (.ctor F.d 0 [⟨_, data⟩, ⟨_, key⟩, ⟨_, state⟩])

def instCheckAt (m : MachineV T d e) (F : Found L (Ty.machineContext d m.key m.state))
    (inv : RulesCode L (Ty.machineContext d m.key m.state)) (data : Term (L.sort d)) (now : Term .int) :
    InstanceSlot L m → InstanceCheck (L.sort m.key) × Term .bool
  | ⟨f, key, entry⟩ =>
    let (rs, c) := inv.apply (instContextT L m F key entry data now)
    (⟨f, key, rs⟩, .ite f c tt)

def encodeInstInvariants (m : MachineV T d e) (me : MachineEnv L m)
    (inv : RulesCode L (Ty.machineContext d m.key m.state)) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) (now : Term .int) :
    InstanceChecks × Term .bool :=
  let checks := (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl).map
    (instCheckAt L m me.checks.context.1 inv data now)
  (⟨me.checks.order.1, checks.map (·.1)⟩, allT (checks.map (·.2)))

/-- For each slot of `prev`, whether it is occupied by `x`. -/
def prevEqs {s : SmtSort} (eq : EqT s) (prev : List (Slot [s])) (x : Term s) : List (Term .bool) :=
  prev.map fun (f', x', ()) => Term.and f' (eq x' x)

def firstSlots {s : SmtSort} (eq : EqT s) : List (Slot [s]) → List (Slot [s]) → List (Term .bool)
  | _, [] => []
  | prev, (f, x, ()) :: rest =>
    Term.share (.and f (allT ((prevEqs eq prev x).map .not))) :: firstSlots eq (prev ++ [(f, x, ())]) rest

def hitAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (kt : Term (L.sort m.key)) :
    InstanceSlot L m → Term .bool × Term .bool × Term (L.sort m.state)
  | ⟨g, key, entry⟩ => (g, eq key kt, entry)

def reactAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (F : Found L (Ty.machineContext d m.key m.state))
    (rc : ReactCode L m) (N : Found L (Ty.next m.state))
    (So : List (InstanceSlot L m)) (init dflt : Term (L.sort m.state))
    (nilT : Term (L.sort (.list (.dsl .request [e])))) (data : Term (L.sort d)) (now : Term .int) (evc : Code L e) :
    Slot [L.sort m.key] × Term .bool → (InstanceSlot L m × Term (L.sort (.list (.dsl .request [e])))) × Term .bool
  | ((f, key, ()), first) =>
    let hits := So.map (hitAt L m eq key)
    let found := anyT (hits.map fun (g, h, _) => .and g h)
    let old := Term.pickT dflt hits
    let (o, c1) := rc.on.callOpen (instContextT L m F key old data now, evc, ())
    let (g, nx) := Term.caseK (s := L.sort m.state) N.d 1 0 (N.view o)
    let g := Term.share g
    let st := Term.ite found (.ite g nx old) init
    let entered := Term.or (.not found) g
    let (x, c2) := rc.entry.callOpen (instContextT L m F key st data now, ())
    ((⟨first, key, st⟩, Term.share (.ite entered x nilT)),
      Term.ite f (andT (.ite found c1 tt) (.ite entered c2 tt)) tt)

structure StartSlot (L : Layout) {d e : Ty} (m : MachineV T d e) where
  flag : Term .bool
  key : Term (L.sort m.key)
  requests : Term (L.sort (.list (.dsl .request [e])))

def StartSlot.slot {L : Layout} {d e : Ty} {m : MachineV T d e} (s : StartSlot L m) :
    Slot [L.sort m.key, L.sort (.list (.dsl .request [e]))] :=
  (s.flag, s.key, s.requests, ())

structure ReactOut (L : Layout) (m : MachineV T d e) where
  table : Term (L.sort m.table)
  starts : List (StartSlot L m)

def encodeReact (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) (me : MachineEnv L m)
    (rc : ReactCode L m) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) (now : Term .int) (ev : Term (L.sort e)) :
    ReactOut L m × Term .bool :=
  let nilT := me.checks.nil.1.1
  let dcd := Code.ofSorted d data hd
  let evc := Code.ofSorted e ev he
  let (bag, c0) := rc.instances.callOpen (dcd, ())
  let SB := knownSlotsAll (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bag
  let So := instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl
  let firsts := firstSlots me.checks.keyEq.1 [] SB
  let slots := (SB.zip firsts).map (reactAt L m me.checks.keyEq.1 me.checks.context.1 rc me.next So me.checks.init.1
    me.stateDefault.term nilT data now evc)
  let pad := List.replicate (me.table.n - me.instances.n) (⟨.bool false, me.keyDefault.term, me.stateDefault.term⟩ : InstanceSlot ..)
  (⟨(slotsTerm (L.dtOf m.table) me.table.dt ((slots.map (·.1.1) ++ pad).map InstanceSlot.slot)),
      slots.map fun ((sl, x), _) => ⟨sl.flag, sl.key, x⟩⟩,
    andT c0 (allT (slots.map (·.2))))

def keyLEIn {s : SmtSort} (M : SolverModel) (order : Term s → Term s → Term .bool × Term .bool) (a b : InstanceCheck s) : Bool :=
  ((order a.key b.key).2.denote M).toBool

def instBroken (M : SolverModel) (checks : InstanceChecks) : List String :=
  ((checks.slots.filter fun c => (c.occupied.denote M).toBool).mergeSort (keyLEIn M checks.order)).flatMap
    (brokenIn M ·.rules)

end

end Tazuna.Smt
