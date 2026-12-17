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
    Except EncodeGap (ReactCode L m × Term .bool) := do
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

def _root_.Tazuna.Ir.MachineV.timerDefine (L : Layout) (m : MachineV T d e) : Except EncodeGap (TimerDef L m) :=
  match m.timers with
  | some t => .due <$> t.due.define L rfl rfl
  | none => .none <$> Found.of L T (Ty.option (Ty.timer m.state))

def _root_.Tazuna.Ir.MachineV.timerCode (L : Layout) (m : MachineV T d e) :
    Enc (Code L (Ty.fn [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state)))) :=
  match m.timers with
  | some t => t.due.code L
  | none => do
    let F ← Found.of L T (Ty.option (Ty.timer m.state))
    pure (fun _ => pure (F.term (.ctor F.d 1 []), tt), tt)

/-- The machine's handlers, each defined once: what a step reads of their code. -/
structure MachineCode (L : Layout) (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) where
  instances : Memo (m.instances.define L (instances_termCoded hd) rfl)
  on : Memo (m.on.define L (on_termCoded m he) rfl)
  entry : Memo (m.entry.define L rfl rfl)
  timer : Memo (m.timerDefine L)
  invariants : Memo (RuleV.codes L rfl m.invariants)

def MachineCode.of (L : Layout) (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e) :
    MachineCode L hd he m :=
  ⟨.of _, .of _, .of _, .of _, .of _⟩

/-- The handlers a machine reacts to an event with: its kept `instances`, `on` and `entry`. -/
def MachineCode.react {L : Layout} {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    (mc : MachineCode L hd he m) : Except EncodeGap (ReactCode L m × Term .bool) := do
  let i ← mc.instances.1
  let o ← mc.on.1
  let x ← mc.entry.1
  pure (⟨i, o, x⟩, andT i.fits (andT o.fits x.fits))

theorem MachineCode.react_eq {L : Layout} {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    (mc : MachineCode L hd he m) : mc.react = ReactCode.of L hd he m := by
  rw [MachineCode.react, mc.instances.2, mc.on.2, mc.entry.2]; rfl

/-- The gap of each of the machine's handlers whose body has no terms. -/
def MachineCode.failures {L : Layout} {hd : d.termCoded = true} {he : e.termCoded = true} {m : MachineV T d e}
    (mc : MachineCode L hd he m) : List EncodeGap :=
  gapOf mc.instances.1 ++ gapOf mc.on.1 ++ gapOf mc.entry.1 ++ gapOf mc.timer.1 ++ gapOf mc.invariants.1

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

def MachineEnv.of (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true) (m : MachineV T d e)
    (hk : m.key.termCoded = true) :
    Except EncodeGap (MachineEnv L m) := do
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
      MachineCode.of L hd he m⟩
  else .error (.layout (.instanceSlots m.table))

section
variable (L : Layout) {d e : Ty}

def instContextT (m : MachineV T d e) (key : Term (L.sort m.key)) (state : Term (L.sort m.state)) (data : Term (L.sort d)) (now : Term .int) :
    Except EncodeGap (Code L (Ty.machineContext d m.key m.state)) :=
  ctorOf L T (Ty.machineContext d m.key m.state) 0 [⟨_, data⟩, ⟨_, key⟩, ⟨_, state⟩, ⟨_, now⟩]

def timerContextT (m : MachineV T d e) (key : Term (L.sort m.key)) (state : Term (L.sort m.state)) (data : Term (L.sort d)) :
    Except EncodeGap (Code L (Ty.timerContext d m.key m.state)) :=
  ctorOf L T (Ty.timerContext d m.key m.state) 0 [⟨_, data⟩, ⟨_, key⟩, ⟨_, state⟩]

def instCheckAt (m : MachineV T d e) (inv : RulesCode L (Ty.machineContext d m.key m.state))
    (data : Term (L.sort d)) (now : Term .int) : InstanceSlot L m → Except EncodeGap (InstanceCheck (L.sort m.key) × Term .bool)
  | ⟨f, key, entry⟩ => do
    let cx ← instContextT L m key entry data now
    let (rs, c) := inv.apply cx
    pure (⟨f, key, rs⟩, .ite f c tt)

def encodeInstInvariants (m : MachineV T d e) (me : MachineEnv L m)
    (inv : RulesCode L (Ty.machineContext d m.key m.state)) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) (now : Term .int) :
    Except EncodeGap (InstanceChecks × Term .bool) := do
  let checks ← (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl).mapM
    (instCheckAt L m inv data now)
  let order ← need (lacks T m.key) (ordOf? L T m.key)
  pure (⟨order, checks.map (·.1)⟩, allT (checks.map (·.2)))

def firstSlots (T : TypeTable) (t : Ty) (ht : t.termCoded = true) :
    List (Slot [L.sort t]) → List (Slot [L.sort t]) → Except EncodeGap (List (Term .bool))
  | _, [] => pure []
  | prev, (f, x, ()) :: rest => do
    let k := Code.ofSorted t x ht
    let eqs ← prev.mapM fun (f', x', ()) => do
      pure (Term.and f' (← eqCode L T t (Code.ofSorted t x' ht) k))
    pure (Term.share (.and f (allT (eqs.map .not))) :: (← firstSlots T t ht (prev ++ [(f, x, ())]) rest))

def hitAt (m : MachineV T d e) (hk : m.key.termCoded = true) (kc : Code L m.key) :
    InstanceSlot L m → Except EncodeGap (Term .bool × Term .bool × Term (L.sort m.state))
  | ⟨g, key, entry⟩ => do
    pure (g, ← eqCode L T m.key (Code.ofSorted m.key key hk) kc, entry)

def reactAt (m : MachineV T d e) (hk : m.key.termCoded = true) (rc : ReactCode L m) (N : Found L (Ty.next m.state))
    (So : List (InstanceSlot L m)) (init dflt : Term (L.sort m.state))
    (nilT : Term (L.sort (.list (.dsl .request [e])))) (data : Term (L.sort d)) (now : Term .int) (evc : Code L e) :
    Slot [L.sort m.key] × Term .bool →
      Except EncodeGap ((InstanceSlot L m × Term (L.sort (.list (.dsl .request [e])))) × Term .bool)
  | ((f, key, ()), first) => do
    let kc := Code.ofSorted m.key key hk
    let hits ← So.mapM (hitAt L m hk kc)
    let found := anyT (hits.map fun (g, h, _) => .and g h)
    let old := Term.pickT dflt hits
    let octx ← instContextT L m key old data now
    let (o, c1) := rc.on.call (octx, evc, ())
    let ot := N.view o
    let st := Term.ite found (.ite (.is N.d 1 ot) (.sel N.d 1 0 ot) old) init
    let nctx ← instContextT L m key st data now
    let entered := Term.or (.not found) (.is N.d 1 ot)
    let (x, c2) := rc.entry.call (nctx, ())
    pure ((⟨first, key, st⟩, Term.share (.ite entered x nilT)),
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
    Except EncodeGap (ReactOut L m × Term .bool) := do
  let (nilT, _) ← listOf L T (.dsl .request [e]) []
  let dcd := Code.ofSorted d data hd
  let evc := Code.ofSorted e ev he
  let (bag, c0) := rc.instances.call (dcd, ())
  let SB := slotsOf (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bag
  let So := instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl
  let init ← need (.unencodable (.slots m.state)) (embedT (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial))
  let firsts ← firstSlots L T m.key me.key [] SB
  let slots ← (SB.zip firsts).mapM (reactAt L m me.key rc me.next So init me.stateDefault.term nilT data now evc)
  let pad := List.replicate (me.table.n - me.instances.n) (⟨.bool false, me.keyDefault.term, me.stateDefault.term⟩ : InstanceSlot ..)
  pure (⟨(slotsTerm (L.dtOf m.table) me.table.dt ((slots.map (·.1.1) ++ pad).map InstanceSlot.slot)),
      slots.map fun ((sl, x), _) => ⟨sl.flag, sl.key, x⟩⟩,
    andT c0 (allT (slots.map (·.2))))

def keyLEIn {s : SmtSort} (M : SolverModel) (order : Term s → Term s → Term .bool × Term .bool) (a b : InstanceCheck s) : Bool :=
  ((order a.key b.key).2.denote M).toBool

def instBroken (M : SolverModel) (checks : InstanceChecks) : List String :=
  ((checks.slots.filter fun c => (c.occupied.denote M).toBool).mergeSort (keyLEIn M checks.order)).flatMap
    (brokenIn M ·.rules)

end

end Tazuna.Smt
