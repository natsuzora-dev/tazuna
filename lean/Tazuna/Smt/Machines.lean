import Tazuna.Smt.Admit
import Tazuna.Smt.Order
import Tazuna.Smt.EncodeExact

/-! The step encoding of machine instances. A machine's instances are one table from key to entry
(`MachineV.table`), whose slots have no order, while the step visits instances in the canonical order of their keys.
So each slot is encoded alone, and where the step's order shows in the outcome, as the name of the first broken
invariant, it is read from the model by sorting the occupied slots with the order terms (`ordOf?`), which denote the
canonical order. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- One slot of a machine's instance table as the invariant check reads it: whether it holds an instance, the key's
term, and the name and holds terms of the instance's invariants. -/
structure InstCheck (s : SmtSort) where
  occupied : TTerm .bool
  key : TTerm s
  rules : List (String × TTerm .bool)

/-- A machine's invariant checks: its key type's order terms, by which the model's occupied slots are sorted into the
order the step checks instances in, and each slot's check. -/
structure InstChecks where
  {s : SmtSort}
  order : TTerm s → TTerm s → TTerm .bool × TTerm .bool
  slots : List (InstCheck s)

/-- One slot of machine `m`'s instance table in the layout `L`: whether it holds an instance, the instance's key and
its entry. -/
structure InstSlot (L : Layout) {r e : Ty} (m : MachineV r e) where
  flag : TTerm .bool
  key : TTerm (L.sort m.key)
  entry : TTerm (L.sort m.state)

/-- An instance slot as a slot with the key and the entry as items. -/
def InstSlot.slot {L : Layout} {r e : Ty} {m : MachineV r e} (s : InstSlot L m) : Slot [L.sort m.key, L.sort m.state] :=
  (s.flag, s.key, s.entry, ())

/-- The `n` slots of the instance table `s`, as `slotsOf` reads them. -/
def instSlotsOf (L : Layout) {r e : Ty} (m : MachineV r e) (d dt n : Nat) (s : TTerm (.dt d)) : List (InstSlot L m) :=
  (slotsOf d dt n [L.sort m.key, L.sort m.state] s).map fun (f, k, x, ()) => ⟨f, k, x⟩

theorem instSlotsOf_slot (L : Layout) {r e : Ty} (m : MachineV r e) (d dt n : Nat) (s : TTerm (.dt d)) :
    (instSlotsOf L m d dt n s).map InstSlot.slot = slotsOf d dt n [L.sort m.key, L.sort m.state] s := by
  simp only [instSlotsOf, List.map_map]
  exact List.map_id'' (fun _ => rfl) _

/-- What a machine's encodings read from the layout, looked up once: its instance table, its `next` result, its
instances bag (no more slots than the table), the values free slots hold of its state and key, its timer option and
timer, its key's tuple, its effect list, and that terms code its key. -/
structure MachineEnv (L : Layout) {r e : Ty} (m : MachineV r e) where
  table : FoundColl L m.table [m.key, m.state]
  next : Found L (Ty.next m.state)
  instances : FoundColl L (.bag m.key) [m.key]
  hslots : instances.n ≤ table.n
  stateDefault : FoundDefault L m.state
  keyDefault : FoundDefault L m.key
  timerOption : Found L (Ty.option (Ty.timer m.state))
  timer : Found L (Ty.timer m.state)
  keyTuple : Found L (.tuple [m.key])
  effects : FoundColl L (.list (.dsl .effect [e])) [.dsl .effect [e]]
  key : m.key.termCoded = true

/-- The machine's environment in the layout. -/
def MachineEnv.of (L : Layout) {r e : Ty} (m : MachineV r e) (hk : m.key.termCoded = true) :
    Except EncodeGap (MachineEnv L m) := do
  let table ← FoundColl.of L m.table [m.key, m.state]
  let next ← Found.of L (Ty.next m.state)
  let instances ← FoundColl.of L (.bag m.key) [m.key]
  let stateDefault ← FoundDefault.of L m.state
  let keyDefault ← FoundDefault.of L m.key
  let timerOption ← Found.of L (Ty.option (Ty.timer m.state))
  let timer ← Found.of L (Ty.timer m.state)
  let keyTuple ← Found.of L (.tuple [m.key])
  let effects ← FoundColl.of L (.list (.dsl .effect [e])) [.dsl .effect [e]]
  if hslots : instances.n ≤ table.n then
    pure ⟨table, next, instances, hslots, stateDefault, keyDefault, timerOption, timer, keyTuple, effects, hk⟩
  else .error (.layout (.instanceSlots m.table))

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- The context a machine's functions see of the instance with these terms. -/
def instContextT (m : MachineV r e) (key : TTerm (L.sort m.key)) (state : TTerm (L.sort m.state)) (records : TTerm (L.sort r)) (now : TTerm .int) :
    Except EncodeGap (Code L (Ty.machineContext r m.key m.state)) :=
  ctorOf L (Ty.machineContext r m.key m.state) 0 [⟨_, records⟩, ⟨_, key⟩, ⟨_, state⟩, ⟨_, now⟩]

/-- The context `due` sees of the instance with these terms: no time. -/
def timerContextT (m : MachineV r e) (key : TTerm (L.sort m.key)) (state : TTerm (L.sort m.state)) (records : TTerm (L.sort r)) :
    Except EncodeGap (Code L (Ty.timerContext r m.key m.state)) :=
  ctorOf L (Ty.timerContext r m.key m.state) 0 [⟨_, records⟩, ⟨_, key⟩, ⟨_, state⟩]

/-- The invariant check of one slot of an instance table, and its condition, which asks for the invariants'
condition only where the slot holds an instance. -/
def instCheckAt (R : RulesD L) (m : MachineV r e) (inv : Code L (Ty.fn [Ty.machineContext r m.key m.state] Ty.rules))
    (records : TTerm (L.sort r)) (now : TTerm .int) : InstSlot L m → Except EncodeGap (InstCheck (L.sort m.key) × TTerm .bool)
  | ⟨f, key, entry⟩ => do
    let cx ← instContextT L m key entry records now
    let (rs, c) ← inv (cx, ())
    pure (⟨f, key, ← ruleTerms L R rs⟩, .ite f c tt)

/-- The invariant check of each slot of the instance table `tbl` with the key type's order, and their condition.
A gap when the key type has no order terms. -/
def encodeInstInvariants (R : RulesD L) (m : MachineV r e) (me : MachineEnv L m)
    (inv : Code L (Ty.fn [Ty.machineContext r m.key m.state] Ty.rules)) (tbl : TTerm (L.sort m.table)) (records : TTerm (L.sort r)) (now : TTerm .int) :
    Except EncodeGap (InstChecks × TTerm .bool) := do
  let checks ← (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl).mapM
    (instCheckAt L R m inv records now)
  let order ← need (lacks m.key) (ordOf? L T m.key)
  pure (⟨order, checks.map (·.1)⟩, allT (checks.map (·.2)))

variable {L} in
/-- The codes of the functions a machine's reaction to an event reads. -/
structure ReactCode (L : Layout) (m : MachineV r e) where
  instances : Code L (Ty.fn [r] (.bag m.key))
  on : Code L (Ty.fn [Ty.machineContext r m.key m.state, e] (Ty.next m.state))
  effect : Code L (Ty.fn [Ty.machineContext r m.key m.state] (.list (.dsl .effect [e])))

/-- A machine's reaction codes, from the sources it keeps, with their condition. -/
def ReactCode.of (m : MachineV r e) : Except EncodeGap (ReactCode L m × TTerm .bool) := do
  let (i, c1) ← m.instances.code L
  let (o, c2) ← m.on.code L
  let (x, c3) ← m.effect.code L
  pure (⟨i, o, x⟩, andT c1 (andT c2 c3))

/-- The terms of `n` slots, each `(f, [k])` with the flag `f` and that no earlier occupied slot holds an equal item:
the slots that hold the first occurrence of their item. -/
def firstSlots (t : Ty) (ht : t.termCoded = true) :
    List (Slot [L.sort t]) → List (Slot [L.sort t]) → Except EncodeGap (List (TTerm .bool))
  | _, [] => pure []
  | prev, (f, x, ()) :: rest => do
    let k := Code.ofSorted t x ht
    let eqs ← prev.mapM fun (f', x', ()) => do
      pure (TTerm.and f' (← eqCode L t (Code.ofSorted t x' ht) k))
    pure (TTerm.share (.and f (allT (eqs.map .not))) :: (← firstSlots t ht (prev ++ [(f, x, ())]) rest))

/-- Whether an old table slot holds the key `kc`: its flag, the equality term, and its entry. -/
def hitAt (m : MachineV r e) (hk : m.key.termCoded = true) (kc : Code L m.key) :
    InstSlot L m → Except EncodeGap (TTerm .bool × TTerm .bool × TTerm (L.sort m.state))
  | ⟨g, key, entry⟩ => do
    pure (g, ← eqCode L m.key (Code.ofSorted m.key key hk) kc, entry)

/-- The new table's slot for one slot of the instances bag, the effects it starts, and its condition: flagged by
`first`, it holds the key and the state of the instance after the event. The effects are the `effect` code's list
where the instance enters a state (it starts, or `on` gives Enter), else `nilT`, the empty list. -/
def reactAt (m : MachineV r e) (hk : m.key.termCoded = true) (rc : ReactCode L m) (N : Found L (Ty.next m.state))
    (So : List (InstSlot L m)) (init dflt : TTerm (L.sort m.state))
    (nilT : TTerm (L.sort (.list (.dsl .effect [e])))) (records : TTerm (L.sort r)) (now : TTerm .int) (evc : Code L e) :
    Slot [L.sort m.key] × TTerm .bool →
      Except EncodeGap ((InstSlot L m × TTerm (L.sort (.list (.dsl .effect [e])))) × TTerm .bool)
  | ((f, key, ()), first) => do
    let kc := Code.ofSorted m.key key hk
    let hits ← So.mapM (hitAt L m hk kc)
    let found := anyT (hits.map fun (g, h, _) => .and g h)
    let old := TTerm.pickT dflt hits
    let octx ← instContextT L m key old records now
    let (o, c1) ← rc.on (octx, evc, ())
    let ot := N.view o
    let st := TTerm.ite found (.ite (.is N.d 1 ot) (.sel N.d 1 0 ot) old) init
    let nctx ← instContextT L m key st records now
    let entered := TTerm.or (.not found) (.is N.d 1 ot)
    let (x, c2) ← rc.effect (nctx, ())
    pure ((⟨first, key, st⟩, TTerm.share (.ite entered x nilT)),
      TTerm.ite f (andT (.ite found c1 tt) (.ite entered c2 tt)) tt)

/-- A slot of the keys machine `m`'s instances start effects at: whether it holds an instance, its key, and the list
of effects the instance starts. -/
structure StartSlot (L : Layout) {r e : Ty} (m : MachineV r e) where
  flag : TTerm .bool
  key : TTerm (L.sort m.key)
  effects : TTerm (L.sort (.list (.dsl .effect [e])))

/-- A start slot as a slot with the key and the effect list as items. -/
def StartSlot.slot {L : Layout} {r e : Ty} {m : MachineV r e} (s : StartSlot L m) :
    Slot [L.sort m.key, L.sort (.list (.dsl .effect [e]))] :=
  (s.flag, s.key, s.effects, ())

/-- What a machine's reaction encodes: the new instance table, and per slot of the instances bag its start slot. -/
structure ReactOut (L : Layout) (m : MachineV r e) where
  table : TTerm (L.sort m.table)
  starts : List (StartSlot L m)

/-- The new instance table of a machine after an event, the effects it starts, and its condition, from the instance
table `tbl`, the records after the event, the time and the event. One slot per slot of the bag `instances` returns:
occupied where the slot holds the first occurrence of a key; the instance with that key, if any, reacts with `on` (a
state it enters starts its effect), else one starts at `initial`. The bag has at most the
table's slots, else the encoding has a gap. -/
def encodeReact (hr : r.termCoded = true) (he : e.termCoded = true) (m : MachineV r e) (me : MachineEnv L m)
    (rc : ReactCode L m) (tbl : TTerm (L.sort m.table)) (records : TTerm (L.sort r)) (now : TTerm .int) (ev : TTerm (L.sort e)) :
    Except EncodeGap (ReactOut L m × TTerm .bool) := do
  let (nilT, _) ← listOf L (.dsl .effect [e]) []
  let rcd := Code.ofSorted r records hr
  let evc := Code.ofSorted e ev he
  let (bag, c0) ← rc.instances (rcd, ())
  let SB := slotsOf (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bag
  let So := instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl
  let init ← need (.unencodable (.slots m.state)) ((embedV L m.state (Ty.up _ m.state_data m.initial)).map Val.term)
  let firsts ← firstSlots L m.key me.key [] SB
  let slots ← (SB.zip firsts).mapM (reactAt L m me.key rc me.next So ⟨init⟩ me.stateDefault.term nilT records now evc)
  let pad := List.replicate (me.table.n - me.instances.n) (⟨.bool false, me.keyDefault.term, me.stateDefault.term⟩ : InstSlot ..)
  pure (⟨(slotsTerm (L.dtOf m.table) me.table.dt ((slots.map (·.1.1) ++ pad).map InstSlot.slot)),
      slots.map fun ((sl, x), _) => ⟨sl.flag, sl.key, x⟩⟩,
    andT c0 (allT (slots.map (·.2))))

/-- Whether the key of `a` comes no later than the key of `b` in the model, by the order terms `order`. -/
def keyLEIn {s : SmtSort} (M : Model) (order : TTerm s → TTerm s → TTerm .bool × TTerm .bool) (a b : InstCheck s) : Bool :=
  ((order a.key b.key).2.raw.denote M).toBool

/-- The names of the broken invariants of the instances the model's table holds, in the canonical order of their
keys: the order the step checks them in. -/
def instBroken (M : Model) (checks : InstChecks) : List String :=
  ((checks.slots.filter fun c => (c.occupied.raw.denote M).toBool).mergeSort (keyLEIn M checks.order)).flatMap
    (brokenIn M ·.rules)

end

end Tazuna.Smt
