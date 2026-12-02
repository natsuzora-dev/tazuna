import Tazuna.Smt.Admit
import Tazuna.Smt.Order

/-! The step encoding of machine instances. A machine's instances are one table from key to entry
(`MachineV.table`), whose slots have no order, while the step visits instances in the canonical order of their keys.
So each slot is encoded alone, and where the step's order shows in the outcome, as the name of the first broken
invariant, it is read from the model by sorting the occupied slots with the order terms (`ordOf?`), which denote the
canonical order. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- One slot of a machine's instance table as the invariant check reads it: whether it holds an instance, the key's
term, and the name and holds terms of the instance's invariants. -/
structure InstCheck where
  occupied : Term
  key : Term
  rules : List (String × Term)

/-- A machine's invariant checks: its key type's order terms, by which the model's occupied slots are sorted into the
order the step checks instances in, and each slot's check. -/
structure InstChecks where
  order : Term → Term → Term × Term
  slots : List InstCheck

/-- One slot of a machine's instance table: whether it holds an instance, the instance's key and its entry. -/
structure InstSlot where
  flag : Term
  key : Term
  entry : Term

/-- An instance slot as a slot of width two. -/
def InstSlot.slot (s : InstSlot) : Slot 2 := (s.flag, ⟨[s.key, s.entry], rfl⟩)

/-- The `n` slots of the instance table `s`, as `slotsOf` reads them. -/
def instSlotsOf (d dt n : Nat) (s : Term) : List InstSlot :=
  (List.range n).map fun i =>
    let x := Term.sel d 0 i s.share
    ⟨.sel dt 0 0 x, .sel dt 0 1 x, .sel dt 0 2 x⟩

theorem instSlotsOf_slot (d dt n : Nat) (s : Term) :
    (instSlotsOf d dt n s).map InstSlot.slot = slotsOf d dt n 2 s := by
  simp only [instSlotsOf, slotsOf, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, InstSlot.slot, Prod.mk.injEq, true_and]
  exact Subtype.ext (by simp [List.range_succ])

/-- What a machine's encodings read from the layout, looked up once: its instance table's datatype with its slot
count and its slots' datatype, its `next` result, its instances bag's (no more slots than the table), the values free
slots hold of its state and key, its timer option and timer, and its key's tuple, each with the lookup that found
it. -/
structure MachineEnv (L : Layout) {r e : Ty} (m : MachineV r e) where
  dd : Nat
  n : Nat
  dt : Nat
  hT : collD L m.table [m.key, m.state] = .ok (dd, n, dt)
  dn : Nat
  nn : Nat
  hn : L.find? (Ty.next m.state) = some (dn, nn)
  db : Nat
  nb : Nat
  dtb : Nat
  hb : collD L (.bag m.key) [m.key] = .ok (db, nb, dtb)
  hslots : nb ≤ n
  sdflt : Term
  hsdflt : defaultT L m.state = some sdflt
  kdflt : Term
  hkdflt : defaultT L m.key = some kdflt
  dto : Nat
  nto : Nat
  hto : L.find? (Ty.option (Ty.timer m.state)) = some (dto, nto)
  dtm : Nat
  ntm : Nat
  htm : L.find? (Ty.timer m.state) = some (dtm, ntm)
  dk : Nat
  nk : Nat
  hk : L.find? (.tuple [m.key]) = some (dk, nk)
  dL : Nat
  nL : Nat
  dtL : Nat
  hL : collD L (.list (.dsl .effect [e])) [.dsl .effect [e]] = .ok (dL, nL, dtL)

/-- The machine's environment in the layout. -/
def MachineEnv.of (L : Layout) {r e : Ty} (m : MachineV r e) : Except EncodeGap (MachineEnv L m) :=
  match hT : collD L m.table [m.key, m.state], hn : L.find? (Ty.next m.state), hb : collD L (.bag m.key) [m.key],
    hsdflt : defaultT L m.state, hkdflt : defaultT L m.key, hto : L.find? (Ty.option (Ty.timer m.state)),
    htm : L.find? (Ty.timer m.state), hk : L.find? (.tuple [m.key]),
    hL : collD L (.list (.dsl .effect [e])) [.dsl .effect [e]] with
  | .ok (dd, n, dt), some (dn, nn), .ok (db, nb, dtb), some sdflt, some kdflt, some (dto, nto), some (dtm, ntm),
    some (dk, nk), .ok (dL, nL, dtL) =>
    if hslots : nb ≤ n then
      .ok ⟨dd, n, dt, hT, dn, nn, hn, db, nb, dtb, hb, hslots, sdflt, hsdflt, kdflt, hkdflt, dto, nto, hto, dtm, ntm, htm,
        dk, nk, hk, dL, nL, dtL, hL⟩
    else .error (.layout (.instanceSlots m.table))
  | .error r, _, _, _, _, _, _, _, _ => .error r
  | _, none, _, _, _, _, _, _, _ => .error (lacks (Ty.next m.state))
  | _, _, .error r, _, _, _, _, _, _ => .error r
  | _, _, _, none, _, _, _, _, _ => .error (lacks m.state)
  | _, _, _, _, none, _, _, _, _ => .error (lacks m.key)
  | _, _, _, _, _, none, _, _, _ => .error (lacks (Ty.option (Ty.timer m.state)))
  | _, _, _, _, _, _, none, _, _ => .error (lacks (Ty.timer m.state))
  | _, _, _, _, _, _, _, none, _ => .error (lacks (.tuple [m.key]))
  | _, _, _, _, _, _, _, _, .error r => .error r

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- The context a machine's functions see of the instance with these terms. -/
def instContextT (m : MachineV r e) (key state records now : Term) : Except EncodeGap Term :=
  ctorOf L (Ty.machineContext r m.key m.state) 0 [records, key, state, now]

/-- The context `due` sees of the instance with these terms: no time. -/
def timerContextT (m : MachineV r e) (key state records : Term) : Except EncodeGap Term :=
  ctorOf L (Ty.timerContext r m.key m.state) 0 [records, key, state]

/-- The invariant check of one slot of an instance table, and its condition, which asks for the invariants'
condition only where the slot holds an instance. -/
def instCheckAt (m : MachineV r e) (inv : Code (Ty.fn [Ty.machineContext r m.key m.state] Ty.rules))
    (records now : Term) : InstSlot → Except EncodeGap (InstCheck × Term)
  | ⟨f, key, entry⟩ => do
    let ctx ← instContextT L m key entry records now
    let cx ← Code.ofDataE _ ctx
    let (rs, c) ← inv (cx, ())
    pure (⟨f, key, ← ruleTerms L rs⟩, Term.ite f c tt)

/-- The invariant check of each slot of the instance table `tbl` with the key type's order, and their condition.
ReportedGap when the key type has no order terms. -/
def encodeInstInvariants (m : MachineV r e) (me : MachineEnv L m)
    (inv : Code (Ty.fn [Ty.machineContext r m.key m.state] Ty.rules)) (tbl records now : Term) :
    Except EncodeGap (InstChecks × Term) := do
  let checks ← (instSlotsOf me.dd me.dt me.n tbl).mapM (instCheckAt L m inv records now)
  let order ← need (lacks m.key) (ordOf? L T m.key)
  pure (⟨order, checks.map (·.1)⟩, allT (checks.map (·.2)))

/-- The codes of the functions a machine's reaction to an event reads. -/
structure ReactCode (m : MachineV r e) where
  instances : Code (Ty.fn [r] (.bag m.key))
  on : Code (Ty.fn [Ty.machineContext r m.key m.state, e] (Ty.next m.state))
  effect : Code (Ty.fn [Ty.machineContext r m.key m.state] (.list (.dsl .effect [e])))

/-- A machine's reaction codes, from the sources it keeps, with their condition. -/
def ReactCode.of (m : MachineV r e) : Except EncodeGap (ReactCode m × Term) := do
  let (i, c1) ← m.instances.code L
  let (o, c2) ← m.on.code L
  let (x, c3) ← m.effect.code L
  pure (⟨i, o, x⟩, andT c1 (andT c2 c3))

/-- The terms of `n` slots, each `(f, [k])` with the flag `f` and that no earlier occupied slot holds an equal item:
the slots that hold the first occurrence of their item. -/
def firstSlots (t : Ty) : List (Slot 1) → List (Slot 1) → Except EncodeGap (List Term)
  | _, [] => pure []
  | prev, (f, xs) :: rest => do
    let k ← Code.ofDataE t xs[0]
    let eqs ← prev.mapM fun (f', xs') => do
      pure (Term.and f' (← eqCode L t (← Code.ofDataE t xs'[0]) k))
    pure (Term.share (.and f (allT (eqs.map .not))) :: (← firstSlots t (prev ++ [(f, xs)]) rest))

/-- Whether an old table slot holds the key `kc`: its flag, the equality term, and its entry. -/
def hitAt (m : MachineV r e) (kc : Code m.key) : InstSlot → Except EncodeGap (Term × Term × Term)
  | ⟨g, key, entry⟩ => do
    pure (g, ← eqCode L m.key (← Code.ofDataE m.key key) kc, entry)

/-- The new table's slot for one slot of the instances bag, the effects it starts, and its condition: flagged by
`first`, it holds the key and the state of the instance after the event. The effects are the `effect` code's list
where the instance enters a state (it starts, or `on` gives Enter), else `nilT`, the empty list. -/
def reactAt (m : MachineV r e) (rc : ReactCode m) (dn : Nat) (So : List InstSlot) (init : Term)
    (dflt nilT records now : Term) (evc : Code e) : Slot 1 × Term → Except EncodeGap ((InstSlot × Term) × Term)
  | ((f, xs), first) => do
    let key := xs[0]
    let kc ← Code.ofDataE m.key key
    let hits ← So.mapM (hitAt L m kc)
    let found := anyT (hits.map fun (g, h, _) => .and g h)
    let old := pickT dflt hits
    let octx ← Code.ofDataE _ (← instContextT L m key old records now)
    let (o, c1) ← rc.on (octx, evc, ())
    let ot ← Code.dataTermE _ o
    let st := Term.ite found (.ite (.is dn 1 ot) (.sel dn 1 0 ot) old) init
    let nctx ← Code.ofDataE _ (← instContextT L m key st records now)
    let entered := Term.or (.not found) (.is dn 1 ot)
    let (x, c2) ← rc.effect (nctx, ())
    let xt ← Code.dataTermE _ x
    pure ((⟨first, key, st⟩, Term.share (.ite entered xt nilT)),
      Term.ite f (andT (.ite found c1 tt) (.ite entered c2 tt)) tt)

/-- A slot of the keys a machine's instances start effects at: whether it holds an instance, its key, and the list
of effects the instance starts. -/
structure StartSlot where
  flag : Term
  key : Term
  effects : Term

/-- A start slot as a slot of width two: the key and the effect list. -/
def StartSlot.slot (s : StartSlot) : Slot 2 := (s.flag, ⟨[s.key, s.effects], rfl⟩)

/-- What a machine's reaction encodes: the new instance table, and per slot of the instances bag its start slot. -/
structure ReactOut where
  table : Term
  starts : List StartSlot

/-- The new instance table of a machine after an event, the effects it starts, and its condition, from the instance
table `tbl`, the records after the event, the time and the event. One slot per slot of the bag `instances` returns:
occupied where the slot holds the first occurrence of a key; the instance with that key, if any, reacts with `on` (a
state it enters starts its effect), else one starts at `initial`. The bag has at most the
table's slots, else the encoding is refused. -/
def encodeReact (m : MachineV r e) (me : MachineEnv L m) (rc : ReactCode m) (tbl records now ev : Term) :
    Except EncodeGap (ReactOut × Term) := do
  let (nilT, _) ← listOf L (.dsl .effect [e]) []
  let rcd ← Code.ofDataE r records
  let evc ← Code.ofDataE e ev
  let (bag, c0) ← rc.instances (rcd, ())
  let bagT ← Code.dataTermE _ bag
  let SB := slotsOf me.db me.dtb me.nb 1 bagT
  let So := instSlotsOf me.dd me.dt me.n tbl
  let init ← need (.unencodable (.slots m.state)) ((embedV L m.state (Ty.up _ m.state_data m.initial)).map Val.term)
  let firsts ← firstSlots L m.key [] SB
  let slots ← (SB.zip firsts).mapM (reactAt L m rc me.dn So init me.sdflt nilT records now evc)
  let pad := List.replicate (me.n - me.nb) (⟨.bool false, me.kdflt, me.sdflt⟩ : InstSlot)
  pure (⟨slotsTerm me.dd me.dt ((slots.map (·.1.1) ++ pad).map InstSlot.slot),
      slots.map fun ((sl, x), _) => ⟨sl.flag, sl.key, x⟩⟩,
    andT c0 (allT (slots.map (·.2))))

/-- Whether the key of `a` comes no later than the key of `b` in the model, by the order terms `order`. -/
def keyLEIn (M : Model) (order : Term → Term → Term × Term) (a b : InstCheck) : Bool :=
  ((order a.key b.key).2.denote M).toBool

/-- The names of the broken invariants of the instances the model's table holds, in the canonical order of their
keys: the order the step checks them in. -/
def instBroken (M : Model) (checks : InstChecks) : List String :=
  ((checks.slots.filter fun c => (c.occupied.denote M).toBool).mergeSort (keyLEIn M checks.order)).flatMap
    (brokenIn M ·.rules)

end

end Tazuna.Smt
