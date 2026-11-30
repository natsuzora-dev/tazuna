import Tazuna.Smt.Admit
import Tazuna.Smt.Order

/-! The step encoding of machine instances. A machine's instances are one table from key to entry
(`MachineV.table`), whose slots have no order, while the step visits instances in the canonical order of their keys.
So each slot is encoded alone, and where the step's order shows in the outcome, as the name of the first broken
invariant, it is read from the model by sorting the occupied slots with the order terms (`ordT`), which denote the
canonical order. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- One slot of a machine's instance table as the invariant check reads it: whether it holds an instance, the key's
term, and the name and holds terms of the instance's invariants. -/
structure InstCheck where
  occupied : Term
  key : Term
  rules : List (String × Term)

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

/-- The machine's environment in the layout. -/
def MachineEnv.of (L : Layout) {r e : Ty} (m : MachineV r e) : Except Refusal (MachineEnv L m) :=
  match hT : collD L m.table [m.key, m.state], hn : L.find? (Ty.next m.state), hb : collD L (.bag m.key) [m.key],
    hsdflt : defaultT L m.state, hkdflt : defaultT L m.key, hto : L.find? (Ty.option (Ty.timer m.state)),
    htm : L.find? (Ty.timer m.state), hk : L.find? (.tuple [m.key]) with
  | .ok (dd, n, dt), some (dn, nn), .ok (db, nb, dtb), some sdflt, some kdflt, some (dto, nto), some (dtm, ntm),
    some (dk, nk) =>
    if hslots : nb ≤ n then
      .ok ⟨dd, n, dt, hT, dn, nn, hn, db, nb, dtb, hb, hslots, sdflt, hsdflt, kdflt, hkdflt, dto, nto, hto, dtm, ntm, htm,
        dk, nk, hk⟩
    else .error (.layout (.instanceSlots m.table))
  | .error r, _, _, _, _, _, _, _ => .error r
  | _, none, _, _, _, _, _, _ => .error (lacks (Ty.next m.state))
  | _, _, .error r, _, _, _, _, _ => .error r
  | _, _, _, none, _, _, _, _ => .error (lacks m.state)
  | _, _, _, _, none, _, _, _ => .error (lacks m.key)
  | _, _, _, _, _, none, _, _ => .error (lacks (Ty.option (Ty.timer m.state)))
  | _, _, _, _, _, _, none, _ => .error (lacks (Ty.timer m.state))
  | _, _, _, _, _, _, _, none => .error (lacks (.tuple [m.key]))

section
variable (L : Layout) (T : List TypeDecl) {r e : Ty}

/-- The context a machine's functions see of the instance with these terms. -/
def instCtxT (m : MachineV r e) (key state records now : Term) : Except Refusal Term :=
  ctorOf L (Ty.machineCtx m.key m.state r) 0 [key, state, records, now]

/-- The context `timer` sees of the instance with these terms: no time. -/
def timerCtxT (m : MachineV r e) (key state records : Term) : Except Refusal Term :=
  ctorOf L (Ty.timerCtx m.key m.state r) 0 [key, state, records]

/-- The invariant check of one slot of an instance table, and its condition, which asks for the invariants'
condition only where the slot holds an instance. -/
def instCheckAt (m : MachineV r e) (inv : Code (Ty.fn [Ty.machineCtx m.key m.state r] Ty.rules))
    (records now : Term) : InstSlot → Except Refusal (InstCheck × Term)
  | ⟨f, key, entry⟩ => do
    let ctx ← instCtxT L m key entry records now
    let cx ← Code.ofDataE _ ctx
    let (rs, c) ← inv (cx, ())
    pure (⟨f, key, ← ruleTerms L rs⟩, Term.ite f c tt)

/-- The invariant check of each slot of the instance table `tbl`, and their condition. Refused when the key type has
no order terms. -/
def encodeInstInvariants (m : MachineV r e) (me : MachineEnv L m)
    (inv : Code (Ty.fn [Ty.machineCtx m.key m.state r] Ty.rules)) (tbl records now : Term) :
    Except Refusal (List InstCheck × Term) := do
  let checks ← (instSlotsOf me.dd me.dt me.n tbl).mapM (instCheckAt L m inv records now)
  let _ ← need (lacks m.key) (ordT L T m.key tt tt)
  pure (checks.map (·.1), allT (checks.map (·.2)))

/-- The codes of the functions a machine's reaction to an event reads. -/
structure ReactCode (m : MachineV r e) where
  instances : Code (Ty.fn [r] (.bag m.key))
  on : Code (Ty.fn [Ty.machineCtx m.key m.state r, e] (Ty.next m.state))
  effect : Code (Ty.fn [Ty.machineCtx m.key m.state r] (Ty.option (.dsl .effect [e])))

/-- A machine's reaction codes, from the sources it keeps, with their condition. -/
def ReactCode.of (m : MachineV r e) : Except Refusal (ReactCode m × Term) := do
  let (i, c1) ← m.instances.code L
  let (o, c2) ← m.on.code L
  let (x, c3) ← m.effect.code L
  pure (⟨i, o, x⟩, andT c1 (andT c2 c3))

/-- The terms of `n` slots, each `(f, [k])` with the flag `f` and that no earlier occupied slot holds an equal item:
the slots that hold the first occurrence of their item. -/
def firstSlots (t : Ty) : List (Slot 1) → List (Slot 1) → Except Refusal (List Term)
  | _, [] => pure []
  | prev, (f, xs) :: rest => do
    let k ← Code.ofDataE t xs[0]
    let eqs ← prev.mapM fun (f', xs') => do
      pure (Term.and f' (← eqCode L t (← Code.ofDataE t xs'[0]) k))
    pure (Term.share (.and f (allT (eqs.map .not))) :: (← firstSlots t (prev ++ [(f, xs)]) rest))

/-- Whether an old table slot holds the key `kc`: its flag, the equality term, and its entry. -/
def hitAt (m : MachineV r e) (kc : Code m.key) : InstSlot → Except Refusal (Term × Term × Term)
  | ⟨g, key, entry⟩ => do
    pure (g, ← eqCode L m.key (← Code.ofDataE m.key key) kc, entry)

/-- The new table's slot for one slot of the instances bag, the effect it starts, and its condition: flagged by
`first`, it holds the key and the state of the instance after the event. The effect is the `effect` code's option
where the instance enters a state (it starts, or `on` gives Enter), else `noneT`. -/
def reactAt (m : MachineV r e) (rc : ReactCode m) (dn : Nat) (So : List InstSlot) (init : Term)
    (dflt noneT records now : Term) (evc : Code e) : Slot 1 × Term → Except Refusal ((InstSlot × Term) × Term)
  | ((f, xs), first) => do
    let key := xs[0]
    let kc ← Code.ofDataE m.key key
    let hits ← So.mapM (hitAt L m kc)
    let found := anyT (hits.map fun (g, h, _) => .and g h)
    let old := pickT dflt hits
    let octx ← Code.ofDataE _ (← instCtxT L m key old records now)
    let (o, c1) ← rc.on (octx, evc, ())
    let ot ← Code.dataTermE _ o
    let st := Term.ite found (.ite (.is dn 1 ot) (.sel dn 1 0 ot) old) init
    let nctx ← Code.ofDataE _ (← instCtxT L m key st records now)
    let entered := Term.or (.not found) (.is dn 1 ot)
    let (x, c2) ← rc.effect (nctx, ())
    let xt ← Code.dataTermE _ x
    pure ((⟨first, key, st⟩, Term.share (.ite entered xt noneT)),
      Term.ite f (andT (.ite found c1 tt) (.ite entered c2 tt)) tt)

/-- A slot of the keys a machine's instances start effects at: whether it holds an instance, its key, and the effect
option the instance starts. -/
structure StartSlot where
  flag : Term
  key : Term
  effect : Term

/-- A start slot as a slot of width two: the key and the effect option. -/
def StartSlot.slot (s : StartSlot) : Slot 2 := (s.flag, ⟨[s.key, s.effect], rfl⟩)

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
    Except Refusal (ReactOut × Term) := do
  let (dopt, _) ← L.findE (Ty.option (.dsl .effect [e]))
  let rcd ← Code.ofDataE r records
  let evc ← Code.ofDataE e ev
  let (bag, c0) ← rc.instances (rcd, ())
  let bagT ← Code.dataTermE _ bag
  let SB := slotsOf me.db me.dtb me.nb 1 bagT
  let So := instSlotsOf me.dd me.dt me.n tbl
  let init ← need (.limit (.slots m.state)) ((embedV L m.state (Ty.up _ m.state_data m.initial)).bind Val.term?)
  let firsts ← firstSlots L m.key [] SB
  let slots ← (SB.zip firsts).mapM (reactAt L m rc me.dn So init me.sdflt (.ctor dopt 1 []) records now evc)
  let pad := List.replicate (me.n - me.nb) (⟨.bool false, me.kdflt, me.sdflt⟩ : InstSlot)
  pure (⟨slotsTerm me.dd me.dt ((slots.map (·.1.1) ++ pad).map InstSlot.slot),
      slots.map fun ((sl, x), _) => ⟨sl.flag, sl.key, x⟩⟩,
    andT c0 (allT (slots.map (·.2))))

/-- Whether the key of `a` comes no later than the key of `b` in the model, by the order terms. -/
def keyLEIn (M : Model) (t : Ty) (a b : InstCheck) : Bool :=
  match ordT L T t a.key b.key with
  | some (_, le) => (le.denote M).toBool
  | none => true

/-- The names of the broken invariants of the instances the model's table holds, in the canonical order of their
keys: the order the step checks them in. -/
def instBroken (M : Model) (t : Ty) (checks : List InstCheck) : List String :=
  ((checks.filter fun c => (c.occupied.denote M).toBool).mergeSort (keyLEIn L T M t)).flatMap (brokenIn M ·.rules)

end

end Tazuna.Smt

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {α β γ : Type}

/-- In a list with no key twice, two items whose keys are equal are the same item. -/
theorem eq_of_keysUnique {κ ν : Type} (f : κ → κ → Bool) (g : κ × ν → β) (key : β → κ) (hkey : ∀ p, key (g p) = p.1) :
    (l : List (κ × ν)) → KeysUnique f l → {a b : β} → a ∈ l.map g → b ∈ l.map g → f (key a) (key b) = true → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | p :: l, hu, a, b, ha, hb, hab => by
    unfold KeysUnique at hu
    rw [List.pairwise_cons] at hu
    simp only [List.map_cons, List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      rw [hkey, hkey] at hab
      exact absurd hab (by simp [(hu.1 q hq).1])
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      rw [hkey, hkey] at hab
      exact absurd hab (by simp [(hu.1 q hq).2])
    · exact eq_of_keysUnique f g key hkey l hu.2 ha hb hab

end

mutual
/-- Whether the order terms exist depends on the type alone, not on the compared terms. -/
theorem ordT_isSome (L : Layout) (T : List TypeDecl) : (t : Ty) → (x y x' y' : Term) → (ordT L T t x y).isSome = (ordT L T t x' y').isSome
  | .int, _, _, _, _ | .point _, _, _, _, _ | .str, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => rfl
  | .id, _, _, _, _ => by simp only [ordT]; cases L.find? .id <;> rfl
  | .tuple ts, x, y, x', y' => by
    simp only [ordT]
    cases L.find? (.tuple ts) with
    | none => rfl
    | some p => exact ordFields_isSome L T p.1 ts x y x' y' 0
  | .adt i a vs, x, y, x', y' => by
    rcases vs with _ | ⟨fs, _ | ⟨_, _⟩⟩
    · simp only [ordT]; cases L.find? (.adt i a []) <;> rfl
    · simp only [ordT]
      cases L.find? (.adt i a [fs]) with
      | none => rfl
      | some p => exact ordFields_isSome L T p.1 fs x y x' y' 0
    · simp only [ordT]; split <;> simp [Option.isSome_map]
  | .list _, _, _, _, _ | .bag _, _, _, _, _ | .table .., _, _, _, _ | .fn .., _, _, _, _ | .param _, _, _, _, _
  | .dsl .., _, _, _, _ => by simp [ordT]
theorem ordFields_isSome (L : Layout) (T : List TypeDecl) (d : Nat) : (ts : List Ty) → (x y x' y' : Term) → (j : Nat) →
    (ordFields L T d ts x y j).isSome = (ordFields L T d ts x' y' j).isSome
  | [], _, _, _, _, _ => rfl
  | t :: ts, x, y, x', y', j => by
    simp only [ordFields]
    have h1 := ordT_isSome L T t (.sel d 0 j x) (.sel d 0 j y) (.sel d 0 j x') (.sel d 0 j y')
    have h2 := ordFields_isSome L T d ts x y x' y' (j + 1)
    cases ha : ordT L T t (.sel d 0 j x) (.sel d 0 j y) <;> cases hb : ordT L T t (.sel d 0 j x') (.sel d 0 j y') <;>
      simp_all
    all_goals cases hc : ordFields L T d ts x y (j + 1) <;> cases hd : ordFields L T d ts x' y' (j + 1) <;> simp_all
end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

/-- The context of an instance, read at the level codes relate to. -/
theorem up_mctx (m : MachineV r e) (h : (Ty.machineCtx m.key m.state r).isData = true) (k : m.key.den0)
    (st : m.state.den0) (recs : r.den0) (now : Int) :
    Ty.up _ h (.inl (k, st, recs, now, ()) : (Ty.machineCtx m.key m.state r).den0) =
      Alts.inj (vs := [[m.key, m.state, r, .point .ms]]) ⟨0, by simp⟩
        (Ty.up _ m.key_data k, Ty.up _ m.state_data st, Ty.up _ m.records_data recs, now, ()) := by
  refine (Ty.up_inl 8 [m.key, m.state, r] [m.key, m.state, r, .point .ms] [] h
    (by simp [Ty.isData, Ty.isDatas, m.key_data, m.state_data, m.records_data]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  refine (Ty.up_tuple _ _ _ m.key_data (by simp [Ty.isData, Ty.isDatas, m.state_data, m.records_data]) _).trans
    (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ m.state_data (by simp [Ty.isData, Ty.isDatas, m.records_data]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ m.records_data (by simp [Ty.isData, Ty.isDatas]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ rfl rfl _)

theorem _root_.Tazuna.Ir.MachineV.inv_data (m : MachineV r e) : (Ty.fn [Ty.machineCtx m.key m.state r] Ty.rules).isData = true :=
  m.invariants.ht

theorem _root_.Tazuna.Ir.MachineV.ctx_data (m : MachineV r e) : (Ty.machineCtx m.key m.state r).isData = true := by
  have h := m.invariants.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.1.1

/-- One occupied slot's check: its key term denotes the slot's key, and its rules' names and holds terms the
instance's invariants. -/
theorem inst_check (m : MachineV r e) {inv : Code (Ty.fn [Ty.machineCtx m.key m.state r] Ty.rules)}
    (hinv : Smt.Rel M L _ (Ty.up _ m.inv_data m.invariants.fn) inv) (recs : r.den0) (tnow : Int) {records now : Term}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow)
    {f tk te : Term} {zk zv : Val} (hf : f.denote M = .bool true) (hxs : Term.denotes M [tk, te] = [zk, zv])
    (k0 : m.key.den0) (e0 : m.state.den0)
    (hk : RelV L m.key (Ty.up _ m.key_data k0) zk) (he : RelV L m.state (Ty.up _ m.state_data e0) zv)
    {c : InstCheck} {cj : Term} (hg : instCheckAt L m inv records now ⟨f, tk, te⟩ = .ok (c, cj))
    (hcj : Holds M cj) :
    c.occupied = f ∧ c.key.denote M = zk ∧
      brokenIn M c.rules = Step.broken (m.invariants.fn (.inl (k0, e0, recs, tnow, ()), ())) := by
  simp only [Term.denotes, List.cons.injEq, and_true] at hxs
  obtain ⟨htk, hte⟩ := hxs
  obtain ⟨ctx, h1, hg⟩ := bind_ok.1 hg
  obtain ⟨cx, h2, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨rs, c1⟩, h3, hg⟩ := bind_ok.1 hg
  obtain ⟨rules, h4, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  refine ⟨rfl, htk, ?_⟩
  have hc1 : Holds M c1 := by
    have := (holds_ite _ _ _).1 hcj; simpa [hf, Val.toBool] using this
  have hctx := ctorOf_rel (L := L) (M := M) (vs := [[m.key, m.state, r, .point .ms]]) ⟨0, by simp⟩ _ _ h1
    (Ty.up _ m.key_data k0, Ty.up _ m.state_data e0, Ty.up _ m.records_data recs, tnow, ())
    ⟨_, _, rfl, htk ▸ hk, _, _, rfl, hte ▸ he, _, _, rfl, hrec, _, _, rfl, hnow, rfl⟩
  rw [← up_mctx m m.ctx_data] at hctx
  have hcx : Smt.Rel M L _ (Ty.up _ m.ctx_data (.inl (k0, e0, recs, tnow, ()))) cx :=
    (rel_ofTerm (need_ok.1 h2) _).2 hctx
  have hargs : (Ty.tuple [Ty.machineCtx m.key m.state r]).isData = true := by
    simp [Ty.isData, Ty.isDatas, m.ctx_data]
  have hrels : Smt.Rels M L [Ty.machineCtx m.key m.state r]
      (Ty.up (.tuple [Ty.machineCtx m.key m.state r]) hargs (.inl (k0, e0, recs, tnow, ()), ())) (cx, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineCtx m.key m.state r]) hargs
      (.inl (k0, e0, recs, tnow, ()), ())).1 cx ∧ True
    erw [Ty.up_tuple _ _ _ m.ctx_data rfl]; exact ⟨hcx, trivial⟩
  have hrs := hinv _ _ hrels rs c1 h3 hc1
  erw [Ty.up_fn _ Ty.rules _ hargs rfl] at hrs
  exact rules_broken h4 _ hrs

theorem instCheckAt_occupied (m : MachineV r e) {inv : Code (Ty.fn [Ty.machineCtx m.key m.state r] Ty.rules)}
    {records now : Term} {sl : InstSlot} {c : InstCheck} {cj : Term}
    (hg : instCheckAt L m inv records now sl = .ok (c, cj)) : c.occupied = sl.flag := by
  obtain ⟨_, _, hg⟩ := bind_ok.1 hg
  obtain ⟨_, _, hg⟩ := bind_ok.1 hg
  obtain ⟨_, _, hg⟩ := bind_ok.1 hg
  obtain ⟨_, _, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  rfl

/-- The occupied slots' checks, in slot order, relate to the table's entries in that order. -/
theorem occupied_checks (m : MachineV r e) {inv : Code (Ty.fn [Ty.machineCtx m.key m.state r] Ty.rules)}
    (hinv : Smt.Rel M L _ (Ty.up _ m.inv_data m.invariants.fn) inv) (recs : r.den0) (tnow : Int) {records now : Term}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow) :
    (S : List InstSlot) → (sv : List (Bool × List Val)) → (cs : List (InstCheck × Term)) →
    (ys : List (m.key.den × m.state.den)) → SlotsDen M (S.map InstSlot.slot) sv →
    Forall2 (fun sl y => instCheckAt L m inv records now sl = .ok y) S cs → (∀ y ∈ cs, Holds M y.2) →
    Forall2 (ETab L m.key m.state) ys (occupied sv) →
    Forall2 (fun c y => RelV L m.key y.1 (c.key.denote M) ∧ brokenIn M c.rules =
        Step.broken (m.invariants.fn (.inl (Ty.down _ m.key_data y.1, Ty.down _ m.state_data y.2, recs, tnow, ()), ())))
      ((cs.map (·.1)).filter fun c => (c.occupied.denote M).toBool) ys
  | [], [], [], ys, _, _, _, hy => by
    cases ys with
    | nil => trivial
    | cons _ _ => exact hy.elim
  | ⟨f, tk, te⟩ :: S, (b, vs) :: sv, (c, cj) :: cs, ys, ⟨hf, hxs, hS⟩, ⟨hg, hgs⟩, hcs, hy => by
    have hcs' : ∀ y ∈ cs, Holds M y.2 := fun y hy => hcs y (by simp [hy])
    have hocc := instCheckAt_occupied m hg
    cases b with
    | false =>
      have ih := occupied_checks m hinv recs tnow hrec hnow S sv cs ys hS hgs hcs' (by simpa [occupied] using hy)
      simpa [List.filter_cons, hocc, hf, Val.toBool] using ih
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hz, hk, he⟩, hys⟩ =>
        have ih := occupied_checks m hinv recs tnow hrec hnow S sv cs ys hS hgs hcs' hys
        obtain ⟨_, hkey, hb⟩ := inst_check m hinv recs tnow hrec hnow hf (hxs.trans hz) (Ty.down _ m.key_data y.1)
          (Ty.down _ m.state_data y.2) (by rw [Ty.up_down]; exact hk) (by rw [Ty.up_down]; exact he) hg
          (hcs (c, cj) (by simp))
        simp only [List.map_cons, List.filter_cons, hocc, hf, Val.toBool, ite_true]
        exact ⟨⟨hkey ▸ hk, hb⟩, ih⟩
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => h.elim
  | [], [], _ :: _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, h, _, _ => h.elim

/-- T2 for machine invariants: wherever the condition holds, the names `instBroken` reads from the model are the
broken invariants of the table's instances, in the order the step checks them. -/
theorem instBroken_eq (m : MachineV r e) (hko : m.key.ordered T = true)
    {inv : Code (Ty.fn [Ty.machineCtx m.key m.state r] Ty.rules)}
    (hinv : Smt.Rel M L _ (Ty.up _ m.inv_data m.invariants.fn) inv) (recs : r.den0) (tnow : Int) {records now : Term}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow)
    {x : Term} (tbl : m.table.den0) (htbl : RelV L m.table (Ty.up _ m.table_data tbl) (x.denote M))
    {me : MachineEnv L m} {checks : List InstCheck} {cond : Term}
    (henc : encodeInstInvariants L T m me inv x records now = .ok (checks, cond)) (hc : Holds M cond) :
    instBroken L T M m.key checks =
      (instancesOf T m tbl).flatMap fun i => Step.broken (m.invariants.fn (.inl (i.key, i.state, recs, tnow, ()), ())) := by
  obtain ⟨d, n, dt, h1⟩ := me
  obtain ⟨cs, h3, henc⟩ := bind_ok.1 henc
  obtain ⟨p0, h4, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_data tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' h1
  rw [← instSlotsOf_slot] at hS
  have hQ := occupied_checks m hinv recs tnow hrec hnow _ sv cs ys hS (mapM_ok _ _ _ h3)
    (fun y hy => (holds_allT _).1 hc y.2 (List.mem_map.2 ⟨y, hy, rfl⟩)) hh
  let inst : m.key.den × m.state.den → Step.Instance m :=
    fun y => instOf m (Ty.down _ m.key_data y.1) (Ty.down _ m.state_data y.2)
  have hQ' := forall2_map_right inst (R' := fun c (i : Step.Instance m) =>
      RelV L m.key (Ty.up _ m.key_data i.key) (c.key.denote M) ∧
      brokenIn M c.rules = Step.broken (m.invariants.fn (.inl (i.key, i.state, recs, tnow, ()), ())))
    (fun c y ⟨hk, hb⟩ => ⟨by simp only [inst, instOf]; rw [Ty.up_down]; exact hk, hb⟩) hQ
  have hsort := forall2_mergeSort (le := keyLEIn L T M m.key) (le' := keyLE T m) hQ' (by
    intro a b i j ⟨ha, _⟩ ⟨hb, _⟩
    have hs : (ordT L T m.key a.key b.key).isSome = true := by
      rw [ordT_isSome L T m.key a.key b.key tt tt]; exact Option.isSome_iff_exists.2 ⟨_, need_ok.1 h4⟩
    obtain ⟨p, hpp⟩ := Option.isSome_iff_exists.1 hs
    have ho := ordT_rel L T m.key a.key b.key p hpp m.key_data i.key j.key ha hb
    simp only [keyLEIn, hpp, keyLE, ho.2, Val.toBool])
  unfold instBroken
  rw [forall2_flatMap (fun c i h => h.2) hsort]
  congr 1
  -- The table's instances sort to the same list from either order, since no key occurs twice.
  have hperm : (ys.map inst).Perm (tbl.1.map fun (k, x) => instOf m k x) := by
    have := hp.map inst
    erw [Ty.up_table m.key m.state m.table_data m.key_data m.state_data tbl, List.map_map] at this
    refine this.trans (List.Perm.of_eq (List.map_congr_left fun q _ => ?_))
    simp [inst, Ty.down_up]
  have trans : ∀ a b c : Step.Instance m, keyLE T m a b = true → keyLE T m b c = true → keyLE T m a c = true :=
    fun _ _ _ h1 h2 => Std.TransCmp.isLE_trans (cmp := Ty.cmp T m.key) h1 h2
  have total : ∀ a b : Step.Instance m, (keyLE T m a b || keyLE T m b a) = true := by
    intro a b
    simp only [keyLE]
    rw [Std.OrientedCmp.eq_swap (cmp := Ty.cmp T m.key) (a := a.key) (b := b.key)]
    cases Ty.cmp T m.key b.key a.key <;> rfl
  refine List.Perm.eq_of_pairwise (le := fun a b => keyLE T m a b = true) ?_
    (List.pairwise_mergeSort trans total _) (List.pairwise_mergeSort trans total _)
    ((List.mergeSort_perm _ _).trans (hperm.trans (List.mergeSort_perm _ _).symm))
  intro a b ha hb hab hba
  unfold instancesOf at hb
  have heq : Ty.cmp T m.key a.key b.key = .eq := Std.OrientedCmp.isLE_antisymm (cmp := Ty.cmp T m.key) hab hba
  exact eq_of_keysUnique _ (fun (k, x) => instOf m k x) Step.Instance.key (fun _ => rfl) tbl.1 tbl.2
    (hperm.mem_iff.1 ((List.mergeSort_perm _ _).mem_iff.1 ha)) ((List.mergeSort_perm _ _).mem_iff.1 hb)
    ((Ty.cmp_eq_iff T hko _ _).1 heq)

end

end Tazuna.Smt

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

/-- Looking a key up in the old table's slots: some occupied slot's key equals it exactly when the table's entries
hold it, and the picked entry is the first such entry's. -/
theorem lookup_slots (m : MachineV r e) {kc : Code m.key} {k : m.key.den} (hk : Smt.Rel M L m.key k kc) (dflt : Term) :
    (So : List InstSlot) → (sv : List (Bool × List Val)) → (hits : List (Term × Term × Term)) →
    (ys : List (m.key.den × m.state.den)) → SlotsDen M (So.map InstSlot.slot) sv →
    Forall2 (fun sl h => hitAt L m kc sl = .ok h) So hits → Forall2 (ETab L m.key m.state) ys (occupied sv) →
    (anyT (hits.map fun (g, h, _) => .and g h)).denote M = .bool (ys.any fun y => Ty.deq m.key y.1 k) ∧
      ∀ y, ys.find? (fun y => Ty.deq m.key y.1 k) = some y →
        RelV L m.state y.2 ((pickT dflt hits).denote M)
  | [], [], [], ys, _, _, hy => by
    cases ys with
    | nil => exact ⟨rfl, fun _ h => by simp at h⟩
    | cons _ _ => exact hy.elim
  | ⟨g, tk, te⟩ :: So, (b, vs) :: sv, (g', hq, ent) :: hits, ys, ⟨hg, hxs, hS⟩, ⟨hh, hhs⟩, hy => by
    obtain ⟨kt, h1, hh⟩ := bind_ok.1 hh
    obtain ⟨q, h2, hh⟩ := bind_ok.1 hh
    cases pure_ok.1 hh
    cases b with
    | false =>
      obtain ⟨ih1, ih2⟩ := lookup_slots m hk dflt So sv hits ys hS hhs (by simpa [occupied] using hy)
      refine ⟨?_, fun y hy' => ?_⟩
      · simp only [List.map_cons, anyT_denote, List.any_cons, Term.denote, hg, Val.toBool, Bool.false_and,
          Bool.false_or] at ih1 ⊢
        exact ih1
      · simp only [pickT, Term.denote, hg, Val.toBool, Bool.false_and]; exact ih2 y hy'
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hz, hyk, hye⟩, hys⟩ =>
        obtain ⟨ih1, ih2⟩ := lookup_slots m hk dflt So sv hits ys hS hhs hys
        rw [hz] at hxs
        simp only [Term.denotes, List.cons.injEq, and_true] at hxs
        obtain ⟨htk, hte⟩ := hxs
        have hkt : Smt.Rel M L m.key y.1 kt := (rel_ofTerm (need_ok.1 h1) _).2 (htk ▸ hyk)
        have hq := eqCode_rel hkt hk h2
        refine ⟨?_, fun y' hy' => ?_⟩
        · simp only [List.map_cons, anyT_denote, List.any_cons, Term.denote, hg, hq, Val.toBool, Bool.true_and]
            at ih1 ⊢
          rw [Val.bool.inj ih1]
        · simp only [pickT, Term.denote, hg, hq, Val.toBool, Bool.true_and]
          simp only [List.find?_cons] at hy'
          cases hd : Ty.deq m.key y.1 k with
          | true =>
            rw [hd] at hy'; cases hy'
            simp only [ite_true]; rw [hte]; exact hye
          | false =>
            rw [hd] at hy'
            simp only [Bool.false_eq_true, ite_false]; exact ih2 y' hy'
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, [], _, _, h, _ => h.elim

theorem beq_symm_plain {t : Ty} (h : t.plain = true) (a b : t.den0) :
    (Ty.semWith Dsl.base t).2 a b = (Ty.semWith Dsl.base t).2 b a := by
  rw [Bool.eq_iff_iff, Ty.beq_plain t h, Ty.beq_plain t h]; exact eq_comm

/-- The old table's entries looked up by a key, in any order of them, find the instance the step finds. -/
theorem lookup_eq (m : MachineV r e) (hpl : m.key.plain = true) (tbl : m.table.den0)
    {ys : List (m.key.den × m.state.den)} (hp : ys.Perm (Ty.up _ m.table_data tbl).1) (k : m.key.den0) :
    ys.find? (fun y => Ty.deq m.key y.1 (Ty.up _ m.key_data k)) =
      ((instancesOf T m tbl).find? (fun i => (Ty.semWith Dsl.base m.key).2 k i.key)).map fun i =>
        (Ty.up _ m.key_data i.key, Ty.up _ m.state_data i.state) := by
  let U : m.key.den0 × m.state.den0 → m.key.den × m.state.den :=
    fun p => (Ty.up _ m.key_data p.1, Ty.up _ m.state_data p.2)
  have hup : (Ty.up _ m.table_data tbl).1 = tbl.1.map U :=
    Ty.up_table m.key m.state m.table_data m.key_data m.state_data tbl
  rw [hup] at hp
  have hbeq : ∀ a, Ty.deq m.key (Ty.up _ m.key_data a) (Ty.up _ m.key_data k) = (Ty.semWith Dsl.base m.key).2 k a := by
    intro a; show (Ty.semWith Dsl.val m.key).2 _ _ = _; rw [Ty.deq_up, beq_symm_plain hpl]
  have huniq : ∀ a ∈ tbl.1, ∀ b ∈ tbl.1, (Ty.semWith Dsl.base m.key).2 k a.1 = true →
      (Ty.semWith Dsl.base m.key).2 k b.1 = true → a = b := by
    intro a ha b hb hka hkb
    rw [Ty.beq_plain _ hpl] at hka hkb
    exact eq_of_keysUnique _ id Prod.fst (fun _ => rfl) tbl.1 tbl.2 (by simpa using ha) (by simpa using hb)
      (by rw [← hka, ← hkb]; exact (Ty.beq_plain _ hpl _ _).2 rfl)
  rw [find?_perm_unique hp (fun a ha b hb h1 h2 => by
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 ha)
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hb)
    simp only [U, hbeq] at h1 h2
    rw [huniq a0 ha0 b0 hb0 h1 h2]), List.find?_map]
  unfold instancesOf
  have hms := List.mergeSort_perm (tbl.1.map fun (k, x) => instOf m k x) (keyLE T m)
  rw [find?_perm_unique hms (fun a ha b hb h1 h2 => by
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 (hms.mem_iff.1 ha)
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 (hms.mem_iff.1 hb)
    rw [huniq a0 ha0 b0 hb0 h1 h2]), List.find?_map, Option.map_map]
  have hf : (fun y => Ty.deq m.key y.1 (Ty.up _ m.key_data k)) ∘ U = fun p => (Ty.semWith Dsl.base m.key).2 k p.1 := by
    funext p; simp only [Function.comp_apply, U, hbeq]
  rw [hf]
  rfl

theorem _root_.Tazuna.Ir.MachineV.timer_data (m : MachineV r e) : (Ty.option (Ty.timer m.state)).isData = true := by
  simp [Ty.option, Ty.timer, Ty.isData, Ty.isDatas, Ty.isDatass, m.state_data]

/-- What the terms of a timer value read: whether there is one, and its deadline and the state it enters. -/
theorem timer_view (m : MachineV r e) {dopt n1 dtm n2 : Nat}
    (h1 : L.find? (Ty.option (Ty.timer m.state)) = some (dopt, n1)) (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (a : (Ty.option (Ty.timer m.state)).den0) {tm : Term} (ha : RelV L _ (Ty.up _ m.timer_data a) (tm.denote M)) :
    (Term.is dopt 0 tm).denote M = .bool (Step.timerVal a).isSome ∧
      ∀ dl tg, Step.timerVal a = some (dl, tg) → (Term.sel dtm 0 0 (.sel dopt 0 0 tm)).denote M = .int dl ∧
        RelV L m.state (Ty.up _ m.state_data tg) ((Term.sel dtm 0 1 (.sel dopt 0 0 tm)).denote M) := by
  have hs := m.state_data
  have htm1 : (Ty.tuple [Ty.timer m.state]).isData = true := by simp [Ty.timer, Ty.isData, Ty.isDatas, Ty.isDatass, hs]
  have hpair : (Ty.tuple [.point .ms, m.state]).isData = true := by simp [Ty.isData, Ty.isDatas, hs]
  have hnone : (Ty.adt 3 [Ty.timer m.state] [[]]).isData = true := by simp [Ty.isData, Ty.isDatass, Ty.isDatas]
  obtain ⟨d', n', hf', hra⟩ := ha
  obtain rfl := find_det hf' h1
  match a with
  | .inl (.inl (dl, target, ()), ()) =>
    erw [Ty.up_inl 3 _ [Ty.timer m.state] [[]] m.timer_data htm1] at hra
    obtain ⟨vals, hv, hvals⟩ := hra
    erw [Ty.up_tuple _ _ _ (by simp [Ty.timer, Ty.isData, Ty.isDatas, Ty.isDatass, hs]) rfl] at hvals
    obtain ⟨v0, _, rfl, hv0, rfl⟩ := hvals
    obtain ⟨d7, n7, hf7, hr7⟩ := hv0
    obtain rfl := find_det hf7 h2
    erw [Ty.up_inl 7 _ [.point .ms, m.state] [] (by simp [Ty.isData, Ty.isDatas, Ty.isDatass, hs]) hpair] at hr7
    obtain ⟨vals7, hv7, hvals7⟩ := hr7
    erw [Ty.up_tuple _ _ _ rfl (by simp [Ty.isData, Ty.isDatas, hs])] at hvals7
    obtain ⟨vd, vs7, rfl, hvd, hvals7⟩ := hvals7
    erw [Ty.up_tuple _ _ _ hs rfl] at hvals7
    obtain ⟨vt, _, rfl, hvt, rfl⟩ := hvals7
    change vd = .int dl at hvd
    subst hvd
    refine ⟨by simp [Term.denote, hv, Step.timerVal], fun dl' tg' h => ?_⟩
    simp only [Step.timerVal, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Term.denote, hv, hv7], by simpa [Term.denote, hv, hv7] using hvt⟩
  | .inr (.inl ()) =>
    erw [Ty.up_inr 3 _ [Ty.timer m.state] [[]] m.timer_data hnone, Ty.up_inl 3 _ [] [] hnone rfl] at hra
    obtain ⟨vals, hv, -⟩ := hra
    exact ⟨by simp [Term.denote, hv, Step.timerVal], fun _ _ h => nomatch h⟩
  | .inr (.inr x) => nomatch x

theorem any_find? {α : Type} (p : α → Bool) (l : List α) : l.any p = (l.find? p).isSome := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.find?_isSome]

theorem _root_.Tazuna.Ir.MachineV.next_data (m : MachineV r e) : (Ty.next m.state).isData = true := by
  simp [Ty.next, Ty.isData, Ty.isDatas, Ty.isDatass, m.state_data]

theorem _root_.Tazuna.Ir.MachineV.event_data (m : MachineV r e) : e.isData = true := by
  have h := m.on.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.1.2.1

/-- What `on` answers, as its value's constructor: Stay is constructor 0, Enter(s) constructor 1 with the state. -/
theorem next_rel (m : MachineV r e) {dn nn : Nat} (hdn : L.find? (Ty.next m.state) = some (dn, nn))
    (x : (Ty.next m.state).den0) (w : Val) (h : RelV L _ (Ty.up _ m.next_data x) w) :
    match x with
    | .inr (.inl (s, ())) => ∃ v, w = .ctor dn 1 [v] ∧ RelV L m.state (Ty.up _ m.state_data s) v
    | _ => w = .ctor dn 0 [] := by
  have hs := m.state_data
  obtain ⟨d', n', hf, hr⟩ := h
  obtain rfl := find_det hf hdn
  have h1 : (Ty.adt 6 [m.state] [[m.state]]).isData = true := by simp [Ty.isData, Ty.isDatas, Ty.isDatass, hs]
  match x with
  | .inl () =>
    erw [Ty.up_inl 6 _ [] [[m.state]] m.next_data rfl] at hr
    obtain ⟨vals, hv, hvals⟩ := hr
    cases hvals; exact hv
  | .inr (.inl (s, ())) =>
    erw [Ty.up_inr 6 _ [] [[m.state]] m.next_data h1, Ty.up_inl 6 _ [m.state] [] h1 (by simp [Ty.isData, Ty.isDatas, hs])]
      at hr
    obtain ⟨vals, hv, hvals⟩ := hr
    erw [Ty.up_tuple _ _ _ hs rfl] at hvals
    obtain ⟨v, _, rfl, hvr, rfl⟩ := hvals
    exact ⟨v, hv, hvr⟩
  | .inr (.inr x) => nomatch x

theorem ctx_rel (m : MachineV r e) {key st records now ctxT : Term} {k : m.key.den0} {sv : m.state.den0} {recs : r.den0}
    {tnow : Int} (hk : RelV L m.key (Ty.up _ m.key_data k) (key.denote M))
    (hs : RelV L m.state (Ty.up _ m.state_data sv) (st.denote M))
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow)
    (h : instCtxT L m key st records now = .ok ctxT) {cx : Code (Ty.machineCtx m.key m.state r)}
    (hcx : Code.ofTerm? _ ctxT = some cx) :
    Smt.Rel M L _ (Ty.up _ m.ctx_data (.inl (k, sv, recs, tnow, ()))) cx := by
  have hctx := ctorOf_rel (L := L) (M := M) (vs := [[m.key, m.state, r, .point .ms]]) ⟨0, by simp⟩ _ _ h
    (Ty.up _ m.key_data k, Ty.up _ m.state_data sv, Ty.up _ m.records_data recs, tnow, ())
    ⟨_, _, rfl, hk, _, _, rfl, hs, _, _, rfl, hrec, _, _, rfl, hnow, rfl⟩
  rw [← up_mctx m m.ctx_data] at hctx
  exact (rel_ofTerm hcx _).2 hctx

theorem _root_.Tazuna.Ir.MachineV.tctx_data (m : MachineV r e) : (Ty.timerCtx m.key m.state r).isData = true := by
  simp [Ty.timerCtx, Ty.isData, Ty.isDatas, Ty.isDatass, m.key_data, m.state_data, m.records_data]

/-- The timer context of an instance, read at the level codes relate to. -/
theorem up_tctx (m : MachineV r e) (k : m.key.den0) (st : m.state.den0) (recs : r.den0) :
    Ty.up _ m.tctx_data (.inl (k, st, recs, ()) : (Ty.timerCtx m.key m.state r).den0) =
      Alts.inj (vs := [[m.key, m.state, r]]) ⟨0, by simp⟩
        (Ty.up _ m.key_data k, Ty.up _ m.state_data st, Ty.up _ m.records_data recs, ()) := by
  refine (Ty.up_inl 14 [m.key, m.state, r] [m.key, m.state, r] [] m.tctx_data
    (by simp [Ty.isData, Ty.isDatas, m.key_data, m.state_data, m.records_data]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  refine (Ty.up_tuple _ _ _ m.key_data (by simp [Ty.isData, Ty.isDatas, m.state_data, m.records_data]) _).trans
    (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ m.state_data (by simp [Ty.isData, Ty.isDatas, m.records_data]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ m.records_data rfl _)

theorem tctx_rel (m : MachineV r e) {key st records ctxT : Term} {k : m.key.den0} {sv : m.state.den0} {recs : r.den0}
    (hk : RelV L m.key (Ty.up _ m.key_data k) (key.denote M))
    (hs : RelV L m.state (Ty.up _ m.state_data sv) (st.denote M))
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M))
    (h : timerCtxT L m key st records = .ok ctxT) {cx : Code (Ty.timerCtx m.key m.state r)}
    (hcx : Code.ofTerm? _ ctxT = some cx) :
    Smt.Rel M L _ (Ty.up _ m.tctx_data (.inl (k, sv, recs, ()))) cx := by
  have hctx := ctorOf_rel (L := L) (M := M) (vs := [[m.key, m.state, r]]) ⟨0, by simp⟩ _ _ h
    (Ty.up _ m.key_data k, Ty.up _ m.state_data sv, Ty.up _ m.records_data recs, ())
    ⟨_, _, rfl, hk, _, _, rfl, hs, _, _, rfl, hrec, rfl⟩
  rw [← up_tctx m] at hctx
  exact (rel_ofTerm hcx _).2 hctx

theorem tctx_rels (m : MachineV r e) {x : (Ty.timerCtx m.key m.state r).den0} {cx : Code _}
    (hcx : Smt.Rel M L _ (Ty.up _ m.tctx_data x) cx) (h : (Ty.tuple [Ty.timerCtx m.key m.state r]).isData = true) :
    Smt.Rels M L [Ty.timerCtx m.key m.state r] (Ty.up (.tuple [_]) h (x, ())) (cx, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [Ty.timerCtx m.key m.state r]) h (x, ())).1 cx ∧ True
  erw [Ty.up_tuple _ _ _ m.tctx_data rfl]; exact ⟨hcx, trivial⟩

/-- A `due` code applied to an instance's timer context. -/
theorem due_app (m : MachineV r e) (t : TimerV m.key m.state r)
    {tc : Code (Ty.fn [Ty.timerCtx m.key m.state r] (Ty.option (Ty.timer m.state)))}
    (htc : Smt.Rel M L _ (Ty.up _ t.due.ht t.due.fn) tc) {x : (Ty.timerCtx m.key m.state r).den0}
    {cx : Code _} (hcx : Smt.Rel M L _ (Ty.up _ m.tctx_data x) cx) {a : Code _} {c : Term}
    (h : tc (cx, ()) = .ok (a, c)) (hc : Holds M c) : Smt.Rel M L _ (Ty.up _ m.timer_data (t.due.fn (x, ()))) a := by
  have hargs : (Ty.tuple [Ty.timerCtx m.key m.state r]).isData = true := by simp [Ty.isData, Ty.isDatas, m.tctx_data]
  have := htc _ _ (tctx_rels m hcx hargs) a c h hc
  erw [Ty.up_fn _ _ _ hargs m.timer_data] at this
  exact this

/-- The on code applied to an instance's context and the event. -/
theorem on_app (m : MachineV r e) {oc : Code (Ty.fn [Ty.machineCtx m.key m.state r, e] (Ty.next m.state))}
    (hon : Smt.Rel M L _ (Ty.up _ m.on.ht m.on.fn) oc) {x : (Ty.machineCtx m.key m.state r).den0} {ev : e.den0}
    {cx : Code _} (hcx : Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx) {evc : Code e}
    (hev : Smt.Rel M L e (Ty.up _ m.event_data ev) evc) {o : Code _} {c : Term}
    (h : oc (cx, evc, ()) = .ok (o, c)) (hc : Holds M c) : Smt.Rel M L _ (Ty.up _ m.next_data (m.on.fn (x, ev, ()))) o := by
  have hargs : (Ty.tuple [Ty.machineCtx m.key m.state r, e]).isData = true := by
    simp [Ty.isData, Ty.isDatas, m.ctx_data, m.event_data]
  have hrels : Smt.Rels M L [Ty.machineCtx m.key m.state r, e] (Ty.up (.tuple [_, _]) hargs (x, ev, ())) (cx, evc, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineCtx m.key m.state r, e]) hargs (x, ev, ())).1 cx ∧
      Smt.Rels M L [e] (Ty.up (.tuple [Ty.machineCtx m.key m.state r, e]) hargs (x, ev, ())).2 (evc, ())
    erw [Ty.up_tuple _ _ _ m.ctx_data (by simp [Ty.isData, Ty.isDatas, m.event_data])]
    refine ⟨hcx, ?_⟩
    show Smt.Rel M L _ (Ty.up (.tuple [e]) (by simp [Ty.isData, Ty.isDatas, m.event_data]) (ev, ())).1 evc ∧ True
    erw [Ty.up_tuple _ _ _ m.event_data rfl]; exact ⟨hev, trivial⟩
  have := hon _ _ hrels o c h hc
  erw [Ty.up_fn _ _ _ hargs m.next_data] at this
  exact this

/-- The effect option the instance of key `k` starts on an event, as the effect code returns it: the effect of the
state it enters (an instance starts at `initial`, or `on` gives Enter), else none. -/
def startedOf (m : MachineV r e) (insts : List (Step.Instance m)) (recs : r.den0) (tnow : Int) (ev : e.den0)
    (k : m.key.den0) : (Ty.option (.dsl .effect [e])).den :=
  match insts.find? ((Ty.semWith Dsl.base m.key).2 k ·.key) with
  | some i => match m.on.fn (.inl (i.key, i.state, recs, tnow, ()), ev, ()) with
    | .inr (.inl (s, ())) => m.effect.apply (.inl (i.key, s, recs, tnow, ()), ())
    | _ => .inr (.inl ())
  | none => m.effect.apply (.inl (k, m.initial, recs, tnow, ()), ())

/-- The effects the step starts for the key `k` are the option `startedOf` gives, sent by the instance of `k`. -/
theorem reactKey_effects (m : MachineV r e) (hpl : m.key.plain = true) (insts : List (Step.Instance m)) (recs : r.den0)
    (tnow : Int) (ev : e.den0) (k : m.key.den0) :
    (Step.reactKey m insts recs tnow ev k).2 =
      (Ty.toOption (startedOf m insts recs tnow ev k)).toList.map (.machine m.name ⟨m.key, k⟩, ·) := by
  unfold Step.reactKey startedOf
  cases h : insts.find? (fun i => (Ty.semWith Dsl.base m.key).2 k i.key) with
  | none => rfl
  | some i =>
    have hki : i.key = k := by
      have := List.find?_some h
      exact ((Ty.beq_plain _ hpl _ _).1 this).symm
    subst hki
    simp only
    cases hon : m.on.fn (.inl (i.key, i.state, recs, tnow, ()), ev, ()) with
    | inl _ => rfl
    | inr x => match x with
      | .inl (s, ()) => rfl
      | .inr y => nomatch y

/-- The effect code relates to the machine's effect at every context. -/
def EffectCodeRel (m : MachineV r e) (xc : Code (Ty.fn [Ty.machineCtx m.key m.state r] (Ty.option (.dsl .effect [e]))))
    : Prop :=
  ∀ (x : (Ty.machineCtx m.key m.state r).den0) (cx : Code _), Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx →
    ∀ o c, xc (cx, ()) = .ok (o, c) → Holds M c → Smt.Rel M L _ (m.effect.apply (x, ())) o

theorem effect_codeRel (m : MachineV r e) {xc : Code _} {c : Term} (h : m.effect.code L = .ok (xc, c)) (hc : Holds M c) :
    EffectCodeRel (M := M) (L := L) m xc := by
  intro x cx hcx o c' ho hc'
  have hargs : (Ty.tuple [Ty.machineCtx m.key m.state r]).isData = true := m.effect.hps
  have hrels : Smt.Rels M L [Ty.machineCtx m.key m.state r] (Ty.up (.tuple [_]) m.effect.hps (x, ())) (cx, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineCtx m.key m.state r]) hargs (x, ())).1 cx ∧ True
    erw [Ty.up_tuple _ _ _ m.ctx_data rfl]; exact ⟨hcx, trivial⟩
  exact m.effect.code_apply h hc (x, ()) (cx, ()) hrels ho hc'

/-- The none value of an effect option and its term. -/
theorem none_rel {dopt nopt : Nat} (hopt : L.find? (Ty.option (.dsl .effect [e])) = some (dopt, nopt)) :
    RelV L (Ty.option (.dsl .effect [e])) (.inr (.inl ())) (.ctor dopt 1 []) :=
  ⟨dopt, nopt, hopt, [], rfl, by simp [RelVs]⟩

/-- The term of a machine's initial state denotes it. -/
theorem initial_rel (m : MachineV r e) {init : Term}
    (h : (embedV L m.state (Ty.up _ m.state_data m.initial)).bind Val.term? = some init) :
    RelV L m.state (Ty.up _ m.state_data m.initial) (init.denote M) := by
  obtain ⟨w, hw, hwt⟩ := Option.bind_eq_some_iff.1 h
  rw [Val.denote_term M w hwt]; exact embed_rel _ _ _ hw

/-- One occupied slot of the instances bag, holding the key `k`: its new table slot holds `k` and the entry of the
instance the step gives that key. -/
theorem react_at (m : MachineV r e) (hpl : m.key.plain = true) (rc : ReactCode m)
    (hon : Smt.Rel M L _ (Ty.up _ m.on.ht m.on.fn) rc.on) 
    (recs : r.den0) (tnow : Int) (ev : e.den0) {records now : Term}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow)
    {evc : Code e} (hev : Smt.Rel M L e (Ty.up _ m.event_data ev) evc)
    (tbl : m.table.den0) {So : List InstSlot} {sv : List (Bool × List Val)} {ys : List (m.key.den × m.state.den)}
    (hS : SlotsDen M (So.map InstSlot.slot) sv) (hp : ys.Perm (Ty.up _ m.table_data tbl).1)
    (hh : Holds2 (ETab L m.key m.state) ys sv)
    {dn nn : Nat} (hdn : L.find? (Ty.next m.state) = some (dn, nn))
    {init : Term} (hinit : RelV L m.state (Ty.up _ m.state_data m.initial) (init.denote M)) (dflt : Term)
    (hfx : EffectCodeRel (M := M) (L := L) m rc.effect) {dopt nopt : Nat}
    (hopt : L.find? (Ty.option (.dsl .effect [e])) = some (dopt, nopt))
    {f first : Term} {xs : SlotItems 1} {zk : Val} (hf : f.denote M = .bool true) (hxs : Term.denotes M xs.1 = [zk])
    (k : m.key.den0) (hk : RelV L m.key (Ty.up _ m.key_data k) zk)
    {sl : InstSlot} {fx cj : Term}
    (hg : reactAt L m rc dn So init dflt (.ctor dopt 1 []) records now evc ((f, xs), first) = .ok ((sl, fx), cj))
    (hcj : Holds M cj) :
    ∃ kt et, sl = ⟨first, kt, et⟩ ∧ kt.denote M = zk ∧
      RelV L m.state
        (Ty.up _ m.state_data (Step.reactKey m (instancesOf T m tbl) recs tnow ev k).1.state) (et.denote M) ∧
      (Step.reactKey m (instancesOf T m tbl) recs tnow ev k).1.key = k ∧
      RelV L (Ty.option (.dsl .effect [e])) (startedOf m (instancesOf T m tbl) recs tnow ev k) (fx.denote M) := by
  obtain ⟨kt, rfl⟩ := xs.one
  simp only [Term.denotes, List.cons.injEq, and_true] at hxs
  obtain ⟨kc, h1, hg⟩ := bind_ok.1 hg
  obtain ⟨hits, h2, hg⟩ := bind_ok.1 hg
  obtain ⟨octxT, h3, hg⟩ := bind_ok.1 hg
  obtain ⟨octx, h4, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨o, c1⟩, h5, hg⟩ := bind_ok.1 hg
  obtain ⟨ot, h6, hg⟩ := bind_ok.1 hg
  obtain ⟨nctxT, h7, hg⟩ := bind_ok.1 hg
  obtain ⟨nctx, h8, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨xo, c3⟩, h12, hg⟩ := bind_ok.1 hg
  obtain ⟨xt, h13, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  simp only [SlotItems.getElem_mk, List.getElem_cons_zero] at h1 h3 h7
  refine ⟨kt, _, rfl, hxs, ?_⟩
  have hkr : RelV L m.key (Ty.up _ m.key_data k) (kt.denote M) := hxs ▸ hk
  have hkc : Smt.Rel M L m.key (Ty.up _ m.key_data k) kc := (rel_ofTerm (need_ok.1 h1) _).2 hkr
  obtain ⟨hfound, hpick⟩ := lookup_slots m hkc dflt So sv hits ys hS (mapM_ok _ _ _ h2) hh
  have hlook := lookup_eq (T := T) m hpl tbl hp k
  rw [any_find?, hlook] at hfound
  have hc' := (holds_ite _ _ _).1 hcj
  simp only [hf, Val.toBool, ite_true] at hc'
  obtain ⟨hc1', hc23'⟩ := (holds_andT _ _).1 hc'
  cases hfind : (instancesOf T m tbl).find? (fun i => (Ty.semWith Dsl.base m.key).2 k i.key) with
  | none =>
    rw [hfind] at hfound
    have hfd : (anyT (hits.map fun (g, h, _) => .and g h)).denote M = .bool false := hfound
    have hreact : Step.reactKey m (instancesOf T m tbl) recs tnow ev k = Step.enter m recs tnow k m.initial := by
      unfold Step.reactKey; rw [hfind]
    have hstarted : startedOf m (instancesOf T m tbl) recs tnow ev k =
        m.effect.apply (.inl (k, m.initial, recs, tnow, ()), ()) := by
      unfold startedOf; rw [hfind]
    rw [hreact, hstarted]
    have hst : (Term.ite (anyT (hits.map fun (g, h, _) => .and g h)) (.ite (.is dn 1 ot) (.sel dn 1 0 ot)
        (pickT dflt hits)) init).denote M = init.denote M := by
      simp only [Term.denote, hfd, Val.toBool, Bool.false_eq_true, ite_false]
    have hstr : RelV L m.state (Ty.up _ m.state_data m.initial) (init.denote M) := hinit
    have hcx := ctx_rel m hkr (hst ▸ hstr) hrec hnow h7 (need_ok.1 h8)
    have hc3 : Holds M c3 := by
      have := (holds_ite _ _ _).1 hc23'; simpa [Term.denote, hfd, Val.toBool] using this
    have hxo := (rel_term (need_ok.1 h13) _).1 (hfx _ _ hcx _ _ h12 hc3)
    refine ⟨?_, rfl, ?_⟩
    · simp only [Step.enter]
      rw [hst]; exact hstr
    · simp only [Term.denote_share, Term.denote, hfd, Val.toBool, Bool.not_false, Bool.true_or, ite_true]
      exact hxo
  | some i =>
    rw [hfind] at hfound hlook
    have hfd : (anyT (hits.map fun (g, h, _) => .and g h)).denote M = .bool true := hfound
    have hki : i.key = k := by
      have := List.find?_some hfind
      exact ((Ty.beq_plain _ hpl _ _).1 this).symm
    subst hki
    have hc1 : Holds M c1 := by
      have := (holds_ite _ _ _).1 hc1'; simpa [hfd, Val.toBool] using this
    have hold := hpick _ (by rw [hlook]; rfl)
    have hocx := ctx_rel m hkr hold hrec hnow h3 (need_ok.1 h4)
    have hoo := on_app m hon hocx hev h5 hc1
    have hot := (rel_term (need_ok.1 h6) _).1 hoo
    unfold Step.reactKey startedOf
    rw [hfind]
    simp only
    cases hon' : m.on.fn (.inl (i.key, i.state, recs, tnow, ()), ev, ()) with
    | inl u =>
      rw [hon'] at hot
      have hnext : ot.denote M = .ctor dn 0 [] := next_rel m hdn _ _ hot
      show RelV L m.state (Ty.up _ m.state_data i.state) _ ∧ i.key = i.key ∧ _
      refine ⟨?_, rfl, ?_⟩
      · simpa [Term.denote, hfd, hnext, Val.toBool] using hold
      · simp [Term.denote, hfd, hnext, Val.toBool, Term.denotes]
        exact none_rel hopt
    | inr x =>
      match x with
      | .inl (s', ()) =>
        rw [hon'] at hot
        obtain ⟨vs, hvs, hvsr⟩ := next_rel m hdn _ _ hot
        have hst : (Term.ite (anyT (hits.map fun (g, h, _) => .and g h)) (.ite (.is dn 1 ot) (.sel dn 1 0 ot)
            (pickT dflt hits)) init).denote M = vs := by
          simp [Term.denote, hfd, hvs, Val.toBool]
        have hcx := ctx_rel m hkr (by rw [hst]; exact hvsr) hrec hnow h7 (need_ok.1 h8)
        have hc3 : Holds M c3 := by
          have := (holds_ite _ _ _).1 hc23'
          simpa [Term.denote, hfd, hvs, Val.toBool] using this
        have hxo := (rel_term (need_ok.1 h13) _).1 (hfx _ _ hcx _ _ h12 hc3)
        refine ⟨?_, rfl, ?_⟩
        · simp only [Step.enter]
          rw [hst]; exact hvsr
        · simpa [Term.denote, hfd, hvs, Val.toBool] using hxo
      | .inr y => nomatch y

theorem reactAt_shape (m : MachineV r e) {rc : ReactCode m} {dn : Nat} {So : List InstSlot} {init : Term}
    {dflt noneT records now : Term} {evc : Code e} {f first : Term} {xs : SlotItems 1} {sl : InstSlot} {fx cj : Term}
    (hg : reactAt L m rc dn So init dflt noneT records now evc ((f, xs), first) = .ok ((sl, fx), cj)) :
    ∃ kt et, sl = ⟨first, kt, et⟩ ∧ xs[0] = kt := by
  repeat obtain ⟨_, _, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  exact ⟨_, _, rfl, rfl⟩

/-- Deduplicating one more value: it is kept when no earlier value equals it. -/
theorem dedupBy_append_one {α : Type} (eq : α → α → Bool) (xs : List α) (x : α) :
    dedupBy eq (xs ++ [x]) = if (dedupBy eq xs).any (eq x) then dedupBy eq xs else dedupBy eq xs ++ [x] := by
  simp [dedupBy, List.foldl_append]

/-- The terms that no earlier occupied slot holds the key: each earlier occupied item compared with it. -/
theorem prev_eqs (m : MachineV r e) {kc : Code m.key} {k : m.key.den} (hk : Smt.Rel M L m.key k kc) :
    (prevS : List (Slot 1)) → (svP : List (Bool × List Val)) → (ysP : List m.key.den) → SlotsDen M prevS svP →
    Holds2 (EBag L m.key) ysP svP → {eqs : List Term} →
    prevS.mapM (fun (f', xs') => do
      pure (Term.and f' (← eqCode L m.key (← Code.ofDataE m.key xs'[0]) kc)))
      = .ok eqs →
    (allT (eqs.map .not)).denote M = .bool !(ysP.any fun y => Ty.deq m.key y k)
  | [], [], ysP, _, hy, eqs, h => by
    cases ysP with
    | nil => simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
    | cons _ _ => exact hy.elim
  | (f, xs) :: prevS, (b, vs) :: svP, ysP, ⟨hf, hxs, hS⟩, hy, eqs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨q, h1, h⟩ := bind_ok.1 h
    obtain ⟨qs, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨kt, h3, h1⟩ := bind_ok.1 h1
    obtain ⟨e', h4, h1⟩ := bind_ok.1 h1
    cases pure_ok.1 h1
    cases b with
    | false =>
      have ih := prev_eqs m hk prevS svP ysP hS (by simpa [Holds2, occupied] using hy) h2
      simp only [List.map_cons, allT, Term.denote, hf, Val.toBool, Bool.false_and, Bool.not_false, Bool.true_and]
      rw [ih]
    | true =>
      match ysP, hy with
      | y :: ysP, ⟨⟨z, hz, hyz⟩, hys⟩ =>
        have ih := prev_eqs m hk prevS svP ysP hS hys h2
        obtain ⟨t0, rfl⟩ := xs.one
        rw [hz] at hxs
        simp only [Term.denotes, List.cons.injEq, and_true] at hxs
        simp only [SlotItems.getElem_mk, List.getElem_cons_zero] at h3
        have hkt : Smt.Rel M L m.key y kt := (rel_ofTerm (need_ok.1 h3) _).2 (hxs ▸ hyz)
        have he := eqCode_rel hkt hk h4
        simp only [List.map_cons, allT, Term.denote, hf, he, Val.toBool, Bool.true_and, List.any_cons]
        rw [ih]
        cases Ty.deq m.key y k <;> rfl
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ => h.elim

theorem deq_down (m : MachineV r e) (a b : m.key.den) :
    Ty.deq m.key a b = (Ty.semWith Dsl.base m.key).2 (Ty.down _ m.key_data a) (Ty.down _ m.key_data b) := by
  rw [← Ty.deq_up m.key m.key_data, Ty.up_down, Ty.up_down]

theorem holds2_append_unoccupied {α : Type} {E : α → List Val → Prop} {ys : List α} {sv : List (Bool × List Val)}
    (h : Holds2 E ys sv) (vs : List Val) : Holds2 E ys (sv ++ [(false, vs)]) := by
  simpa [Holds2, occupied, List.filterMap_append] using h

theorem holds2_append_occupied {α : Type} {E : α → List Val → Prop} {ys : List α} {sv : List (Bool × List Val)}
    (h : Holds2 E ys sv) {y : α} {vs : List Val} (hy : E y vs) : Holds2 E (ys ++ [y]) (sv ++ [(true, vs)]) := by
  unfold Holds2 at h ⊢
  rw [show occupied (sv ++ [(true, vs)]) = occupied sv ++ [vs] by simp [occupied, List.filterMap_append]]
  exact forall2_append_one hy h

/-- A key's new entry, as a table's slot relates to it: the key and the entry of the instance the step gives it. -/
def entryUp (m : MachineV r e) (insts : List (Step.Instance m)) (recs : r.den0) (tnow : Int) (ev : e.den0)
    (k : m.key.den0) : m.key.den × m.state.den :=
  (Ty.up _ m.key_data k, Ty.up _ m.state_data (Step.reactKey m insts recs tnow ev k).1.state)

/-- An item's start, as a start slot relates to it: its key `κ` and the effect option `F` it starts. -/
def EOpt (m : MachineV r e) {α : Type} (κ : α → m.key.den0) (F : α → (Ty.option (.dsl .effect [e])).den) :
    α → List Val → Prop := fun a vs => ∃ zk z, vs = [zk, z] ∧ RelV L m.key (Ty.up _ m.key_data (κ a)) zk ∧
      RelV L (Ty.option (.dsl .effect [e])) (F a) z

/-- A key's start on an event: the effect option the step starts for it. -/
abbrev EStart (m : MachineV r e) (insts : List (Step.Instance m)) (recs : r.den0) (tnow : Int) (ev : e.den0) :
    m.key.den0 → List Val → Prop := EOpt (L := L) m id (startedOf m insts recs tnow ev)

/-- The new table's slots for the bag's slots after `prevS`: occupied, in order, by the keys whose first occurrence
they hold, each with the entry the step gives it; the start slots alike, each with the effect option it starts. -/
theorem assemble (m : MachineV r e) (hpl : m.key.plain = true) (rc : ReactCode m)
    (hon : Smt.Rel M L _ (Ty.up _ m.on.ht m.on.fn) rc.on) 
    (recs : r.den0) (tnow : Int) (ev : e.den0) {records now : Term}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow)
    {evc : Code e} (hev : Smt.Rel M L e (Ty.up _ m.event_data ev) evc)
    (tbl : m.table.den0) {So : List InstSlot} {sv : List (Bool × List Val)} {ys : List (m.key.den × m.state.den)}
    (hS : SlotsDen M (So.map InstSlot.slot) sv) (hp : ys.Perm (Ty.up _ m.table_data tbl).1)
    (hh : Holds2 (ETab L m.key m.state) ys sv)
    {dn nn : Nat} (hdn : L.find? (Ty.next m.state) = some (dn, nn))
    {init : Term} (hinit : RelV L m.state (Ty.up _ m.state_data m.initial) (init.denote M)) (dflt : Term)
    (hfx : EffectCodeRel (M := M) (L := L) m rc.effect) {dopt nopt : Nat}
    (hopt : L.find? (Ty.option (.dsl .effect [e])) = some (dopt, nopt)) :
    (SB : List (Slot 1)) → (svB : List (Bool × List Val)) → (ysB : List m.key.den) →
    (prevS : List (Slot 1)) → (svP : List (Bool × List Val)) → (ysP : List m.key.den) →
    {firsts : List Term} → {outs : List ((InstSlot × Term) × Term)} →
    SlotsDen M SB svB → Holds2 (EBag L m.key) ysB svB →
    SlotsDen M prevS svP → Holds2 (EBag L m.key) ysP svP →
    firstSlots L m.key prevS SB = .ok firsts →
    Forall2 (fun p o => reactAt L m rc dn So init dflt (.ctor dopt 1 []) records now evc p = .ok o) (SB.zip firsts)
      outs →
    (∀ o ∈ outs, Holds M o.2) →
    ∃ svN svX E, SlotsDen M ((outs.map (·.1.1)).map InstSlot.slot) svN ∧ svN.length = SB.length ∧ (∀ p ∈ svN, p.2.length = 2) ∧
      dedupBy (Ty.semWith Dsl.base m.key).2 ((ysP ++ ysB).map (Ty.down _ m.key_data)) =
        dedupBy (Ty.semWith Dsl.base m.key).2 (ysP.map (Ty.down _ m.key_data)) ++ E ∧
      Holds2 (ETab L m.key m.state) (E.map (entryUp m (instancesOf T m tbl) recs tnow ev)) svN ∧
      SlotsDen M ((outs.map fun ((sl, x), _) => (⟨sl.flag, sl.key, x⟩ : StartSlot)).map StartSlot.slot) svX ∧
      Holds2 (EStart (L := L) m (instancesOf T m tbl) recs tnow ev) E svX
  | [], [], ysB, prevS, svP, ysP, firsts, outs, _, hyB, _, _, hfs, ho, _ => by
    cases ysB with
    | cons _ _ => exact hyB.elim
    | nil =>
      simp only [firstSlots, pure, Except.pure, Except.ok.injEq] at hfs
      subst hfs
      cases outs with
      | cons _ _ => exact ho.elim
      | nil => exact ⟨[], [], [], trivial, rfl, by simp, by simp, trivial, trivial, trivial⟩
  | (f, xs) :: SB, (b, vs) :: svB, ysB, prevS, svP, ysP, firsts, outs, ⟨hf, hxs, hSB⟩, hyB, hSP, hyP, hfs,
      ho, hc => by
    obtain ⟨kc, h1, hfs⟩ := bind_ok.1 hfs
    obtain ⟨eqs, h2, hfs⟩ := bind_ok.1 hfs
    obtain ⟨rest, h3, hfs⟩ := bind_ok.1 hfs
    cases pure_ok.1 hfs
    match outs, ho with
    | o :: outs, ⟨ho1, hos⟩ =>
    have hc' : ∀ o ∈ outs, Holds M o.2 := fun o h => hc o (by simp [h])
    obtain ⟨⟨sl, fx⟩, cj⟩ := o
    obtain ⟨kt, et, hsl, -⟩ := reactAt_shape m ho1
    subst hsl
    have hSP' : SlotsDen M (prevS ++ [(f, xs)]) (svP ++ [(b, vs)]) := slotsDen_append hSP ⟨hf, hxs, trivial⟩
    have hden2 : Term.denotes M (⟨[kt, et], rfl⟩ : SlotItems 2).1 = [kt.denote M, et.denote M] := rfl
    cases b with
    | false =>
      obtain ⟨svN, svX, E, hN, hl, hwN, hE, hhN, hX, hhX⟩ := assemble m hpl rc hon recs tnow ev hrec hnow hev tbl hS
        hp hh hdn hinit dflt hfx hopt SB svB ysB _ _ ysP hSB (by simpa [Holds2, occupied] using hyB) hSP'
        (holds2_append_unoccupied hyP vs) h3 hos hc'
      have hf0 : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool false := by simp [Term.denote, hf, Val.toBool]
      refine ⟨(false, [kt.denote M, et.denote M]) :: svN, (false, [kt.denote M, fx.denote M]) :: svX, E, ⟨hf0, hden2, hN⟩,
        by simp [hl], ?_, hE, ?_, ⟨hf0, rfl, hX⟩, by simpa [Holds2, occupied] using hhX⟩
      · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact hwN p hp
      · simpa [Holds2, occupied] using hhN
    | true =>
      match ysB, hyB with
      | y :: ysB, ⟨⟨z, hz, hyz⟩, hys⟩ =>
      subst hz
      obtain ⟨t0, rfl⟩ := xs.one
      simp only [Term.denotes, List.cons.injEq, and_true] at hxs
      simp only [SlotItems.getElem_mk, List.getElem_cons_zero] at h1
      have hkc : Smt.Rel M L m.key y kc := (rel_ofTerm (need_ok.1 h1) _).2 (hxs ▸ hyz)
      have hprev := prev_eqs m hkc prevS svP ysP hSP hyP h2
      obtain ⟨svN, svX, E, hN, hl, hwN, hE, hhN, hX, hhX⟩ := assemble m hpl rc hon recs tnow ev hrec hnow hev tbl hS
        hp hh hdn hinit dflt hfx hopt SB svB ysB _ _ (ysP ++ [y]) hSB hys hSP'
        (holds2_append_occupied hyP ⟨z, rfl, hyz⟩) h3 hos hc'
      have hany : (dedupBy (Ty.semWith Dsl.base m.key).2 (ysP.map (Ty.down _ m.key_data))).any
          ((Ty.semWith Dsl.base m.key).2 (Ty.down _ m.key_data y)) = ysP.any fun y' => Ty.deq m.key y' y := by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨a, ha, hya⟩
          obtain ⟨y', hy', rfl⟩ := List.mem_map.1 ((mem_dedupBy (Ty.beq_plain _ hpl) _ _).1 ha)
          exact ⟨y', hy', by rw [deq_down, beq_symm_plain hpl]; exact hya⟩
        · rintro ⟨y', hy', hd⟩
          refine ⟨_, (mem_dedupBy (Ty.beq_plain _ hpl) _ _).2 (List.mem_map.2 ⟨y', hy', rfl⟩), ?_⟩
          rw [deq_down, beq_symm_plain hpl] at hd; exact hd
      have hsplit : (ysP ++ y :: ysB).map (Ty.down _ m.key_data) =
          ((ysP ++ [y]) ++ ysB).map (Ty.down _ m.key_data) := by simp
      rw [hsplit, hE, List.map_append, List.map_singleton, dedupBy_append_one, hany]
      have hfirst : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool !(ysP.any fun y' => Ty.deq m.key y' y) := by
        simp only [Term.denote_share, Term.denote, hf, hprev, Val.toBool, Bool.true_and]
      cases hb : ysP.any fun y' => Ty.deq m.key y' y with
      | true =>
        have hf0 : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool false := by rw [hfirst, hb]; rfl
        refine ⟨(false, [kt.denote M, et.denote M]) :: svN, (false, [kt.denote M, fx.denote M]) :: svX, E,
          ⟨hf0, hden2, hN⟩, by simp [hl], ?_, by simp, ?_, ⟨hf0, rfl, hX⟩, by simpa [Holds2, occupied] using hhX⟩
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hwN p hp
        · simpa [Holds2, occupied] using hhN
      | false =>
        have hk : RelV L m.key (Ty.up _ m.key_data (Ty.down _ m.key_data y)) z := by rw [Ty.up_down]; exact hyz
        obtain ⟨kt', et', hsl, hkt, het, -, hfxr⟩ := react_at (T := T) m hpl rc hon recs tnow ev hrec hnow hev tbl hS
          hp hh hdn hinit dflt hfx hopt hf (by simp [Term.denotes, hxs]) _ hk ho1
          (hc ((⟨Term.share (.and f (allT (eqs.map .not))), kt, et⟩, fx), cj) (by simp))
        simp only [InstSlot.mk.injEq] at hsl
        obtain ⟨-, rfl, rfl⟩ := hsl
        have hf1 : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool true := by rw [hfirst, hb]; rfl
        refine ⟨(true, [z, et.denote M]) :: svN, (true, [z, fx.denote M]) :: svX, Ty.down _ m.key_data y :: E,
          ⟨hf1, by simp [Term.denotes, hkt], hN⟩, by simp [hl], ?_, by simp, ?_,
          ⟨hf1, by simp [Term.denotes, hkt], hX⟩, ⟨⟨z, fx.denote M, rfl, hk, hfxr⟩, hhX⟩⟩
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hwN p hp
        · exact ⟨⟨z, et.denote M, rfl, hk, het⟩, hhN⟩
  | [], _ :: _, _, _, _, _, _, _, h, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _, _, _ =>
    h.elim

theorem reactKey_key (m : MachineV r e) (hpl : m.key.plain = true) (insts : List (Step.Instance m)) (recs : r.den0)
    (tnow : Int) (ev : e.den0) (k : m.key.den0) : (Step.reactKey m insts recs tnow ev k).1.key = k := by
  unfold Step.reactKey
  cases h : insts.find? (fun i => (Ty.semWith Dsl.base m.key).2 k i.key) with
  | none => rfl
  | some i =>
    have hki : i.key = k := by
      have := List.find?_some h
      exact ((Ty.beq_plain _ hpl _ _).1 this).symm
    simp only
    split <;> simp [Step.enter, hki]

theorem slotsDen_replicate {w : Nat} (b : Bool) (ts : SlotItems w) (hb : Term.denote M (.bool b) = .bool b) :
    (j : Nat) → SlotsDen M (List.replicate j (Term.bool b, ts)) (List.replicate j (b, Term.denotes M ts.1))
  | 0 => trivial
  | j + 1 => ⟨hb, rfl, slotsDen_replicate b ts hb j⟩

/-- T2 for a machine's reaction to an event: wherever the condition holds, the new table term denotes a table whose
instances, in key order, are the machine's instances after the step. -/
theorem react_step (m : MachineV r e) (hor : m.key.orderable = true) {rc : ReactCode m}
    {crc : Term} (hrc : ReactCode.of L m = .ok (rc, crc)) (hcrc : Holds M crc) (recs : r.den0) (tnow : Int) (ev : e.den0)
    {records now evT : Term} (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M))
    (hnow : now.denote M = .int tnow) (hevT : RelV L e (Ty.up _ m.event_data ev) (evT.denote M))
    (tbl : m.table.den0) {x : Term} (htbl : RelV L m.table (Ty.up _ m.table_data tbl) (x.denote M))
    {me : MachineEnv L m} {o : ReactOut} {cond : Term} (henc : encodeReact L m me rc x records now evT = .ok (o, cond))
    (hc : Holds M cond) :
    (∃ tbl', RelV L m.table (Ty.up _ m.table_data tbl') (o.table.denote M) ∧
      instancesOf T m tbl' = (Step.machineStep T recs tnow ev m (instancesOf T m tbl)).1) ∧
    ∃ svX E, SlotsDen M (o.starts.map StartSlot.slot) svX ∧
      Holds2 (EStart (L := L) m (instancesOf T m tbl) recs tnow ev) E svX ∧
      E.Perm (Ty.sortBy T m.key (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (recs, ())))) := by
  have hpl := Ty.plain_of_orderable _ hor
  have hkd := m.key_data
  -- The codes.
  obtain ⟨⟨ic, c1⟩, g1, hrc⟩ := bind_ok.1 hrc
  obtain ⟨⟨oc, c2⟩, g2, hrc⟩ := bind_ok.1 hrc
  obtain ⟨⟨xc, c4⟩, g4, hrc⟩ := bind_ok.1 hrc
  cases pure_ok.1 hrc
  obtain ⟨hc1, hc23⟩ := (holds_andT _ _).1 hcrc
  obtain ⟨hc2, hc4⟩ := (holds_andT _ _).1 hc23
  have hfx := effect_codeRel (M := M) m g4 hc4
  have hbagd : (Ty.fn [r] (.bag m.key)).isData = true := m.instances.ht
  have hi := m.instances.code_fn hbagd g1 hc1
  have hon := m.on.code_fn m.on.ht g2 hc2
  -- The encoding's parts.
  obtain ⟨d, n, dt, h1, dn, nn, h3, db, nb, dtb, h8, h13, dflt, h10, kd, h14⟩ := me
  obtain ⟨⟨dopt, nopt⟩, h3', henc⟩ := bind_ok.1 henc
  obtain ⟨rcd, h4, henc⟩ := bind_ok.1 henc
  obtain ⟨evc, h5, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨bag, c0⟩, h6, henc⟩ := bind_ok.1 henc
  obtain ⟨bagT, h7, henc⟩ := bind_ok.1 henc
  obtain ⟨init, h9, henc⟩ := bind_ok.1 henc
  obtain ⟨firsts, h11, henc⟩ := bind_ok.1 henc
  obtain ⟨slots, h12, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨hc0, hcs⟩ := (holds_andT _ _).1 hc
  have hnb : nb ≤ n := h13
  have hrcd : Smt.Rel M L r (Ty.up _ m.records_data recs) rcd := (rel_ofTerm (need_ok.1 h4) _).2 hrec
  have hevc : Smt.Rel M L e (Ty.up _ m.event_data ev) evc := (rel_ofTerm (need_ok.1 h5) _).2 hevT
  -- The bag `instances` returns.
  have hargs : (Ty.tuple [r]).isData = true := by simp [Ty.isData, Ty.isDatas, m.records_data]
  have hbagT : (Ty.bag m.key).isData = true := by simp [Ty.isData, hkd]
  have hbag : Smt.Rel M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (recs, ()))) bag := by
    have hrels : Smt.Rels M L [r] (Ty.up (.tuple [r]) hargs (recs, ())) (rcd, ()) := by
      show Smt.Rel M L _ (Ty.up (.tuple [r]) hargs (recs, ())).1 rcd ∧ True
      erw [Ty.up_tuple _ _ _ m.records_data rfl]; exact ⟨hrcd, trivial⟩
    have := hi _ _ hrels bag c0 h6 hc0
    erw [Ty.up_fn _ _ _ hargs hbagT] at this
    exact this
  have hbag' : Smt.Rel M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (recs, ()))) bagT :=
    (rel_term (need_ok.1 h7) _).1 hbag
  obtain ⟨svB, ysB, hSB, hlB, hwB, hpB, hyB⟩ := bag_view hbag' h8
  -- The old table.
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_data tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' h1
  rw [← instSlotsOf_slot] at hS
  -- The new slots.
  obtain ⟨svN, svX, E, hN, hlN, hwN, hE, hhN, hX, hhX⟩ := assemble (T := T) m hpl _ hon recs tnow ev hrec hnow hevc
    tbl hS hp hh h3 (initial_rel m (need_ok.1 h9)) dflt hfx (need_ok.1 h3') _ svB ysB [] [] [] hSB hyB trivial trivial h11
    (mapM_ok _ _ _ h12) (fun o ho => (holds_allT _).1 hcs o.2 (List.mem_map.2 ⟨o, ho, rfl⟩))
  simp only [List.nil_append, List.map_nil] at hE
  rw [show dedupBy (Ty.semWith Dsl.base m.key).2 [] = [] from rfl, List.nil_append] at hE
  -- The step's instances.
  let keys := Ty.sortBy T m.key (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (recs, ())))
  let O := keys.map fun k => (Step.reactKey m (instancesOf T m tbl) recs tnow ev k).1
  have hO : (Step.machineStep T recs tnow ev m (instancesOf T m tbl)).1 = O := by
    simp [Step.machineStep, O, keys, List.map_map]
  have hentries : instEntries m O = keys.map fun k => (k, (Step.reactKey m (instancesOf T m tbl) recs tnow ev k).1.state) := by
    simp only [instEntries, O, List.map_map]
    exact List.map_congr_left fun k _ => by simp [Function.comp_apply, reactKey_key m hpl]
  have hnd : keys.Nodup := by
    have : (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (recs, ()))).Nodup :=
      (dedupBy_pairwise (Ty.semWith Dsl.base m.key).2 _).imp fun {a _} hab heq => by
        subst heq; rw [(Ty.beq_plain _ hpl a a).2 rfl] at hab; cases hab
    exact (List.mergeSort_perm _ _).nodup_iff.2 this
  have hU : KeysUnique (Ty.semWith Dsl.base m.key).2 (instEntries m O) := by
    rw [hentries]
    unfold KeysUnique
    rw [List.pairwise_map]
    exact hnd.imp fun {a b} hab => ⟨by
      cases h : (Ty.semWith Dsl.base m.key).2 a b
      · rfl
      · exact absurd ((Ty.beq_plain _ hpl _ _).1 h) hab, by
      cases h : (Ty.semWith Dsl.base m.key).2 b a
      · rfl
      · exact absurd ((Ty.beq_plain _ hpl _ _).1 h).symm hab⟩
  have hsorted : O.Pairwise fun a b => keyLE T m a b = true := by
    have trans : ∀ a b c : m.key.den0, (Ty.cmp T m.key a b).isLE = true → (Ty.cmp T m.key b c).isLE = true →
        (Ty.cmp T m.key a c).isLE = true := fun _ _ _ h1 h2 => Std.TransCmp.isLE_trans (cmp := Ty.cmp T m.key) h1 h2
    have total : ∀ a b : m.key.den0, ((Ty.cmp T m.key a b).isLE || (Ty.cmp T m.key b a).isLE) = true := by
      intro a b
      rw [Std.OrientedCmp.eq_swap (cmp := Ty.cmp T m.key) (a := a) (b := b)]
      cases Ty.cmp T m.key b a <;> rfl
    have := List.pairwise_mergeSort trans total (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (recs, ())))
    simp only [O, List.pairwise_map, keyLE, reactKey_key m hpl]
    exact this
  have hb : (ysB.map (Ty.down _ hkd)).Perm (m.instances.fn (recs, ())) := by
    have := hpB.map (Ty.down _ hkd)
    rw [Ty.up_bag _ hbagT hkd] at this
    erw [map_down_up m.key hkd] at this
    exact this
  have hEp : E.Perm keys := by
    rw [← hE]
    exact (dedupBy_perm (Ty.beq_plain _ hpl) hb).trans
      (List.mergeSort_perm _ (fun a b => (Ty.cmp T m.key a b).isLE)).symm
  refine ⟨⟨m.tableOf O hU, ?_, by rw [hO]; exact instancesOf_entries T m O ⟨hsorted, hU⟩⟩, svX, E,
    by simpa [List.map_map, Function.comp_def, StartSlot.slot] using hX, hhX, hEp⟩
  -- The new table term.
  obtain ⟨hf1, m1, hft1⟩ := collD_ok h1
  have hpad := slotsDen_replicate (M := M) false (⟨[kd, dflt], rfl⟩ : SlotItems 2) rfl (n - nb)
  have hlS : (slotsOf db dtb nb 1 bagT).length = nb := by simp [slotsOf]
  refine ⟨d, n, dt, m1, svN ++ List.replicate (n - nb) (false, Term.denotes M [kd, dflt]), hf1, hft1, ?_,
    slotsTerm_den d dt (by rw [List.map_append, List.map_replicate]; exact slotsDen_append hN hpad), ?_, E.map (entryUp m (instancesOf T m tbl) recs tnow ev), ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, hlN, hlS]; omega
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hwN p hp
    · obtain ⟨-, rfl⟩ := List.mem_replicate.1 hp; rfl
  · -- The new entries are the step's, in another order.
    have hup : (Ty.up _ m.table_data (m.tableOf O hU)).1 =
        (instEntries m O).map fun p => (Ty.up _ hkd p.1, Ty.up _ m.state_data p.2) :=
      Ty.up_table m.key m.state m.table_data hkd m.state_data (m.tableOf O hU)
    rw [hup, hentries, List.map_map]
    exact hEp.map _
  · have hocc : occupied (svN ++ List.replicate (n - nb) (false, Term.denotes M [kd, dflt])) = occupied svN := by
      simp [occupied, List.filterMap_append]
    unfold Holds2; rw [hocc]; exact hhN

end

end Tazuna.Smt
