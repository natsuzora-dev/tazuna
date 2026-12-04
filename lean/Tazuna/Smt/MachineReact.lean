import Tazuna.Smt.MachineInvariants

/-! A machine's reaction to an event as the step runs it: each slot's terms denote the instance the step reaches at
its key, and its condition is exact (`react_at`); the new table with its start slots is the step's (`react_step`). -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

/-- Looking a key up in the old table's slots: some occupied slot's key equals it exactly when the table's entries
hold it, and the picked entry is the first such entry's. -/
theorem lookup_slots (m : MachineV r e) {hkT : m.key.termCoded = true} {kc : Code L m.key} {k : m.key.den}
    (hk : Smt.Rel M L m.key k kc) (dflt : Term (L.sort m.state)) :
    (So : List (InstanceSlot L m)) → (sv : List (Bool × List Val)) →
    (hits : List (Term .bool × Term .bool × Term (L.sort m.state))) →
    (ys : List (m.key.den × m.state.den)) → SlotsDen M (So.map InstanceSlot.slot) sv →
    Forall2 (fun sl h => hitAt L m hkT kc sl = .ok h) So hits → Forall2 (ETab L m.key m.state) ys (occupied sv) →
    (anyT (hits.map fun (g, h, _) => .and g h)).denote M = .bool (ys.any fun y => Ty.deq m.key y.1 k) ∧
      ∀ y, ys.find? (fun y => Ty.deq m.key y.1 k) = some y →
        RelV L m.state y.2 ((Term.pickT dflt hits).denote M)
  | [], [], [], ys, _, _, hy => by
    cases ys with
    | nil => exact ⟨rfl, fun _ h => by simp at h⟩
    | cons _ _ => exact hy.elim
  | ⟨g, tk, te⟩ :: So, (b, vs) :: sv, (g', hq, ent) :: hits, ys, ⟨hg, hxs, hS⟩, ⟨hh, hhs⟩, hy => by
    obtain ⟨q, h2, hh⟩ := bind_ok.1 hh
    cases pure_ok.1 hh
    cases b with
    | false =>
      obtain ⟨ih1, ih2⟩ := lookup_slots m hk dflt So sv hits ys hS hhs (by simpa [occupied] using hy)
      refine ⟨?_, fun y hy' => ?_⟩
      · simp only at ih1
        simp only [List.map_cons, anyT, Term.denote, hg, ih1, Val.toBool, Bool.false_and, Bool.false_or]
      · simp only [Term.pickT, Term.denote, hg, Val.toBool, Bool.false_and]; exact ih2 y hy'
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hz, hyk, hye⟩, hys⟩ =>
        obtain ⟨ih1, ih2⟩ := lookup_slots m hk dflt So sv hits ys hS hhs hys
        rw [hz] at hxs
        simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
        obtain ⟨htk, hte⟩ := hxs
        have hkt : Smt.Rel M L m.key y.1 (Code.ofSorted m.key tk hkT) := by
          exact (rel_ofSorted _).2 (htk ▸ hyk)
        have hq := eqCode_rel hkt hk h2
        refine ⟨?_, fun y' hy' => ?_⟩
        · simp only at ih1
          simp only [List.map_cons, anyT, Term.denote, hg, hq, ih1, Val.toBool, Bool.true_and, List.any_cons]
        · simp only [Term.pickT, Term.denote, hg, hq, Val.toBool, Bool.true_and]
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

/-- What the terms of a timer value read: whether there is one, and its deadline and the state it enters. -/
theorem timer_view (m : MachineV r e) {dopt n1 dtm n2 : Nat}
    (h1 : L.find? (Ty.option (Ty.timer m.state)) = some (dopt, n1)) (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (a : (Ty.option (Ty.timer m.state)).den0) {tm : Term (.dt dopt)} (ha : RelV L _ (Ty.up _ m.timer_data a) (tm.denote M)) :
    (Term.is dopt 0 tm).denote M = .bool (Step.timerVal a).isSome ∧
      ∀ dl tg, Step.timerVal a = some (dl, tg) →
        (Term.sel (s := .int) dtm 0 0 (Term.sel (s := .dt dtm) dopt 0 0 tm)).denote M = .int dl ∧
        RelV L m.state (Ty.up _ m.state_data tg)
          ((Term.sel (s := L.sort m.state) dtm 0 1 (Term.sel (s := .dt dtm) dopt 0 0 tm)).denote M) := by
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

theorem ctx_rel (m : MachineV r e) {key : Term (L.sort m.key)} {st : Term (L.sort m.state)} {records : Term (L.sort r)} {now : Term .int} {k : m.key.den0} {sv : m.state.den0} {recs : r.den0}
    {tnow : Int} (hk : RelV L m.key (Ty.up _ m.key_data k) (key.denote M))
    (hs : RelV L m.state (Ty.up _ m.state_data sv) (st.denote M))
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow)
    {cx : Code L (Ty.machineContext r m.key m.state)} (h : instContextT L m key st records now = .ok cx) :
    Smt.Rel M L _ (Ty.up _ m.ctx_data (.inl (recs, k, sv, tnow, ()))) cx := by
  have hctx := ctorOf_rel (L := L) (M := M) (vs := [[r, m.key, m.state, .point .ms]]) ⟨0, by simp⟩ _ _ h
    (Ty.up _ m.records_data recs, Ty.up _ m.key_data k, Ty.up _ m.state_data sv, tnow, ())
    ⟨_, _, rfl, hrec, _, _, rfl, hk, _, _, rfl, hs, _, _, rfl, hnow, rfl⟩
  rw [← up_mctx m m.ctx_data] at hctx
  exact hctx

/-- The timer context of an instance, read at the level codes relate to. -/
theorem up_tctx (m : MachineV r e) (k : m.key.den0) (st : m.state.den0) (recs : r.den0) :
    Ty.up _ m.tctx_data (.inl (recs, k, st, ()) : (Ty.timerContext r m.key m.state).den0) =
      Alts.inj (vs := [[r, m.key, m.state]]) ⟨0, by simp⟩
        (Ty.up _ m.records_data recs, Ty.up _ m.key_data k, Ty.up _ m.state_data st, ()) := by
  refine (Ty.up_inl 14 [r, m.key, m.state] [r, m.key, m.state] [] m.tctx_data
    (by simp [Ty.isData, Ty.isDatas, m.key_data, m.state_data, m.records_data]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  refine (Ty.up_tuple _ _ _ m.records_data (by simp [Ty.isData, Ty.isDatas, m.key_data, m.state_data]) _).trans
    (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ m.key_data (by simp [Ty.isData, Ty.isDatas, m.state_data]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ m.state_data rfl _)

theorem tctx_rel (m : MachineV r e) {key : Term (L.sort m.key)} {st : Term (L.sort m.state)} {records : Term (L.sort r)} {k : m.key.den0} {sv : m.state.den0} {recs : r.den0}
    (hk : RelV L m.key (Ty.up _ m.key_data k) (key.denote M))
    (hs : RelV L m.state (Ty.up _ m.state_data sv) (st.denote M))
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M))
    {cx : Code L (Ty.timerContext r m.key m.state)} (h : timerContextT L m key st records = .ok cx) :
    Smt.Rel M L _ (Ty.up _ m.tctx_data (.inl (recs, k, sv, ()))) cx := by
  have hctx := ctorOf_rel (L := L) (M := M) (vs := [[r, m.key, m.state]]) ⟨0, by simp⟩ _ _ h
    (Ty.up _ m.records_data recs, Ty.up _ m.key_data k, Ty.up _ m.state_data sv, ())
    ⟨_, _, rfl, hrec, _, _, rfl, hk, _, _, rfl, hs, rfl⟩
  rw [← up_tctx m] at hctx
  exact hctx

theorem tctx_rels (m : MachineV r e) {x : (Ty.timerContext r m.key m.state).den0} {cx : Code L _}
    (hcx : Smt.Rel M L _ (Ty.up _ m.tctx_data x) cx) (h : (Ty.tuple [Ty.timerContext r m.key m.state]).isData = true) :
    Smt.Rels M L [Ty.timerContext r m.key m.state] (Ty.up (.tuple [_]) h (x, ())) (cx, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [Ty.timerContext r m.key m.state]) h (x, ())).1 cx ∧ True
  erw [Ty.up_tuple _ _ _ m.tctx_data rfl]; exact ⟨hcx, trivial⟩

/-- A `due` code applied to an instance's timer context. -/
theorem due_app (m : MachineV r e) (t : TimersV m.key m.state r)
    {tc : Code L (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state)))}
    (htc : Smt.Rel M L _ (Ty.up _ t.due.ht t.due.fn) tc) {x : (Ty.timerContext r m.key m.state).den0}
    {cx : Code L _} (hcx : Smt.Rel M L _ (Ty.up _ m.tctx_data x) cx) {a : Code L _} {c : Term .bool}
    (h : tc (cx, ()) = .ok (a, c)) (hc : Holds M c) : Smt.Rel M L _ (Ty.up _ m.timer_data (t.due.fn (x, ()))) a := by
  have hargs : (Ty.tuple [Ty.timerContext r m.key m.state]).isData = true := by simp [Ty.isData, Ty.isDatas, m.tctx_data]
  have := htc _ _ (tctx_rels m hcx hargs) a c h hc
  erw [Ty.up_fn _ _ _ hargs m.timer_data] at this
  exact this

/-- The on code applied to an instance's context and the event. -/
theorem on_app (m : MachineV r e) {oc : Code L (Ty.fn [Ty.machineContext r m.key m.state, e] (Ty.next m.state))}
    (hon : Smt.Rel M L _ (Ty.up _ m.on.ht m.on.fn) oc) {x : (Ty.machineContext r m.key m.state).den0} {ev : e.den0}
    {cx : Code L _} (hcx : Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx) {evc : Code L e}
    (hev : Smt.Rel M L e (Ty.up _ m.event_data ev) evc) {o : Code L _} {c : Term .bool}
    (h : oc (cx, evc, ()) = .ok (o, c)) (hc : Holds M c) : Smt.Rel M L _ (Ty.up _ m.next_data (m.on.fn (x, ev, ()))) o := by
  have hargs : (Ty.tuple [Ty.machineContext r m.key m.state, e]).isData = true := by
    simp [Ty.isData, Ty.isDatas, m.ctx_data, m.event_data]
  have hrels : Smt.Rels M L [Ty.machineContext r m.key m.state, e] (Ty.up (.tuple [_, _]) hargs (x, ev, ())) (cx, evc, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineContext r m.key m.state, e]) hargs (x, ev, ())).1 cx ∧
      Smt.Rels M L [e] (Ty.up (.tuple [Ty.machineContext r m.key m.state, e]) hargs (x, ev, ())).2 (evc, ())
    erw [Ty.up_tuple _ _ _ m.ctx_data (by simp [Ty.isData, Ty.isDatas, m.event_data])]
    refine ⟨hcx, ?_⟩
    show Smt.Rel M L _ (Ty.up (.tuple [e]) (by simp [Ty.isData, Ty.isDatas, m.event_data]) (ev, ())).1 evc ∧ True
    erw [Ty.up_tuple _ _ _ m.event_data rfl]; exact ⟨hev, trivial⟩
  have := hon _ _ hrels o c h hc
  erw [Ty.up_fn _ _ _ hargs m.next_data] at this
  exact this

/-- The effects the instance of key `k` starts on an event, as the effect code returns them: the effects of the
state it enters (an instance starts at `initial`, or `on` gives Enter), else none. -/
def startedOf (m : MachineV r e) (insts : List (Step.Instance m)) (recs : r.den0) (tnow : Int) (ev : e.den0)
    (k : m.key.den0) : List (EffectV e) :=
  match insts.find? ((Ty.semWith Dsl.base m.key).2 k ·.key) with
  | some i => match m.on.fn (.inl (recs, i.key, i.state, tnow, ()), ev, ()) with
    | .inr (.inl (s, ())) => m.effect.apply (.inl (recs, i.key, s, tnow, ()), ())
    | _ => []
  | none => m.effect.apply (.inl (recs, k, m.initial, tnow, ()), ())

/-- The effects the step starts for the key `k` are those `startedOf` gives, sent by the instance of `k`. -/
theorem reactKey_effects (m : MachineV r e) (hpl : m.key.plain = true) (insts : List (Step.Instance m)) (recs : r.den0)
    (tnow : Int) (ev : e.den0) (k : m.key.den0) :
    (Step.reactKey m insts recs tnow ev k).2 =
      (startedOf m insts recs tnow ev k).map (.machine m.name ⟨m.key, k⟩, ·) := by
  unfold Step.reactKey startedOf
  cases h : insts.find? (fun i => (Ty.semWith Dsl.base m.key).2 k i.key) with
  | none => rfl
  | some i =>
    have hki : i.key = k := by
      have := List.find?_some h
      exact ((Ty.beq_plain _ hpl _ _).1 this).symm
    subst hki
    simp only
    cases hon : m.on.fn (.inl (recs, i.key, i.state, tnow, ()), ev, ()) with
    | inl _ => rfl
    | inr x => match x with
      | .inl (s, ()) => rfl
      | .inr y => nomatch y

/-- The effect code relates to the machine's effect at every context. -/
def EffectCodeRel (m : MachineV r e) (xc : Code L (Ty.fn [Ty.machineContext r m.key m.state] (.list (.dsl .effect [e]))))
    : Prop :=
  ∀ (x : (Ty.machineContext r m.key m.state).den0) (cx : Code L _), Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx →
    ∀ o c, xc (cx, ()) = .ok (o, c) → Holds M c → Smt.Rel M L _ (m.effect.apply (x, ())) o

theorem effect_codeRel (m : MachineV r e) {xc : Code L _} {c : Term .bool} (h : m.effect.code L = .ok (xc, c)) (hc : Holds M c) :
    EffectCodeRel (M := M) (L := L) m xc := by
  intro x cx hcx o c' ho hc'
  have hargs : (Ty.tuple [Ty.machineContext r m.key m.state]).isData = true := m.effect.hps
  have hrels : Smt.Rels M L [Ty.machineContext r m.key m.state] (Ty.up (.tuple [_]) m.effect.hps (x, ())) (cx, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineContext r m.key m.state]) hargs (x, ())).1 cx ∧ True
    erw [Ty.up_tuple _ _ _ m.ctx_data rfl]; exact ⟨hcx, trivial⟩
  exact m.effect.code_apply h hc (x, ()) (cx, ()) hrels ho hc'

/-- The empty list of effects and its term. -/
theorem nil_rel {nilT : Term (L.sort (.list (.dsl .effect [e])))} {c : Term .bool}
    (h : listOf L (.dsl .effect [e]) [] = .ok (nilT, c)) : RelV L (.list (.dsl .effect [e])) [] (nilT.denote M) := by
  have hc : Holds M c := by
    obtain ⟨_, -, h'⟩ := bind_ok.1 h
    obtain ⟨_, -, h'⟩ := bind_ok.1 h'
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte] at h'
    cases pure_ok.1 h'
    exact holds_tt
  exact listOf_rel (xs := []) (ts := []) trivial h hc

/-- The term of a machine's initial state denotes it. -/
theorem initial_rel (m : MachineV r e) {init : Term (L.sort m.state)}
    (h : embedT L m.state (Ty.up _ m.state_data m.initial) = some init) :
    RelV L m.state (Ty.up _ m.state_data m.initial) (init.denote M) := by
  obtain ⟨w, hw, hiw⟩ := embedT_denote h M
  rw [hiw]; exact embed_rel _ _ _ hw

/-- Whether the functions the step applies to the key `k` fit: `on` where an instance has the key, and `effect` at
the state the instance enters (`initial` for a new one), only where it enters one. -/
def keyFits (S : Ty → Nat) (m : MachineV r e) (insts : List (Step.Instance m)) (recs : r.den0) (tnow : Int)
    (ev : e.den0) (k : m.key.den0) : Prop :=
  match insts.find? ((Ty.semWith Dsl.base m.key).2 k ·.key) with
  | some i => m.on.appFits S (.inl (recs, i.key, i.state, tnow, ()), ev, ()) ∧
    match m.on.fn (.inl (recs, i.key, i.state, tnow, ()), ev, ()) with
    | .inr (.inl (s, ())) => m.effect.appFits S (.inl (recs, k, s, tnow, ()), ())
    | _ => True
  | none => m.effect.appFits S (.inl (recs, k, m.initial, tnow, ()), ())

/-- The exactness of the two codes a reaction slot applies, at related arguments. -/
structure ReactExact (m : MachineV r e) (rc : ReactCode L m) : Prop where
  on : ∀ (x : (Ty.machineContext r m.key m.state).den0) (ev : e.den0) cx evc,
    Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx → Smt.Rel M L e (Ty.up _ m.event_data ev) evc →
    ∀ o c, rc.on (cx, evc, ()) = .ok (o, c) → (Holds M c ↔ m.on.appFits L.count (x, ev, ()))
  effect : ∀ (x : (Ty.machineContext r m.key m.state).den0) cx, Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx →
    ∀ o c, rc.effect (cx, ()) = .ok (o, c) → (Holds M c ↔ m.effect.appFits L.count (x, ()))

/-- One occupied slot of the instances bag, holding the key `k`. Where its condition holds, its new table slot holds
`k` and the entry of the instance the step gives that key. Where the codes it applies are exact, its condition holds
exactly when the functions the step applies to `k` fit. -/
theorem react_at (m : MachineV r e) (hpl : m.key.plain = true) (rc : ReactCode L m)
    (hon : Smt.Rel M L _ (Ty.up _ m.on.ht m.on.fn) rc.on)
    (recs : r.den0) (tnow : Int) (ev : e.den0) {records : Term (L.sort r)} {now : Term .int}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow)
    {evc : Code L e} (hev : Smt.Rel M L e (Ty.up _ m.event_data ev) evc)
    (tbl : m.table.den0) {So : List (InstanceSlot L m)} {sv : List (Bool × List Val)}
    {ys : List (m.key.den × m.state.den)}
    (hS : SlotsDen M (So.map InstanceSlot.slot) sv) (hp : ys.Perm (Ty.up _ m.table_data tbl).1)
    (hh : Holds2 (ETab L m.key m.state) ys sv) (N : Found L (Ty.next m.state))
    {init : Term (L.sort m.state)} (hinit : RelV L m.state (Ty.up _ m.state_data m.initial) (init.denote M))
    (dflt : Term (L.sort m.state))
    (hfx : EffectCodeRel (M := M) (L := L) m rc.effect) {nilT : Term (L.sort (.list (.dsl .effect [e])))}
    (hnil : RelV L (.list (.dsl .effect [e])) [] (nilT.denote M))
    {f first : Term .bool} {kt : Term (L.sort m.key)} {zk : Val} (hf : f.denote M = .bool true)
    (hxs : [kt.denote M] = [zk])
    (k : m.key.den0) (hk : RelV L m.key (Ty.up _ m.key_data k) zk)
    {sl : InstanceSlot L m} {fx : Term (L.sort (.list (.dsl .effect [e])))} {cj : Term .bool}
    {hkT : m.key.termCoded = true}
    (hg : reactAt L m hkT rc N So init dflt nilT records now evc ((f, kt, ()), first) = .ok ((sl, fx), cj)) :
    (Holds M cj → ∃ et, sl = ⟨first, kt, et⟩ ∧ kt.denote M = zk ∧
      RelV L m.state
        (Ty.up _ m.state_data (Step.reactKey m (instancesOf T m tbl) recs tnow ev k).1.state) (et.denote M) ∧
      (Step.reactKey m (instancesOf T m tbl) recs tnow ev k).1.key = k ∧
      RelV L (.list (.dsl .effect [e])) (startedOf m (instancesOf T m tbl) recs tnow ev k) (fx.denote M)) ∧
    (ReactExact (M := M) (L := L) m rc → (Holds M cj ↔ keyFits L.count m (instancesOf T m tbl) recs tnow ev k)) := by
  simp only [List.cons.injEq, and_true] at hxs
  obtain ⟨hits, h2, hg⟩ := bind_ok.1 hg
  obtain ⟨octxT, h3, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨o, c1⟩, h5, hg⟩ := bind_ok.1 hg
  obtain ⟨nctxT, h7, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨xo, c3⟩, h12, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  generalize hfn : anyT (hits.map fun (g, h, _) => Term.and g h) = found at *
  generalize hold' : Term.pickT dflt hits = old at *
  have hot0 : ∀ v, Smt.Rel M L (Ty.next m.state) v o ↔ RelV L (Ty.next m.state) v ((N.view o).denote M) := fun v => by
    erw [Found.denote_view]; exact rel_sorted (h := rfl) v
  generalize N.view o = ot at *
  have hkr : RelV L m.key (Ty.up _ m.key_data k) (kt.denote M) := hxs ▸ hk
  have hkc : Smt.Rel M L m.key (Ty.up _ m.key_data k) (Code.ofSorted m.key kt hkT) := by
    exact (rel_ofSorted _).2 hkr
  obtain ⟨hfound, hpick⟩ := lookup_slots m hkc dflt So sv hits ys hS (mapM_ok _ _ _ h2) hh
  rw [hfn, hold'] at *
  have hlook := lookup_eq (T := T) m hpl tbl hp k
  rw [any_find?, hlook] at hfound
  have hcj : Holds M (Term.ite f (andT (.ite found c1 tt)
      (.ite (Term.or (.not found) (.is N.d 1 ot)) c3 tt)) tt) ↔
      Holds M (andT (.ite found c1 tt) (.ite (Term.or (.not found) (.is N.d 1 ot)) c3 tt)) := by
    simp [holds_ite, hf, Val.toBool]
  rw [hcj, holds_andT]
  unfold keyFits
  cases hfind : (instancesOf T m tbl).find? (fun i => (Ty.semWith Dsl.base m.key).2 k i.key) with
  | none =>
    rw [hfind] at hfound
    have hfd : found.denote M = .bool false := hfound
    have hreact : Step.reactKey m (instancesOf T m tbl) recs tnow ev k = Step.enter m recs tnow k m.initial := by
      unfold Step.reactKey; rw [hfind]
    have hstarted : startedOf m (instancesOf T m tbl) recs tnow ev k =
        m.effect.apply (.inl (recs, k, m.initial, tnow, ()), ()) := by
      unfold startedOf; rw [hfind]
    rw [hreact, hstarted]
    have hst : (Term.ite found (.ite (.is N.d 1 ot) (.sel N.d 1 0 ot) old) init).denote M = init.denote M := by
      simp only [Term.denote, hfd, Val.toBool, Bool.false_eq_true, ite_false]
    have hstr : RelV L m.state (Ty.up _ m.state_data m.initial) (init.denote M) := hinit
    have hcx := ctx_rel m hkr (hst ▸ hstr) hrec hnow h7
    have e1 : Holds M (.ite found c1 tt) := by
      simp [holds_ite, hfd, Val.toBool, holds_tt]
    have e2 : Holds M (.ite (Term.or (.not found) (.is N.d 1 ot)) c3 tt) ↔ Holds M c3 := by
      simp [holds_ite, Term.denote, hfd, Val.toBool]
    refine ⟨fun hc => ⟨_, rfl, hxs, ?_, rfl, ?_⟩, fun hx => ?_⟩
    · simp only [Step.enter]
      rw [hst]; exact hstr
    · have hxo := (rel_sorted (h := rfl) _).1 (hfx _ _ hcx _ _ h12 (e2.1 hc.2))
      simp only [Term.denote_share, Term.denote, hfd, Val.toBool, Bool.not_false, Bool.true_or, ite_true]
      exact hxo
    · simp only
      rw [e2, hx.effect _ _ hcx xo c3 h12]
      exact ⟨fun h => h.2, fun h => ⟨e1, h⟩⟩
  | some i =>
    rw [hfind] at hfound hlook
    have hfd : found.denote M = .bool true := hfound
    have hki : i.key = k := by
      have := List.find?_some hfind
      exact ((Ty.beq_plain _ hpl _ _).1 this).symm
    subst hki
    have hold := hpick _ (by rw [hlook]; rfl)
    have hocx := ctx_rel m hkr hold hrec hnow h3
    have hot := fun (hc1 : Holds M c1) => (hot0 _).1 (on_app m hon hocx hev h5 hc1)
    have e1 : Holds M (.ite found c1 tt) ↔ Holds M c1 := by
      simp [holds_ite, hfd, Val.toBool]
    unfold Step.reactKey startedOf
    rw [hfind, e1]
    simp only
    cases hon' : m.on.fn (.inl (recs, i.key, i.state, tnow, ()), ev, ()) with
    | inl u =>
      have hnext : ∀ hc1 : Holds M c1, ot.denote M = .ctor N.d 0 [] := fun hc1 => by
        have h := hot hc1; rw [hon'] at h; exact next_rel m N.h _ _ h
      refine ⟨fun hc => ⟨_, rfl, hxs, ?_, rfl, ?_⟩, fun hx => ⟨fun hc => ⟨(hx.on _ _ _ _ hocx hev o c1 h5).1 hc.1, trivial⟩,
        fun hp => ?_⟩⟩
      · simpa [Term.denote, hfd, hnext hc.1, Val.toBool] using hold
      · simp [Term.denote, hfd, hnext hc.1, Val.toBool]
        exact hnil
      · have hc1 := (hx.on _ _ _ _ hocx hev o c1 h5).2 hp.1
        exact ⟨hc1, by simp [holds_ite, Term.denote, hfd, hnext hc1, Val.toBool, holds_tt]⟩
    | inr x =>
      match x with
      | .inl (s', ()) =>
        have hent : ∀ hc1 : Holds M c1, ∃ vs, ot.denote M = .ctor N.d 1 [vs] ∧
            RelV L m.state (Ty.up _ m.state_data s') vs ∧
            (Holds M (.ite (Term.or (.not found) (.is N.d 1 ot)) c3 tt) ↔ Holds M c3) ∧
            (Term.ite found (.ite (.is N.d 1 ot) (.sel N.d 1 0 ot) old) init).denote M = vs := fun hc1 => by
          have h := hot hc1; rw [hon'] at h
          obtain ⟨vs, hvs, hvsr⟩ := next_rel m N.h _ _ h
          exact ⟨vs, hvs, hvsr, by simp [holds_ite, Term.denote, hfd, hvs, Val.toBool],
            by simp [Term.denote, hfd, hvs, Val.toBool]⟩
        refine ⟨fun hc => ?_, fun hx => ⟨fun hc => ?_, fun hp => ?_⟩⟩
        · obtain ⟨vs, hvs, hvsr, e2, hst⟩ := hent hc.1
          have hcx := ctx_rel m hkr (by rw [hst]; exact hvsr) hrec hnow h7
          have hxo : RelV L (.list (.dsl .effect [e])) _ (xo.denote M) :=
            (rel_sorted (h := rfl) _).1 (hfx _ _ hcx _ _ h12 (e2.1 hc.2))
          refine ⟨_, rfl, hxs, ?_, rfl, ?_⟩
          · simp only [Step.enter]
            simpa [Term.denote, hfd, hvs, Val.toBool] using hvsr
          · simpa [Term.denote, hfd, hvs, Val.toBool] using hxo
        · obtain ⟨vs, -, hvsr, e2, hst⟩ := hent hc.1
          have hcx := ctx_rel m hkr (by rw [hst]; exact hvsr) hrec hnow h7
          exact ⟨(hx.on _ _ _ _ hocx hev o c1 h5).1 hc.1, (hx.effect _ _ hcx xo c3 h12).1 (e2.1 hc.2)⟩
        · have hc1 := (hx.on _ _ _ _ hocx hev o c1 h5).2 hp.1
          obtain ⟨vs, -, hvsr, e2, hst⟩ := hent hc1
          have hcx := ctx_rel m hkr (by rw [hst]; exact hvsr) hrec hnow h7
          exact ⟨hc1, e2.2 ((hx.effect _ _ hcx xo c3 h12).2 hp.2)⟩
      | .inr y => nomatch y

theorem reactAt_shape (m : MachineV r e) {rc : ReactCode L m} {N : Found L (Ty.next m.state)}
    {So : List (InstanceSlot L m)} {init dflt : Term (L.sort m.state)}
    {noneT : Term (L.sort (.list (.dsl .effect [e])))} {records : Term (L.sort r)} {now : Term .int} {evc : Code L e} {f first : Term .bool}
    {kt : Term (L.sort m.key)} {sl : InstanceSlot L m}
    {fx : Term (L.sort (.list (.dsl .effect [e])))} {cj : Term .bool} {hkT : m.key.termCoded = true}
    (hg : reactAt L m hkT rc N So init dflt noneT records now evc ((f, kt, ()), first) = .ok ((sl, fx), cj)) :
    ∃ et, sl = ⟨first, kt, et⟩ := by
  repeat obtain ⟨_, _, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  exact ⟨_, rfl⟩

/-- Deduplicating one more value under a symmetric `eq`: it is kept when no earlier value equals it. -/
theorem dedupBy_append_one {α : Type} {eq : α → α → Bool} (hsymm : ∀ a b, eq a b = eq b a) (xs : List α) (x : α) :
    dedupBy eq (xs ++ [x]) = if (dedupBy eq xs).any (eq x) then dedupBy eq xs else dedupBy eq xs ++ [x] := by
  have e : (fun k' => eq x k' || eq k' x) = eq x := funext fun k' => by rw [hsymm k' x, Bool.or_self]
  simp only [dedupBy, List.foldl_append, List.foldl_cons, List.foldl_nil, dedupStep, e]
  split <;> rename_i h <;> simp [h]

/-- The terms that no earlier occupied slot holds the key: each earlier occupied item compared with it. -/
theorem prev_eqs (m : MachineV r e) (hkT : m.key.termCoded = true) {kc : Code L m.key} {k : m.key.den}
    (hk : Smt.Rel M L m.key k kc) :
    (prevS : List (Slot [L.sort m.key])) → (svP : List (Bool × List Val)) → (ysP : List m.key.den) →
    SlotsDen M prevS svP → Holds2 (EBag L m.key) ysP svP → {eqs : List (Term .bool)} →
    prevS.mapM (fun (f', x', ()) => do
      pure (Term.and f' (← eqCode L m.key (Code.ofSorted m.key x' hkT) kc)))
      = .ok eqs →
    (allT (eqs.map .not)).denote M = .bool !(ysP.any fun y => Ty.deq m.key y k)
  | [], [], ysP, _, hy, eqs, h => by
    cases ysP with
    | nil => simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
    | cons _ _ => exact hy.elim
  | (f, t0, ()) :: prevS, (b, vs) :: svP, ysP, ⟨hf, hxs, hS⟩, hy, eqs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨q, h1, h⟩ := bind_ok.1 h
    obtain ⟨qs, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨e', h4, h1⟩ := bind_ok.1 h1
    cases pure_ok.1 h1
    cases b with
    | false =>
      have ih := prev_eqs m hkT hk prevS svP ysP hS (by simpa [Holds2, occupied] using hy) h2
      simp only [List.map_cons, allT, Term.denote, hf, Val.toBool, Bool.false_and, Bool.not_false, Bool.true_and]
      rw [ih]
    | true =>
      match ysP, hy with
      | y :: ysP, ⟨⟨z, hz, hyz⟩, hys⟩ =>
        have ih := prev_eqs m hkT hk prevS svP ysP hS hys h2
        rw [hz] at hxs
        simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
        have hkt : Smt.Rel M L m.key y (Code.ofSorted m.key t0 hkT) := by
          exact (rel_ofSorted _).2 (hxs ▸ hyz)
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

/-- An item's start, as a start slot relates to it: its key `κ` and the effects `F` it starts. -/
def EList (m : MachineV r e) {α : Type} (κ : α → m.key.den0) (F : α → List (EffectV e)) :
    α → List Val → Prop := fun a vs => ∃ zk z, vs = [zk, z] ∧ RelV L m.key (Ty.up _ m.key_data (κ a)) zk ∧
      RelV L (.list (.dsl .effect [e])) (F a) z

/-- A key's start on an event: the effects the step starts for it. -/
abbrev EStart (m : MachineV r e) (insts : List (Step.Instance m)) (recs : r.den0) (tnow : Int) (ev : e.den0) :
    m.key.den0 → List Val → Prop := EList (L := L) m id (startedOf m insts recs tnow ev)

/-- The new table's slots for the bag's slots after `prevS`: occupied, in order, by the keys whose first occurrence
they hold, each with the entry the step gives it; the start slots alike, each with the effects it starts. -/
theorem assemble (m : MachineV r e) (hpl : m.key.plain = true) {hkT : m.key.termCoded = true} (rc : ReactCode L m)
    (hon : Smt.Rel M L _ (Ty.up _ m.on.ht m.on.fn) rc.on) 
    (recs : r.den0) (tnow : Int) (ev : e.den0) {records : Term (L.sort r)} {now : Term .int}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow)
    {evc : Code L e} (hev : Smt.Rel M L e (Ty.up _ m.event_data ev) evc)
    (tbl : m.table.den0) {So : List (InstanceSlot L m)} {sv : List (Bool × List Val)}
    {ys : List (m.key.den × m.state.den)}
    (hS : SlotsDen M (So.map InstanceSlot.slot) sv) (hp : ys.Perm (Ty.up _ m.table_data tbl).1)
    (hh : Holds2 (ETab L m.key m.state) ys sv) (N : Found L (Ty.next m.state))
    {init : Term (L.sort m.state)} (hinit : RelV L m.state (Ty.up _ m.state_data m.initial) (init.denote M))
    (dflt : Term (L.sort m.state))
    (hfx : EffectCodeRel (M := M) (L := L) m rc.effect) {nilT : Term (L.sort (.list (.dsl .effect [e])))}
    (hnil : RelV L (.list (.dsl .effect [e])) [] (nilT.denote M)) :
    (SB : List (Slot [L.sort m.key])) → (svB : List (Bool × List Val)) → (ysB : List m.key.den) →
    (prevS : List (Slot [L.sort m.key])) → (svP : List (Bool × List Val)) → (ysP : List m.key.den) →
    {firsts : List (Term .bool)} →
    {outs : List ((InstanceSlot L m × Term (L.sort (.list (.dsl .effect [e])))) × Term .bool)} →
    SlotsDen M SB svB → Holds2 (EBag L m.key) ysB svB →
    SlotsDen M prevS svP → Holds2 (EBag L m.key) ysP svP →
    firstSlots L m.key hkT prevS SB = .ok firsts →
    Forall2 (fun p o => reactAt L m hkT rc N So init dflt nilT records now evc p = .ok o) (SB.zip firsts)
      outs →
    (∀ o ∈ outs, Holds M o.2) →
    ∃ svN svX E, SlotsDen M ((outs.map (·.1.1)).map InstanceSlot.slot) svN ∧ svN.length = SB.length ∧ (∀ p ∈ svN, p.2.length = 2) ∧
      dedupBy (Ty.semWith Dsl.base m.key).2 ((ysP ++ ysB).map (Ty.down _ m.key_data)) =
        dedupBy (Ty.semWith Dsl.base m.key).2 (ysP.map (Ty.down _ m.key_data)) ++ E ∧
      Holds2 (ETab L m.key m.state) (E.map (entryUp m (instancesOf T m tbl) recs tnow ev)) svN ∧
      SlotsDen M ((outs.map fun ((sl, x), _) => (⟨sl.flag, sl.key, x⟩ : StartSlot L m)).map StartSlot.slot) svX ∧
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
  | (f, kt, ()) :: SB, (b, vs) :: svB, ysB, prevS, svP, ysP, firsts, outs, ⟨hf, hxs, hSB⟩, hyB, hSP, hyP, hfs,
      ho, hc => by
    obtain ⟨eqs, h2, hfs⟩ := bind_ok.1 hfs
    obtain ⟨rest, h3, hfs⟩ := bind_ok.1 hfs
    cases pure_ok.1 hfs
    match outs, ho with
    | o :: outs, ⟨ho1, hos⟩ =>
    have hc' : ∀ o ∈ outs, Holds M o.2 := fun o h => hc o (by simp [h])
    obtain ⟨⟨sl, fx⟩, cj⟩ := o
    obtain ⟨et, hsl⟩ := reactAt_shape m ho1
    subst hsl
    have hSP' : SlotsDen M (prevS ++ [(f, kt, ())]) (svP ++ [(b, vs)]) := slotsDen_append hSP ⟨hf, hxs, trivial⟩
    have hden2 : (SlotItems.denotes M (ss := [L.sort m.key, L.sort m.state]) (kt, et, ())) =
        [kt.denote M, et.denote M] := rfl
    cases b with
    | false =>
      obtain ⟨svN, svX, E, hN, hl, hwN, hE, hhN, hX, hhX⟩ := assemble m hpl rc hon recs tnow ev hrec hnow hev tbl hS
        hp hh N hinit dflt hfx hnil SB svB ysB _ _ ysP hSB (by simpa [Holds2, occupied] using hyB) hSP'
        (holds2_append_unoccupied hyP vs) h3 hos hc'
      have hf0 : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool false := by
        simp only [Term.denote_share, Term.denote, hf, Val.toBool, Bool.false_and]
      refine ⟨(false, [kt.denote M, et.denote M]) :: svN, (false, [kt.denote M, fx.denote M]) :: svX, E,
        ⟨hf0, hden2, hN⟩,
        by simp [hl], ?_, hE, ?_, ⟨hf0, rfl, hX⟩, by simpa [Holds2, occupied] using hhX⟩
      · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact hwN p hp
      · simpa [Holds2, occupied] using hhN
    | true =>
      match ysB, hyB with
      | y :: ysB, ⟨⟨z, hz, hyz⟩, hys⟩ =>
      subst hz
      simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
      have hkc : Smt.Rel M L m.key y (Code.ofSorted m.key kt hkT) := by
        exact (rel_ofSorted _).2 (hxs ▸ hyz)
      have hprev := prev_eqs m hkT hkc prevS svP ysP hSP hyP h2
      obtain ⟨svN, svX, E, hN, hl, hwN, hE, hhN, hX, hhX⟩ := assemble m hpl rc hon recs tnow ev hrec hnow hev tbl hS
        hp hh N hinit dflt hfx hnil SB svB ysB _ _ (ysP ++ [y]) hSB hys hSP'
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
      rw [hsplit, hE, List.map_append, List.map_singleton, dedupBy_append_one (beq_symm_plain hpl), hany]
      have hfirst : (Term.share (.and f (allT (eqs.map .not)))).denote M =
          .bool !(ysP.any fun y' => Ty.deq m.key y' y) := by
        simp only [Term.denote_share, Term.denote, hf, hprev, Val.toBool, Bool.true_and]
      cases hb : ysP.any fun y' => Ty.deq m.key y' y with
      | true =>
        have hf0 : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool false := by
          rw [hfirst, hb]; rfl
        refine ⟨(false, [kt.denote M, et.denote M]) :: svN, (false, [kt.denote M, fx.denote M]) :: svX, E,
          ⟨hf0, hden2, hN⟩, by simp [hl], ?_, by simp, ?_, ⟨hf0, rfl, hX⟩, by simpa [Holds2, occupied] using hhX⟩
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hwN p hp
        · simpa [Holds2, occupied] using hhN
      | false =>
        have hk : RelV L m.key (Ty.up _ m.key_data (Ty.down _ m.key_data y)) z := by rw [Ty.up_down]; exact hyz
        obtain ⟨et', hsl, hkt, het, -, hfxr⟩ := (react_at (T := T) m hpl rc hon recs tnow ev hrec hnow hev tbl hS
          hp hh N hinit dflt hfx hnil hf (by simp [hxs]) _ hk ho1).1
          (hc ((⟨Term.share (.and f (allT (eqs.map .not))), kt, et⟩, fx), cj) (by simp))
        simp only [InstanceSlot.mk.injEq, true_and] at hsl
        subst hsl
        have hf1 : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool true := by
          rw [hfirst, hb]; rfl
        refine ⟨(true, [z, et.denote M]) :: svN, (true, [z, fx.denote M]) :: svX, Ty.down _ m.key_data y :: E,
          ⟨hf1, by simp [hkt], hN⟩, by simp [hl], ?_, by simp, ?_,
          ⟨hf1, by simp [hkt], hX⟩, ⟨⟨z, fx.denote M, rfl, hk, hfxr⟩, hhX⟩⟩
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hwN p hp
        · exact ⟨⟨z, et.denote M, rfl, hk, het⟩, hhN⟩
  | [], _ :: _, _, _, _, _, _, _, h, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _, _, _ =>
    h.elim

theorem slotsDen_replicate {ss : List SmtSort} (b : Bool) (ts : SlotItems ss)
    (hb : Term.denote M (.bool b) = .bool b) :
    (j : Nat) → SlotsDen M (List.replicate j (Term.bool b, ts)) (List.replicate j (b, SlotItems.denotes M ts))
  | 0 => trivial
  | j + 1 => ⟨hb, rfl, slotsDen_replicate b ts hb j⟩

/-- `step_encode` for a machine's reaction to an event: wherever the condition holds, the new table term denotes a table whose
instances, in key order, are the machine's instances after the step. -/
theorem react_step (m : MachineV r e) (hor : m.key.orderable = true) {rc : ReactCode L m}
    {crc : Term .bool} (hrc : ReactCode.of L m = .ok (rc, crc)) (hcrc : Holds M crc) (recs : r.den0) (tnow : Int) (ev : e.den0)
    {records : Term (L.sort r)} {now : Term .int} {evT : Term (L.sort e)} (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M))
    (hnow : now.denote M = .int tnow) (hevT : RelV L e (Ty.up _ m.event_data ev) (evT.denote M))
    (tbl : m.table.den0) {x : Term (L.sort m.table)} (htbl : RelV L m.table (Ty.up _ m.table_data tbl) (x.denote M))
    {me : MachineEnv L m} {o : ReactOut L m} {cond : Term .bool} {hrT : r.termCoded = true} {heT : e.termCoded = true}
    (henc : encodeReact L hrT heT m me rc x records now evT = .ok (o, cond))
    (hc : Holds M cond) :
    (∃ tbl', RelV L m.table (Ty.up _ m.table_data tbl') (o.table.denote M) ∧
      instancesIn T m tbl' = (Step.machineStep T recs tnow ev m (instancesIn T m tbl)).1) ∧
    ∃ svX E, SlotsDen M (o.starts.map StartSlot.slot) svX ∧
      Holds2 (EStart (L := L) m (instancesOf T m tbl) recs tnow ev) E svX ∧
      E.Perm (Ty.sortBy T m.key (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (recs, ())))) := by
  have hpl := Ty.plain_of_orderable _ hor
  have hkd := m.key_data
  obtain ⟨⟨ic, c1⟩, g1, hrc⟩ := bind_ok.1 hrc
  obtain ⟨⟨oc, c2⟩, g2, hrc⟩ := bind_ok.1 hrc
  obtain ⟨⟨xc, c4⟩, g4, hrc⟩ := bind_ok.1 hrc
  cases pure_ok.1 hrc
  obtain ⟨hc1, hc23⟩ := (holds_andT _ _).1 hcrc
  obtain ⟨hc2, hc4⟩ := (holds_andT _ _).1 hc23
  have hfx := effect_codeRel (M := M) m g4 hc4
  have hbagd : (Ty.fn [r] (.bag m.key)).isData = true := m.instances.ht
  have hi := m.instances.code_fn g1 hc1
  have hon := m.on.code_fn g2 hc2
  obtain ⟨⟨nilT, cnil⟩, h3', henc⟩ := bind_ok.1 henc
  obtain ⟨⟨bag, c0⟩, h6, henc⟩ := bind_ok.1 henc
  obtain ⟨init, h9, henc⟩ := bind_ok.1 henc
  obtain ⟨firsts, h11, henc⟩ := bind_ok.1 henc
  obtain ⟨slots, h12, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨hc0, hcs⟩ := (holds_andT _ _).1 hc
  have hnb : me.instances.n ≤ me.table.n := me.hslots
  generalize hrcd' : Code.ofSorted r records hrT = rcd at h6
  have hrcd : Smt.Rel M L r (Ty.up _ m.records_data recs) rcd := hrcd' ▸ (rel_ofSorted _).2 hrec
  have hevc : Smt.Rel M L e (Ty.up _ m.event_data ev) (Code.ofSorted e evT heT) := (rel_ofSorted _).2 hevT
  have hargs : (Ty.tuple [r]).isData = true := by simp [Ty.isData, Ty.isDatas, m.records_data]
  have hbagT : (Ty.bag m.key).isData = true := by simp [Ty.isData, hkd]
  have hbag : Smt.Rel M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (recs, ()))) bag := by
    have hrels : Smt.Rels M L [r] (Ty.up (.tuple [r]) hargs (recs, ())) (rcd, ()) := by
      show Smt.Rel M L _ (Ty.up (.tuple [r]) hargs (recs, ())).1 rcd ∧ True
      erw [Ty.up_tuple _ _ _ m.records_data rfl]; exact ⟨hrcd, trivial⟩
    have := hi _ _ hrels bag c0 h6 hc0
    erw [Ty.up_fn _ _ _ hargs hbagT] at this
    exact this
  have hbag' : Smt.Rel M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (recs, ()))) bag :=
    hbag
  obtain ⟨svB, ysB, hSB, hlB, hwB, hpB, hyB⟩ := bag_view hbag' me.instances.h
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_data tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS
  obtain ⟨svN, svX, E, hN, hlN, hwN, hE, hhN, hX, hhX⟩ := assemble (T := T) m hpl _ hon recs tnow ev hrec hnow hevc
    tbl hS hp hh me.next (initial_rel m (need_ok.1 h9)) me.stateDefault.term hfx (nil_rel h3') _ svB ysB [] [] [] hSB hyB
    trivial trivial h11
    (mapM_ok _ _ _ h12) (fun o ho => (holds_allT _).1 hcs o.2 (List.mem_map.2 ⟨o, ho, rfl⟩))
  simp only [List.nil_append, List.map_nil] at hE
  rw [show dedupBy (Ty.semWith Dsl.base m.key).2 [] = [] from rfl, List.nil_append] at hE
  let keys := Ty.sortBy T m.key (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (recs, ())))
  let O := keys.map fun k => (Step.reactKey m (instancesOf T m tbl) recs tnow ev k).1
  let S := (Step.machineStep T recs tnow ev m (instancesIn T m tbl)).1
  have hO : S.1 = O := by
    simp [S, Step.machineStep, O, keys, List.map_map, instancesIn]
  have hentries : instEntries m O = keys.map fun k => (k, (Step.reactKey m (instancesOf T m tbl) recs tnow ev k).1.state) := by
    simp only [instEntries, O, List.map_map]
    exact List.map_congr_left fun k _ => by simp [Function.comp_apply]
  have hsorted : O.Pairwise fun a b => keyLE T m a b = true := by
    have trans : ∀ a b c : m.key.den0, (Ty.cmp T m.key a b).isLE = true → (Ty.cmp T m.key b c).isLE = true →
        (Ty.cmp T m.key a c).isLE = true := fun _ _ _ h1 h2 => Std.TransCmp.isLE_trans (cmp := Ty.cmp T m.key) h1 h2
    have total : ∀ a b : m.key.den0, ((Ty.cmp T m.key a b).isLE || (Ty.cmp T m.key b a).isLE) = true := by
      intro a b
      rw [Std.OrientedCmp.eq_swap (cmp := Ty.cmp T m.key) (a := a) (b := b)]
      cases Ty.cmp T m.key b a <;> rfl
    have := List.pairwise_mergeSort trans total (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (recs, ())))
    simp only [O, List.pairwise_map, keyLE, Step.reactKey_fst_key]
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
  refine ⟨⟨m.tableOf S, ?_, instancesOf_entries T m S (hO ▸ hsorted)⟩, svX, E,
    by simpa [List.map_map, Function.comp_def, StartSlot.slot] using hX, hhX, hEp⟩
  obtain ⟨hf1, m1, hft1⟩ := collD_ok me.table.h
  have hpad := slotsDen_replicate (M := M) (ss := [L.sort m.key, L.sort m.state]) false
    (me.keyDefault.term, me.stateDefault.term, ()) rfl
    (me.table.n - me.instances.n)
  have hlS : (slotsOf (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bag).length = me.instances.n := by
    simp [slotsOf]
  refine ⟨me.table.d, me.table.n, me.table.dt,
    svN ++ List.replicate (me.table.n - me.instances.n) (false, [me.keyDefault.term.denote M, me.stateDefault.term.denote M]),
    Layout.coll?_of hf1 hft1, ?_,
    (by rw [← collD_dtOf me.table.h]; dsimp only; refine slotsTerm_den _ me.table.dt ?_; rw [List.map_append, List.map_replicate]; exact slotsDen_append hN hpad), ?_,
    E.map (entryUp m (instancesOf T m tbl) recs tnow ev), ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, hlN, hlS]; omega
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hwN p hp
    · obtain ⟨-, rfl⟩ := List.mem_replicate.1 hp; rfl
  · -- The new entries are the step's, in another order.
    have hup : (Ty.up _ m.table_data (m.tableOf S)).1 =
        (instEntries m S.1).map fun p => (Ty.up _ hkd p.1, Ty.up _ m.state_data p.2) :=
      Ty.up_table m.key m.state m.table_data hkd m.state_data (m.tableOf S)
    rw [hup, hO, hentries, List.map_map]
    exact hEp.map _
  · have hocc : occupied (svN ++ List.replicate (me.table.n - me.instances.n)
        (false, [me.keyDefault.term.denote M, me.stateDefault.term.denote M])) = occupied svN := by
      simp [occupied, List.filterMap_append]
    unfold Holds2; rw [hocc]; exact hhN

end

end Tazuna.Smt
