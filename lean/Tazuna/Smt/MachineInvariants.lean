import Tazuna.Smt.Machines

/-! A machine's instance invariants as the step checks them: each occupied slot's check denotes the invariant at its
instance (`inst_check`), and the rules read off a model as broken, in the canonical order of the keys, are the step's
(`instBroken_eq`). -/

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
    {me : MachineEnv L m} {checks : InstChecks} {cond : Term}
    (henc : encodeInstInvariants L T m me inv x records now = .ok (checks, cond)) (hc : Holds M cond) :
    instBroken M checks =
      (instancesOf T m tbl).flatMap fun i => Step.broken (m.invariants.fn (.inl (i.key, i.state, recs, tnow, ()), ())) := by
  obtain ⟨d, n, dt, h1⟩ := me
  obtain ⟨cs, h3, henc⟩ := bind_ok.1 henc
  obtain ⟨order, h4, henc⟩ := bind_ok.1 henc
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
  have hsort := forall2_mergeSort (le := keyLEIn M order) (le' := keyLE T m) hQ' (by
    intro a b i j ⟨ha, _⟩ ⟨hb, _⟩
    have ho := ordOf_rel L T m.key a.key b.key order (need_ok.1 h4) m.key_data i.key j.key ha hb
    simp only [keyLEIn, keyLE, ho.2, Val.toBool])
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
