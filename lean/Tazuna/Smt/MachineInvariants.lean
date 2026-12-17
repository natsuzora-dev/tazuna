import Tazuna.Smt.Machines

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {α β γ : Type}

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
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem up_mctx (m : MachineV T d e) (h : (Ty.machineContext d m.key m.state).isStructureFree T = true) (k : m.key.den0 T)
    (st : m.state.den0 T) (dat : d.den0 T) (now : Int) :
    Ty.up (T := T) _ h (.inl (dat, k, st, now, ()) : (Ty.machineContext d m.key m.state).den0 T) =
      Adt.ofAlts (D := Dsl.val T) (i := 7) (args := [d, m.key, m.state]) (Alts.inj (T := T) ⟨0, by simp⟩
        (Ty.up (T := T) _ m.data_isStructureFree dat, Ty.up _ m.key_isStructureFree k, Ty.up _ m.state_isStructureFree st, now, ())) := by
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp [m.key_isStructureFree, m.state_isStructureFree, m.data_isStructureFree, Ty.instFields, Ty.inst]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  congr 1
  refine (Ty.up_tuple _ _ _ m.data_isStructureFree (by simp [m.key_isStructureFree, m.state_isStructureFree, Ty.instFields, Ty.inst]) _).trans
    (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ m.key_isStructureFree (by simp [m.state_isStructureFree, Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ m.state_isStructureFree (by simp [Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ rfl rfl _)

theorem inst_check (m : MachineV T d e) {F : Found L (Ty.machineContext d m.key m.state)} {inv : RulesCode L (Ty.machineContext d m.key m.state)}
    (hinv : RulesCode.Rel M L m.invariants inv) (dat : d.den0 T) (tnow : Int) {data : Term (L.sort d)} {now : Term .int}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    {f : Term .bool} {tk : Term (L.sort m.key)} {te : Term (L.sort m.state)} {zk zv : Val}
    (hf : f.denote M = .bool true) (hxs : [tk.denote M, te.denote M] = [zk, zv])
    (k0 : m.key.den0 T) (e0 : m.state.den0 T)
    (hk : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) zk) (he : RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) zv)
    {c : InstanceCheck (L.sort m.key)} {cj : Term .bool} (hg : instCheckAt L m F inv data now ⟨f, tk, te⟩ = (c, cj))
    (hcj : Holds M cj) :
    c.occupied = f ∧ c.key.denote M = zk ∧
      brokenIn M c.rules = Step.broken (rulesAt m.invariants (.inl (dat, k0, e0, tnow, ()))) := by
  simp only [List.cons.injEq, and_true] at hxs
  obtain ⟨htk, hte⟩ := hxs
  have h1 : ctorOf L T (Ty.machineContext d m.key m.state) 0 _ = .ok (instContextT L m F tk te data now) := ctorOf_found L (T := T) F 0 _
  simp only [instCheckAt] at hg
  generalize instContextT L m F tk te data now = cx at h1 hg
  generalize h3 : inv.apply cx = rc at hg
  obtain ⟨rs, c1⟩ := rc
  cases hg
  refine ⟨rfl, htk, ?_⟩
  have hc1 : Holds M c1 := by
    have := (holds_ite _ _ _).1 hcj; simpa [hf, Val.toBool] using this
  have hctx := ctorOf_rel (L := L) (M := M) ⟨0, by simp⟩ _ _ h1
    (Ty.up _ m.data_isStructureFree dat, Ty.up _ m.key_isStructureFree k0, Ty.up _ m.state_isStructureFree e0, tnow, ())
    ⟨_, _, rfl, hdata, _, _, rfl, by simp only [htk]; exact hk, _, _, rfl, by simp only [hte]; exact he, _, _, rfl, (RelWith_point L).2 hnow, rfl⟩
  rw [← up_mctx m m.ctx_isStructureFree] at hctx
  have hcx : Smt.Rel M L _ (Ty.up _ m.ctx_isStructureFree (.inl (dat, k0, e0, tnow, ()))) cx := hctx
  exact RulesCode.apply_broken m.ctx_isStructureFree _ hcx hinv h3 hc1

theorem instCheckAt_occupied (m : MachineV T d e) {F : Found L (Ty.machineContext d m.key m.state)}
    {inv : RulesCode L (Ty.machineContext d m.key m.state)} {data : Term (L.sort d)} {now : Term .int} (sl : InstanceSlot L m) :
    (instCheckAt L m F inv data now sl).1.occupied = sl.flag := rfl

theorem occupied_checks (m : MachineV T d e) {F : Found L (Ty.machineContext d m.key m.state)} {inv : RulesCode L (Ty.machineContext d m.key m.state)}
    (hinv : RulesCode.Rel M L m.invariants inv) (dat : d.den0 T) (tnow : Int) {data : Term (L.sort d)} {now : Term .int}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow) :
    (S : List (InstanceSlot L m)) → (sv : List (Bool × List Val)) →
    (ys : List (m.key.den T × m.state.den T)) → SlotsDen M (S.map InstanceSlot.slot) sv →
    (∀ y ∈ S.map (instCheckAt L m F inv data now), Holds M y.2) →
    Forall2 (ETab L m.key m.state) ys (occupied sv) →
    Forall2 (fun c y => RelV L m.key y.1 (c.key.denote M) ∧ brokenIn M c.rules =
        Step.broken (rulesAt m.invariants (.inl (dat, Ty.down _ m.key_isStructureFree y.1, Ty.down _ m.state_isStructureFree y.2, tnow, ()))))
      (((S.map (instCheckAt L m F inv data now)).map (·.1)).filter fun c => (c.occupied.denote M).toBool) ys
  | [], [], ys, _, _, hy => by
    cases ys with
    | nil => trivial
    | cons _ _ => exact hy.elim
  | ⟨f, tk, te⟩ :: S, (b, vs) :: sv, ys, ⟨hf, hxs, hS⟩, hcs, hy => by
    have hcs' : ∀ y ∈ S.map (instCheckAt L m F inv data now), Holds M y.2 := fun y hy => hcs y (by simp at hy ⊢; exact .inr hy)
    have hocc := instCheckAt_occupied m (F := F) (inv := inv) (data := data) (now := now) ⟨f, tk, te⟩
    generalize hg : instCheckAt L m F inv data now ⟨f, tk, te⟩ = cc at hocc hcs
    obtain ⟨c, cj⟩ := cc
    simp only at hocc
    cases b with
    | false =>
      have ih := occupied_checks m hinv dat tnow hdata hnow S sv ys hS hcs' (by simpa [occupied] using hy)
      simp only [List.map_cons, hg, List.filter_cons, hocc, hf, Val.toBool, Bool.false_eq_true, ite_false]
      exact ih
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hz, hk, he⟩, hys⟩ =>
        have ih := occupied_checks m hinv dat tnow hdata hnow S sv ys hS hcs' hys
        obtain ⟨_, hkey, hb⟩ := inst_check m hinv dat tnow hdata hnow hf (hxs.trans hz) (Ty.down _ m.key_isStructureFree y.1)
          (Ty.down _ m.state_isStructureFree y.2) (by rw [Ty.up_down]; exact hk) (by rw [Ty.up_down]; exact he) hg
          (hcs (c, cj) (by simp [hg]))
        simp only [List.map_cons, hg, List.filter_cons, hocc, hf, Val.toBool, ite_true]
        exact ⟨⟨hkey ▸ hk, hb⟩, ih⟩
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

theorem instBroken_eq (m : MachineV T d e) (hko : m.key.comparable T = true)
    {inv : RulesCode L (Ty.machineContext d m.key m.state)}
    (hinv : RulesCode.Rel M L m.invariants inv) (dat : d.den0 T) (tnow : Int) {data : Term (L.sort d)} {now : Term .int}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    {x : Term (L.sort m.table)} (tbl : m.table.den0 T) (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    {me : MachineEnv L m} {checks : InstanceChecks} {cond : Term .bool}
    (henc : encodeInstInvariants L m me inv x data now = (checks, cond)) (hc : Holds M cond) :
    instBroken M checks =
      (instancesOf m tbl).flatMap fun i => Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ()))) := by
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := Prod.ext_iff.1 henc
  have h4 := me.checks.order.2
  simp only [encodeInstInvariants] at hc ⊢
  generalize me.checks.order.1 = order at h4 ⊢
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_isStructureFree tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS
  have hQ := occupied_checks m hinv dat tnow hdata hnow _ sv ys hS
    (fun y hy => (holds_allT _).1 hc y.2 (List.mem_map.2 ⟨y, hy, rfl⟩)) hh
  let inst : m.key.den T × m.state.den T → Step.Instance m :=
    fun y => instOf m (Ty.down _ m.key_isStructureFree y.1) (Ty.down _ m.state_isStructureFree y.2)
  have hQ' := forall2_map_right inst (R' := fun c (i : Step.Instance m) =>
      RelV L m.key (Ty.up _ m.key_isStructureFree i.key) (c.key.denote M) ∧
      brokenIn M c.rules = Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ()))))
    (fun c y ⟨hk, hb⟩ => ⟨by simp only [inst, instOf]; rw [Ty.up_down]; exact hk, hb⟩) hQ
  have hsort := forall2_mergeSort (le := keyLEIn M order) (le' := keyLE m) hQ' (by
    intro a b i j ⟨ha, _⟩ ⟨hb, _⟩
    have ho := ordOf_rel L m.key a.key b.key order (need_ok.1 h4) m.key_isStructureFree i.key j.key ha hb
    simp only [keyLEIn, keyLE, ho.2, Val.toBool])
  unfold instBroken
  rw [forall2_flatMap (fun c i h => h.2) hsort]
  congr 1
  have hperm : (ys.map inst).Perm (tbl.1.map fun (k, x) => instOf m k x) := by
    have := hp.map inst
    erw [Ty.up_table m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree tbl, List.map_map] at this
    refine this.trans (List.Perm.of_eq (List.map_congr_left fun q _ => ?_))
    simp [inst, Ty.down_up]
  have trans : ∀ a b c : Step.Instance m, keyLE m a b = true → keyLE m b c = true → keyLE m a c = true :=
    fun _ _ _ h1 h2 => Std.TransCmp.isLE_trans (cmp := Ty.cmp m.key) h1 h2
  have total : ∀ a b : Step.Instance m, (keyLE m a b || keyLE m b a) = true := by
    intro a b
    simp only [keyLE]
    rw [Std.OrientedCmp.eq_swap (cmp := Ty.cmp m.key) (a := a.key) (b := b.key)]
    cases Ty.cmp m.key b.key a.key <;> rfl
  refine List.Perm.eq_of_pairwise (le := fun a b => keyLE m a b = true) ?_
    (List.pairwise_mergeSort trans total _) (List.pairwise_mergeSort trans total _)
    ((List.mergeSort_perm _ _).trans (hperm.trans (List.mergeSort_perm _ _).symm))
  intro a b ha hb hab hba
  unfold instancesOf at hb
  have heq : Ty.cmp m.key a.key b.key = .eq := Std.OrientedCmp.isLE_antisymm (cmp := Ty.cmp m.key) hab hba
  exact eq_of_keysUnique _ (fun (k, x) => instOf m k x) Step.Instance.key (fun _ => rfl) tbl.1 tbl.2
    (hperm.mem_iff.1 ((List.mergeSort_perm _ _).mem_iff.1 ha)) ((List.mergeSort_perm _ _).mem_iff.1 hb)
    ((Ty.cmp_eq_iff hko _ _).1 heq)

end

end Tazuna.Smt
