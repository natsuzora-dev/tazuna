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

open TermTable

theorem instContextT_made (m : MachineV T d e) (F : Found L (Ty.machineContext d m.key m.state)) {st : Interning}
    {key : Tm (L.sort m.key)} {state : Tm (L.sort m.state)} {data : Tm (L.sort d)} {now : Tm .int}
    (hv : st.tab.AllValid [⟨_, data⟩, ⟨_, key⟩, ⟨_, state⟩, ⟨_, now⟩]) :
    Made st (instContextT L m F key state data now st) fun X cx => Code.Valid X _ cx ∧ ∀ M dat k0 e0 tnow,
      RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M key.id) →
      RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) (X.den M state.id) → X.den M now.id = .int tnow →
      Smt.Rel (T := T) M L X _ (Ty.up _ m.ctx_isStructureFree (.inl (dat, k0, e0, tnow, ()))) cx := by
  simp only [instContextT]
  refine Made.bind' (found_ctor_made (T := T) F ⟨0, by simp⟩ hv) fun c st1 h1 hc => Made.pure' fun X hX =>
    ⟨Code.Valid.ofSorted (t := Ty.machineContext d m.key m.state) rfl (hc X hX).1,
      fun M dat k0 e0 tnow hd hk he hn => ?_⟩
  refine (rel_ofSorted? (t := Ty.machineContext d m.key m.state) (x := F.term c) rfl _).2 ⟨(hc X hX).1, ?_⟩
  rw [up_mctx m m.ctx_isStructureFree]
  exact (hc X hX).2 M _ ⟨_, _, rfl, hd, _, _, rfl, hk, _, _, rfl, he, _, _, rfl, (RelWith_point L).2 hn, rfl⟩

/-- One instance slot's invariant check: occupied by the slot's flag and keyed by its key; where the slot holds an
instance, the condition is exact for the invariants' fittings on its context and, where it holds, the rules reported
broken are the ones broken there. -/
theorem instCheckAt_made (m : MachineV T d e) (F : Found L (Ty.machineContext d m.key m.state))
    {inv : RulesCode L (Ty.machineContext d m.key m.state)} {X0 : TermTable} (hinv : RulesCode.Ok X0 m.invariants inv)
    {st : Interning} (hX : X0.Le st.tab) {data : Tm (L.sort d)} {now : Tm .int} (hdata : data.Valid st.tab) (hnow : now.Valid st.tab) (sl : InstanceSlot L m)
    (hf : sl.flag.Valid st.tab) (hk : sl.key.Valid st.tab) (he : sl.entry.Valid st.tab) :
    Made st (instCheckAt L m F inv data now sl st) fun X cc => cc.1.occupied = sl.flag ∧ cc.1.key = sl.key ∧
      (∀ p ∈ cc.1.rules, p.2.Valid X) ∧ cc.2.Valid X ∧ (∀ M, ¬ X.Holds M sl.flag → X.Holds M cc.2) ∧ ∀ M, RuleV.fits L.count m.invariants → ∀ dat tnow k0 e0,
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M sl.key.id) →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) (X.den M sl.entry.id) →
        (X.Holds M cc.2 ↔ (X.Holds M sl.flag → RuleV.appFits L.count m.invariants (.inl (dat, k0, e0, tnow, ())))) ∧
        (X.Holds M sl.flag → X.Holds M cc.2 →
          brokenIn X M cc.1.rules = Step.broken (rulesAt m.invariants (.inl (dat, k0, e0, tnow, ())))) := by
  obtain ⟨f, key, entry⟩ := sl
  have hv : st.tab.AllValid [⟨_, data⟩, ⟨_, key⟩, ⟨_, entry⟩, ⟨_, now⟩] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hdata
    · exact hk
    · exact he
    · exact hnow
  simp only [instCheckAt]
  refine Made.bind' (instContextT_made m F hv) fun cx st1 h1 hcx => ?_
  refine Made.bind' (RulesCode.apply_made m.ctx_isStructureFree hinv (hX.trans h1) (hcx _ (Le.refl _)).1)
    fun ac st2 h2 hac => ?_
  obtain ⟨rs, c⟩ := ac
  refine Made.bind' tt_made fun t st3 h3 ht => ?_
  refine Made.bind' (B.ite_made (hf.le (h1.trans (h2.trans h3))) ((hac _ h3).1) (ht _ (Le.refl _)).1)
    fun g st4 h4 hg => Made.pure' fun X hX' => ⟨rfl, rfl, (hac X (by le_chain)).2.1, (hg X hX').1,
      fun M hnf => ?_, fun M hfits dat tnow k0 e0 hd hn hk' he' => ?_⟩
  · rw [holds_ite ((hg X hX').2 M)]
    exact ⟨fun hf' => absurd hf' hnf, fun _ => by simp [Holds, (ht X (by le_chain)).2 M, Val.toBool]⟩
  have l1 : st1.tab.Le X := by le_chain
  have hctx := (hcx _ (Le.refl _)).2 M dat k0 e0 tnow
    (by rw [← den_le l1 M (hdata.le h1).1]; exact hd) (by rw [← den_le l1 M (hk.le h1).1]; exact hk')
    (by rw [← den_le l1 M (he.le h1).1]; exact he') (by rw [← den_le l1 M (hnow.le h1).1]; exact hn)
  have hr := (hac X (by le_chain)).2.2 M hfits _ hctx
  have hgate : X.Holds M g ↔ (X.Holds M f → X.Holds M c) := by
    rw [holds_ite ((hg X hX').2 M)]
    have htX : X.Holds M t := by simp [Holds, (ht X (by le_chain)).2 M, Val.toBool]
    exact ⟨fun h hf' => h.1 hf', fun h => ⟨h, fun _ => htX⟩⟩
  refine ⟨hgate.trans (imp_congr_right fun _ => hr.1), fun hf' hg' => hr.2 (hgate.1 hg' hf')⟩

/-- Checks over slots, each holding where its slot is empty and exact for `P` of the element its occupied slot
holds: all hold exactly where `P` holds of every element. -/
theorem slots_holds2 {ss : List SmtSort} {X : TermTable} {M : SolverModel} {α : Type} {E : α → List Val → Prop}
    {P : α → Prop} : (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen X M S sv → (ys : List α) →
    Holds2 E ys sv → (cs : List (Tm .bool)) →
    Forall2 (fun sl c => (X.den M sl.1.id = .bool false → X.Holds M c) ∧
      ∀ y, X.den M sl.1.id = .bool true → E y (sl.2.dens X M) → (X.Holds M c ↔ P y)) S cs →
    ((∀ c ∈ cs, X.Holds M c) ↔ ∀ y ∈ ys, P y)
  | [], [], _, ys, hy, [], _ => by
    cases ys with
    | nil => simp
    | cons _ _ => exact hy.elim
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, ys, hy, c :: cs, ⟨hc, hcs⟩ => by
    cases b with
    | false =>
      have ih := slots_holds2 S sv hS ys (by simpa [Holds2, occupied] using hy) cs hcs
      simp only [List.mem_cons, forall_eq_or_imp, ih, hc.1 hf, true_and]
    | true =>
      match ys, hy with
      | y :: ys, ⟨hE, hys⟩ =>
        have ih := slots_holds2 S sv hS ys hys cs hcs
        have h1 := hc.2 y hf (by rw [hxs]; exact hE)
        simp only [List.mem_cons, forall_eq_or_imp, ih, h1]
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim
  | [], [], _, _, _, _ :: _, h | _ :: _, _ :: _, _, _, _, [], h => by simp [Forall2] at h

theorem instSlotsOf_made (m : MachineV T d e) {dx dt n : Nat} {s : Tm (.dt dx)} {st : Interning}
    (hs : s.Valid st.tab) :
    Made st (instSlotsOf L m dx dt n s st) fun X S => SlotsValid X (S.map InstanceSlot.slot) ∧ S.length = n ∧
      ∀ M sv, X.den M s.id = slotsVal dx dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = 2) →
        SlotsDen X M (S.map InstanceSlot.slot) sv := by
  have h := slotsOf_made (ss := [L.sort m.key, L.sort m.state]) (dt := dt) (n := n) hs
  rw [← instSlotsOf_slot] at h
  exact ⟨h.1, fun X hX => by
    obtain ⟨h1, h2, h3⟩ := h.2 X hX
    exact ⟨h1, by simpa using h2, h3⟩⟩

theorem occupied_checks {X : TermTable} {M : SolverModel} (m : MachineV T d e)
    (Bk : m.key.den0 T → m.state.den0 T → List String) :
    (S : List (InstanceSlot L m)) → (checks : List (InstanceCheck (L.sort m.key) × Tm .bool)) →
    (sv : List (Bool × List Val)) → (ys : List (m.key.den T × m.state.den T)) →
    Forall2 (fun sl cc => cc.1.occupied = sl.flag ∧ cc.1.key = sl.key ∧ ∀ k0 e0,
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M sl.key.id) →
      RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) (X.den M sl.entry.id) →
      X.Holds M sl.flag → X.Holds M cc.2 → brokenIn X M cc.1.rules = Bk k0 e0) S checks →
    SlotsDen X M (S.map InstanceSlot.slot) sv → (∀ cc ∈ checks, X.Holds M cc.2) →
    Holds2 (ETab L m.key m.state) ys sv →
    Forall2 (fun c y => RelV L m.key y.1 (X.den M c.key.id) ∧
        brokenIn X M c.rules = Bk (Ty.down _ m.key_isStructureFree y.1) (Ty.down _ m.state_isStructureFree y.2))
      ((checks.map (·.1)).filter fun c => (X.den M c.occupied.id).toBool) ys
  | [], [], [], ys, _, _, _, hy => by
    cases ys with
    | nil => trivial
    | cons _ _ => exact hy.elim
  | ⟨f, key, entry⟩ :: S, cc :: checks, (b, vs) :: sv, ys, ⟨⟨hocc, hkey, hb⟩, hF⟩, ⟨hf, hxs, hS⟩, hall, hy => by
    have hall' : ∀ c ∈ checks, X.Holds M c.2 := fun c hc => hall c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, List.filter_cons, hocc, hf, Val.toBool]
    cases b with
    | false =>
      exact occupied_checks m Bk S checks sv ys hF hS hall' (by simpa [Holds2, occupied] using hy)
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hz, hk, he⟩, hys⟩ =>
        simp only [SlotItems.dens, hz, List.cons.injEq, and_true] at hxs
        simp only [ite_true]
        refine ⟨⟨by rw [hkey, hxs.1]; exact hk, hb _ _ (by rw [Ty.up_down, hxs.1]; exact hk)
          (by rw [Ty.up_down, hxs.2]; exact he) (by simp [Holds, hf, Val.toBool]) (hall cc List.mem_cons_self)⟩,
          occupied_checks m Bk S checks sv ys hF hS hall' hys⟩
  | [], [], _ :: _, _, _, h, _, _ | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h, _, _ => h.elim

/-- The invariant checks of a machine's instances: the condition is exact for every instance's invariant fittings
and, where it holds, the rules reported broken are the instances' broken rules in key order. -/
theorem encodeInstInvariants_made (m : MachineV T d e) (me : MachineEnv L m)
    {inv : RulesCode L (Ty.machineContext d m.key m.state)} {X0 : TermTable} (hinv : RulesCode.Ok X0 m.invariants inv)
    {st : Interning} (hX : X0.Le st.tab) {tbl : Tm (L.sort m.table)}
    {data : Tm (L.sort d)} {now : Tm .int} (htbl : tbl.Valid st.tab) (hdata : data.Valid st.tab)
    (hnow : now.Valid st.tab) :
    Made st (encodeInstInvariants L m me inv tbl data now st) fun X r =>
      (∀ c ∈ r.1.slots, c.occupied.Valid X ∧ c.key.Valid X ∧ ∀ p ∈ c.rules, p.2.Valid X) ∧ r.2.Valid X ∧
      ∀ M, RuleV.fits L.count m.invariants → ∀ dat tnow (tb : m.table.den0 T), RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
        X.den M now.id = .int tnow →
        RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tb) (X.den M tbl.id) →
        (X.Holds M r.2 ↔
          ∀ i ∈ instancesOf m tb, RuleV.appFits L.count m.invariants (.inl (dat, i.key, i.state, tnow, ()))) ∧
        (m.key.comparable T = true → X.Holds M r.2 → instBroken X M r.1 =
          (instancesOf m tb).flatMap fun i => Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ())))) := by
  simp only [encodeInstInvariants]
  refine Made.bind' (instSlotsOf_made m (dt := me.table.dt) (n := me.table.n) htbl) fun S st1 h1 hS => ?_
  have hSv := (hS _ (Le.refl _)).1
  refine Made.bind' (Made.mapM S fun sl hsl st' h' => by
    have hv := hSv sl.slot (List.mem_map_of_mem hsl)
    simp only [InstanceSlot.slot, SlotItems.Valid] at hv
    exact instCheckAt_made m me.checks.context.1 hinv (hX.trans (h1.trans h')) (hdata.le (h1.trans h'))
      (hnow.le (h1.trans h')) sl (hv.1.le h') (hv.2.1.le h') (hv.2.2.1.le h')) fun checks st2 h2 hch => ?_
  have hv2 : ∀ a ∈ checks.map (·.2), a.Valid st2.tab := by
    intro a ha
    obtain ⟨cc, hcc, rfl⟩ := List.mem_map.1 ha
    obtain ⟨sl, -, h⟩ := forall2_mem_right (hch _ (Le.refl _)) cc hcc
    exact h.2.2.2.1
  refine Made.bind' (B.allT_made hv2) fun c st3 h3 hc => Made.pure' fun X hX' => ⟨?_, (hc X hX').1, ?_⟩
  · intro cc hcc
    obtain ⟨cc', hcc', rfl⟩ := List.mem_map.1 hcc
    obtain ⟨sl, hsl, h⟩ := forall2_mem_right (hch X (h3.trans hX')) cc' hcc'
    have hv := (hS X (h2.trans (h3.trans hX'))).1 sl.slot (List.mem_map_of_mem hsl)
    simp only [InstanceSlot.slot, SlotItems.Valid] at hv
    exact ⟨h.1 ▸ hv.1, h.2.1 ▸ hv.2.1, h.2.2.1⟩
  intro M hfits dat tnow tb hd hn ht
  have lX : st2.tab.Le X := h3.trans hX'
  have hch' := hch X lX
  have htb : Smt.Rel M L X (.table m.key m.state) (Ty.up _ m.table_isStructureFree tb) tbl :=
    ⟨htbl.le (h1.trans (h2.trans lX)), ht⟩
  obtain ⟨sv, ys, hsv, hl, hw, hp, hh⟩ := table_view htb me.table.h
  have hSD := (hS X (h2.trans lX)).2.2 M sv hsv hl hw
  let inst : m.key.den T × m.state.den T → Step.Instance m :=
    fun y => instOf m (Ty.down _ m.key_isStructureFree y.1) (Ty.down _ m.state_isStructureFree y.2)
  have hperm : (ys.map inst).Perm (tb.1.map fun (k, x) => instOf m k x) := by
    have := hp.map inst
    erw [Ty.up_table m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree tb,
      List.map_map] at this
    refine this.trans (List.Perm.of_eq (List.map_congr_left fun q _ => ?_))
    simp [inst, Ty.down_up]
  have hperm' : (ys.map inst).Perm (instancesOf m tb) := hperm.trans (List.mergeSort_perm _ _).symm
  have hiff : X.Holds M c ↔ ∀ i ∈ instancesOf m tb,
      RuleV.appFits L.count m.invariants (.inl (dat, i.key, i.state, tnow, ())) := by
    rw [(hc X hX').2 M]
    rw [slots_holds2 (P := fun y => RuleV.appFits L.count m.invariants
      (.inl (dat, (inst y).key, (inst y).state, tnow, ()))) _ sv hSD ys hh _ (forall2_map2 (fun sl cc h => ⟨fun hf =>
        h.2.2.2.2.1 M (by have hf' : X.den M sl.flag.id = _ := hf; simp [Holds, hf', Val.toBool]), fun y hf hey => by
          have hf' : X.den M sl.flag.id = _ := hf
          obtain ⟨zk, zv, hz, hk, he⟩ := hey
          simp only [InstanceSlot.slot, SlotItems.dens, List.cons.injEq, and_true] at hz
          refine ((h.2.2.2.2.2 M hfits dat tnow _ _ hd hn (by rw [Ty.up_down, hz.1]; exact hk)
            (by rw [Ty.up_down, hz.2]; exact he)).1).trans ?_
          exact ⟨fun h' => h' (by simp [Holds, hf', Val.toBool]), fun h' _ => h'⟩⟩) hch')]
    constructor
    · intro h i hi
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm'.mem_iff.2 hi)
      exact h y hy
    · intro h y hy
      exact h (inst y) (hperm'.mem_iff.1 (List.mem_map.2 ⟨y, hy, rfl⟩))
  refine ⟨hiff, fun hko hcH => ?_⟩
  have hall : ∀ cc ∈ checks, X.Holds M cc.2 := fun cc hcc =>
    ((hc X hX').2 M).1 hcH cc.2 (List.mem_map.2 ⟨cc, hcc, rfl⟩)
  have hQ := occupied_checks (X := X) (M := M) m
    (fun k0 e0 => Step.broken (rulesAt m.invariants (.inl (dat, k0, e0, tnow, ())))) S checks sv ys
    (forall2_imp (fun sl cc h => ⟨h.1, h.2.1, fun k0 e0 hk he hf hcc =>
      (h.2.2.2.2.2 M hfits dat tnow k0 e0 hd hn hk he).2 hf hcc⟩) hch') hSD hall hh
  have hQ' := forall2_map_right inst (R' := fun c (i : Step.Instance m) =>
      RelV L m.key (Ty.up _ m.key_isStructureFree i.key) (X.den M c.key.id) ∧
      brokenIn X M c.rules = Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ()))))
    (fun c y ⟨hk, hb⟩ => ⟨by simp only [inst, instOf]; rw [Ty.up_down]; exact hk, hb⟩) hQ
  have hkv : ∀ c ∈ (checks.map (·.1)).filter (fun c => (X.den M c.occupied.id).toBool), c.key.Valid X := by
    intro c hc
    obtain ⟨cc, hcc, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
    obtain ⟨sl, hsl, h⟩ := forall2_mem_right hch' cc hcc
    have hv := (hS X (h2.trans lX)).1 sl.slot (List.mem_map_of_mem hsl)
    simp only [InstanceSlot.slot, SlotItems.Valid] at hv
    exact h.2.1 ▸ hv.2.1
  have hQ'' := forall2_imp_mem (r' := fun c (i : Step.Instance m) => c.key.Valid X ∧
      RelV L m.key (Ty.up _ m.key_isStructureFree i.key) (X.den M c.key.id) ∧
      brokenIn X M c.rules = Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ()))))
    (fun c hc _ _ h => ⟨hkv c hc, h⟩) hQ'
  have hsort := forall2_mergeSort (le := keyLEIn X M me.checks.order.1) (le' := keyLE m) hQ'' (by
    intro a b i j ⟨va, ha, _⟩ ⟨vb, hb, _⟩
    have ho := me.checks.order_ok (Interning.on X) a.key b.key va vb
    unfold keyLEIn
    revert ho
    generalize me.checks.order.1 a.key b.key (Interning.on X) = r
    obtain ⟨p, st'⟩ := r
    intro ho
    have := ho.here.2.2 M m.key_isStructureFree i.key j.key (by rw [den_le ho.le M va.1]; exact ha)
      (by rw [den_le ho.le M vb.1]; exact hb)
    simp only [keyLE, this.2, Val.toBool])
  unfold instBroken
  dsimp only
  rw [forall2_flatMap (fun c i h => h.2.2) hsort]
  congr 1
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
  exact eq_of_keysUnique _ (fun (k, x) => instOf m k x) Step.Instance.key (fun _ => rfl) tb.1 tb.2
    (hperm.mem_iff.1 ((List.mergeSort_perm _ _).mem_iff.1 ha)) ((List.mergeSort_perm _ _).mem_iff.1 hb)
    ((Ty.cmp_eq_iff hko _ _).1 heq)

end

end Tazuna.Smt
