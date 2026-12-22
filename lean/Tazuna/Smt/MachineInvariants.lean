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
variable {m : MachineV T d e}

/-- A machine's context at an instance. -/
def instContextT (F : Found L (Ty.machineContext d m.key m.state)) {t : TermTable} (key : TmIn t (L.sort m.key))
    (state : TmIn t (L.sort m.state)) (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    Grown t (TmIn · (L.sort (Ty.machineContext d m.key m.state))) :=
  (G.ctor F.d 0 (.cons data <| .cons key <| .cons state <| .cons now .nil)).bind fun _ c =>
  .pure (F.termIn c)

theorem instContextT_keeps (F : Found L (Ty.machineContext d m.key m.state)) {t : TermTable}
    (key : TmIn t (L.sort m.key)) (state : TmIn t (L.sort m.state)) (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    (instContextT F key state data now).Keeps fun X cx => ∀ M dat k0 e0 tnow,
      RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M key.id) →
      RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) (X.den M state.id) → X.den M now.id = .int tnow →
      RelV (T := T) L _ (Ty.up _ m.ctx_isStructureFree (.inl (dat, k0, e0, tnow, ()))) (X.den M cx.id) := by
  unfold instContextT
  refine Grown.Keeps.bind (found_ctor_keeps (T := T) F ⟨0, by simp⟩ _) fun _ c hc X hX M dat k0 e0 tnow hd hk he hn => ?_
  rw [up_mctx m m.ctx_isStructureFree]
  exact hc X hX M _ ⟨_, _, rfl, hd, _, _, rfl, hk, _, _, rfl, he, _, _, rfl, (RelWith_point L).2 hn, rfl⟩

/-- One instance slot's invariant check, and its condition, which an empty slot's always meets. -/
def instCheckAt (F : Found L (Ty.machineContext d m.key m.state)) {inv : RulesCode L (Ty.machineContext d m.key m.state)}
    {X0 : TermTable} (hinv : RulesCode.Ok X0 m.invariants inv) {t : TermTable} (h0 : X0.Le t)
    (data : TmIn t (L.sort d)) (now : TmIn t .int) (sl : InstIn L m t) :
    Grown t (In (BothIn (InstanceCheck.Valid (s := L.sort m.key)) (@Tm.Valid .bool))) :=
  (instContextT F sl.key sl.entry data now).bind fun h1 cx =>
  (RulesCode.applyIn m.ctx_isStructureFree (hdT := rfl) inv hinv (h0.trans h1) cx).bind fun h2 a =>
  (G.lit true).bind fun h3 tr =>
  (G.ite (sl.flag.lift (by le_chain)) (a.2.lift h3) tr).bind fun h4 c =>
  .pure ⟨(⟨sl.flag.tm, sl.key.tm, a.1.val⟩, c.tm), ⟨sl.flag.valid.le (by le_chain), sl.key.valid.le (by le_chain),
    fun q hq => (a.1.valid q hq).le (h3.trans h4)⟩, c.valid⟩

/-- One instance slot's invariant check: occupied by the slot's flag and keyed by its key; where the slot holds an
instance, the condition is exact for the invariants' fittings on its context and, where it holds, the rules reported
broken are the ones broken there. -/
theorem instCheckAt_keeps (F : Found L (Ty.machineContext d m.key m.state))
    {inv : RulesCode L (Ty.machineContext d m.key m.state)} {X0 : TermTable} (hinv : RulesCode.Ok X0 m.invariants inv)
    {t : TermTable} (h0 : X0.Le t) (data : TmIn t (L.sort d)) (now : TmIn t .int) (sl : InstIn L m t) :
    (instCheckAt F hinv h0 data now sl).Keeps fun X cc => cc.val.1.occupied = sl.val.flag ∧ cc.val.1.key = sl.val.key ∧
      (∀ M, ¬ X.Holds M sl.val.flag → X.Holds M cc.val.2) ∧ ∀ M, RuleV.fits L.count m.invariants → ∀ dat tnow k0 e0,
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M sl.val.key.id) →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) (X.den M sl.val.entry.id) →
        (X.Holds M cc.val.2 ↔ (X.Holds M sl.val.flag → RuleV.appFits L.count m.invariants (.inl (dat, k0, e0, tnow, ())))) ∧
        (X.Holds M sl.val.flag → X.Holds M cc.val.2 →
          brokenIn X M cc.val.1.rules = Step.broken (rulesAt m.invariants (.inl (dat, k0, e0, tnow, ())))) := by
  refine Grown.Keeps.bind (instContextT_keeps F _ _ _ _) fun h1 cx hcx => ?_
  refine Grown.Keeps.bind (RulesCode.applyIn_keeps m.ctx_isStructureFree inv hinv _ cx) fun h2 a ha => ?_
  refine Grown.Keeps.bind (G.lit_holds true) fun h3 tr htr => ?_
  refine Grown.Keeps.bind (G.ite_keeps _ _ _) fun h4 c hc X hX => ⟨rfl, rfl, ?_⟩
  have hgate : ∀ M, (X.Holds M c.tm ↔ (X.Holds M sl.val.flag → X.Holds M a.2.tm)) := fun M => by
    rw [holds_ite (c := sl.flag.tm) (a := a.2.tm) (b := tr.tm) (r := c.tm) (hc X hX M)]
    exact ⟨fun h hf => h.1 hf, fun h => ⟨h, fun _ => (htr X (by le_chain) M).2 rfl⟩⟩
  refine ⟨fun M hnf => (hgate M).2 fun hf => absurd hf hnf, fun M hfits dat tnow k0 e0 hd hn hk he => ?_⟩
  have hr := ha X (by le_chain) M hfits _ (hcx X (by le_chain) M dat k0 e0 tnow hd hk he hn)
  exact ⟨(hgate M).trans (imp_congr_right fun _ => hr.1), fun hf hg => hr.2 ((hgate M).1 hg hf)⟩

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

/-- The instance slots of the table `x`. -/
def instSlotsOf (me : MachineEnv L m) {t : TermTable} (x : TmIn t (L.sort m.table)) : Grown t (InstsIn L m) :=
  (G.slotsOf (L.dtOf (.table m.key m.state)) me.table.dt me.table.n [L.sort m.key, L.sort m.state] x).bind fun _ S =>
  .pure ⟨S.val.map fun (f, k, x, ()) => ⟨f, k, x⟩, by rw [List.map_map, List.map_id'' fun ⟨_, _, _, ()⟩ => rfl]; exact S.valid⟩

/-- The slots of a table stand for its entries. -/
theorem instSlotsOf_keeps (me : MachineEnv L m) {t : TermTable} (x : TmIn t (L.sort m.table)) :
    (instSlotsOf me x).Keeps fun X S => ∀ M (tb : m.table.den0 T),
      RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tb) (X.den M x.id) →
      ∃ sv ys, SlotsDen X M (S.val.map InstanceSlot.slot) sv ∧ sv.length = me.table.n ∧ (∀ p ∈ sv, p.2.length = 2) ∧
        ys.Perm (Ty.up _ m.table_isStructureFree tb).1 ∧ Holds2 (ETab L m.key m.state) ys sv := by
  refine Grown.Keeps.bind (G.slotsOf_keeps _) fun h1 S hS X hX M tb htb => ?_
  obtain ⟨sv, ys, hsv, hl, hw, hp, hh⟩ := table_view (b := x.tm) ⟨x.valid.le (h1.trans hX), htb⟩ me.table.h
  refine ⟨sv, ys, ?_, hl, hw, hp, hh⟩
  dsimp only [Grown.pure]
  rw [List.map_map, List.map_id'' fun ⟨_, _, _, ()⟩ => rfl]
  exact (hS X hX).2 M sv hsv hl hw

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

/-- The invariant checks of a machine's instances, and their condition. -/
def encodeInstInvariants (me : MachineEnv L m) {inv : RulesCode L (Ty.machineContext d m.key m.state)} {X0 : TermTable}
    (hinv : RulesCode.Ok X0 m.invariants inv) {t : TermTable} (h0 : X0.Le t) (tbl : TmIn t (L.sort m.table))
    (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    Grown t fun u => In (fun u (c : InstanceChecks) => AllIn InstanceCheck.Valid u c.slots) u × TmIn u .bool :=
  (instSlotsOf me tbl).bind fun h1 S =>
  (G.mapT (fun o => o) S.val fun h _ hsl => instCheckAt me.checks.context.1 hinv (h0.trans (h1.trans h))
    (data.lift (h1.trans h)) (now.lift (h1.trans h)) (slotMem S h hsl)).bind fun _ cs =>
  (G.allT (cs.val.map (·.2)) (List.forall_mem_map.2 fun c hc => (cs.valid c hc).2)).bind fun h3 c =>
  .pure (⟨⟨me.checks.order.1, cs.val.map (·.1)⟩, List.forall_mem_map.2 fun c hc => Stays.le (cs.valid c hc).1 h3⟩, c)

/-- The invariant checks of a machine's instances: the condition is exact for every instance's invariant fittings
and, where it holds, the rules reported broken are the instances' broken rules in key order. -/
theorem encodeInstInvariants_keeps (me : MachineEnv L m) {inv : RulesCode L (Ty.machineContext d m.key m.state)}
    {X0 : TermTable} (hinv : RulesCode.Ok X0 m.invariants inv) {t : TermTable} (h0 : X0.Le t)
    (tbl : TmIn t (L.sort m.table)) (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    (encodeInstInvariants me hinv h0 tbl data now).Keeps fun X r =>
      ∀ M, RuleV.fits L.count m.invariants → ∀ dat tnow (tb : m.table.den0 T),
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tb) (X.den M tbl.id) →
        (X.Holds M r.2.tm ↔
          ∀ i ∈ instancesOf m tb, RuleV.appFits L.count m.invariants (.inl (dat, i.key, i.state, tnow, ()))) ∧
        (m.key.comparable T = true → X.Holds M r.2.tm → instBroken X M r.1.val =
          (instancesOf m tb).flatMap fun i => Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ())))) := by
  refine Grown.Keeps.bind (instSlotsOf_keeps me tbl) fun h1 S hS => ?_
  refine Grown.Keeps.bind (G.mapT_keeps (R := fun sl X cc => cc.1.occupied = sl.flag ∧ cc.1.key = sl.key ∧
      (∀ M, ¬ X.Holds M sl.flag → X.Holds M cc.2) ∧ ∀ M, RuleV.fits L.count m.invariants → ∀ dat tnow k0 e0,
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M sl.key.id) →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) (X.den M sl.entry.id) →
        (X.Holds M cc.2 ↔ (X.Holds M sl.flag → RuleV.appFits L.count m.invariants (.inl (dat, k0, e0, tnow, ())))) ∧
        (X.Holds M sl.flag → X.Holds M cc.2 →
          brokenIn X M cc.1.rules = Step.broken (rulesAt m.invariants (.inl (dat, k0, e0, tnow, ()))))) _ _
    fun _ hsl _ h => instCheckAt_keeps me.checks.context.1 hinv _ _ _ (slotMem S h hsl)) fun h2 cs hch => ?_
  refine Grown.Keeps.bind (G.allT_holds _ _) fun h3 c hc X hX' => ?_
  intro M hfits dat tnow tb hd hn ht
  obtain ⟨S, hSv⟩ := S
  obtain ⟨checks, hcv⟩ := cs
  have hch' := hch X (h3.trans hX')
  obtain ⟨sv, ys, hSD, hl, hw, hp, hh⟩ := hS X (h2.trans (h3.trans hX')) M tb ht
  let inst : m.key.den T × m.state.den T → Step.Instance m :=
    fun y => instOf m (Ty.down _ m.key_isStructureFree y.1) (Ty.down _ m.state_isStructureFree y.2)
  have hperm : (ys.map inst).Perm (tb.1.map fun (k, x) => instOf m k x) := by
    have := hp.map inst
    erw [Ty.up_table m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree tb,
      List.map_map] at this
    refine this.trans (List.Perm.of_eq (List.map_congr_left fun q _ => ?_))
    simp [inst, Ty.down_up]
  have hperm' : (ys.map inst).Perm (instancesOf m tb) := hperm.trans (List.mergeSort_perm _ _).symm
  have hiff : X.Holds M c.tm ↔ ∀ i ∈ instancesOf m tb,
      RuleV.appFits L.count m.invariants (.inl (dat, i.key, i.state, tnow, ())) := by
    rw [hc X hX' M]
    rw [slots_holds2 (P := fun y => RuleV.appFits L.count m.invariants
      (.inl (dat, (inst y).key, (inst y).state, tnow, ()))) _ sv hSD ys hh _ (forall2_map2 (fun sl cc h => ⟨fun hf =>
        h.2.2.1 M (by have hf' : X.den M sl.flag.id = _ := hf; simp [Holds, hf', Val.toBool]), fun y hf hey => by
          have hf' : X.den M sl.flag.id = _ := hf
          obtain ⟨zk, zv, hz, hk, he⟩ := hey
          simp only [InstanceSlot.slot, SlotItems.dens, List.cons.injEq, and_true] at hz
          refine ((h.2.2.2 M hfits dat tnow _ _ hd hn (by rw [Ty.up_down, hz.1]; exact hk)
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
    (hc X hX' M).1 hcH cc.2 (List.mem_map.2 ⟨cc, hcc, rfl⟩)
  have hQ := occupied_checks (X := X) (M := M) m
    (fun k0 e0 => Step.broken (rulesAt m.invariants (.inl (dat, k0, e0, tnow, ())))) S checks sv ys
    (forall2_imp (fun sl cc h => ⟨h.1, h.2.1, fun k0 e0 hk he hf hcc =>
      (h.2.2.2 M hfits dat tnow k0 e0 hd hn hk he).2 hf hcc⟩) hch') hSD hall hh
  have hQ' := forall2_map_right inst (R' := fun c (i : Step.Instance m) =>
      RelV L m.key (Ty.up _ m.key_isStructureFree i.key) (X.den M c.key.id) ∧
      brokenIn X M c.rules = Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ()))))
    (fun c y ⟨hk, hb⟩ => ⟨by simp only [inst, instOf]; rw [Ty.up_down]; exact hk, hb⟩) hQ
  have hkv : ∀ c ∈ (checks.map (·.1)).filter (fun c => (X.den M c.occupied.id).toBool), c.key.Valid X := by
    intro c hc
    obtain ⟨cc, hcc, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
    exact (hcv cc hcc).1.2.1.le (h3.trans hX')
  have hQ'' := forall2_imp_mem (r' := fun c (i : Step.Instance m) => c.key.Valid X ∧
      RelV L m.key (Ty.up _ m.key_isStructureFree i.key) (X.den M c.key.id) ∧
      brokenIn X M c.rules = Step.broken (rulesAt m.invariants (.inl (dat, i.key, i.state, tnow, ()))))
    (fun c hc _ _ h => ⟨hkv c hc, h⟩) hQ'
  have hsort := forall2_mergeSort (le := keyLEIn X M me.checks.order.1) (le' := keyLE m) hQ'' (by
    intro a b i j ⟨va, ha, _⟩ ⟨vb, hb, _⟩
    have ho := me.checks.order_ok X a.key b.key va vb
    unfold keyLEIn
    revert ho
    generalize me.checks.order.1 a.key b.key X = r
    obtain ⟨p, st'⟩ := r
    intro ho
    have := ho.here.2.2 M m.key_isStructureFree i.key j.key (by rw [den_le ho.le M va.1]; exact ha)
      (by rw [den_le ho.le M vb.1]; exact hb)
    simp only [keyLE, this.2, Val.toBool])
  unfold instBroken
  dsimp only [Grown.pure]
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
