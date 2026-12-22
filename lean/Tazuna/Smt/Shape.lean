import Tazuna.Smt.StepNoGap

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {d e : Ty}

/-- Whether a table slot is free or its key is among the bag's. -/
def inBagAt {m : MachineV T d e} {t : TermTable} (eq : EqIn (L.sort m.key) t) (SB : SlotsIn t [L.sort m.key])
    (sl : InstIn L m t) : Grown t (TmIn · .bool) :=
  (G.not sl.flag).bind fun h1 nf =>
  (prevEqs (eq.lift h1) (SB.lift h1) (sl.key.lift h1)).bind fun h2 qs =>
  (G.mapT TmIn.plain qs.val fun h q hq => G.not ⟨q.id, (qs.valid q hq).le h⟩).bind fun h3 ns =>
  (G.allT ns.val ns.valid).bind fun h4 all =>
  (G.not all).bind fun h5 na => G.or (nf.lift (h2.trans (h3.trans (h4.trans h5)))) na

/-- Whether a bag slot is free or its key is among the table's. -/
def inTableAt {m : MachineV T d e} {t : TermTable} (eq : EqIn (L.sort m.key) t) (So : InstsIn L m t)
    (f : TmIn t .bool) (key : TmIn t (L.sort m.key)) : Grown t (TmIn · .bool) :=
  (G.not f).bind fun h1 nf =>
  (G.keyQs (eq.lift h1) (slotsBy (So.lift h1)) (key.lift h1)).bind fun h2 qs =>
  (G.anyBothT (slotsBy (So.lift (h1.trans h2))) qs).bind fun h3 found => G.or (nf.lift (h2.trans h3)) found

/-- Whether the machine's table holds an instance exactly at each key its instances function gives, where that function
fits and applies. -/
def shapeT {m : MachineV T d e} {me : MachineEnv L m} {X0 : TermTable} (hme : me.Ok X0) {t : TermTable} (h0 : X0.Le t)
    (tbl : TmIn t (L.sort m.table)) (data : TmIn t (L.sort d)) : Grown t (TmIn · .bool) :=
  have hic : me.code.instances.Ok X0 m.instances.toClosure := hme.1.1.1
  have heq := MachineChecks.eqIn hme.2.1
  (HandlerDef.callOpenIn hic h0 ⟨(data.tm, ()), data.valid, trivial⟩).bind fun h1 b =>
  (G.knownSlotsAll (L.dtOf (.bag m.key)) me.instances.dt me.instances.n (ss := [L.sort m.key]) b.1).bind fun h2 SB =>
  (instSlotsOf me (tbl.lift (h1.trans h2))).bind fun h3 So =>
  have l3 := h1.trans (h2.trans h3)
  (G.mapT TmIn.plain So.val fun h _ hsl =>
    inBagAt (heq.lift (h0.trans (l3.trans h))) (SB.lift (h3.trans h)) (slotMem So h hsl)).bind fun h4 inBag =>
  (G.mapT TmIn.plain SB.val fun h sl hsl =>
    have hv := SB.valid sl hsl
    inTableAt (heq.lift (h0.trans (l3.trans (h4.trans h)))) (So.lift (h4.trans h)) ⟨sl.1.id, hv.1.le (h3.trans (h4.trans h))⟩
      ⟨sl.2.1.id, hv.2.1.le (h3.trans (h4.trans h))⟩).bind fun h5 inTable =>
  have l5 := h4.trans h5
  (G.andT ⟨me.code.instances.fits.id, hic.1.2.1.le (h0.trans (l3.trans l5))⟩ (b.2.lift (h2.trans (h3.trans l5)))).bind fun h6 c =>
  (G.allT (inBag.val ++ inTable.val) fun a ha => (List.mem_append.1 ha).elim
    (fun h => (inBag.valid a h).le (h5.trans h6)) fun h => (inTable.valid a h).le h6).bind fun h7 all =>
  (G.lit true).bind fun h8 tt => G.ite (c.lift (h7.trans h8)) (all.lift h8) tt

/-- Whether every machine's table holds exactly the instances its data asks for. -/
def shapesT {X0 : TermTable} : (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) →
    (∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → X0.Le t → TablesIn L ms t → TmIn t (L.sort d) →
    Grown t (TmIn · .bool)
  | [], .nil, _, _, _, _, _ => G.lit true
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data =>
    (shapeT (hme ⟨m, me⟩ List.mem_cons_self) h0 ⟨x.id, hxs ⟨m, x⟩ List.mem_cons_self⟩ data).bind fun h1 a =>
    (shapesT ms mes (fun p hp => hme p (List.mem_cons_of_mem _ hp)) (h0.trans h1)
      ⟨xs, fun p hp => (hxs p (List.mem_cons_of_mem _ hp)).le h1⟩ (data.lift h1)).bind fun h2 b =>
    G.andT (a.lift h2) b

end

section
variable {M : SolverModel} {L : Layout} {d e : Ty}

theorem deq_iff (m : MachineV T d e) (hpl : m.key.isKeyable T = true) (a b : m.key.den T) :
    Ty.deq T m.key a b = true ↔ a = b := by
  rw [deq_down m, Ty.beq_isKeyable _ hpl]
  exact ⟨fun h => by rw [← Ty.up_down _ m.key_isStructureFree a, h, Ty.up_down], fun h => h ▸ rfl⟩

theorem keys_of_erls (m : MachineV T d e) (hor : m.key.orderable T = true)
    {l : List (Step.Instance m)} {ks : List (m.key.den0 T)}
    (h : l.map (fun i => Ty.erl m.key i.key) = ks.map (Ty.erl m.key)) : l.map (·.key) = ks := by
  have hinj : Function.Injective (Ty.erl m.key) := fun a b hab =>
    (Ty.beq_isKeyable _ (Ty.isKeyable_of_orderable _ hor) a b).1 ((Ty.erl_iff m.key (comparable_of_orderable _ hor) a b).2 hab)
  induction l generalizing ks with
  | nil => cases ks <;> simp_all
  | cons i l ih =>
    cases ks with
    | nil => simp at h
    | cons k ks =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨hinj h.1, ih h.2⟩

/-- What an `inBagAt` term means for its table slot: it holds at a free slot, and at a slot whose key is among the
bag's. -/
def InBagAt (X : TermTable) (M : SolverModel) (m : MachineV T d e) (SB : List (Slot [L.sort m.key]))
    (sl : InstanceSlot L m) (t : Tm .bool) : Prop :=
  (X.den M sl.flag.id = .bool false → X.Holds M t) ∧ ∀ key svB ysB, RelV L m.key key (X.den M sl.key.id) →
    SlotsDen X M SB svB → Holds2 (EBag L m.key) ysB svB → ysB.any (fun y => Ty.deq T m.key y key) = true →
    X.Holds M t

/-- What an `inTableAt` term means for its bag slot: it holds at a free slot, and at a slot whose key is among the
table's. -/
def InTableAt (X : TermTable) (M : SolverModel) (m : MachineV T d e) (So : List (InstanceSlot L m))
    (sl : Slot [L.sort m.key]) (t : Tm .bool) : Prop :=
  (X.den M sl.1.id = .bool false → X.Holds M t) ∧ ∀ key sv ys, RelV L m.key key (X.den M sl.2.1.id) →
    SlotsDen X M (So.map InstanceSlot.slot) sv → Holds2 (ETab L m.key m.state) ys sv →
    ys.any (fun y => Ty.deq T m.key y.1 key) = true → X.Holds M t

theorem inBagAt_keeps {m : MachineV T d e} {t : TermTable} {eq : EqIn (L.sort m.key) t}
    (heq : ∀ M, EqMeans (T := T) M L m.key eq.val) (SB : SlotsIn t [L.sort m.key]) (sl : InstIn L m t) :
    (inBagAt eq SB sl).Keeps fun X t => ∀ M, InBagAt X M m SB.val sl.val t.tm := by
  unfold inBagAt
  refine .bind (G.not_keeps _) fun h1 nf hnf => ?_
  refine .bind (by exact prevEqs_keeps (eq := In.lift eq h1) heq (SB.lift h1) (sl.key.lift h1)) fun h2 qs hqs => ?_
  refine .bind (G.mapT_keeps (R := fun (q : Tm .bool) X (n : Tm .bool) => ∀ M, X.den M n.id = .bool !(X.den M q.id).toBool) _ _
    fun q hq _ h => G.not_keeps _) fun h3 ns hns => ?_
  refine .bind (G.allT_holds _ _) fun h4 all hall => ?_
  refine .bind (G.not_holds _) fun h5 na hna => (G.or_keeps _ _).mono fun X hX ht M => ?_
  have x5 := (Grown.le _).trans hX
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  have ht : X.den M _ = .bool ((X.den M nf.id).toBool || (X.den M na.id).toBool) := ht M
  refine ⟨fun hf0 => ?_, fun key svB ysB hkey hSd hy hany => ?_⟩
  · have hnf : X.den M nf.id = .bool !(X.den M sl.val.flag.id).toBool := hnf X (h2.trans x2) M
    exact (congrArg Val.toBool ht).trans (by rw [hnf, hf0]; rfl)
  · have hpn := prev_nots key hkey (hqs X x2 M) (forall2_imp (fun _ _ h => h M) (hns X x3)) hSd hy
    have hna' : (X.den M na.id).toBool = true := (hna X x5 M).2 fun h => by
      have := hpn.1 ((hall X x4 M).1 h)
      rw [hany] at this; exact Bool.noConfusion this
    exact (congrArg Val.toBool ht).trans (by rw [hna', Bool.or_true]; rfl)

theorem inTableAt_keeps {m : MachineV T d e} {t : TermTable} {eq : EqIn (L.sort m.key) t}
    (heq : ∀ M, EqMeans (T := T) M L m.key eq.val) (So : InstsIn L m t) (f : TmIn t .bool)
    (key : TmIn t (L.sort m.key)) :
    (inTableAt eq So f key).Keeps fun X t => ∀ M, InTableAt X M m So.val (f.tm, key.tm, ()) t.tm := by
  unfold inTableAt
  refine .bind (G.not_keeps _) fun h1 nf hnf => ?_
  refine .bind (Q' := fun {u} X (qs : TmsIn .bool u) => ∀ M (k : m.key.den T) sv ys, RelV L m.key k (X.den M key.id) →
      SlotsDen X M (So.val.map InstanceSlot.slot) sv → Holds2 (ETab L m.key m.state) ys sv → Aligned X M
        (ETab L m.key m.state) (fun y => Ty.deq T m.key y.1 k) (So.val.map InstanceSlot.slot) qs.val sv ys)
    (fun X hX M => G.keyQs_keeps (eq := In.lift eq h1) (heq M) (slotsBy (So.lift h1)) (key.lift h1) Prod.fst
      (fun _ _ ⟨z, _, h, hk, _⟩ => ⟨z, _, h, hk⟩) X hX) fun h2 qs hqs => ?_
  refine .bind (G.anyBothT_keeps _ _) fun h3 found hf => (G.or_keeps _ _).mono fun X hX ht M => ?_
  have x3 := (Grown.le _).trans hX
  have ht : X.den M _ = .bool ((X.den M nf.id).toBool || (X.den M found.id).toBool) := ht M
  refine ⟨fun hf0 => ?_, fun k sv ys hkey hSd hy hany => ?_⟩
  · have hnf : X.den M nf.id = .bool !(X.den M f.id).toBool := hnf X (h2.trans (h3.trans x3)) M
    exact (congrArg Val.toBool ht).trans (by rw [hnf, show X.den M f.id = _ from hf0]; rfl)
  · have hfd : X.den M found.id = .bool true := by
      rw [hf X x3 M sv ys (hqs X (h3.trans x3) M k sv ys hkey hSd hy), hany]
    exact (congrArg Val.toBool ht).trans (by rw [hfd]; exact Bool.or_true _)

theorem inBag_holds (m : MachineV T d e) {X : TermTable} {SB : List (Slot [L.sort m.key])}
    {svB : List (Bool × List Val)} {ysB : List (m.key.den T)}
    (hSB : SlotsDen X M SB svB) (hyB : Holds2 (EBag L m.key) ysB svB) :
    (So : List (InstanceSlot L m)) → (ts : List (Tm .bool)) → (sv : List (Bool × List Val)) →
    (ys : List (m.key.den T × m.state.den T)) → Forall2 (InBagAt X M m SB) So ts →
    SlotsDen X M (So.map InstanceSlot.slot) sv → Holds2 (ETab L m.key m.state) ys sv →
    (∀ y ∈ ys, ysB.any (fun b => Ty.deq T m.key b y.1) = true) → ∀ t ∈ ts, X.Holds M t
  | [], [], _, _, _, _, _, _ => by simp
  | ⟨g, tk, te⟩ :: So, t :: ts, (b, vs) :: sv, ys, ⟨ht, hts⟩, ⟨hg, hxs, hS⟩, hy, hall => by
    simp only [List.mem_cons, forall_eq_or_imp]
    cases b with
    | false =>
      exact ⟨ht.1 hg, inBag_holds m hSB hyB So ts sv ys hts hS (by simpa [Holds2, occupied] using hy) hall⟩
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hz, hyk, _⟩, hys⟩ =>
        rw [hz] at hxs
        simp only [SlotItems.dens, List.cons.injEq] at hxs
        exact ⟨ht.2 y.1 svB ysB (hxs.1 ▸ hyk) hSB hyB (hall y List.mem_cons_self),
          inBag_holds m hSB hyB So ts sv ys hts hS hys (fun y' hy' => hall y' (List.mem_cons_of_mem _ hy'))⟩
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h, _, _ => h.elim

theorem inTable_holds (m : MachineV T d e) {X : TermTable} {So : List (InstanceSlot L m)}
    {sv : List (Bool × List Val)} {ys : List (m.key.den T × m.state.den T)}
    (hS : SlotsDen X M (So.map InstanceSlot.slot) sv) (hh : Holds2 (ETab L m.key m.state) ys sv) :
    (SB : List (Slot [L.sort m.key])) → (ts : List (Tm .bool)) → (svB : List (Bool × List Val)) →
    (ysB : List (m.key.den T)) → Forall2 (InTableAt X M m So) SB ts → SlotsDen X M SB svB →
    Holds2 (EBag L m.key) ysB svB → (∀ b ∈ ysB, ys.any (fun y => Ty.deq T m.key y.1 b) = true) →
    ∀ t ∈ ts, X.Holds M t
  | [], [], _, _, _, _, _, _ => by simp
  | (f, t0, ()) :: SB, t :: ts, (b, vs) :: svB, ysB, ⟨ht, hts⟩, ⟨hf, hxs, hSB⟩, hy, hall => by
    simp only [List.mem_cons, forall_eq_or_imp]
    cases b with
    | false =>
      exact ⟨ht.1 hf, inTable_holds m hS hh SB ts svB ysB hts hSB (by simpa [Holds2, occupied] using hy) hall⟩
    | true =>
      match ysB, hy with
      | y :: ysB, ⟨⟨z, hz, hyz⟩, hys⟩ =>
        rw [hz] at hxs
        simp only [SlotItems.dens, List.cons.injEq, and_true] at hxs
        exact ⟨ht.2 y sv ys (hxs ▸ hyz) hS hh (hall y List.mem_cons_self),
          inTable_holds m hS hh SB ts svB ysB hts hSB hys (fun y' hy' => hall y' (List.mem_cons_of_mem _ hy'))⟩
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h, _, _ => h.elim

/-- A machine's shape question: where the instances function fits and applies at data related to `dat`, the table
holds an instance exactly at each of the function's keys, so the question holds for a table related to `tbl` whose
instances have `dat`'s keys. -/
theorem shapeT_keeps {m : MachineV T d e} {me : MachineEnv L m} {X0 : TermTable} (hme : me.Ok X0) {t : TermTable}
    (h0 : X0.Le t) (tbl : TmIn t (L.sort m.table)) (data : TmIn t (L.sort d)) :
    (shapeT hme h0 tbl data).Keeps fun X t => ∀ M (dat : d.den0 T) (tblv : m.table.den0 T),
      m.key.orderable T = true → RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
      RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tblv) (X.den M tbl.id) →
      (instancesOf m tblv).map (·.key) = m.keysAt dat → X.Holds M t.tm := by
  have hkd := m.key_isStructureFree
  have hbagT : (Ty.bag m.key).isStructureFree T = true := by simp [hkd]
  have hic : me.code.instances.Ok X0 m.instances.toClosure := hme.1.1.1
  unfold shapeT
  refine .bind (HandlerDef.callOpenIn_keeps hic hbagT _ _) fun h1 b hb => ?_
  refine .bind (G.knownSlotsAll_keeps _) fun h2 SB hSB => ?_
  refine .bind (instSlotsOf_keeps me _) fun h3 So hSo => ?_
  refine .bind (G.mapT_keeps (R := fun sl X (t : Tm .bool) => ∀ M, InBagAt X M m SB.val sl t) _ _ fun _ hsl _ h =>
    inBagAt_keeps (eq := In.lift _ _) (eqIn_means hme.2.1.1) (SB.lift _) (slotMem So h hsl)) fun h4 inBag hin => ?_
  refine .bind (G.mapT_keeps (R := fun sl X (t : Tm .bool) => ∀ M, InTableAt X M m So.val sl t) _ _ fun _ _ _ _ =>
    inTableAt_keeps (eq := In.lift _ _) (eqIn_means hme.2.1.1) (So.lift _) _ _) fun h5 inTable hint => ?_
  refine .bind (G.andT_holds _ _) fun h6 c hc => ?_
  refine .bind (G.allT_holds _ _) fun h7 all hall => ?_
  refine .bind (G.lit_holds true) fun h8 tt ht => (G.ite_holds _ _ _).mono fun X hX hr M dat tblv hor hdat htb hk => ?_
  have hpl := Ty.isKeyable_of_orderable _ hor
  have x8 := (Grown.le _).trans hX
  have x7 := h8.trans x8
  have x6 := h7.trans x7
  have x5 := h6.trans x6
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  have x1 := h2.trans x2
  refine (hr M).2 ⟨fun hcT => ?_, fun _ => (ht X x8 M).2 rfl⟩
  · obtain ⟨hfI, hc0⟩ := (hc X x6 M).1 hcT
    have hfC := ((hic.le (h0.trans (h1.trans x1))).2 M).1.1 hfI
    have hbagR := (hb X x1 M ((hic.2 M).1.2 hfC) (dat, ()) ⟨_, _, rfl, relV_up _ _ _ _ hdat, rfl⟩).2 hc0
    obtain ⟨svb, ysB, hv, hl, hw, hpB, hh⟩ := bag_view (M := M) (X := X) ⟨b.1.valid.le x1, hbagR⟩ me.instances.h
    obtain ⟨svB, hSBd, hyB⟩ := SlotsDen.holds2 (slotReads_den ((hSB X x2).2 M svb hv hl hw)) hh
    obtain ⟨sv, ys, hS, -, -, hp, hhT⟩ := hSo X x3 M tblv htb
    have hb : (ysB.map (Ty.down _ hkd)).Perm (m.instances.fn (dat, ())) := by
      have := hpB.map (Ty.down _ hkd)
      rw [Ty.up_bag _ hbagT hkd] at this
      erw [map_down_up m.key hkd] at this
      exact this
    have hkeys : ∀ k, k ∈ (ys.map (instOfD m)).map (·.key) ↔ k ∈ ysB.map (Ty.down _ hkd) := fun k => by
      rw [((instancesOf_perm m tblv hp).map (fun i : Step.Instance m => i.key)).mem_iff, hk, MachineV.keysAt, Ty.sortBy,
        (List.mergeSort_perm _ _).mem_iff, hb.mem_iff]
      exact mem_dedupBy (Ty.beq_isKeyable _ hpl) _ k
    refine (hall X x7 M).2 fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · refine inBag_holds m hSBd hyB So.val inBag.val sv ys (forall2_imp (fun _ _ h => h M) (hin X x4)) hS hhT
        (fun y hy => ?_) a ha
      have hin' : Ty.down _ hkd y.1 ∈ ysB.map (Ty.down _ hkd) :=
        (hkeys _).1 (List.mem_map.2 ⟨instOfD m y, List.mem_map_of_mem hy, rfl⟩)
      obtain ⟨b, hbm, hbe⟩ := List.mem_map.1 hin'
      refine List.any_eq_true.2 ⟨b, hbm, (deq_iff m hpl _ _).2 ?_⟩
      rw [← Ty.up_down _ hkd b, hbe, Ty.up_down]
    · refine inTable_holds m hS hhT SB.val inTable.val svB ysB (forall2_imp (fun _ _ h => h M) (hint X x5)) hSBd
        hyB (fun b hbm => ?_) a ha
      obtain ⟨i, hi, hik⟩ := List.mem_map.1 ((hkeys _).2 (List.mem_map_of_mem hbm))
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
      refine List.any_eq_true.2 ⟨y, hy, (deq_iff m hpl _ _).2 ?_⟩
      rw [← Ty.up_down _ hkd y.1, ← Ty.up_down _ hkd b]
      exact congrArg _ hik

theorem shapesT_keeps {v : ServiceV T} {X0 : TermTable} : (ms : List (MachineV T v.data v.event)) →
    (mes : PerMachine (MachineEnv L) ms) → (hme : ∀ p ∈ mes.toSigma, p.2.Ok X0) → {t : TermTable} → (h0 : X0.Le t) →
    (xs : TablesIn L ms t) → (data : TmIn t (L.sort v.data)) → (shapesT ms mes hme h0 xs data).Keeps fun X t =>
      ∀ M (dat : v.data.den0 T) (sms : Step.Machines ms), (∀ m ∈ ms, m.key.orderable T = true) →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → MachinesRel X M L ms xs.val sms →
      (∀ sm ∈ sms.toSigma, sm.2.1.map (fun i => Ty.erl sm.1.key i.key) = (sm.1.keysAt dat).map (Ty.erl sm.1.key)) →
      X.Holds M t.tm
  | [], .nil, _, _, _, _, _ => (G.lit_holds true).mono fun X _ h M _ _ _ _ _ _ => (h M).2 rfl
  | m :: ms, .cons me mes, hme, _, h0, ⟨.cons x xs, hxs⟩, data => by
    unfold shapesT
    refine .bind (shapeT_keeps _ _ _ _) fun h1 a ha => .bind (shapesT_keeps ms mes _ _ _ _) fun h2 b hb =>
      (G.andT_holds _ _).mono fun X hX ht M dat sms hor hdat hms hsh => ?_
    match sms, hms with
    | .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩ =>
      subst hsm
      have hm := hor m List.mem_cons_self
      have x2 := (Grown.le _).trans hX
      exact (ht M).2 ⟨ha X (h2.trans x2) M dat tbl hm hdat htbl
        (keys_of_erls m hm (hsh ⟨m, instancesIn m tbl⟩ (by simp [PerMachine.toSigma_cons]))),
        hb X x2 M dat sms (fun m' h' => hor m' (List.mem_cons_of_mem _ h')) hdat hrest
          (fun sm h' => hsh sm (by simp [PerMachine.toSigma_cons, h']))⟩

end

end Tazuna.Smt
