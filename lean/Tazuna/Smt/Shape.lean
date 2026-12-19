import Tazuna.Smt.StepNoGap

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {d e : Ty}

def inBagAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (SB : List (Slot [L.sort m.key])) (sl : InstanceSlot L m) :
    B (Tm .bool) := do
  B.or (← B.not sl.flag) (← B.not (← B.allT (← (← prevEqs eq SB sl.key).mapM B.not)))

def inTableAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (So : List (InstanceSlot L m)) (sl : Slot [L.sort m.key]) :
    B (Tm .bool) := do
  B.or (← B.not sl.1) (← B.anyT (← (← So.mapM (hitAt L m eq sl.2.1)).mapM fun (f, h, _) => B.and f h))

def shapeT (hd : d.termCoded = true) (m : MachineV T d e) (me : MachineEnv L m) (tbl : Tm (L.sort m.table))
    (data : Tm (L.sort d)) : B (Tm .bool) := do
  let ic := me.code.instances
  let (bag, c0) ← ic.callOpen (Code.ofSorted d data hd, ())
  let SB ← knownSlotsAll (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bag
  let So ← instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl
  let inBag ← So.mapM (inBagAt L m me.checks.keyEq SB)
  let inTable ← SB.mapM (inTableAt L m me.checks.keyEq So)
  B.ite (← B.andT ic.fits c0) (← B.allT (inBag ++ inTable)) (← tt)

def shapesT (hd : d.termCoded = true) :
    (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => Tm (L.sort m.table)) ms →
      Tm (L.sort d) → B (Tm .bool)
  | [], .nil, .nil, _ => tt
  | m :: ms, .cons me mes, .cons x xs, data => do B.andT (← shapeT L hd m me x data) (← shapesT hd ms mes xs data)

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

theorem inBagAt_made (m : MachineV T d e) {X0 : TermTable} {eq : EqT (L.sort m.key)}
    (heq : ∀ M, EqOk T M L X0 m.key eq) {SB : List (Slot [L.sort m.key])} {sl : InstanceSlot L m} {st : Interning}
    (h0 : X0.Le st.tab) (hSB : SlotsValid st.tab SB) (hf : sl.flag.Valid st.tab) (hk : sl.key.Valid st.tab) :
    Made st (inBagAt L m eq SB sl st) fun X t => t.Valid X ∧ ∀ M, InBagAt X M m SB sl t := by
  simp only [inBagAt]
  refine Made.bind' (B.not_made hf) fun nf st1 h1 hnf => ?_
  refine Made.bind' (prevEqs_made heq (h0.trans h1) (hk.le h1) (hSB.le h1)) fun qs st2 h2 hqs => ?_
  have hq2 := hqs _ (TermTable.Le.refl _)
  refine Made.bind' (Made.mapM (R := fun q X n => n.Valid X ∧ ∀ M, X.den M n.id = .bool !(X.den M q.id).toBool) qs
    fun q hq st' h' => B.not_made ((hq2.1 q hq).le h')) fun ns st3 h3 hns => ?_
  have hn3 := hns _ (TermTable.Le.refl _)
  have hnv : ∀ n ∈ ns, n.Valid st3.tab := fun n hn => by
    obtain ⟨_, _, h⟩ := forall2_mem_right hn3 n hn; exact h.1
  refine Made.bind' (B.allT_made hnv) fun all st4 h4 hall => ?_
  refine Made.bind' (B.not_made (hall _ (TermTable.Le.refl _)).1) fun na st5 h5 hna => ?_
  have vo := B.or_made ((hnf _ (TermTable.Le.refl _)).1.le (h2.trans (h3.trans (h4.trans h5))))
    (hna _ (TermTable.Le.refl _)).1
  have h6 := vo.le
  refine vo.mono fun X t hX ht => ⟨ht.1, fun M => ⟨fun hf0 => ?_, fun key svB ysB hkey hSd hy hany => ?_⟩⟩
  · simp only [TermTable.Holds, ht.2 M, (hnf X (by le_chain)).2 M, hf0, Val.toBool, Bool.not_false, Bool.true_or]
  · have hpn := prev_nots key hkey ((hqs X (by le_chain)).2 M)
      (forall2_imp (fun _ _ h => h.2 M) (hns X (by le_chain))) hSd hy
    have hna' : ¬ X.Holds M all := fun h => by
      have := hpn.1 (((hall X (by le_chain)).2 M).1 h)
      rw [hany] at this; exact Bool.noConfusion this
    have hnaX := (hna X (by le_chain)).2 M
    simp only [TermTable.Holds, Bool.not_eq_true] at hna'
    simp only [TermTable.Holds, ht.2 M, hnaX, hna']
    simp [Val.toBool]

theorem inTableAt_made (m : MachineV T d e) {X0 : TermTable} {eq : EqT (L.sort m.key)}
    (heq : ∀ M, EqOk T M L X0 m.key eq) {So : List (InstanceSlot L m)} {sl : Slot [L.sort m.key]} {st : Interning}
    (h0 : X0.Le st.tab) (hS : SlotsValid st.tab (So.map InstanceSlot.slot)) (hf : sl.1.Valid st.tab)
    (hk : sl.2.1.Valid st.tab) :
    Made st (inTableAt L m eq So sl st) fun X t => t.Valid X ∧ ∀ M, InTableAt X M m So sl t := by
  simp only [inTableAt]
  refine Made.bind' (B.not_made hf) fun nf st1 h1 hnf => ?_
  refine Made.bind' (hitAt_made m heq (h0.trans h1) (hk.le h1) (hS.le h1)) fun hits st2 h2 hhits => ?_
  have hh2 := hhits _ (TermTable.Le.refl _)
  have hshape := hits_shape hh2
  refine Made.bind' (Made.mapM (R := fun (gh : Tm .bool × Tm .bool × Tm (L.sort m.state)) X a => a.Valid X ∧ ∀ M,
      X.den M a.id = .bool ((X.den M gh.1.id).toBool && (X.den M gh.2.1.id).toBool)) hits
      fun gh hgh st' h' => ?_) fun as st3 h3 has => ?_
  · obtain ⟨sl', hsl, hok⟩ := forall2_mem_right hh2 gh hgh
    have hok := hok SolverModel.arbitrary
    obtain ⟨g0, q0, x0⟩ := gh
    simp only [HitOk, Prod.mk.injEq] at hok
    obtain ⟨⟨rfl, -, rfl⟩, hq0, -⟩ := hok
    exact B.and_made ((hS _ (List.mem_map_of_mem hsl)).1.le (h1.trans (h2.trans h'))) (hq0.le h')
  have has3 := has _ (TermTable.Le.refl _)
  have hv3 : ∀ a ∈ as, a.Valid st3.tab := fun a ha => by
    obtain ⟨_, _, h⟩ := forall2_mem_right has3 a ha; exact h.1
  refine Made.bind' (B.anyT_made hv3) fun found st4 h4 hfound => ?_
  have vo := B.or_made ((hnf _ (TermTable.Le.refl _)).1.le (h2.trans (h3.trans h4))) (hfound _ (TermTable.Le.refl _)).1
  have h5 := vo.le
  refine vo.mono fun X t hX ht => ⟨ht.1, fun M => ⟨fun hf0 => ?_, fun key sv ys hkey hSd hy hany => ?_⟩⟩
  · simp only [TermTable.Holds, ht.2 M, (hnf X (by le_chain)).2 M, hf0, Val.toBool, Bool.not_false, Bool.true_or]
  · have hal := hits_aligned key hkey (hhits X (by le_chain)) hSd hy
    have hz := has X (by le_chain)
    rw [hshape] at hz
    have hfd : X.den M found.id = .bool true := by
      rw [(hfound X (by le_chain)).2 M, anyHits_den (fun (xs : SlotItems [L.sort m.key, L.sort m.state]) => xs.2.1)
        (forall2_imp (fun _ _ h => h.2 M) hz) hal, hany]
    simp only [TermTable.Holds, ht.2 M, hfd, Val.toBool, Bool.or_true]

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
theorem shapeT_made (m : MachineV T d e) {hdT : d.termCoded = true} {me : MachineEnv L m} {X0 : TermTable}
    (hme : me.Ok X0) {x : Tm (L.sort m.table)} {data : Tm (L.sort d)} {st : Interning} (h0 : X0.Le st.tab)
    (hdv : data.Valid st.tab) (hxv : x.Valid st.tab) :
    Made st (shapeT L hdT m me x data st) fun X t => t.Valid X ∧ ∀ M (dat : d.den0 T) (tbl : m.table.den0 T),
      m.key.orderable T = true → RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
      RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (X.den M x.id) →
      (instancesOf m tbl).map (·.key) = m.keysAt dat → X.Holds M t := by
  have hkd := m.key_isStructureFree
  have hbagT : (Ty.bag m.key).isStructureFree T = true := by simp [hkd]
  have heq : ∀ M, EqOk T M L X0 m.key me.checks.keyEq := hme.2.1.1
  have hic : me.code.instances.Ok X0 m.instances.toClosure := hme.1.1.1
  simp only [shapeT]
  refine Made.bind' (instances_exact (rc := ⟨me.code.instances, me.code.on, me.code.entry⟩) m hbagT hme.1.1 h0
    (Code.Valid.ofSorted hdT hdv)) fun bc st1 h1 hbc => ?_
  obtain ⟨bag, c0⟩ := bc
  have hb1 := hbc _ (TermTable.Le.refl _)
  have hbagv : Tm.Valid st1.tab (s := L.sort (.bag m.key)) bag := hb1.1.sorted (Code.sorted?_eq (h := rfl))
  refine Made.bind' (knownSlotsAll_made hbagv) fun SB st2 h2 hSB => ?_
  have hSB2 := hSB _ (TermTable.Le.refl _)
  refine Made.bind' (instSlotsOf_made (L := L) m (dt := me.table.dt) (n := me.table.n) (hxv.le (h1.trans h2)))
    fun So st3 h3 hSo => ?_
  have hSo3 := hSo _ (TermTable.Le.refl _)
  refine Made.bind' (Made.mapM (R := fun sl X t => t.Valid X ∧ ∀ M, InBagAt X M m SB sl t) So fun sl hsl st' h' =>
    inBagAt_made m heq (h0.trans (h1.trans (h2.trans (h3.trans h')))) (hSB2.1.le (h3.trans h'))
      ((hSo3.1 _ (List.mem_map_of_mem hsl)).1.le h') ((hSo3.1 _ (List.mem_map_of_mem hsl)).2.1.le h'))
    fun inBag st4 h4 hin => ?_
  refine Made.bind' (Made.mapM (R := fun sl X t => t.Valid X ∧ ∀ M, InTableAt X M m So sl t) SB fun sl hsl st' h' =>
    inTableAt_made m heq (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h'))))) (hSo3.1.le (h4.trans h'))
      ((hSB2.1 _ hsl).1.le (h3.trans (h4.trans h'))) ((hSB2.1 _ hsl).2.1.le (h3.trans (h4.trans h'))))
    fun inTable st5 h5 hint => ?_
  have l05 : X0.Le st5.tab := h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))
  refine Made.bind' (B.andT_holds ((hic.le l05).1.2.1) (hb1.2.1.le (h2.trans (h3.trans (h4.trans h5)))))
    fun c st6 h6 hc => ?_
  have hall6 : ∀ a ∈ inBag ++ inTable, a.Valid st6.tab := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨_, _, h⟩ := forall2_mem_right (hin _ (h5.trans h6)) a ha; exact h.1
    · obtain ⟨_, _, h⟩ := forall2_mem_right (hint _ h6) a ha; exact h.1
  refine Made.bind' (B.allT_made hall6) fun all st7 h7 hall => ?_
  refine Made.bind' tt_made fun t st8 h8 ht => ?_
  have vo := B.ite_made ((hc _ (TermTable.Le.refl _)).1.le (h7.trans h8)) ((hall _ (TermTable.Le.refl _)).1.le h8)
    (ht _ (TermTable.Le.refl _)).1
  have h9 := vo.le
  refine vo.mono fun X r hX hr => ⟨hr.1, fun M dat tbl hor hdat htb hk => ?_⟩
  have hpl := Ty.isKeyable_of_orderable _ hor
  simp only [TermTable.Holds, hr.2 M]
  split
  · rename_i hcT
    obtain ⟨hfI, hc0⟩ := ((hc X (by le_chain)).2 M).1 hcT
    have hfC := ((hic.le (l05.trans (h6.trans (h7.trans (h8.trans (h9.trans hX)))))).2 M).1.1 hfI
    have hdc : Smt.Rel (T := T) M L st.tab d (Ty.up _ m.data_isStructureFree dat) (Code.ofSorted d data hdT) :=
      (rel_ofSorted _).2 ⟨hdv, by rw [TermTable.den_le (show st.tab.Le X by le_chain) M hdv.1] at hdat; exact hdat⟩
    obtain ⟨-, hbagR⟩ := (hbc X (by le_chain)).2.2 M hfC dat hdc
    obtain ⟨svb, ysB, hv, hl, hw, hpB, hh⟩ := bag_view (hbagR hc0) me.instances.h
    obtain ⟨svB, hSBd, hyB⟩ := SlotsDen.holds2 (slotReads_den ((hSB X (by le_chain)).2.2 M svb hv hl hw)) hh
    have htR : Smt.Rel (T := T) M L X (.table m.key m.state) (Ty.up _ m.table_isStructureFree tbl) x :=
      ⟨hxv.le (by le_chain), htb⟩
    obtain ⟨sv, ys, hvT, hlT, hwT, hp, hhT⟩ := table_view htR me.table.h
    have hS := (hSo X (by le_chain)).2.2 M sv hvT hlT hwT
    have hb : (ysB.map (Ty.down _ hkd)).Perm (m.instances.fn (dat, ())) := by
      have := hpB.map (Ty.down _ hkd)
      rw [Ty.up_bag _ hbagT hkd] at this
      erw [map_down_up m.key hkd] at this
      exact this
    have hkeys : ∀ k, k ∈ (ys.map (instOfD m)).map (·.key) ↔ k ∈ ysB.map (Ty.down _ hkd) := fun k => by
      rw [((instancesOf_perm m tbl hp).map (fun i : Step.Instance m => i.key)).mem_iff, hk, MachineV.keysAt, Ty.sortBy,
        (List.mergeSort_perm _ _).mem_iff, hb.mem_iff]
      exact mem_dedupBy (Ty.beq_isKeyable _ hpl) _ k
    refine ((hall X (by le_chain)).2 M).2 fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · refine inBag_holds m hSBd hyB So inBag sv ys (forall2_imp (fun _ _ h => h.2 M) (hin X (by le_chain))) hS hhT
        (fun y hy => ?_) a ha
      have hin' : Ty.down _ hkd y.1 ∈ ysB.map (Ty.down _ hkd) :=
        (hkeys _).1 (List.mem_map.2 ⟨instOfD m y, List.mem_map_of_mem hy, rfl⟩)
      obtain ⟨b, hbm, hbe⟩ := List.mem_map.1 hin'
      refine List.any_eq_true.2 ⟨b, hbm, (deq_iff m hpl _ _).2 ?_⟩
      rw [← Ty.up_down _ hkd b, hbe, Ty.up_down]
    · refine inTable_holds m hS hhT SB inTable svB ysB (forall2_imp (fun _ _ h => h.2 M) (hint X (by le_chain))) hSBd
        hyB (fun b hbm => ?_) a ha
      obtain ⟨i, hi, hik⟩ := List.mem_map.1 ((hkeys _).2 (List.mem_map_of_mem hbm))
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
      refine List.any_eq_true.2 ⟨y, hy, (deq_iff m hpl _ _).2 ?_⟩
      rw [← Ty.up_down _ hkd y.1, ← Ty.up_down _ hkd b]
      exact congrArg _ hik
  · simp [(ht X (by le_chain)).2 M, Val.toBool]

theorem shapesT_made {v : ServiceV T} {hdT : v.data.termCoded = true} {X0 : TermTable} :
    (ms : List (MachineV T v.data v.event)) → (mes : PerMachine (MachineEnv L) ms) → (∀ p ∈ mes.toSigma, p.2.Ok X0) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → {data : Tm (L.sort v.data)} → {st : Interning} →
    X0.Le st.tab → data.Valid st.tab → (∀ p ∈ xs.toSigma, p.2.Valid st.tab) →
    Made st (shapesT L hdT ms mes xs data st) fun X t => t.Valid X ∧ ∀ M (dat : v.data.den0 T)
      (sms : Step.Machines ms), (∀ m ∈ ms, m.key.orderable T = true) →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M data.id) → MachinesRel X M L ms xs sms →
      (∀ sm ∈ sms.toSigma, sm.2.1.map (fun i => Ty.erl sm.1.key i.key) = (sm.1.keysAt dat).map (Ty.erl sm.1.key)) →
      X.Holds M t
  | [], .nil, _, .nil, data, st, _, _, _ => by
    rw [shapesT]
    exact tt_made.mono fun X t _ h => ⟨h.1, fun M _ _ _ _ _ _ => holds_of_true h.2 M⟩
  | m :: ms, .cons me mes, hme, .cons x xs, data, st, h0, hdv, hxs => by
    rw [shapesT]
    refine Made.bind' (shapeT_made m (hme ⟨m, me⟩ List.mem_cons_self) h0 hdv (hxs ⟨m, x⟩ List.mem_cons_self))
      fun a st1 h1 ha => ?_
    refine Made.bind' (shapesT_made ms mes (fun p hp => hme p (List.mem_cons_of_mem _ hp)) xs (h0.trans h1) (hdv.le h1)
      (fun p hp => (hxs p (List.mem_cons_of_mem _ hp)).le h1)) fun b st2 h2 hb => ?_
    have vo := B.andT_holds ((ha _ (TermTable.Le.refl _)).1.le h2) (hb _ (TermTable.Le.refl _)).1
    have h3 := vo.le
    refine vo.mono fun X t hX ht => ⟨ht.1, fun M dat sms hor hdat hms hsh => ?_⟩
    match sms, hms with
    | .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩ =>
      subst hsm
      have hm := hor m List.mem_cons_self
      refine (ht.2 M).2 ⟨(ha X (by le_chain)).2 M dat tbl hm hdat htbl
        (keys_of_erls m hm (hsh ⟨m, instancesIn m tbl⟩ (by simp [PerMachine.toSigma_cons]))),
        (hb X (by le_chain)).2 M dat sms (fun m' h' => hor m' (List.mem_cons_of_mem _ h')) hdat hrest
          (fun sm h' => hsh sm (by simp [PerMachine.toSigma_cons, h']))⟩

end

end Tazuna.Smt
