import Tazuna.Smt.StepNoGap

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {d e : Ty}

def inBagAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (SB : List (Slot [L.sort m.key])) (sl : InstanceSlot L m) :
    Term .bool :=
  .or (.not sl.flag) (.not (allT ((prevEqs eq SB sl.key).map .not)))

def inTableAt (m : MachineV T d e) (eq : EqT (L.sort m.key)) (So : List (InstanceSlot L m)) (sl : Slot [L.sort m.key]) :
    Term .bool :=
  .or (.not sl.1) (anyT ((So.map (hitAt L m eq sl.2.1)).map fun (f, h, _) => .and f h))

def shapeT (hd : d.termCoded = true) (m : MachineV T d e) (me : MachineEnv L m) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) :
    Term .bool :=
  let ic := me.code.instances.1
  let (bag, c0) := ic.callOpen (Code.ofSorted d data hd, ())
  let SB := knownSlotsAll (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bag
  let So := instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n tbl
  let inBag := So.map (inBagAt L m me.checks.keyEq.1 SB)
  let inTable := SB.map (inTableAt L m me.checks.keyEq.1 So)
  .ite (andT ic.fits c0) (allT (inBag ++ inTable)) tt

def shapesT (hd : d.termCoded = true) :
    (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => Term (L.sort m.table)) ms → Term (L.sort d) →
      Term .bool
  | [], .nil, .nil, _ => tt
  | m :: ms, .cons me mes, .cons x xs, data => andT (shapeT L hd m me x data) (shapesT hd ms mes xs data)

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

theorem holds_or_unflagged {f b : Term .bool} (h : f.denote M = .bool false) : Holds M (.or (.not f) b) := by
  simp [Holds, Term.denote, h, Val.toBool]

theorem holds_or_of {a b : Term .bool} (h : (b.denote M).toBool = true) : Holds M (.or a b) := by
  show ((a.denote M).toBool || (b.denote M).toBool) = true
  rw [h, Bool.or_true]

theorem inBag_holds (m : MachineV T d e) {hkT : m.key.termCoded = true} {eq : EqT (L.sort m.key)}
    (heq : eqFn L T m.key = .ok eq) {SB : List (Slot [L.sort m.key])}
    {svB : List (Bool × List Val)} {ysB : List (m.key.den T)}
    (hSB : SlotsDen M SB svB) (hyB : Holds2 (EBag L m.key) ysB svB) :
    (So : List (InstanceSlot L m)) → (sv : List (Bool × List Val)) → (ys : List (m.key.den T × m.state.den T)) →
    SlotsDen M (So.map InstanceSlot.slot) sv → Holds2 (ETab L m.key m.state) ys sv →
    (∀ y ∈ ys, ysB.any (fun b => Ty.deq T m.key b y.1) = true) → ∀ t ∈ So.map (inBagAt L m eq SB), Holds M t
  | [], [], ys, _, _, _ => by simp
  | ⟨g, tk, te⟩ :: So, (b, vs) :: sv, ys, ⟨hg, hxs, hS⟩, hy, hall => by
    intro t' ht'
    rw [List.map_cons] at ht'
    cases b with
    | false =>
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact holds_or_unflagged hg
      · exact inBag_holds m (hkT := hkT) heq hSB hyB So sv ys hS (by simpa [Holds2, occupied] using hy) hall t' ht'
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hz, hyk, _⟩, hys⟩ =>
        rcases List.mem_cons.1 ht' with rfl | ht'
        · rw [hz] at hxs
          simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
          have hkt : Smt.Rel M L m.key y.1 (Code.ofSorted m.key tk hkT) := by
            exact (rel_ofSorted _).2 (hxs.1 ▸ hyk)
          have hp := prev_eqs m hkT heq hkt SB svB ysB hSB hyB
          have ha := hall y (List.mem_cons_self ..)
          refine holds_or_of ?_
          show ((Term.not (allT ((prevEqs eq SB tk).map Term.not))).denote M).toBool = true
          simp only [Term.denote, hp, Val.toBool, ha, Bool.not_not]
        · exact inBag_holds m (hkT := hkT) heq hSB hyB So sv ys hS hys (fun y' hy' => hall y' (List.mem_cons_of_mem _ hy')) t' ht'
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

theorem inTable_holds (m : MachineV T d e) {hkT : m.key.termCoded = true} {eq : EqT (L.sort m.key)}
    (heq : eqFn L T m.key = .ok eq) {So : List (InstanceSlot L m)}
    {sv : List (Bool × List Val)}
    {ys : List (m.key.den T × m.state.den T)} (hS : SlotsDen M (So.map InstanceSlot.slot) sv)
    (hh : Holds2 (ETab L m.key m.state) ys sv) :
    (SB : List (Slot [L.sort m.key])) → (svB : List (Bool × List Val)) → (ysB : List (m.key.den T)) → SlotsDen M SB svB →
    Holds2 (EBag L m.key) ysB svB → (∀ b ∈ ysB, ys.any (fun y => Ty.deq T m.key y.1 b) = true) →
    ∀ t ∈ SB.map (inTableAt L m eq So), Holds M t
  | [], [], ysB, _, _, _ => by simp
  | (f, t0, ()) :: SB, (b, vs) :: svB, ysB, ⟨hf, hxs, hSB⟩, hy, hall => by
    intro t' ht'
    rw [List.map_cons] at ht'
    cases b with
    | false =>
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact holds_or_unflagged hf
      · exact inTable_holds m (hkT := hkT) heq hS hh SB svB ysB hSB (by simpa [Holds2, occupied] using hy) hall t' ht'
    | true =>
      match ysB, hy with
      | y :: ysB, ⟨⟨z, hz, hyz⟩, hys⟩ =>
        rcases List.mem_cons.1 ht' with rfl | ht'
        · rw [hz] at hxs
          simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
          have hkt : Smt.Rel M L m.key y (Code.ofSorted m.key t0 hkT) := by
            exact (rel_ofSorted _).2 (hxs ▸ hyz)
          have hl := (lookup_slots m heq hkt (.var 0) So sv _ ys hS (forall2_map_self _ _) hh).1
          have ha := hall y (List.mem_cons_self ..)
          exact holds_or_of ((congrArg Val.toBool hl).trans (by simpa [Val.toBool] using ha))
        · exact inTable_holds m (hkT := hkT) heq hS hh SB svB ysB hSB hys (fun y' hy' => hall y' (List.mem_cons_of_mem _ hy')) t' ht'
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

theorem shape_holds (m : MachineV T d e) (hor : m.key.orderable T = true) (dat : d.den0 T) {data : Term (L.sort d)}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (tbl : m.table.den0 T) {x : Term (L.sort m.table)}
    (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    (hk : (instancesOf m tbl).map (·.key) = m.keysAt dat) {hdT : d.termCoded = true}
    {me : MachineEnv L m} : Holds M (shapeT L hdT m me x data) := by
  have hpl := Ty.isKeyable_of_orderable _ hor
  have hkd := m.key_isStructureFree
  have h8 := me.instances.h
  have h1 := me.table.h
  have heq := me.checks.keyEq.2
  unfold shapeT
  dsimp only
  generalize me.code.instances = Dx
  obtain ⟨ic, g1⟩ := Dx
  dsimp only
  have hOB := HandlerDef.callOpen_denote (M := M) ic (Code.ofSorted d data hdT, ())
  have hFB := HandlerDef.callOpen_fits ic (Code.ofSorted d data hdT, ())
  generalize hb : ic.call (Code.ofSorted d data hdT, ()) = bc at hOB hFB
  obtain ⟨bag, c0⟩ := bc
  have h6 : ic.code (Code.ofSorted d data hdT, ()) = .ok (bag, c0) := congrArg Except.ok hb
  generalize ic.callOpen (Code.ofSorted d data hdT, ()) = bo at hOB hFB ⊢
  obtain ⟨bago, c0'⟩ := bo
  obtain rfl : c0 = c0' := hFB.symm
  dsimp only
  generalize hrcd' : Code.ofSorted d data hdT = dcd at h6
  refine holds_ite_hit.2 fun hc => ?_
  obtain ⟨hc1, hc0⟩ := (holds_andT _ _).1 hc
  have hbagd : (Ty.fn [d] (.bag m.key)).isStructureFree T = true := m.instances.ht
  have hi := m.instances.code_fn g1 hc1
  have hrcd : Smt.Rel M L d (Ty.up _ m.data_isStructureFree dat) dcd := hrcd' ▸ (rel_ofSorted _).2 hdata
  have hargs : (Ty.tuple [d]).isStructureFree T = true := by simp [m.data_isStructureFree]
  have hbagT : (Ty.bag m.key).isStructureFree T = true := by simp [hkd]
  have hbag : Smt.Rel (T := T) M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (dat, ()))) bag := by
    have hrels : Smt.Rels (T := T) M L [d] (Ty.up (.tuple [d]) hargs (dat, ())) (dcd, ()) := by
      show Smt.Rel M L _ (Ty.up (.tuple [d]) hargs (dat, ())).1 dcd ∧ True
      erw [Ty.up_tuple _ _ _ m.data_isStructureFree rfl]; exact ⟨hrcd, trivial⟩
    have := hi _ _ hrels bag c0 h6 hc0
    erw [Ty.up_fn _ _ _ hargs hbagT] at this
    exact this
  have hbag' : Smt.Rel M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (dat, ()))) bag :=
    hbag
  obtain ⟨svB, ysB, hSB, -, -, hpB, hyB⟩ := bag_view hbag' h8
  obtain ⟨svB, hSB, hyB⟩ := (knownSlotsAll_agree _ _ _ _ (show bago.denote M = bag.denote M from hOB)).holds2 ⟨svB, hSB, hyB⟩
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_isStructureFree tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' h1
  erw [← instSlotsOf_slot] at hS
  have hb : (ysB.map (Ty.down _ hkd)).Perm (m.instances.fn (dat, ())) := by
    have := hpB.map (Ty.down _ hkd)
    rw [Ty.up_bag _ hbagT hkd] at this
    erw [map_down_up m.key hkd] at this
    exact this
  have hkeys : ∀ k, k ∈ (ys.map (instOfD m)).map (·.key) ↔ k ∈ ysB.map (Ty.down _ hkd) := fun k => by
    rw [((instancesOf_perm m tbl hp).map (fun i : Step.Instance m => i.key)).mem_iff, hk, MachineV.keysAt, Ty.sortBy,
      (List.mergeSort_perm _ _).mem_iff, hb.mem_iff]
    exact mem_dedupBy (Ty.beq_isKeyable _ hpl) _ k
  rw [holds_allT]
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · refine inBag_holds m (hkT := me.key) heq hSB hyB _ sv ys hS hh (fun y hy => ?_) t ht
    have hin : Ty.down _ hkd y.1 ∈ ysB.map (Ty.down _ hkd) :=
      (hkeys _).1 (List.mem_map.2 ⟨instOfD m y, List.mem_map_of_mem hy, rfl⟩)
    obtain ⟨b, hbm, hbe⟩ := List.mem_map.1 hin
    refine List.any_eq_true.2 ⟨b, hbm, (deq_iff m hpl _ _).2 ?_⟩
    rw [← Ty.up_down _ hkd b, hbe, Ty.up_down]
  · refine inTable_holds m (hkT := me.key) heq hS hh _ svB ysB hSB hyB (fun b hbm => ?_) t ht
    obtain ⟨i, hi, hik⟩ := List.mem_map.1 ((hkeys _).2 (List.mem_map_of_mem hbm))
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
    refine List.any_eq_true.2 ⟨y, hy, (deq_iff m hpl _ _).2 ?_⟩
    rw [← Ty.up_down _ hkd y.1, ← Ty.up_down _ hkd b]
    exact congrArg _ hik

theorem shapes_holds {v : ServiceV T} (dat : v.data.den0 T) {data : Term (L.sort v.data)}
    (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (data.denote M)) :
    (ms : List (MachineV T v.data v.event)) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    MachinesRel M L ms xs sms → (∀ m ∈ ms, m.key.orderable T = true) →
    (∀ sm ∈ sms.toSigma, sm.2.1.map (fun i => Ty.erl sm.1.key i.key) = (sm.1.keysAt dat).map (Ty.erl sm.1.key)) →
    (mes : PerMachine (MachineEnv L) ms) → {hdT : v.data.termCoded = true} →
    Holds M (shapesT L hdT ms mes xs data)
  | [], .nil, .nil, _, _, _, .nil, _ => holds_tt
  | m :: ms, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, hk, hsh, .cons me mes, _ => by
    simp only [shapesT]
    subst hsm
    have hm := hk m (List.mem_cons_self ..)
    rw [holds_andT]
    refine ⟨shape_holds m hm dat hdata tbl htbl
      (keys_of_erls m hm (hsh ⟨m, instancesIn m tbl⟩ (by simp [PerMachine.toSigma_cons]))),
      shapes_holds dat hdata ms xs sms hrest (fun m' h' => hk m' (List.mem_cons_of_mem _ h'))
        (fun sm h' => hsh sm (by simp [PerMachine.toSigma_cons, h'])) mes⟩

end

end Tazuna.Smt
