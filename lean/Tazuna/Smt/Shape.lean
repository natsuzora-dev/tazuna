import Tazuna.Smt.StepNoGap

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

variable {tb : Nat}

section
variable (L : Layout) {d e : Ty}

def bagHasT (m : MachineV T d e) (hk : m.key.termCoded = true) (SB : List (Slot [L.sort m.key])) (kc : Code L m.key) :
    Except EncodeGap (Term .bool) := do
  let eqs ← SB.mapM fun (f', x', ()) => do
    pure (Term.and f' (← eqCode L T m.key (Code.ofSorted m.key x' hk) kc))
  pure (.not (allT (eqs.map .not)))

def inBagAt (m : MachineV T d e) (hk : m.key.termCoded = true) (SB : List (Slot [L.sort m.key])) (sl : InstanceSlot L m) :
    Except EncodeGap (Term .bool) := do
  pure (.or (.not sl.flag) (← bagHasT L m hk SB (Code.ofSorted m.key sl.key hk)))

def inTableAt (m : MachineV T d e) (hk : m.key.termCoded = true) (So : List (InstanceSlot L m)) (sl : Slot [L.sort m.key]) :
    Except EncodeGap (Term .bool) := do
  let hits ← So.mapM (hitAt L m hk (Code.ofSorted m.key sl.2.1 hk))
  pure (.or (.not sl.1) (anyT (hits.map fun (f, h, _) => .and f h)))

def shapeT (hd : d.termCoded = true) (m : MachineV T d e) (me : MachineEnv L m) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) :
    Except EncodeGap (Term .bool) := do
  let hk := me.key
  let ic ← me.code.instances.1
  let (bag, c0) := ic.call (Code.ofSorted d data hd, ())
  let (_, nb, dtb) ← collD L T (.bag m.key) [m.key]
  let SB := slotsOf (L.dtOf (.bag m.key)) dtb nb [L.sort m.key] bag
  let (_, n, dt) ← collD L T m.table [m.key, m.state]
  let So := instSlotsOf L m (L.dtOf (.table m.key m.state)) dt n tbl
  let inBag ← So.mapM (inBagAt L m hk SB)
  let inTable ← SB.mapM (inTableAt L m hk So)
  pure (.ite (andT ic.fits c0) (allT (inBag ++ inTable)) tt)

def shapesT (hd : d.termCoded = true) :
    (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms → PerMachine (fun m => Term (L.sort m.table)) ms → Term (L.sort d) →
      Except EncodeGap (Term .bool)
  | [], .nil, .nil, _ => pure tt
  | m :: ms, .cons me mes, .cons x xs, data => do
    pure (andT (← shapeT L hd m me x data) (← shapesT hd ms mes xs data))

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

theorem inBag_holds (m : MachineV T d e) {hkT : m.key.termCoded = true} {SB : List (Slot [L.sort m.key])}
    {svB : List (Bool × List Val)} {ysB : List (m.key.den T)}
    (hSB : SlotsDen M SB svB) (hyB : Holds2 (EBag L m.key) ysB svB) :
    (So : List (InstanceSlot L m)) → (sv : List (Bool × List Val)) → (ys : List (m.key.den T × m.state.den T)) →
    SlotsDen M (So.map InstanceSlot.slot) sv → Holds2 (ETab L m.key m.state) ys sv →
    (∀ y ∈ ys, ysB.any (fun b => Ty.deq T m.key b y.1) = true) → {ts : List (Term .bool)} →
    So.mapM (inBagAt L m hkT SB) = .ok ts → ∀ t ∈ ts, Holds M t
  | [], [], ys, _, _, _, ts, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | ⟨g, tk, te⟩ :: So, (b, vs) :: sv, ys, ⟨hg, hxs, hS⟩, hy, hall, ts, h => by
    rw [List.mapM_cons] at h
    obtain ⟨t, h1, h⟩ := bind_ok.1 h
    obtain ⟨ts', h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    unfold inBagAt at h1
    obtain ⟨q, hq, h1⟩ := bind_ok.1 h1
    cases pure_ok.1 h1
    unfold bagHasT at hq
    obtain ⟨eqs, he, hq⟩ := bind_ok.1 hq
    cases pure_ok.1 hq
    cases b with
    | false =>
      intro t' ht'
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact holds_or_unflagged hg
      · exact inBag_holds m hSB hyB So sv ys hS (by simpa [Holds2, occupied] using hy) hall h2 t' ht'
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hz, hyk, _⟩, hys⟩ =>
        intro t' ht'
        rcases List.mem_cons.1 ht' with rfl | ht'
        · rw [hz] at hxs
          simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
          have hkt : Smt.Rel M L m.key y.1 (Code.ofSorted m.key tk hkT) := by
            exact (rel_ofSorted _).2 (hxs.1 ▸ hyk)
          have hp := prev_eqs m hkT hkt SB svB ysB hSB hyB he
          have ha := hall y (List.mem_cons_self ..)
          refine holds_or_of ?_
          show ((Term.not (allT (eqs.map Term.not))).denote M).toBool = true
          simp only [Term.denote, hp, Val.toBool, ha, Bool.not_not]
        · exact inBag_holds m hSB hyB So sv ys hS hys (fun y' hy' => hall y' (List.mem_cons_of_mem _ hy')) h2 t' ht'
  | [], _ :: _, _, h, _, _, _, _ | _ :: _, [], _, h, _, _, _, _ => h.elim

theorem inTable_holds (m : MachineV T d e) {hkT : m.key.termCoded = true} {So : List (InstanceSlot L m)}
    {sv : List (Bool × List Val)}
    {ys : List (m.key.den T × m.state.den T)} (hS : SlotsDen M (So.map InstanceSlot.slot) sv)
    (hh : Holds2 (ETab L m.key m.state) ys sv) :
    (SB : List (Slot [L.sort m.key])) → (svB : List (Bool × List Val)) → (ysB : List (m.key.den T)) → SlotsDen M SB svB →
    Holds2 (EBag L m.key) ysB svB → (∀ b ∈ ysB, ys.any (fun y => Ty.deq T m.key y.1 b) = true) → {ts : List (Term .bool)} →
    SB.mapM (inTableAt L m hkT So) = .ok ts → ∀ t ∈ ts, Holds M t
  | [], [], ysB, _, _, _, ts, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | (f, t0, ()) :: SB, (b, vs) :: svB, ysB, ⟨hf, hxs, hSB⟩, hy, hall, ts, h => by
    rw [List.mapM_cons] at h
    obtain ⟨t, h1, h⟩ := bind_ok.1 h
    obtain ⟨ts', h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    unfold inTableAt at h1
    obtain ⟨hits, hhits, h1⟩ := bind_ok.1 h1
    cases pure_ok.1 h1
    cases b with
    | false =>
      intro t' ht'
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact holds_or_unflagged hf
      · exact inTable_holds m hS hh SB svB ysB hSB (by simpa [Holds2, occupied] using hy) hall h2 t' ht'
    | true =>
      match ysB, hy with
      | y :: ysB, ⟨⟨z, hz, hyz⟩, hys⟩ =>
        intro t' ht'
        rcases List.mem_cons.1 ht' with rfl | ht'
        · rw [hz] at hxs
          simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
          have hkt : Smt.Rel M L m.key y (Code.ofSorted m.key t0 hkT) := by
            exact (rel_ofSorted _).2 (hxs ▸ hyz)
          have hl := (lookup_slots m hkt (.var 0) So sv hits ys hS (mapM_ok _ _ _ hhits) hh).1
          have ha := hall y (List.mem_cons_self ..)
          exact holds_or_of ((congrArg Val.toBool hl).trans (by simpa [Val.toBool] using ha))
        · exact inTable_holds m hS hh SB svB ysB hSB hys (fun y' hy' => hall y' (List.mem_cons_of_mem _ hy')) h2 t' ht'
  | [], _ :: _, _, h, _, _, _, _ | _ :: _, [], _, h, _, _, _, _ => h.elim

theorem shape_holds (m : MachineV T d e) (hor : m.key.orderable T = true) (dat : d.den0 T) {data : Term (L.sort d)}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (tbl : m.table.den0 T) {x : Term (L.sort m.table)}
    (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    (hk : (instancesOf m tbl).map (·.key) = m.keysAt dat) {c : Term .bool} {hdT : d.termCoded = true}
    {me : MachineEnv L m} (henc : shapeT L hdT m me x data = .ok c) :
    Holds M c := by
  have hpl := Ty.isKeyable_of_orderable _ hor
  have hkd := m.key_isStructureFree
  obtain ⟨ic, g1, henc⟩ := bind_ok.1 henc
  rw [me.code.instances.2] at g1
  replace g1 := Closure.define_code _ g1
  dsimp only at henc
  generalize hb : ic.call (Code.ofSorted d data hdT, ()) = bc at henc
  obtain ⟨bag, c0⟩ := bc
  have h6 : ic.code (Code.ofSorted d data hdT, ()) = .ok (bag, c0) := congrArg Except.ok hb
  obtain ⟨⟨db, nb, dtb⟩, h8, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨dx, n, dt⟩, h1, henc⟩ := bind_ok.1 henc
  obtain ⟨inBag, h9, henc⟩ := bind_ok.1 henc
  obtain ⟨inTable, h10, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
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
  · refine inBag_holds m hSB hyB _ sv ys hS hh (fun y hy => ?_) h9 t ht
    have hin : Ty.down _ hkd y.1 ∈ ysB.map (Ty.down _ hkd) :=
      (hkeys _).1 (List.mem_map.2 ⟨instOfD m y, List.mem_map_of_mem hy, rfl⟩)
    obtain ⟨b, hbm, hbe⟩ := List.mem_map.1 hin
    refine List.any_eq_true.2 ⟨b, hbm, (deq_iff m hpl _ _).2 ?_⟩
    rw [← Ty.up_down _ hkd b, hbe, Ty.up_down]
  · refine inTable_holds m hS hh _ svB ysB hSB hyB (fun b hbm => ?_) h10 t ht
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
    (mes : PerMachine (MachineEnv L) ms) → {c : Term .bool} → {hdT : v.data.termCoded = true} →
    shapesT L hdT ms mes xs data = .ok c → Holds M c
  | [], .nil, .nil, _, _, _, .nil, c, _, h => by
    simp only [shapesT, pure, Except.pure, Except.ok.injEq] at h; subst h; exact holds_tt
  | m :: ms, .cons x xs, .cons insts sms, ⟨⟨tbl, htbl, hsm⟩, hrest⟩, hk, hsh, .cons me mes, c, _, h => by
    obtain ⟨c1, h1, h⟩ := bind_ok.1 h
    obtain ⟨c2, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    subst hsm
    have hm := hk m (List.mem_cons_self ..)
    rw [holds_andT]
    refine ⟨shape_holds m hm dat hdata tbl htbl
      (keys_of_erls m hm (hsh ⟨m, instancesIn m tbl⟩ (by simp [PerMachine.toSigma_cons]))) h1,
      shapes_holds dat hdata ms xs sms hrest (fun m' h' => hk m' (List.mem_cons_of_mem _ h'))
        (fun sm h' => hsh sm (by simp [PerMachine.toSigma_cons, h'])) mes h2⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {d e : Ty}

theorem shapeT_sound (hL : SortedLayout L T) {m : MachineV T d e} (h : MachineGot tb L m) (hc : MachineCodes tb L P ds H m)
    (me : MachineEnv L m) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) {hdT : d.termCoded = true} :
    Sound tb (fun _ => True) (shapeT L hdT m me tbl data) := by
  have hkey := avail_of_got h.key
  unfold shapeT
  rw [me.code.instances.2]
  refine sound_bind (MachineCodes.instances_def h hc) fun _ _ => ?_
  refine sound_bind (collD_sound hL (avail_of_got h.bag) fun g => ⟨(Layout.HasWith_bag.1 g).2.2, (Layout.HasWith_bag.1 g).2.1⟩) fun _ _ => ?_
  refine sound_bind (collD_table_sound hL h) fun _ _ => ?_
  refine sound_bind (sound_mapM _ fun sl _ => ?_) fun _ _ => sound_bind (sound_mapM _ fun sl _ => ?_) fun _ _ => trivial
  · simp only [inBagAt, bagHasT]
    refine sound_bind (p := fun _ => True) (sound_bind (sound_mapM _ fun ⟨f', xs', _⟩ _ => ?_) fun _ _ => trivial)
      fun _ _ => trivial
    exact sound_bind (eqCode_sound hL _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) hkey) hkey.within) fun _ _ => trivial
  · simp only [inTableAt]
    refine sound_bind (sound_mapM _ fun ⟨g, key, entry⟩ _ => ?_) fun _ _ => trivial
    simp only [hitAt]
    exact sound_bind (eqCode_sound hL _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) hkey) hkey.within) fun _ _ => trivial

theorem shapesT_sound (hL : SortedLayout L T) :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, MachineGot tb L m ∧ MachineCodes tb L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (data : Term (L.sort d)) →
    {hdT : d.termCoded = true} → Sound tb (fun _ => True) (shapesT L hdT ms mes xs data)
  | [], _, .nil, .nil, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons x xs, data, _ => by
    simp only [shapesT]
    have hm := h m (List.mem_cons_self ..)
    exact sound_bind (shapeT_sound hL hm.1 hm.2 me x data) fun _ _ =>
      sound_bind (shapesT_sound hL ms (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) mes xs data) fun _ _ => trivial

end

end Tazuna.Smt
