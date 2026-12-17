import Tazuna.Smt.MachineReact
import Tazuna.Smt.EncodeExact

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem ctx_rels (m : MachineV T d e) {x : (Ty.machineContext d m.key m.state).den0 T} {cx : Code L _}
    (hcx : Smt.Rel (T := T) M L _ (Ty.up _ m.ctx_isStructureFree x) cx) (h : (Ty.tuple [Ty.machineContext d m.key m.state]).isStructureFree T = true) :
    Smt.Rels (T := T) M L [Ty.machineContext d m.key m.state] (Ty.up (.tuple [_]) h (x, ())) (cx, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineContext d m.key m.state]) h (x, ())).1 cx ∧ True
  erw [Ty.up_tuple _ _ _ m.ctx_isStructureFree rfl]; exact ⟨hcx, trivial⟩

theorem ctx_ev_rels (m : MachineV T d e) {x : (Ty.machineContext d m.key m.state).den0 T} {ev : e.den0 T} {cx : Code L _}
    {evc : Code L e} (hcx : Smt.Rel (T := T) M L _ (Ty.up _ m.ctx_isStructureFree x) cx) (hev : Smt.Rel (T := T) M L e (Ty.up _ m.event_isStructureFree ev) evc)
    (h : (Ty.tuple [Ty.machineContext d m.key m.state, e]).isStructureFree T = true) :
    Smt.Rels (T := T) M L [Ty.machineContext d m.key m.state, e] (Ty.up (.tuple [_, _]) h (x, ev, ())) (cx, evc, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineContext d m.key m.state, e]) h (x, ev, ())).1 cx ∧
    Smt.Rels M L [e] (Ty.up (.tuple [Ty.machineContext d m.key m.state, e]) h (x, ev, ())).2 (evc, ())
  erw [Ty.up_tuple _ _ _ m.ctx_isStructureFree (by simp [m.event_isStructureFree])]
  refine ⟨hcx, ?_⟩
  show Smt.Rel M L _ (Ty.up (.tuple [e]) (by simp [m.event_isStructureFree]) (ev, ())).1 evc ∧ True
  erw [Ty.up_tuple _ _ _ m.event_isStructureFree rfl]; exact ⟨hev, trivial⟩

theorem reactExact_of (m : MachineV T d e) (he : e.isFn = false) {rc : ReactCode L m} {crc : Term .bool}
    {hdR : d.termCoded = true} {heR : e.termCoded = true} (hrc : ReactCode.of L hdR heR m = .ok (rc, crc)) (hcrc : Holds M crc) : ReactExact (M := M) (L := L) m rc := by
  obtain ⟨ic, g1, hrc⟩ := bind_ok.1 hrc
  obtain ⟨oc, g2, hrc⟩ := bind_ok.1 hrc
  obtain ⟨xc, g4, hrc⟩ := bind_ok.1 hrc
  cases pure_ok.1 hrc
  obtain ⟨hc1, hc23⟩ := (holds_andT _ _).1 hcrc
  obtain ⟨hc2, hc4⟩ := (holds_andT _ _).1 hc23
  have hctx : ∀ t ∈ [Ty.machineContext d m.key m.state], t.isFn = false := by simp [Ty.machineContext, Ty.isFn]
  refine ⟨fun x ev cx evc hcx hev o c h => ?_, fun x cx hcx o c h => ?_⟩
  · refine m.on.app_exact g2 hc2 (fun t ht => ?_) _ _ (ctx_ev_rels m hcx hev _) h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · rfl
    · exact he
  · exact m.entry.app_exact g4 hc4 hctx _ _ (ctx_rels m hcx _) h

theorem reactCode_exact (m : MachineV T d e) {rc : ReactCode L m} {crc : Term .bool} {hdR : d.termCoded = true} {heR : e.termCoded = true} (hrc : ReactCode.of L hdR heR m = .ok (rc, crc)) :
    Holds M crc ↔ (m.instances.fits L.count).1 ∧ (m.on.fits L.count).1 ∧ (m.entry.fits L.count).1 := by
  obtain ⟨ic, g1, hrc⟩ := bind_ok.1 hrc
  obtain ⟨oc, g2, hrc⟩ := bind_ok.1 hrc
  obtain ⟨xc, g4, hrc⟩ := bind_ok.1 hrc
  cases pure_ok.1 hrc
  rw [holds_andT, holds_andT, (m.instances.code_exact (M := M) g1).1, (m.on.code_exact (M := M) g2).1,
    (m.entry.code_exact (M := M) g4).1]

theorem firstSlots_length {s : SmtSort} (eq : EqT s) :
    (prev S : List (Slot [s])) → (firstSlots eq prev S).length = S.length
  | _, [] => rfl
  | prev, (f, x, ()) :: rest => by
    simp [firstSlots, firstSlots_length eq _ rest]

theorem allT_slots_exact {α : Type} {E : α → List Val → Prop} {P : α → Prop} {ss : List SmtSort}
    (G : Slot ss → Term .bool → Prop)
    (hG : ∀ sl c, G sl c → (sl.1.denote M = .bool false → Holds M c) ∧
      (∀ y, sl.1.denote M = .bool true → E y (SlotItems.denotes M sl.2) → (Holds M c ↔ P y))) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → {cs : List (Term .bool)} →
    SlotsDen M S sv → Holds2 E ys sv → Forall2 G S cs → (Holds M (allT cs) ↔ ∀ y ∈ ys, P y)
  | [], [], [], [], _, _, _ => by simp [Holds, Term.denote, Val.toBool]
  | [], [], _ :: _, [], _, h, _ => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, c :: cs, ⟨hf, hx, h⟩, he, ⟨hc, hR⟩ => by
    have ih := allT_slots_exact G hG h (by simpa [Holds2, occupied] using he) hR
    rw [← ih, show allT (c :: cs) = .and c (allT cs) from rfl, holds_and]
    exact ⟨fun h => h.2, fun h => ⟨(hG _ c hc).1 hf, h⟩⟩
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, c :: cs, ⟨hf, hx, h⟩, he, ⟨hc, hR⟩ => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at he
    have ih := allT_slots_exact G hG h he.2 hR
    have hy := (hG _ c hc).2 y hf (by rw [hx]; exact he.1)
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [← ih, ← hy, show allT (c :: cs) = .and c (allT cs) from rfl, holds_and]
  | (_, _) :: _, (true, _) :: _, [], _, _, he, _ => by simp [Holds2, occupied, Forall2] at he

theorem reactAt_cond (m : MachineV T d e) {rc : ReactCode L m} {N : Found L (Ty.next m.state)}
    {So : List (InstanceSlot L m)} {init dflt : Term (L.sort m.state)}
    {nilT : Term (L.sort (.list (.dsl .request [e])))} {data : Term (L.sort d)} {now : Term .int} {evc : Code L e} {f first : Term .bool}
    {kt : Term (L.sort m.key)} {sl : InstanceSlot L m}
    {fx : Term (L.sort (.list (.dsl .request [e])))} {cj : Term .bool} {eq : EqT (L.sort m.key)}
    {F : Found L (Ty.machineContext d m.key m.state)}
    (hg : reactAt L m eq F rc N So init dflt nilT data now evc ((f, kt, ()), first) = ((sl, fx), cj)) :
    ∃ X, cj = .ite f X tt := by
  have h := congrArg Prod.snd hg
  simp only [reactAt] at h
  exact ⟨_, h.symm⟩

theorem react_exact (m : MachineV T d e) (hpl : m.key.isKeyable T = true) {rc : ReactCode L m}
    {crc : Term .bool} {hdR : d.termCoded = true} {heR : e.termCoded = true} (hrc : ReactCode.of L hdR heR m = .ok (rc, crc)) (hcrc : Holds M crc) (dat : d.den0 T) (tnow : Int) (ev : e.den0 T)
    {data : Term (L.sort d)} {now : Term .int} {evT : Term (L.sort e)} (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M))
    (hnow : now.denote M = .int tnow) (hevT : RelV (T := T) L e (Ty.up _ m.event_isStructureFree ev) (evT.denote M))
    (tbl : m.table.den0 T) {x : Term (L.sort m.table)} (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    {me : MachineEnv L m} {o : ReactOut L m} {cond : Term .bool} {hdT : d.termCoded = true} {heT : e.termCoded = true}
    (henc : encodeReact L hdT heT m me rc x data now evT = (o, cond)) :
    Holds M cond ↔ m.instances.appFits L.count (dat, ()) ∧
      allFit (m.instances.fn (dat, ())) (keyFits L.count m (instancesOf m tbl) dat tnow ev) := by
  have hkd := m.key_isStructureFree
  have hcodes := hrc
  obtain ⟨ic, g1, hrc'⟩ := bind_ok.1 hcodes
  obtain ⟨oc, g2, hrc'⟩ := bind_ok.1 hrc'
  obtain ⟨xc, g4, hrc'⟩ := bind_ok.1 hrc'
  cases pure_ok.1 hrc'
  obtain ⟨hc1, hc23⟩ := (holds_andT _ _).1 hcrc
  obtain ⟨hc2, hc4⟩ := (holds_andT _ _).1 hc23
  have hbagd : (Ty.fn [d] (.bag m.key)).isStructureFree T = true := m.instances.ht
  have hi := m.instances.code_fn g1 hc1
  have hon := m.on.code_fn g2 hc2
  unfold encodeReact at henc
  dsimp only at henc
  have h3' := me.checks.nil.2
  have h9 := me.checks.init.2
  generalize me.checks.nil.1 = nn at h3' henc
  obtain ⟨nilT, cnil⟩ := nn
  generalize me.checks.init.1 = init at h9 henc
  have hOB := HandlerDef.callOpen_denote (M := M) ic (Code.ofSorted d data hdT, ())
  have hFB := HandlerDef.callOpen_fits ic (Code.ofSorted d data hdT, ())
  generalize hb : ic.call (Code.ofSorted d data hdT, ()) = bc at hOB hFB
  obtain ⟨bag, c0⟩ := bc
  have h6 : ic.code (Code.ofSorted d data hdT, ()) = .ok (bag, c0) := congrArg Except.ok hb
  generalize ic.callOpen (Code.ofSorted d data hdT, ()) = bo at henc hOB hFB
  obtain ⟨bago, c0'⟩ := bo
  obtain rfl : c0 = c0' := hFB.symm
  dsimp only at henc
  cases henc
  generalize hrcd' : Code.ofSorted d data hdT = dcd at h6
  have h5 : Code.ofSorted? (L := L) e evT = some (Code.ofSorted e evT heT) := Code.ofSorted?_some
  have hx := reactExact_of (M := M) m (ofSorted_notFn h5) hcodes hcrc
  have hrcd : Smt.Rel M L d (Ty.up _ m.data_isStructureFree dat) dcd := hrcd' ▸ (rel_ofSorted _).2 hdata
  have hevc : Smt.Rel M L e (Ty.up _ m.event_isStructureFree ev) (Code.ofSorted e evT heT) := (rel_ofSorted _).2 hevT
  have hargs : (Ty.tuple [d]).isStructureFree T = true := by simp [m.data_isStructureFree]
  have hrels : Smt.Rels (T := T) M L [d] (Ty.up (.tuple [d]) hargs (dat, ())) (dcd, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [d]) hargs (dat, ())).1 dcd ∧ True
    erw [Ty.up_tuple _ _ _ m.data_isStructureFree rfl]; exact ⟨hrcd, trivial⟩
  have hc0x : Holds M c0 ↔ m.instances.appFits L.count (dat, ()) :=
    m.instances.app_exact g1 hc1 (by simpa using ofSorted_notFn (Code.ofSorted?_some (L := L) (x := data) (h := hdT))) _ _ hrels h6
  rw [holds_andT, hc0x]
  refine and_congr_right fun hfit => ?_
  have hc0 := hc0x.2 hfit
  have hbagT : (Ty.bag m.key).isStructureFree T = true := by simp [hkd]
  have hbag : Smt.Rel (T := T) M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (dat, ()))) bag := by
    have := hi _ _ hrels bag c0 h6 hc0
    erw [Ty.up_fn _ _ _ hargs hbagT] at this
    exact this
  have hbag' : Smt.Rel M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (dat, ()))) bag :=
    hbag
  obtain ⟨svB, ysB, hSB, -, -, hpB, hyB⟩ := bag_view hbag' me.instances.h
  obtain ⟨svB, hSB, hyB⟩ := (knownSlotsAll_agree _ _ _ _ (show bago.denote M = bag.denote M from hOB)).holds2 ⟨svB, hSB, hyB⟩
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_isStructureFree tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS
  have hlen : (knownSlotsAll (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bago).length ≤
      (firstSlots me.checks.keyEq.1 [] (knownSlotsAll (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bago)).length := by
    rw [firstSlots_length]; exact Nat.le_refl _
  have hF := forall2_zip_left hlen (forall2_map_self (reactAt L m me.checks.keyEq.1 me.checks.context.1 ⟨ic, oc, xc⟩ me.next
    (instSlotsOf L m (L.dtOf (.table m.key m.state)) me.table.dt me.table.n x) init me.stateDefault.term nilT data now
    (Code.ofSorted e evT heT)) _)
  rw [allT_slots_exact (P := fun y => keyFits L.count m (instancesOf m tbl) dat tnow ev (Ty.down _ hkd y)) _ ?_ hSB
    hyB hF]
  · rw [Ty.up_bag _ hbagT hkd] at hpB
    constructor
    · intro h k hk
      have := h _ (hpB.mem_iff.2 (List.mem_map.2 ⟨k, hk, rfl⟩))
      rwa [Ty.down_up] at this
    · intro h y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (hpB.mem_iff.1 hy)
      rw [Ty.down_up]; exact h k hk
  · rintro ⟨f, kt, ⟨⟩⟩ cj ⟨first, ⟨⟨sl, fx⟩, c⟩, hg, rfl⟩
    obtain ⟨X, hX⟩ := reactAt_cond m hg
    refine ⟨fun hf => ?_, fun y hf hey => ?_⟩
    · simp only at hf
      rw [hX]; simp [holds_ite, hf, Val.toBool, holds_tt]
    · obtain ⟨zk, hzk, hzr⟩ := hey
      have hzr' : RelV (T := T) L m.key (Ty.up _ hkd (Ty.down _ hkd y)) zk := by rw [Ty.up_down]; exact hzr
      exact (react_at m hpl _ hon dat tnow ev hdata hnow hevc tbl hS hp hh me.next
        (initial_rel m (need_ok.1 h9)) me.stateDefault.term (entry_codeRel m g4 hc4) (nil_rel h3') hf hzk
        (Ty.down _ hkd y) hzr' me.key me.checks.keyEq.2 _ hg).2 hx

end

end Tazuna.Smt
