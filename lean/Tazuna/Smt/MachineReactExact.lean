import Tazuna.Smt.MachineReact
import Tazuna.Smt.EncodeExact

/-! The condition of a machine's reaction is exact: it holds exactly when every function the step applies fits the
layout's slot counts, where the step applies it: `instances` at the records, `on` at each key with an instance,
`effect` only where the instance enters a state. A guard that asks a function of every instance where only an entered
one applies it makes this theorem false. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {r e : Ty}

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

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

theorem ctx_rels (m : MachineV r e) {x : (Ty.machineContext r m.key m.state).den0} {cx : Code L _}
    (hcx : Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx) (h : (Ty.tuple [Ty.machineContext r m.key m.state]).isData = true) :
    Smt.Rels M L [Ty.machineContext r m.key m.state] (Ty.up (.tuple [_]) h (x, ())) (cx, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineContext r m.key m.state]) h (x, ())).1 cx ∧ True
  erw [Ty.up_tuple _ _ _ m.ctx_data rfl]; exact ⟨hcx, trivial⟩

theorem ctx_ev_rels (m : MachineV r e) {x : (Ty.machineContext r m.key m.state).den0} {ev : e.den0} {cx : Code L _}
    {evc : Code L e} (hcx : Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx) (hev : Smt.Rel M L e (Ty.up _ m.event_data ev) evc)
    (h : (Ty.tuple [Ty.machineContext r m.key m.state, e]).isData = true) :
    Smt.Rels M L [Ty.machineContext r m.key m.state, e] (Ty.up (.tuple [_, _]) h (x, ev, ())) (cx, evc, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineContext r m.key m.state, e]) h (x, ev, ())).1 cx ∧
    Smt.Rels M L [e] (Ty.up (.tuple [Ty.machineContext r m.key m.state, e]) h (x, ev, ())).2 (evc, ())
  erw [Ty.up_tuple _ _ _ m.ctx_data (by simp [Ty.isData, Ty.isDatas, m.event_data])]
  refine ⟨hcx, ?_⟩
  show Smt.Rel M L _ (Ty.up (.tuple [e]) (by simp [Ty.isData, Ty.isDatas, m.event_data]) (ev, ())).1 evc ∧ True
  erw [Ty.up_tuple _ _ _ m.event_data rfl]; exact ⟨hev, trivial⟩

/-- The exactness of the two codes a reaction slot applies, at related arguments. -/
structure ReactExact (m : MachineV r e) (rc : ReactCode L m) : Prop where
  on : ∀ (x : (Ty.machineContext r m.key m.state).den0) (ev : e.den0) cx evc,
    Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx → Smt.Rel M L e (Ty.up _ m.event_data ev) evc →
    ∀ o c, rc.on (cx, evc, ()) = .ok (o, c) → (HoldsRaw M c ↔ m.on.appFits L.count (x, ev, ()))
  effect : ∀ (x : (Ty.machineContext r m.key m.state).den0) cx, Smt.Rel M L _ (Ty.up _ m.ctx_data x) cx →
    ∀ o c, rc.effect (cx, ()) = .ok (o, c) → (HoldsRaw M c ↔ m.effect.appFits L.count (x, ()))

/-- One occupied slot of the instances bag, holding the key `k`: its condition holds exactly when the functions the
step applies to `k` fit. -/
theorem react_at_exact (m : MachineV r e) (hpl : m.key.plain = true) (rc : ReactCode L m)
    (hon : Smt.Rel M L _ (Ty.up _ m.on.ht m.on.fn) rc.on) (hx : ReactExact (M := M) (L := L) m rc)
    (recs : r.den0) (tnow : Int) (ev : e.den0) {records now : Term}
    (hrec : RelV L r (Ty.up _ m.records_data recs) (records.denote M)) (hnow : now.denote M = .int tnow)
    {evc : Code L e} (hev : Smt.Rel M L e (Ty.up _ m.event_data ev) evc)
    (tbl : m.table.den0) {So : List (InstSlot L m)} {sv : List (Bool × List Val)}
    {ys : List (m.key.den × m.state.den)}
    (hS : SlotsDen M (So.map InstSlot.slot) sv) (hp : ys.Perm (Ty.up _ m.table_data tbl).1)
    (hh : Holds2 (ETab L m.key m.state) ys sv) (N : Found L (Ty.next m.state))
    {init : TTerm (L.sort m.state)} (hinit : RelV L m.state (Ty.up _ m.state_data m.initial) (init.raw.denote M))
    (dflt : TTerm (L.sort m.state)) (nilT : TTerm (L.sort (.list (.dsl .effect [e]))))
    {f first : TTerm .bool} {kt : TTerm (L.sort m.key)} {zk : Val} (hf : f.raw.denote M = .bool true)
    (hxs : Term.denotes M [kt.raw] = [zk])
    (k : m.key.den0) (hk : RelV L m.key (Ty.up _ m.key_data k) zk)
    {sl : InstSlot L m} {fx : TTerm (L.sort (.list (.dsl .effect [e])))} {cj : Term}
    {hkT : m.key.termCoded = true}
    (hg : reactAt L m hkT rc N So init dflt nilT records now evc ((f, kt, ()), first) = .ok ((sl, fx), cj)) :
    HoldsRaw M cj ↔ keyFits L.count m (instancesOf T m tbl) recs tnow ev k := by
  simp only [Term.denotes, List.cons.injEq, and_true] at hxs
  obtain ⟨hits, h2, hg⟩ := bind_ok.1 hg
  obtain ⟨octxT, h3, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨o, c1⟩, h5, hg⟩ := bind_ok.1 hg
  obtain ⟨nctxT, h7, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨xo, c3⟩, h12, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  generalize hfn : anyT (hits.map fun (g, h, _) => TTerm.and g h) = found at *
  generalize hold' : TTerm.pickT dflt hits = old at *
  have hot0 : (N.view o).raw = Code.term (Ty.next m.state) o := rfl
  generalize N.view o = ot at *
  have hkr : RelV L m.key (Ty.up _ m.key_data k) (kt.raw.denote M) := hxs ▸ hk
  have hkc : Smt.Rel M L m.key (Ty.up _ m.key_data k) (Code.ofSorted m.key kt hkT) := by
    rw [Code.ofSorted_eq]; exact (rel_ofTerm Code.ofTerm?_eq _).2 hkr
  obtain ⟨hfound, hpick⟩ := lookup_slots m hkc dflt So sv hits ys hS (mapM_ok _ _ _ h2) hh
  rw [hfn, hold'] at *
  have hlook := lookup_eq (T := T) m hpl tbl hp k
  rw [any_find?, hlook] at hfound
  have hcj : HoldsRaw M (Term.ite f.raw (andTRaw (.ite found.raw c1 ttRaw)
      (.ite (TTerm.or (.not found) (.is N.d 1 ot)).raw c3 ttRaw)) ttRaw) ↔
      HoldsRaw M (andTRaw (.ite found.raw c1 ttRaw) (.ite (TTerm.or (.not found) (.is N.d 1 ot)).raw c3 ttRaw)) := by
    simp [holds_iteRaw, hf, Val.toBool]
  rw [hcj, holds_andTRaw]
  unfold keyFits
  cases hfind : (instancesOf T m tbl).find? (fun i => (Ty.semWith Dsl.base m.key).2 k i.key) with
  | none =>
    rw [hfind] at hfound
    have hfd : found.raw.denote M = .bool false := hfound
    have hst : (TTerm.ite found (.ite (.is N.d 1 ot) (.sel N.d 1 0 ot) old) init).raw.denote M = init.raw.denote M := by
      simp only [TTerm.ite, Term.denote, hfd, Val.toBool, Bool.false_eq_true, ite_false]
    have hstr : RelV L m.state (Ty.up _ m.state_data m.initial) (init.raw.denote M) := hinit
    have hcx := ctx_rel m hkr (hst ▸ hstr) hrec hnow h7
    have e1 : HoldsRaw M (.ite found.raw c1 ttRaw) := by
      simp [holds_iteRaw, hfd, Val.toBool, holds_ttRaw]
    have e2 : HoldsRaw M (.ite (TTerm.or (.not found) (.is N.d 1 ot)).raw c3 ttRaw) ↔ HoldsRaw M c3 := by
      simp [holds_iteRaw, Term.denote, hfd, Val.toBool]
    simp only
    rw [e2, hx.effect _ _ hcx xo c3 h12]
    exact ⟨fun h => h.2, fun h => ⟨e1, h⟩⟩
  | some i =>
    rw [hfind] at hfound hlook
    have hfd : found.raw.denote M = .bool true := hfound
    have hki : i.key = k := by
      have := List.find?_some hfind
      exact ((Ty.beq_plain _ hpl _ _).1 this).symm
    subst hki
    have hold := hpick _ (by rw [hlook]; rfl)
    have hocx := ctx_rel m hkr hold hrec hnow h3
    have e1 : HoldsRaw M (.ite found.raw c1 ttRaw) ↔ HoldsRaw M c1 := by
      simp [holds_iteRaw, hfd, Val.toBool]
    simp only
    rw [e1]
    constructor
    · rintro ⟨hc1, hrest⟩
      refine ⟨(hx.on _ _ _ _ hocx hev o c1 h5).1 hc1, ?_⟩
      have hoo := on_app m hon hocx hev h5 hc1
      have hot := (rel_term (hot0 ▸ Code.term?_eq) _).1 hoo
      cases hon' : m.on.fn (.inl (recs, i.key, i.state, tnow, ()), ev, ()) with
      | inl u => trivial
      | inr x => match x with
        | .inl (s', ()) =>
          rw [hon'] at hot
          obtain ⟨vs, hvs, hvsr⟩ := next_rel m N.h _ _ hot
          have hst : (TTerm.ite found (.ite (.is N.d 1 ot) (.sel N.d 1 0 ot) old) init).raw.denote M = vs := by
            simp [Term.denote, hfd, hvs, Val.toBool]
          have hcx := ctx_rel m hkr (by rw [hst]; exact hvsr) hrec hnow h7
          have e2 : HoldsRaw M (.ite (TTerm.or (.not found) (.is N.d 1 ot)).raw c3 ttRaw) ↔ HoldsRaw M c3 := by
            simp [holds_iteRaw, Term.denote, hfd, hvs, Val.toBool]
          rw [e2, hx.effect _ _ hcx xo c3 h12] at hrest
          exact hrest
        | .inr y => nomatch y
    · rintro ⟨p1, hrest⟩
      have hc1 := (hx.on _ _ _ _ hocx hev o c1 h5).2 p1
      refine ⟨hc1, ?_⟩
      have hoo := on_app m hon hocx hev h5 hc1
      have hot := (rel_term (hot0 ▸ Code.term?_eq) _).1 hoo
      cases hon' : m.on.fn (.inl (recs, i.key, i.state, tnow, ()), ev, ()) with
      | inl u =>
        rw [hon'] at hot
        have hnext : ot.raw.denote M = .ctor N.d 0 [] := next_rel m N.h _ _ hot
        simp [holds_iteRaw, Term.denote, hfd, hnext, Val.toBool, holds_ttRaw]
      | inr x => match x with
        | .inl (s', ()) =>
          rw [hon'] at hot hrest
          obtain ⟨vs, hvs, hvsr⟩ := next_rel m N.h _ _ hot
          have hst : (TTerm.ite found (.ite (.is N.d 1 ot) (.sel N.d 1 0 ot) old) init).raw.denote M = vs := by
            simp [Term.denote, hfd, hvs, Val.toBool]
          have hcx := ctx_rel m hkr (by rw [hst]; exact hvsr) hrec hnow h7
          have e2 : HoldsRaw M (.ite (TTerm.or (.not found) (.is N.d 1 ot)).raw c3 ttRaw) ↔ HoldsRaw M c3 := by
            simp [holds_iteRaw, Term.denote, hfd, hvs, Val.toBool]
          rw [e2, hx.effect _ _ hcx xo c3 h12]
          exact hrest
        | .inr y => nomatch y

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

/-- The codes a reaction applies are exact where their own conditions hold. -/
theorem reactExact_of (m : MachineV r e) (he : e.isFn = false) {rc : ReactCode L m} {crc : Term}
    (hrc : ReactCode.of L m = .ok (rc, crc)) (hcrc : HoldsRaw M crc) : ReactExact (M := M) (L := L) m rc := by
  obtain ⟨⟨ic, c1⟩, g1, hrc⟩ := bind_ok.1 hrc
  obtain ⟨⟨oc, c2⟩, g2, hrc⟩ := bind_ok.1 hrc
  obtain ⟨⟨xc, c4⟩, g4, hrc⟩ := bind_ok.1 hrc
  cases pure_ok.1 hrc
  obtain ⟨hc1, hc23⟩ := (holds_andTRaw _ _).1 hcrc
  obtain ⟨hc2, hc4⟩ := (holds_andTRaw _ _).1 hc23
  have hctx : ∀ t ∈ [Ty.machineContext r m.key m.state], t.isFn = false := by simp [Ty.machineContext, Ty.isFn]
  refine ⟨fun x ev cx evc hcx hev o c h => ?_, fun x cx hcx o c h => ?_⟩
  · refine m.on.app_exact g2 hc2 (fun t ht => ?_) _ _ (ctx_ev_rels m hcx hev _) h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · rfl
    · exact he
  · exact m.effect.app_exact g4 hc4 hctx _ _ (ctx_rels m hcx _) h

/-- A reaction's codes' own condition is exact: it holds exactly when the three kept functions' sources fit. -/
theorem reactCode_exact (m : MachineV r e) {rc : ReactCode L m} {crc : Term} (hrc : ReactCode.of L m = .ok (rc, crc)) :
    HoldsRaw M crc ↔ (m.instances.fits L.count).1 ∧ (m.on.fits L.count).1 ∧ (m.effect.fits L.count).1 := by
  obtain ⟨⟨ic, c1⟩, g1, hrc⟩ := bind_ok.1 hrc
  obtain ⟨⟨oc, c2⟩, g2, hrc⟩ := bind_ok.1 hrc
  obtain ⟨⟨xc, c4⟩, g4, hrc⟩ := bind_ok.1 hrc
  cases pure_ok.1 hrc
  rw [holds_andTRaw, holds_andTRaw, (m.instances.code_exact (M := M) g1).1, (m.on.code_exact (M := M) g2).1,
    (m.effect.code_exact (M := M) g4).1]

theorem firstSlots_length (t : Ty) (ht : t.termCoded = true) :
    (prev S : List (Slot [L.sort t])) → (fs : List (TTerm .bool)) → firstSlots L t ht prev S = .ok fs →
    fs.length = S.length
  | _, [], fs, h => by cases h; rfl
  | prev, (f, x, ()) :: rest, fs, h => by
    simp only [firstSlots] at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨fs', h3, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    simp [firstSlots_length t ht _ rest fs' h3]

/-- Conditions of the form "where the slot is occupied": their conjunction holds exactly when the property each
occupied slot's condition decides holds of every item. -/
theorem allT_slots_exact {α : Type} {E : α → List Val → Prop} {P : α → Prop} {ss : List SmtSort}
    (G : Slot ss → Term → Prop)
    (hG : ∀ sl c, G sl c → (sl.1.raw.denote M = .bool false → HoldsRaw M c) ∧
      (∀ y, sl.1.raw.denote M = .bool true → E y (Term.denotes M sl.2.raws) → (HoldsRaw M c ↔ P y))) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → {cs : List Term} →
    SlotsDen M S sv → Holds2 E ys sv → Forall2 G S cs → (HoldsRaw M (allTRaw cs) ↔ ∀ y ∈ ys, P y)
  | [], [], [], [], _, _, _ => by simp [allTRaw, HoldsRaw, ttRaw, Term.denote, Val.toBool]
  | [], [], _ :: _, [], _, h, _ => nomatch h
  | (f, xs) :: S, (false, vs) :: sv, ys, c :: cs, ⟨hf, hx, h⟩, he, ⟨hc, hR⟩ => by
    have ih := allT_slots_exact G hG h (by simpa [Holds2, occupied] using he) hR
    rw [← ih, show allTRaw (c :: cs) = .and c (allTRaw cs) from rfl, holds_andRaw]
    exact ⟨fun h => h.2, fun h => ⟨(hG _ c hc).1 hf, h⟩⟩
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, c :: cs, ⟨hf, hx, h⟩, he, ⟨hc, hR⟩ => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at he
    have ih := allT_slots_exact G hG h he.2 hR
    have hy := (hG _ c hc).2 y hf (by rw [hx]; exact he.1)
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [← ih, ← hy, show allTRaw (c :: cs) = .and c (allTRaw cs) from rfl, holds_andRaw]
  | (_, _) :: _, (true, _) :: _, [], _, _, he, _ => by simp [Holds2, occupied, Forall2] at he

theorem reactAt_cond (m : MachineV r e) {rc : ReactCode L m} {N : Found L (Ty.next m.state)}
    {So : List (InstSlot L m)} {init dflt : TTerm (L.sort m.state)}
    {nilT : TTerm (L.sort (.list (.dsl .effect [e])))} {records now : Term} {evc : Code L e} {f first : TTerm .bool}
    {kt : TTerm (L.sort m.key)} {sl : InstSlot L m}
    {fx : TTerm (L.sort (.list (.dsl .effect [e])))} {cj : Term} {hkT : m.key.termCoded = true}
    (hg : reactAt L m hkT rc N So init dflt nilT records now evc ((f, kt, ()), first) = .ok ((sl, fx), cj)) :
    ∃ X, cj = .ite f.raw X ttRaw := by
  repeat obtain ⟨_, _, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  exact ⟨_, rfl⟩

/-- The condition of a machine's reaction is exact: where the reaction's codes' own condition holds, it holds exactly
when `instances` fits at the records and the functions the step applies to each key of its bag fit
(`keyFits`). -/
theorem react_exact (m : MachineV r e) (hpl : m.key.plain = true) {rc : ReactCode L m}
    {crc : Term} (hrc : ReactCode.of L m = .ok (rc, crc)) (hcrc : HoldsRaw M crc) (recs : r.den0) (tnow : Int) (ev : e.den0)
    {records : TTerm (L.sort r)} {now : Term} {evT : TTerm (L.sort e)} (hrec : RelV L r (Ty.up _ m.records_data recs) (records.raw.denote M))
    (hnow : now.denote M = .int tnow) (hevT : RelV L e (Ty.up _ m.event_data ev) (evT.raw.denote M))
    (tbl : m.table.den0) {x : TTerm (L.sort m.table)} (htbl : RelV L m.table (Ty.up _ m.table_data tbl) (x.raw.denote M))
    {me : MachineEnv L m} {o : ReactOut L m} {cond : Term} {hrT : r.termCoded = true} {heT : e.termCoded = true}
    (henc : encodeReact L hrT heT m me rc x records now evT = .ok (o, cond)) :
    HoldsRaw M cond ↔ m.instances.appFits L.count (recs, ()) ∧
      allFit (m.instances.fn (recs, ())) (keyFits L.count m (instancesOf T m tbl) recs tnow ev) := by
  have hkd := m.key_data
  have hcodes := hrc
  obtain ⟨⟨ic, c1⟩, g1, hrc'⟩ := bind_ok.1 hcodes
  obtain ⟨⟨oc, c2⟩, g2, hrc'⟩ := bind_ok.1 hrc'
  obtain ⟨⟨xc, c4⟩, g4, hrc'⟩ := bind_ok.1 hrc'
  cases pure_ok.1 hrc'
  obtain ⟨hc1, hc23⟩ := (holds_andTRaw _ _).1 hcrc
  obtain ⟨hc2, -⟩ := (holds_andTRaw _ _).1 hc23
  have hbagd : (Ty.fn [r] (.bag m.key)).isData = true := m.instances.ht
  have hi := m.instances.code_fn g1 hc1
  have hon := m.on.code_fn g2 hc2
  obtain ⟨⟨nilT, cnil⟩, h3', henc⟩ := bind_ok.1 henc
  obtain ⟨⟨bag, c0⟩, h6, henc⟩ := bind_ok.1 henc
  obtain ⟨init, h9, henc⟩ := bind_ok.1 henc
  obtain ⟨firsts, h11, henc⟩ := bind_ok.1 henc
  obtain ⟨slots, h12, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  generalize hrcd' : Code.ofSorted r records hrT = rcd at h6
  have h5 : Code.ofTerm? (L := L) e evT.raw = some (Code.ofTerm e evT.raw heT) := Code.ofTerm?_eq
  have hx := reactExact_of (M := M) m (ofTerm_notFn h5) hcodes hcrc
  have hrcd : Smt.Rel M L r (Ty.up _ m.records_data recs) rcd := hrcd' ▸ (rel_ofSorted _).2 hrec
  have hevc : Smt.Rel M L e (Ty.up _ m.event_data ev) (Code.ofSorted e evT heT) := (rel_ofSorted _).2 hevT
  have hargs : (Ty.tuple [r]).isData = true := by simp [Ty.isData, Ty.isDatas, m.records_data]
  have hrels : Smt.Rels M L [r] (Ty.up (.tuple [r]) hargs (recs, ())) (rcd, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [r]) hargs (recs, ())).1 rcd ∧ True
    erw [Ty.up_tuple _ _ _ m.records_data rfl]; exact ⟨hrcd, trivial⟩
  have hc0x : HoldsRaw M c0 ↔ m.instances.appFits L.count (recs, ()) :=
    m.instances.app_exact g1 hc1 (by simpa using ofTerm_notFn (Code.ofTerm?_eq (L := L) (x := records.raw) (h := hrT))) _ _ hrels h6
  rw [holds_andTRaw, hc0x]
  refine and_congr_right fun hfit => ?_
  have hc0 := hc0x.2 hfit
  have hbagT : (Ty.bag m.key).isData = true := by simp [Ty.isData, hkd]
  have hbag : Smt.Rel M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (recs, ()))) bag := by
    have := hi _ _ hrels bag c0 h6 hc0
    erw [Ty.up_fn _ _ _ hargs hbagT] at this
    exact this
  have hbag' : Smt.Rel M L (.bag m.key) (Ty.up _ hbagT (m.instances.fn (recs, ()))) bag :=
    hbag
  obtain ⟨svB, ysB, hSB, -, -, hpB, hyB⟩ := bag_view hbag' me.instances.h
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_data tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS
  have hlen : (slotsOf (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bag).length ≤ firsts.length := by
    rw [firstSlots_length (L := L) m.key _ [] _ firsts h11]; exact Nat.le_refl _
  have hF := forall2_zip_left hlen (mapM_ok _ _ _ h12)
  rw [allT_slots_exact (P := fun y => keyFits L.count m (instancesOf T m tbl) recs tnow ev (Ty.down _ hkd y)) _ ?_ hSB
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
      rw [hX]; simp [holds_iteRaw, hf, Val.toBool, holds_ttRaw]
    · obtain ⟨zk, hzk, hzr⟩ := hey
      have hzr' : RelV L m.key (Ty.up _ hkd (Ty.down _ hkd y)) zk := by rw [Ty.up_down]; exact hzr
      exact react_at_exact (T := T) m hpl _ hon hx recs tnow ev hrec hnow hevc tbl hS hp hh me.next
        (initial_rel m (need_ok.1 h9)) me.stateDefault.term _ hf hzk (Ty.down _ hkd y) hzr' hg

end

end Tazuna.Smt
