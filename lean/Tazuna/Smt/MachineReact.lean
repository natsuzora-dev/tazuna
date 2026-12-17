import Tazuna.Smt.MachineInvariants

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem lookup_slots (m : MachineV T d e) {hkT : m.key.termCoded = true} {eq : EqT (L.sort m.key)}
    (heq : eqFn L T m.key = .ok eq) {kt : Term (L.sort m.key)} {k : m.key.den T}
    (hk : Smt.Rel M L m.key k (Code.ofSorted m.key kt hkT)) (dflt : Term (L.sort m.state)) :
    (So : List (InstanceSlot L m)) → (sv : List (Bool × List Val)) →
    (hits : List (Term .bool × Term .bool × Term (L.sort m.state))) →
    (ys : List (m.key.den T × m.state.den T)) → SlotsDen M (So.map InstanceSlot.slot) sv →
    Forall2 (fun sl h => hitAt L m eq kt sl = h) So hits → Forall2 (ETab L m.key m.state) ys (occupied sv) →
    (anyT (hits.map fun (g, h, _) => .and g h)).denote M = .bool (ys.any fun y => Ty.deq T m.key y.1 k) ∧
      ∀ y, ys.find? (fun y => Ty.deq T m.key y.1 k) = some y →
        RelV L m.state y.2 ((Term.pickT dflt hits).denote M)
  | [], [], [], ys, _, _, hy => by
    cases ys with
    | nil => exact ⟨rfl, fun _ h => by simp at h⟩
    | cons _ _ => exact hy.elim
  | ⟨g, tk, te⟩ :: So, (b, vs) :: sv, (g', hq, ent) :: hits, ys, ⟨hg, hxs, hS⟩, ⟨hh, hhs⟩, hy => by
    cases hh
    cases b with
    | false =>
      obtain ⟨ih1, ih2⟩ := lookup_slots m heq hk dflt So sv hits ys hS hhs (by simpa [occupied] using hy)
      refine ⟨?_, fun y hy' => ?_⟩
      · simp only at ih1
        simp only [List.map_cons, anyT, Term.denote, hg, ih1, Val.toBool, Bool.false_and, Bool.false_or]
      · simp only [Term.pickT, Term.denote, hg, Val.toBool, Bool.false_and]; exact ih2 y hy'
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨zk, zv, hz, hyk, hye⟩, hys⟩ =>
        obtain ⟨ih1, ih2⟩ := lookup_slots m heq hk dflt So sv hits ys hS hhs hys
        rw [hz] at hxs
        simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
        obtain ⟨htk, hte⟩ := hxs
        have hkt : Smt.Rel M L m.key y.1 (Code.ofSorted m.key tk hkT) := by
          exact (rel_ofSorted _).2 (htk ▸ hyk)
        have hq := eqCode_rel hkt hk (eqCode_ofSorted L heq hkT tk kt)
        refine ⟨?_, fun y' hy' => ?_⟩
        · simp only at ih1
          simp only [List.map_cons, anyT, Term.denote, hg, hq, ih1, Val.toBool, Bool.true_and, List.any_cons]
        · simp only [Term.pickT, Term.denote, hg, hq, Val.toBool, Bool.true_and]
          simp only [List.find?_cons] at hy'
          cases hd : Ty.deq T m.key y.1 k with
          | true =>
            rw [hd] at hy'; cases hy'
            simp only [ite_true]; rw [hte]; exact hye
          | false =>
            rw [hd] at hy'
            simp only [Bool.false_eq_true, ite_false]; exact ih2 y' hy'
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, [], _, _, h, _ => h.elim

theorem beq_symm_isKeyable {t : Ty} (h : t.isKeyable T = true) (a b : t.den0 T) :
    (Ty.semWith Dsl.base T t).2 a b = (Ty.semWith Dsl.base T t).2 b a := by
  rw [Bool.eq_iff_iff, Ty.beq_isKeyable t h, Ty.beq_isKeyable t h]; exact eq_comm

theorem lookup_eq (m : MachineV T d e) (hpl : m.key.isKeyable T = true) (tbl : m.table.den0 T)
    {ys : List (m.key.den T × m.state.den T)} (hp : ys.Perm (Ty.up _ m.table_isStructureFree tbl).1) (k : m.key.den0 T) :
    ys.find? (fun y => Ty.deq T m.key y.1 (Ty.up _ m.key_isStructureFree k)) =
      ((instancesOf m tbl).find? (fun i => (Ty.semWith Dsl.base T m.key).2 k i.key)).map fun i =>
        (Ty.up _ m.key_isStructureFree i.key, Ty.up _ m.state_isStructureFree i.state) := by
  let U : m.key.den0 T × m.state.den0 T → m.key.den T × m.state.den T :=
    fun p => (Ty.up _ m.key_isStructureFree p.1, Ty.up _ m.state_isStructureFree p.2)
  have hup : (Ty.up _ m.table_isStructureFree tbl).1 = tbl.1.map U :=
    Ty.up_table m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree tbl
  rw [hup] at hp
  have hbeq : ∀ a, Ty.deq T m.key (Ty.up _ m.key_isStructureFree a) (Ty.up _ m.key_isStructureFree k) = (Ty.semWith Dsl.base T m.key).2 k a := by
    intro a; show (Ty.semWith (Dsl.val T) T m.key).2 _ _ = _; rw [Ty.deq_up, beq_symm_isKeyable hpl]
  have huniq : ∀ a ∈ tbl.1, ∀ b ∈ tbl.1, (Ty.semWith Dsl.base T m.key).2 k a.1 = true →
      (Ty.semWith Dsl.base T m.key).2 k b.1 = true → a = b := by
    intro a ha b hb hka hkb
    rw [Ty.beq_isKeyable _ hpl] at hka hkb
    exact eq_of_keysUnique _ id Prod.fst (fun _ => rfl) tbl.1 tbl.2 (by simpa using ha) (by simpa using hb)
      (by rw [← hka, ← hkb]; exact (Ty.beq_isKeyable _ hpl _ _).2 rfl)
  rw [find?_perm_unique hp (fun a ha b hb h1 h2 => by
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 ha)
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hb)
    simp only [U, hbeq] at h1 h2
    rw [huniq a0 ha0 b0 hb0 h1 h2]), List.find?_map]
  unfold instancesOf
  have hms := List.mergeSort_perm (tbl.1.map fun (k, x) => instOf m k x) (keyLE m)
  rw [find?_perm_unique hms (fun a ha b hb h1 h2 => by
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 (hms.mem_iff.1 ha)
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 (hms.mem_iff.1 hb)
    rw [huniq a0 ha0 b0 hb0 h1 h2]), List.find?_map, Option.map_map]
  have hf : (fun y => Ty.deq T m.key y.1 (Ty.up _ m.key_isStructureFree k)) ∘ U = fun p => (Ty.semWith Dsl.base T m.key).2 k p.1 := by
    funext p; simp only [Function.comp_apply, U, hbeq]
  rw [hf]
  rfl

theorem timer_view (m : MachineV T d e) {dopt n1 dtm n2 : Nat}
    (h1 : L.find? (Ty.option (Ty.timer m.state)) = some (dopt, n1)) (h2 : L.find? (Ty.timer m.state) = some (dtm, n2))
    (a : (Ty.option (Ty.timer m.state)).den0 T) {tm : Term (.dt dopt)} (ha : RelV (T := T) L _ (Ty.up _ m.timer_isStructureFree a) (tm.denote M)) :
    (Term.is dopt 0 tm).denote M = .bool (Step.timerVal a).isSome ∧
      ∀ dl tg, Step.timerVal a = some (dl, tg) →
        (Term.sel (s := .int) dtm 0 0 (Term.sel (s := .dt dtm) dopt 0 0 tm)).denote M = .int dl ∧
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree tg)
          ((Term.sel (s := L.sort m.state) dtm 0 1 (Term.sel (s := .dt dtm) dopt 0 0 tm)).denote M) := by
  have hs := m.state_isStructureFree
  have htm1 : (Ty.tuple [Ty.timer m.state]).isStructureFree T = true := by simp [Ty.timer, hs]
  have hpair : (Ty.tuple [.point .ms, m.state]).isStructureFree T = true := by simp [hs]
  obtain ⟨d', n', hf', hra⟩ := (RelWith_adt L).1 ha
  obtain rfl := find_det hf' h1
  erw [Ty.up_adt, Adt.toAlts_ofAlts] at hra
  match a with
  | .inl (.inl (dl, target, ()), ()) =>
    erw [Ty.upAlts_inl ⟨"Some", [⟨none, Ty.timer m.state⟩]⟩ [⟨"None", []⟩] _ htm1] at hra
    obtain ⟨vals, hv, hvals⟩ := hra
    erw [Ty.up_tuple _ _ _ (by simp [Ty.timer, hs]) rfl] at hvals
    obtain ⟨v0, _, rfl, hv0, rfl⟩ := hvals
    obtain ⟨d7, n7, hf7, hr7⟩ := (RelWith_adt L).1 hv0
    obtain rfl := find_det hf7 h2
    erw [Ty.up_adt, Adt.toAlts_ofAlts,
      Ty.upAlts_inl ⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", m.state⟩]⟩ [] _ hpair] at hr7
    obtain ⟨vals7, hv7, hvals7⟩ := hr7
    erw [Ty.up_tuple _ _ _ rfl (by simp [hs])] at hvals7
    obtain ⟨vd, vs7, rfl, hvd, hvals7⟩ := hvals7
    erw [Ty.up_tuple _ _ _ hs rfl] at hvals7
    obtain ⟨vt, _, rfl, hvt, rfl⟩ := hvals7
    have hvd : vd = .int dl := (RelWith_point (D := Dsl.val T) (u := .ms) L).1 hvd
    subst hvd
    refine ⟨by simp [Term.denote, hv, Step.timerVal], fun dl' tg' h => ?_⟩
    simp only [Step.timerVal, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Term.denote, hv, hv7], by simp [Term.denote, hv, hv7]; exact hvt⟩
  | .inr (.inl ()) =>
    erw [Ty.upAlts_inr ⟨"Some", [⟨none, Ty.timer m.state⟩]⟩ [⟨"None", []⟩] _ (by simp),
      Ty.upAlts_inl ⟨"None", []⟩ [] _ rfl] at hra
    obtain ⟨vals, hv, -⟩ := hra
    exact ⟨by simp [Term.denote, hv, Step.timerVal], fun _ _ h => nomatch h⟩
  | .inr (.inr x) => nomatch x

theorem any_find? {α : Type} (p : α → Bool) (l : List α) : l.any p = (l.find? p).isSome := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.find?_isSome]

theorem next_rel (m : MachineV T d e) {dn nn : Nat} (hdn : L.find? (Ty.next m.state) = some (dn, nn))
    (x : (Ty.next m.state).den0 T) (w : Val) (h : RelV (T := T) L _ (Ty.up _ m.next_isStructureFree x) w) :
    match x with
    | .inr (.inl (s, ())) => ∃ v, w = .ctor dn 1 [v] ∧ RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree s) v
    | _ => w = .ctor dn 0 [] := by
  have hs := m.state_isStructureFree
  obtain ⟨d', n', hf, hr⟩ := (RelWith_adt L).1 h
  obtain rfl := find_det hf hdn
  erw [Ty.up_adt, Adt.toAlts_ofAlts] at hr
  match x with
  | .inl () =>
    erw [Ty.upAlts_inl ⟨"Stay", []⟩ [⟨"Enter", [⟨none, m.state⟩]⟩] _ rfl] at hr
    obtain ⟨vals, hv, hvals⟩ := hr
    cases hvals; exact hv
  | .inr (.inl (s, ())) =>
    erw [Ty.upAlts_inr ⟨"Stay", []⟩ [⟨"Enter", [⟨none, m.state⟩]⟩] _ (by simp [hs]),
      Ty.upAlts_inl ⟨"Enter", [⟨none, m.state⟩]⟩ [] _ (by simp [hs])] at hr
    obtain ⟨vals, hv, hvals⟩ := hr
    erw [Ty.up_tuple _ _ _ hs rfl] at hvals
    obtain ⟨v, _, rfl, hvr, rfl⟩ := hvals
    exact ⟨v, hv, hvr⟩
  | .inr (.inr x) => nomatch x

theorem ctx_rel (m : MachineV T d e) {key : Term (L.sort m.key)} {st : Term (L.sort m.state)} {data : Term (L.sort d)} {now : Term .int} {k : m.key.den0 T} {sv : m.state.den0 T} {dat : d.den0 T}
    {tnow : Int} (hk : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (key.denote M))
    (hs : RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree sv) (st.denote M))
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    (F : Found L (Ty.machineContext d m.key m.state)) :
    Smt.Rel (T := T) M L _ (Ty.up _ m.ctx_isStructureFree (.inl (dat, k, sv, tnow, ()))) (instContextT L m F key st data now) := by
  have hctx := ctorOf_rel (L := L) (M := M) ⟨0, by simp⟩ _ _ (ctorOf_found L (T := T) F 0 [⟨_, data⟩, ⟨_, key⟩, ⟨_, st⟩, ⟨_, now⟩])
    (Ty.up _ m.data_isStructureFree dat, Ty.up _ m.key_isStructureFree k, Ty.up _ m.state_isStructureFree sv, tnow, ())
    ⟨_, _, rfl, hdata, _, _, rfl, hk, _, _, rfl, hs, _, _, rfl, (RelWith_point L).2 hnow, rfl⟩
  rw [← up_mctx m m.ctx_isStructureFree] at hctx
  exact hctx

theorem up_tctx (m : MachineV T d e) (k : m.key.den0 T) (st : m.state.den0 T) (dat : d.den0 T) :
    Ty.up (T := T) _ m.tctx_isStructureFree (.inl (dat, k, st, ()) : (Ty.timerContext d m.key m.state).den0 T) =
      Adt.ofAlts (D := Dsl.val T) (i := 13) (args := [d, m.key, m.state]) (Alts.inj (T := T) ⟨0, by simp⟩
        (Ty.up (T := T) _ m.data_isStructureFree dat, Ty.up _ m.key_isStructureFree k, Ty.up _ m.state_isStructureFree st, ())) := by
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp [m.key_isStructureFree, m.state_isStructureFree, m.data_isStructureFree, Ty.instFields, Ty.inst]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  congr 1
  refine (Ty.up_tuple _ _ _ m.data_isStructureFree (by simp [m.key_isStructureFree, m.state_isStructureFree, Ty.instFields, Ty.inst]) _).trans
    (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ m.key_isStructureFree (by simp [m.state_isStructureFree, Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ m.state_isStructureFree rfl _)

theorem tctx_rel (m : MachineV T d e) {key : Term (L.sort m.key)} {st : Term (L.sort m.state)} {data : Term (L.sort d)} {k : m.key.den0 T} {sv : m.state.den0 T} {dat : d.den0 T}
    (hk : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (key.denote M))
    (hs : RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree sv) (st.denote M))
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M))
    (F : Found L (Ty.timerContext d m.key m.state)) :
    Smt.Rel (T := T) M L _ (Ty.up _ m.tctx_isStructureFree (.inl (dat, k, sv, ()))) (timerContextT L m F key st data) := by
  have hctx := ctorOf_rel (L := L) (M := M) ⟨0, by simp⟩ _ _ (ctorOf_found L (T := T) F 0 [⟨_, data⟩, ⟨_, key⟩, ⟨_, st⟩])
    (Ty.up _ m.data_isStructureFree dat, Ty.up _ m.key_isStructureFree k, Ty.up _ m.state_isStructureFree sv, ())
    ⟨_, _, rfl, hdata, _, _, rfl, hk, _, _, rfl, hs, rfl⟩
  rw [← up_tctx m] at hctx
  exact hctx

theorem tctx_rels (m : MachineV T d e) {x : (Ty.timerContext d m.key m.state).den0 T} {cx : Code L _}
    (hcx : Smt.Rel (T := T) M L _ (Ty.up _ m.tctx_isStructureFree x) cx) (h : (Ty.tuple [Ty.timerContext d m.key m.state]).isStructureFree T = true) :
    Smt.Rels (T := T) M L [Ty.timerContext d m.key m.state] (Ty.up (.tuple [_]) h (x, ())) (cx, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [Ty.timerContext d m.key m.state]) h (x, ())).1 cx ∧ True
  erw [Ty.up_tuple _ _ _ m.tctx_isStructureFree rfl]; exact ⟨hcx, trivial⟩

theorem due_app (m : MachineV T d e) (t : TimersV T m.key m.state d)
    {tc : Code L (Ty.fn [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state)))}
    (htc : Smt.Rel (T := T) M L _ (Ty.up _ t.due.ht t.due.fn) tc) {x : (Ty.timerContext d m.key m.state).den0 T}
    {cx : Code L _} (hcx : Smt.Rel (T := T) M L _ (Ty.up _ m.tctx_isStructureFree x) cx) {a : Code L _} {c : Term .bool}
    (h : tc (cx, ()) = .ok (a, c)) (hc : Holds M c) : Smt.Rel (T := T) M L _ (Ty.up _ m.timer_isStructureFree (t.due.fn (x, ()))) a := by
  have hargs : (Ty.tuple [Ty.timerContext d m.key m.state]).isStructureFree T = true := by simp [m.tctx_isStructureFree]
  have := htc _ _ (tctx_rels m hcx hargs) a c h hc
  erw [Ty.up_fn _ _ _ hargs m.timer_isStructureFree] at this
  exact this

theorem on_app (m : MachineV T d e) {oc : Code L (Ty.fn [Ty.machineContext d m.key m.state, e] (Ty.next m.state))}
    (hon : Smt.Rel (T := T) M L _ (Ty.up _ m.on.ht m.on.fn) oc) {x : (Ty.machineContext d m.key m.state).den0 T} {ev : e.den0 T}
    {cx : Code L _} (hcx : Smt.Rel (T := T) M L _ (Ty.up _ m.ctx_isStructureFree x) cx) {evc : Code L e}
    (hev : Smt.Rel (T := T) M L e (Ty.up _ m.event_isStructureFree ev) evc) {o : Code L _} {c : Term .bool}
    (h : oc (cx, evc, ()) = .ok (o, c)) (hc : Holds M c) : Smt.Rel (T := T) M L _ (Ty.up _ m.next_isStructureFree (m.on.fn (x, ev, ()))) o := by
  have hargs : (Ty.tuple [Ty.machineContext d m.key m.state, e]).isStructureFree T = true := by
    simp [m.ctx_isStructureFree, m.event_isStructureFree]
  have hrels : Smt.Rels (T := T) M L [Ty.machineContext d m.key m.state, e] (Ty.up (.tuple [_, _]) hargs (x, ev, ())) (cx, evc, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineContext d m.key m.state, e]) hargs (x, ev, ())).1 cx ∧
      Smt.Rels M L [e] (Ty.up (.tuple [Ty.machineContext d m.key m.state, e]) hargs (x, ev, ())).2 (evc, ())
    erw [Ty.up_tuple _ _ _ m.ctx_isStructureFree (by simp [m.event_isStructureFree])]
    refine ⟨hcx, ?_⟩
    show Smt.Rel M L _ (Ty.up (.tuple [e]) (by simp [m.event_isStructureFree]) (ev, ())).1 evc ∧ True
    erw [Ty.up_tuple _ _ _ m.event_isStructureFree rfl]; exact ⟨hev, trivial⟩
  have := hon _ _ hrels o c h hc
  erw [Ty.up_fn _ _ _ hargs m.next_isStructureFree] at this
  exact this

def startedOf (m : MachineV T d e) (insts : List (Step.Instance m)) (dat : d.den0 T) (tnow : Int) (ev : e.den0 T)
    (k : m.key.den0 T) : List (RequestV T e) :=
  match insts.find? ((Ty.semWith Dsl.base T m.key).2 k ·.key) with
  | some i => match m.on.fn (.inl (dat, i.key, i.state, tnow, ()), ev, ()) with
    | .inr (.inl (s, ())) => m.entry.apply (.inl (dat, i.key, s, tnow, ()), ())
    | _ => []
  | none => m.entry.apply (.inl (dat, k, m.initial, tnow, ()), ())

theorem reactKey_requests (m : MachineV T d e) (hpl : m.key.isKeyable T = true) (insts : List (Step.Instance m)) (dat : d.den0 T)
    (tnow : Int) (ev : e.den0 T) (k : m.key.den0 T) :
    (Step.reactKey m insts dat tnow ev k).2 =
      (startedOf m insts dat tnow ev k).map (.machine m.name ⟨m.key, k⟩, ·) := by
  unfold Step.reactKey startedOf
  rw [Ty.eqWith_eq]
  cases h : insts.find? (fun i => (Ty.semWith Dsl.base T m.key).2 k i.key) with
  | none => rfl
  | some i =>
    have hki : i.key = k := by
      have := List.find?_some h
      exact ((Ty.beq_isKeyable _ hpl _ _).1 this).symm
    subst hki
    simp only
    cases hon : m.on.fn (.inl (dat, i.key, i.state, tnow, ()), ev, ()) with
    | inl _ => rfl
    | inr x => match x with
      | .inl (s, ()) => rfl
      | .inr y => nomatch y

def EntryCodeRel (m : MachineV T d e) (xc : Code L (Ty.fn [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))))
    : Prop :=
  ∀ (x : (Ty.machineContext d m.key m.state).den0 T) (cx : Code L _), Smt.Rel (T := T) M L _ (Ty.up _ m.ctx_isStructureFree x) cx →
    ∀ o c, xc (cx, ()) = .ok (o, c) → Holds M c → Smt.Rel M L _ (m.entry.apply (x, ())) o

theorem entry_codeRel (m : MachineV T d e) {xd : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))}
    (h : m.entry.define L xd.hps xd.hr = .ok xd) (hc : Holds M xd.fits) : EntryCodeRel (M := M) (L := L) m xd.code := by
  intro x cx hcx o c' ho hc'
  have hargs : (Ty.tuple [Ty.machineContext d m.key m.state]).isStructureFree T = true := m.entry.hps
  have hrels : Smt.Rels (T := T) M L [Ty.machineContext d m.key m.state] (Ty.up (.tuple [_]) m.entry.hps (x, ())) (cx, ()) := by
    show Smt.Rel M L _ (Ty.up (.tuple [Ty.machineContext d m.key m.state]) hargs (x, ())).1 cx ∧ True
    erw [Ty.up_tuple _ _ _ m.ctx_isStructureFree rfl]; exact ⟨hcx, trivial⟩
  exact m.entry.code_apply h hc (x, ()) (cx, ()) hrels ho hc'

theorem nil_rel {nilT : Term (L.sort (.list (.dsl .request [e])))} {c : Term .bool}
    (h : listOf L T (.dsl .request [e]) [] = .ok (nilT, c)) : RelV (T := T) L (.list (.dsl .request [e])) [] (nilT.denote M) := by
  have hc : Holds M c := by
    obtain ⟨_, -, h'⟩ := bind_ok.1 h
    obtain ⟨_, -, h'⟩ := bind_ok.1 h'
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte] at h'
    cases pure_ok.1 h'
    exact holds_tt
  exact listOf_rel (xs := []) (ts := []) trivial h hc

theorem initial_rel (m : MachineV T d e) {init : Term (L.sort m.state)}
    (h : embedT (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) = some init) :
    RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (init.denote M) := by
  obtain ⟨w, hw, hiw⟩ := embedT_denote h M
  rw [hiw]; exact embed_rel _ _ _ hw

def keyFits (S : Ty → Nat) (m : MachineV T d e) (insts : List (Step.Instance m)) (dat : d.den0 T) (tnow : Int)
    (ev : e.den0 T) (k : m.key.den0 T) : Prop :=
  match insts.find? ((Ty.semWith Dsl.base T m.key).2 k ·.key) with
  | some i => m.on.appFits S (.inl (dat, i.key, i.state, tnow, ()), ev, ()) ∧
    match m.on.fn (.inl (dat, i.key, i.state, tnow, ()), ev, ()) with
    | .inr (.inl (s, ())) => m.entry.appFits S (.inl (dat, k, s, tnow, ()), ())
    | _ => True
  | none => m.entry.appFits S (.inl (dat, k, m.initial, tnow, ()), ())

structure ReactExact (m : MachineV T d e) (rc : ReactCode L m) : Prop where
  on : ∀ (x : (Ty.machineContext d m.key m.state).den0 T) (ev : e.den0 T) cx evc,
    Smt.Rel (T := T) M L _ (Ty.up _ m.ctx_isStructureFree x) cx → Smt.Rel (T := T) M L e (Ty.up _ m.event_isStructureFree ev) evc →
    ∀ o c, rc.on.code (cx, evc, ()) = .ok (o, c) → (Holds M c ↔ m.on.appFits L.count (x, ev, ()))
  entry : ∀ (x : (Ty.machineContext d m.key m.state).den0 T) cx, Smt.Rel (T := T) M L _ (Ty.up _ m.ctx_isStructureFree x) cx →
    ∀ o c, rc.entry.code (cx, ()) = .ok (o, c) → (Holds M c ↔ m.entry.appFits L.count (x, ()))

theorem react_at (m : MachineV T d e) (hpl : m.key.isKeyable T = true) (rc : ReactCode L m)
    (hon : Smt.Rel (T := T) M L _ (Ty.up _ m.on.ht m.on.fn) rc.on.code)
    (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) {data : Term (L.sort d)} {now : Term .int}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    {evc : Code L e} (hev : Smt.Rel (T := T) M L e (Ty.up _ m.event_isStructureFree ev) evc)
    (tbl : m.table.den0 T) {So : List (InstanceSlot L m)} {sv : List (Bool × List Val)}
    {ys : List (m.key.den T × m.state.den T)}
    (hS : SlotsDen M (So.map InstanceSlot.slot) sv) (hp : ys.Perm (Ty.up _ m.table_isStructureFree tbl).1)
    (hh : Holds2 (ETab L m.key m.state) ys sv) (N : Found L (Ty.next m.state))
    {init : Term (L.sort m.state)} (hinit : RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (init.denote M))
    (dflt : Term (L.sort m.state))
    (hfx : EntryCodeRel (M := M) (L := L) m rc.entry.code) {nilT : Term (L.sort (.list (.dsl .request [e])))}
    (hnil : RelV (T := T) L (.list (.dsl .request [e])) [] (nilT.denote M))
    {f first : Term .bool} {kt : Term (L.sort m.key)} {zk : Val} (hf : f.denote M = .bool true)
    (hxs : [kt.denote M] = [zk])
    (k : m.key.den0 T) (hk : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) zk)
    {sl : InstanceSlot L m} {fx : Term (L.sort (.list (.dsl .request [e])))} {cj : Term .bool}
    (hkT : m.key.termCoded = true) {eq : EqT (L.sort m.key)} (heq : eqFn L T m.key = .ok eq)
    (F : Found L (Ty.machineContext d m.key m.state))
    (hg : reactAt L m eq F rc N So init dflt nilT data now evc ((f, kt, ()), first) = ((sl, fx), cj)) :
    (Holds M cj → ∃ et, sl = ⟨first, kt, et⟩ ∧ kt.denote M = zk ∧
      RelV (T := T) L m.state
        (Ty.up (T := T) _ m.state_isStructureFree (Step.reactKey m (instancesOf m tbl) dat tnow ev k).1.state) (et.denote M) ∧
      (Step.reactKey m (instancesOf m tbl) dat tnow ev k).1.key = k ∧
      RelV L (.list (.dsl .request [e])) (startedOf m (instancesOf m tbl) dat tnow ev k) (fx.denote M)) ∧
    (ReactExact (M := M) (L := L) m rc → (Holds M cj ↔ keyFits L.count m (instancesOf m tbl) dat tnow ev k)) := by
  simp only [List.cons.injEq, and_true] at hxs
  unfold reactAt at hg
  dsimp only at hg
  have h2 := forall2_map_self (hitAt L m eq kt) So
  generalize So.map (hitAt L m eq kt) = hits at hg h2
  have hO1 := HandlerDef.callOpen_denote (M := M) rc.on (instContextT L m F kt (Term.pickT dflt hits) data now, evc, ())
  have hF1 := HandlerDef.callOpen_fits rc.on (instContextT L m F kt (Term.pickT dflt hits) data now, evc, ())
  generalize h5 : rc.on.call (instContextT L m F kt (Term.pickT dflt hits) data now, evc, ()) = p1 at hO1 hF1
  obtain ⟨o, c1⟩ := p1
  replace h5 : rc.on.code _ = .ok (o, c1) := congrArg Except.ok h5
  generalize rc.on.callOpen (instContextT L m F kt (Term.pickT dflt hits) data now, evc, ()) = q1 at hg hO1 hF1
  obtain ⟨oo, c1'⟩ := q1
  obtain rfl : c1 = c1' := hF1.symm
  dsimp only at hg
  have hK := Term.caseK_ok (M := M) (s := L.sort m.state) N.d 1 0 (N.view oo)
  generalize Term.caseK (s := L.sort m.state) N.d 1 0 (N.view oo) = gx at hg hK
  obtain ⟨g0, nx⟩ := gx
  obtain ⟨hK1, hK2⟩ := hK
  dsimp only at hg hK1 hK2
  have hO2 := HandlerDef.callOpen_denote (M := M) rc.entry (instContextT L m F kt (Term.ite (anyT (hits.map fun (g, h, _) =>
    Term.and g h)) (.ite (Term.share g0) nx (Term.pickT dflt hits)) init) data now, ())
  have hF2 := HandlerDef.callOpen_fits rc.entry (instContextT L m F kt (Term.ite (anyT (hits.map fun (g, h, _) =>
    Term.and g h)) (.ite (Term.share g0) nx (Term.pickT dflt hits)) init) data now, ())
  generalize h12 : rc.entry.call (instContextT L m F kt (Term.ite (anyT (hits.map fun (g, h, _) => Term.and g h))
    (.ite (Term.share g0) nx (Term.pickT dflt hits)) init) data now, ()) = p2 at hO2 hF2
  obtain ⟨xo, c3⟩ := p2
  replace h12 : rc.entry.code _ = .ok (xo, c3) := congrArg Except.ok h12
  generalize rc.entry.callOpen (instContextT L m F kt (Term.ite (anyT (hits.map fun (g, h, _) => Term.and g h))
    (.ite (Term.share g0) nx (Term.pickT dflt hits)) init) data now, ()) = q2 at hg hO2 hF2
  obtain ⟨xoo, c3'⟩ := q2
  obtain rfl : c3 = c3' := hF2.symm
  dsimp only at hg
  cases hg
  generalize hfn : anyT (hits.map fun (g, h, _) => Term.and g h) = found at *
  generalize hold' : Term.pickT dflt hits = old at *
  have hot0 : ∀ v, Smt.Rel (T := T) M L (Ty.next m.state) v o ↔ RelV L (Ty.next m.state) v ((N.view oo).denote M) := fun v => by
    erw [Found.denote_view, hO1]; exact rel_sorted (T := T) (h := rfl) v
  have hxoo : xoo.denote M = xo.denote M := hO2
  generalize N.view oo = ot at *
  have hkr : RelV L m.key (Ty.up _ m.key_isStructureFree k) (kt.denote M) := hxs ▸ hk
  have hkc : Smt.Rel (T := T) M L m.key (Ty.up _ m.key_isStructureFree k) (Code.ofSorted m.key kt hkT) := by
    exact (rel_ofSorted _).2 hkr
  obtain ⟨hfound, hpick⟩ := lookup_slots m heq hkc dflt So sv hits ys hS h2 hh
  rw [hfn, hold'] at *
  have hlook := lookup_eq m hpl tbl hp k
  rw [any_find?, hlook] at hfound
  have hcj : Holds M (Term.ite f (andT (.ite found c1 tt)
      (.ite (Term.or (.not found) (Term.share g0)) c3 tt)) tt) ↔
      Holds M (andT (.ite found c1 tt) (.ite (Term.or (.not found) (Term.share g0)) c3 tt)) := by
    simp [holds_ite, hf, Val.toBool]
  rw [hcj, holds_andT]
  unfold keyFits
  cases hfind : (instancesOf m tbl).find? (fun i => (Ty.semWith Dsl.base T m.key).2 k i.key) with
  | none =>
    rw [hfind] at hfound
    have hfd : found.denote M = .bool false := hfound
    have hreact : Step.reactKey m (instancesOf m tbl) dat tnow ev k = Step.enter m dat tnow k m.initial := by
      unfold Step.reactKey; rw [Ty.eqWith_eq, hfind]
    have hstarted : startedOf m (instancesOf m tbl) dat tnow ev k =
        m.entry.apply (.inl (dat, k, m.initial, tnow, ()), ()) := by
      unfold startedOf; rw [hfind]
    rw [hreact, hstarted]
    have hst : (Term.ite found (.ite (Term.share g0) nx old) init).denote M = init.denote M := by
      simp only [Term.denote, hfd, Val.toBool, Bool.false_eq_true, ite_false]
    have hstr : RelV L m.state (Ty.up _ m.state_isStructureFree m.initial) (init.denote M) := hinit
    have hcx := ctx_rel m hkr (hst ▸ hstr) hdata hnow F
    have e1 : Holds M (.ite found c1 tt) := by
      simp [holds_ite, hfd, Val.toBool, holds_tt]
    have e2 : Holds M (.ite (Term.or (.not found) (Term.share g0)) c3 tt) ↔ Holds M c3 := by
      simp [holds_ite, Term.denote, hfd, Val.toBool]
    refine ⟨fun hc => ⟨_, rfl, hxs, ?_, rfl, ?_⟩, fun hx => ?_⟩
    · simp only [Step.enter]
      rw [hst]; exact hstr
    · have hxo := (rel_sorted (h := rfl) _).1 (hfx _ _ hcx _ _ h12 (e2.1 hc.2))
      simp only [Term.denote_share, Term.denote, hfd, Val.toBool, Bool.not_false, Bool.true_or, ite_true, hxoo]
      exact hxo
    · simp only
      rw [e2, hx.entry _ _ hcx xo c3 h12]
      exact ⟨fun h => h.2, fun h => ⟨e1, h⟩⟩
  | some i =>
    rw [hfind] at hfound hlook
    have hfd : found.denote M = .bool true := hfound
    have hki : i.key = k := by
      have := List.find?_some hfind
      exact ((Ty.beq_isKeyable _ hpl _ _).1 this).symm
    subst hki
    have hold := hpick _ (by rw [hlook]; rfl)
    have hocx := ctx_rel m hkr hold hdata hnow F
    have hot := fun (hc1 : Holds M c1) => (hot0 _).1 (on_app m hon hocx hev h5 hc1)
    have e1 : Holds M (.ite found c1 tt) ↔ Holds M c1 := by
      simp [holds_ite, hfd, Val.toBool]
    unfold Step.reactKey startedOf
    rw [Ty.eqWith_eq, hfind, e1]
    simp only
    cases hon' : m.on.fn (.inl (dat, i.key, i.state, tnow, ()), ev, ()) with
    | inl u =>
      have hnext : ∀ hc1 : Holds M c1, ot.denote M = .ctor N.d 0 [] := fun hc1 => by
        have h := hot hc1; rw [hon'] at h; exact next_rel m N.h _ _ h
      refine ⟨fun hc => ⟨_, rfl, hxs, ?_, rfl, ?_⟩, fun hx => ⟨fun hc => ⟨(hx.on _ _ _ _ hocx hev o c1 h5).1 hc.1, trivial⟩,
        fun hp => ?_⟩⟩
      · simpa [Term.denote, hK1, hfd, hnext hc.1, Val.toBool] using hold
      · simp [Term.denote, hK1, hfd, hnext hc.1, Val.toBool]
        exact hnil
      · have hc1 := (hx.on _ _ _ _ hocx hev o c1 h5).2 hp.1
        exact ⟨hc1, by simp [holds_ite, Term.denote, hK1, hfd, hnext hc1, Val.toBool, holds_tt]⟩
    | inr x =>
      match x with
      | .inl (s', ()) =>
        have hent : ∀ hc1 : Holds M c1, ∃ vs, g0.denote M = .bool true ∧
            RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree s') vs ∧
            (Holds M (.ite (Term.or (.not found) (Term.share g0)) c3 tt) ↔ Holds M c3) ∧
            (Term.ite found (.ite (Term.share g0) nx old) init).denote M = vs := fun hc1 => by
          have h := hot hc1; rw [hon'] at h
          obtain ⟨vs, hvs, hvsr⟩ := next_rel m N.h _ _ h
          have hg0 : g0.denote M = .bool true := by rw [hK1]; simp [Term.denote, hvs]
          exact ⟨vs, hg0, hvsr, by simp [holds_ite, Term.denote, hfd, hg0, Val.toBool],
            by simp [Term.denote, hfd, hg0, hK2 hg0, hvs, Val.toBool]⟩
        refine ⟨fun hc => ?_, fun hx => ⟨fun hc => ?_, fun hp => ?_⟩⟩
        · obtain ⟨vs, hg0, hvsr, e2, hst⟩ := hent hc.1
          have hcx := ctx_rel m hkr (by rw [hst]; exact hvsr) hdata hnow F
          have hxo : RelV L (.list (.dsl .request [e])) _ (xo.denote M) :=
            (rel_sorted (h := rfl) _).1 (hfx _ _ hcx _ _ h12 (e2.1 hc.2))
          refine ⟨_, rfl, hxs, ?_, rfl, ?_⟩
          · simp only [Step.enter]
            rw [hst]; exact hvsr
          · simpa [Term.denote, hfd, hg0, hxoo, Val.toBool] using hxo
        · obtain ⟨vs, -, hvsr, e2, hst⟩ := hent hc.1
          have hcx := ctx_rel m hkr (by rw [hst]; exact hvsr) hdata hnow F
          exact ⟨(hx.on _ _ _ _ hocx hev o c1 h5).1 hc.1, (hx.entry _ _ hcx xo c3 h12).1 (e2.1 hc.2)⟩
        · have hc1 := (hx.on _ _ _ _ hocx hev o c1 h5).2 hp.1
          obtain ⟨vs, -, hvsr, e2, hst⟩ := hent hc1
          have hcx := ctx_rel m hkr (by rw [hst]; exact hvsr) hdata hnow F
          exact ⟨hc1, e2.2 ((hx.entry _ _ hcx xo c3 h12).2 hp.2)⟩
      | .inr y => nomatch y

theorem reactAt_shape (m : MachineV T d e) (eq : EqT (L.sort m.key)) (F : Found L (Ty.machineContext d m.key m.state))
    (rc : ReactCode L m) (N : Found L (Ty.next m.state)) (So : List (InstanceSlot L m)) (init dflt : Term (L.sort m.state))
    (noneT : Term (L.sort (.list (.dsl .request [e])))) (data : Term (L.sort d)) (now : Term .int) (evc : Code L e)
    (f first : Term .bool) (kt : Term (L.sort m.key)) :
    ∃ et, (reactAt L m eq F rc N So init dflt noneT data now evc ((f, kt, ()), first)).1.1 = ⟨first, kt, et⟩ :=
  ⟨_, rfl⟩

theorem dedupBy_append_one {α : Type} {eq : α → α → Bool} (hsymm : ∀ a b, eq a b = eq b a) (xs : List α) (x : α) :
    dedupBy eq (xs ++ [x]) = if (dedupBy eq xs).any (eq x) then dedupBy eq xs else dedupBy eq xs ++ [x] := by
  have e : (fun k' => eq x k' || eq k' x) = eq x := funext fun k' => by rw [hsymm k' x, Bool.or_self]
  simp only [dedupBy, List.foldl_append, List.foldl_cons, List.foldl_nil, dedupStep, e]
  split <;> rename_i h <;> simp [h]

theorem prev_eqs (m : MachineV T d e) (hkT : m.key.termCoded = true) {eq : EqT (L.sort m.key)}
    (heq : eqFn L T m.key = .ok eq) {kt : Term (L.sort m.key)} {k : m.key.den T}
    (hk : Smt.Rel M L m.key k (Code.ofSorted m.key kt hkT)) :
    (prevS : List (Slot [L.sort m.key])) → (svP : List (Bool × List Val)) → (ysP : List (m.key.den T)) →
    SlotsDen M prevS svP → Holds2 (EBag L m.key) ysP svP →
    (allT ((prevEqs eq prevS kt).map .not)).denote M = .bool !(ysP.any fun y => Ty.deq T m.key y k)
  | [], [], ysP, _, hy => by
    cases ysP with
    | nil => rfl
    | cons _ _ => exact hy.elim
  | (f, t0, ()) :: prevS, (b, vs) :: svP, ysP, ⟨hf, hxs, hS⟩, hy => by
    simp only [prevEqs, List.map_cons]
    cases b with
    | false =>
      have ih := prev_eqs m hkT heq hk prevS svP ysP hS (by simpa [Holds2, occupied] using hy)
      simp only [prevEqs] at ih
      simp only [allT, Term.denote, hf, Val.toBool, Bool.false_and, Bool.not_false, Bool.true_and]
      rw [ih]
    | true =>
      match ysP, hy with
      | y :: ysP, ⟨⟨z, hz, hyz⟩, hys⟩ =>
        have ih := prev_eqs m hkT heq hk prevS svP ysP hS hys
        simp only [prevEqs] at ih
        rw [hz] at hxs
        simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
        have hkt : Smt.Rel M L m.key y (Code.ofSorted m.key t0 hkT) := by
          exact (rel_ofSorted _).2 (hxs ▸ hyz)
        have he := eqCode_rel hkt hk (eqCode_ofSorted L heq hkT t0 kt)
        simp only [allT, Term.denote, hf, he, Val.toBool, Bool.true_and, List.any_cons]
        rw [ih]
        cases Ty.deq T m.key y k <;> rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

theorem deq_down (m : MachineV T d e) (a b : m.key.den T) :
    Ty.deq T m.key a b = (Ty.semWith Dsl.base T m.key).2 (Ty.down _ m.key_isStructureFree a) (Ty.down _ m.key_isStructureFree b) := by
  rw [← Ty.deq_up m.key m.key_isStructureFree, Ty.up_down, Ty.up_down]

theorem holds2_append_unoccupied {α : Type} {E : α → List Val → Prop} {ys : List α} {sv : List (Bool × List Val)}
    (h : Holds2 E ys sv) (vs : List Val) : Holds2 E ys (sv ++ [(false, vs)]) := by
  simpa [Holds2, occupied, List.filterMap_append] using h

theorem holds2_append_occupied {α : Type} {E : α → List Val → Prop} {ys : List α} {sv : List (Bool × List Val)}
    (h : Holds2 E ys sv) {y : α} {vs : List Val} (hy : E y vs) : Holds2 E (ys ++ [y]) (sv ++ [(true, vs)]) := by
  unfold Holds2 at h ⊢
  rw [show occupied (sv ++ [(true, vs)]) = occupied sv ++ [vs] by simp [occupied, List.filterMap_append]]
  exact forall2_append_one hy h

def entryUp (m : MachineV T d e) (insts : List (Step.Instance m)) (dat : d.den0 T) (tnow : Int) (ev : e.den0 T)
    (k : m.key.den0 T) : m.key.den T × m.state.den T :=
  (Ty.up _ m.key_isStructureFree k, Ty.up _ m.state_isStructureFree (Step.reactKey m insts dat tnow ev k).1.state)

def EList (m : MachineV T d e) {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) :
    α → List Val → Prop := fun a vs => ∃ zk z, vs = [zk, z] ∧ RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree (κ a)) zk ∧
      RelV L (.list (.dsl .request [e])) (F a) z

abbrev EStart (m : MachineV T d e) (insts : List (Step.Instance m)) (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) :
    m.key.den0 T → List Val → Prop := EList (L := L) m id (startedOf m insts dat tnow ev)

theorem assemble (m : MachineV T d e) (hpl : m.key.isKeyable T = true) {hkT : m.key.termCoded = true} {eq : EqT (L.sort m.key)}
    (heq : eqFn L T m.key = .ok eq) (F : Found L (Ty.machineContext d m.key m.state)) (rc : ReactCode L m)
    (hon : Smt.Rel (T := T) M L _ (Ty.up _ m.on.ht m.on.fn) rc.on.code)
    (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) {data : Term (L.sort d)} {now : Term .int}
    (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    {evc : Code L e} (hev : Smt.Rel (T := T) M L e (Ty.up _ m.event_isStructureFree ev) evc)
    (tbl : m.table.den0 T) {So : List (InstanceSlot L m)} {sv : List (Bool × List Val)}
    {ys : List (m.key.den T × m.state.den T)}
    (hS : SlotsDen M (So.map InstanceSlot.slot) sv) (hp : ys.Perm (Ty.up _ m.table_isStructureFree tbl).1)
    (hh : Holds2 (ETab L m.key m.state) ys sv) (N : Found L (Ty.next m.state))
    {init : Term (L.sort m.state)} (hinit : RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (init.denote M))
    (dflt : Term (L.sort m.state))
    (hfx : EntryCodeRel (M := M) (L := L) m rc.entry.code) {nilT : Term (L.sort (.list (.dsl .request [e])))}
    (hnil : RelV (T := T) L (.list (.dsl .request [e])) [] (nilT.denote M)) :
    (SB : List (Slot [L.sort m.key])) → (svB : List (Bool × List Val)) → (ysB : List (m.key.den T)) →
    (prevS : List (Slot [L.sort m.key])) → (svP : List (Bool × List Val)) → (ysP : List (m.key.den T)) →
    {firsts : List (Term .bool)} →
    {outs : List ((InstanceSlot L m × Term (L.sort (.list (.dsl .request [e])))) × Term .bool)} →
    SlotsDen M SB svB → Holds2 (EBag L m.key) ysB svB →
    SlotsDen M prevS svP → Holds2 (EBag L m.key) ysP svP →
    firstSlots eq prevS SB = firsts →
    Forall2 (fun p o => reactAt L m eq F rc N So init dflt nilT data now evc p = o) (SB.zip firsts) outs →
    (∀ o ∈ outs, Holds M o.2) →
    ∃ svN svX E, SlotsDen M ((outs.map (·.1.1)).map InstanceSlot.slot) svN ∧ svN.length = SB.length ∧ (∀ p ∈ svN, p.2.length = 2) ∧
      dedupBy (Ty.semWith Dsl.base T m.key).2 ((ysP ++ ysB).map (Ty.down _ m.key_isStructureFree)) =
        dedupBy (Ty.semWith Dsl.base T m.key).2 (ysP.map (Ty.down _ m.key_isStructureFree)) ++ E ∧
      Holds2 (ETab L m.key m.state) (E.map (entryUp m (instancesOf m tbl) dat tnow ev)) svN ∧
      SlotsDen M ((outs.map fun ((sl, x), _) => (⟨sl.flag, sl.key, x⟩ : StartSlot L m)).map StartSlot.slot) svX ∧
      Holds2 (EStart (L := L) m (instancesOf m tbl) dat tnow ev) E svX
  | [], [], ysB, prevS, svP, ysP, firsts, outs, _, hyB, _, _, hfs, ho, _ => by
    cases ysB with
    | cons _ _ => exact hyB.elim
    | nil =>
      simp only [firstSlots] at hfs
      subst hfs
      cases outs with
      | cons _ _ => exact ho.elim
      | nil => exact ⟨[], [], [], trivial, rfl, by simp, by simp, trivial, trivial, trivial⟩
  | (f, kt, ()) :: SB, (b, vs) :: svB, ysB, prevS, svP, ysP, firsts, outs, ⟨hf, hxs, hSB⟩, hyB, hSP, hyP, hfs,
      ho, hc => by
    simp only [firstSlots] at hfs
    generalize heqs : prevEqs eq prevS kt = eqs at hfs
    subst hfs
    match outs, ho with
    | o :: outs, ⟨ho1, hos⟩ =>
    have hc' : ∀ o ∈ outs, Holds M o.2 := fun o h => hc o (by simp [h])
    obtain ⟨⟨sl, fx⟩, cj⟩ := o
    obtain ⟨et, hsl⟩ := reactAt_shape m eq F rc N So init dflt nilT data now evc f
      (Term.share (.and f (allT (eqs.map .not)))) kt
    rw [ho1] at hsl
    simp only at hsl
    subst hsl
    have hSP' : SlotsDen M (prevS ++ [(f, kt, ())]) (svP ++ [(b, vs)]) := slotsDen_append hSP ⟨hf, hxs, trivial⟩
    have hden2 : (SlotItems.denotes M (ss := [L.sort m.key, L.sort m.state]) (kt, et, ())) =
        [kt.denote M, et.denote M] := rfl
    cases b with
    | false =>
      obtain ⟨svN, svX, E, hN, hl, hwN, hE, hhN, hX, hhX⟩ := assemble m hpl (hkT := hkT) heq F rc hon dat tnow ev hdata hnow hev tbl hS
        hp hh N hinit dflt hfx hnil SB svB ysB _ _ ysP hSB (by simpa [Holds2, occupied] using hyB) hSP'
        (holds2_append_unoccupied hyP vs) rfl hos hc'
      have hf0 : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool false := by
        simp only [Term.denote_share, Term.denote, hf, Val.toBool, Bool.false_and]
      refine ⟨(false, [kt.denote M, et.denote M]) :: svN, (false, [kt.denote M, fx.denote M]) :: svX, E,
        ⟨hf0, hden2, hN⟩,
        by simp [hl], ?_, hE, ?_, ⟨hf0, rfl, hX⟩, by simpa [Holds2, occupied] using hhX⟩
      · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact hwN p hp
      · simpa [Holds2, occupied] using hhN
    | true =>
      match ysB, hyB with
      | y :: ysB, ⟨⟨z, hz, hyz⟩, hys⟩ =>
      subst hz
      simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
      have hkc : Smt.Rel M L m.key y (Code.ofSorted m.key kt hkT) := by
        exact (rel_ofSorted _).2 (hxs ▸ hyz)
      have hprev := heqs ▸ prev_eqs m hkT heq hkc prevS svP ysP hSP hyP
      obtain ⟨svN, svX, E, hN, hl, hwN, hE, hhN, hX, hhX⟩ := assemble m hpl (hkT := hkT) heq F rc hon dat tnow ev hdata hnow hev tbl hS
        hp hh N hinit dflt hfx hnil SB svB ysB _ _ (ysP ++ [y]) hSB hys hSP'
        (holds2_append_occupied hyP ⟨z, rfl, hyz⟩) rfl hos hc'
      have hany : (dedupBy (Ty.semWith Dsl.base T m.key).2 (ysP.map (Ty.down _ m.key_isStructureFree))).any
          ((Ty.semWith Dsl.base T m.key).2 (Ty.down _ m.key_isStructureFree y)) = ysP.any fun y' => Ty.deq T m.key y' y := by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨a, ha, hya⟩
          obtain ⟨y', hy', rfl⟩ := List.mem_map.1 ((mem_dedupBy (Ty.beq_isKeyable _ hpl) _ _).1 ha)
          exact ⟨y', hy', by rw [deq_down, beq_symm_isKeyable hpl]; exact hya⟩
        · rintro ⟨y', hy', hd⟩
          refine ⟨_, (mem_dedupBy (Ty.beq_isKeyable _ hpl) _ _).2 (List.mem_map.2 ⟨y', hy', rfl⟩), ?_⟩
          rw [deq_down, beq_symm_isKeyable hpl] at hd; exact hd
      have hsplit : (ysP ++ y :: ysB).map (Ty.down _ m.key_isStructureFree) =
          ((ysP ++ [y]) ++ ysB).map (Ty.down _ m.key_isStructureFree) := by simp
      rw [hsplit, hE, List.map_append, List.map_singleton, dedupBy_append_one (beq_symm_isKeyable hpl), hany]
      have hfirst : (Term.share (.and f (allT (eqs.map .not)))).denote M =
          .bool !(ysP.any fun y' => Ty.deq T m.key y' y) := by
        simp only [Term.denote_share, Term.denote, hf, hprev, Val.toBool, Bool.true_and]
      cases hb : ysP.any fun y' => Ty.deq T m.key y' y with
      | true =>
        have hf0 : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool false := by
          rw [hfirst, hb]; rfl
        refine ⟨(false, [kt.denote M, et.denote M]) :: svN, (false, [kt.denote M, fx.denote M]) :: svX, E,
          ⟨hf0, hden2, hN⟩, by simp [hl], ?_, by simp, ?_, ⟨hf0, rfl, hX⟩, by simpa [Holds2, occupied] using hhX⟩
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hwN p hp
        · simpa [Holds2, occupied] using hhN
      | false =>
        have hk : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree (Ty.down _ m.key_isStructureFree y)) z := by rw [Ty.up_down]; exact hyz
        obtain ⟨et', hsl, hkt, het, -, hfxr⟩ := (react_at m hpl rc hon dat tnow ev hdata hnow hev tbl hS
          hp hh N hinit dflt hfx hnil hf (by simp [hxs]) _ hk hkT heq F ho1).1
          (hc ((⟨Term.share (.and f (allT (eqs.map .not))), kt, et⟩, fx), cj) (by simp))
        simp only [InstanceSlot.mk.injEq, true_and] at hsl
        subst hsl
        have hf1 : (Term.share (.and f (allT (eqs.map .not)))).denote M = .bool true := by
          rw [hfirst, hb]; rfl
        refine ⟨(true, [z, et.denote M]) :: svN, (true, [z, fx.denote M]) :: svX, Ty.down _ m.key_isStructureFree y :: E,
          ⟨hf1, by simp [hkt], hN⟩, by simp [hl], ?_, by simp, ?_,
          ⟨hf1, by simp [hkt], hX⟩, ⟨⟨z, fx.denote M, rfl, hk, hfxr⟩, hhX⟩⟩
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hwN p hp
        · exact ⟨⟨z, et.denote M, rfl, hk, het⟩, hhN⟩
  | [], _ :: _, _, _, _, _, _, _, h, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _, _, _ =>
    h.elim

theorem slotsDen_replicate {ss : List SmtSort} (b : Bool) (ts : SlotItems ss)
    (hb : Term.denote M (.bool b) = .bool b) :
    (j : Nat) → SlotsDen M (List.replicate j (Term.bool b, ts)) (List.replicate j (b, SlotItems.denotes M ts))
  | 0 => trivial
  | j + 1 => ⟨hb, rfl, slotsDen_replicate b ts hb j⟩

theorem react_step (m : MachineV T d e) (hor : m.key.orderable T = true) {rc : ReactCode L m}
    {crc : Term .bool} {hdR : d.termCoded = true} {heR : e.termCoded = true} (hrc : ReactCode.of L hdR heR m = .ok (rc, crc)) (hcrc : Holds M crc) (dat : d.den0 T) (tnow : Int) (ev : e.den0 T)
    {data : Term (L.sort d)} {now : Term .int} {evT : Term (L.sort e)} (hdata : RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (data.denote M))
    (hnow : now.denote M = .int tnow) (hevT : RelV (T := T) L e (Ty.up _ m.event_isStructureFree ev) (evT.denote M))
    (tbl : m.table.den0 T) {x : Term (L.sort m.table)} (htbl : RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) (x.denote M))
    {me : MachineEnv L m} {o : ReactOut L m} {cond : Term .bool} {hdT : d.termCoded = true} {heT : e.termCoded = true}
    (henc : encodeReact L hdT heT m me rc x data now evT = (o, cond))
    (hc : Holds M cond) :
    (∃ tbl', RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl') (o.table.denote M) ∧
      instancesIn m tbl' = (Step.machineStep dat tnow ev m (instancesIn m tbl)).1) ∧
    ∃ svX E, SlotsDen M (o.starts.map StartSlot.slot) svX ∧
      Holds2 (EStart (L := L) m (instancesOf m tbl) dat tnow ev) E svX ∧
      E.Perm (Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ())))) := by
  have hpl := Ty.isKeyable_of_orderable _ hor
  have hkd := m.key_isStructureFree
  obtain ⟨ic, g1, hrc⟩ := bind_ok.1 hrc
  obtain ⟨oc, g2, hrc⟩ := bind_ok.1 hrc
  obtain ⟨xc, g4, hrc⟩ := bind_ok.1 hrc
  cases pure_ok.1 hrc
  obtain ⟨hc1, hc23⟩ := (holds_andT _ _).1 hcrc
  obtain ⟨hc2, hc4⟩ := (holds_andT _ _).1 hc23
  have hfx := entry_codeRel (M := M) m g4 hc4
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
  obtain ⟨hc0, hcs⟩ := (holds_andT _ _).1 hc
  have hnb : me.instances.n ≤ me.table.n := me.hslots
  generalize hrcd' : Code.ofSorted d data hdT = dcd at h6
  have hrcd : Smt.Rel M L d (Ty.up _ m.data_isStructureFree dat) dcd := hrcd' ▸ (rel_ofSorted _).2 hdata
  have hevc : Smt.Rel M L e (Ty.up _ m.event_isStructureFree ev) (Code.ofSorted e evT heT) := (rel_ofSorted _).2 hevT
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
  obtain ⟨svB, ysB, hSB, -, -, hpB, hyB⟩ := bag_view hbag' me.instances.h
  obtain ⟨svB, hSB, hyB⟩ := (knownSlotsAll_agree _ _ _ _ (show bago.denote M = bag.denote M from hOB)).holds2 ⟨svB, hSB, hyB⟩
  have htbl' : Smt.Rel M L (.table m.key m.state) (Ty.up _ m.table_isStructureFree tbl) x := htbl
  obtain ⟨sv, ys, hS, -, -, hp, hh⟩ := table_view htbl' me.table.h
  erw [← instSlotsOf_slot] at hS
  obtain ⟨svN, svX, E, hN, hlN, hwN, hE, hhN, hX, hhX⟩ := assemble m hpl (hkT := me.key) me.checks.keyEq.2
    me.checks.context.1 _ hon dat tnow ev hdata hnow hevc
    tbl hS hp hh me.next (initial_rel m (need_ok.1 h9)) me.stateDefault.term hfx (nil_rel h3') _ svB ysB [] [] [] hSB hyB
    trivial trivial rfl
    (forall2_map_self _ _) (fun o ho => (holds_allT _).1 hcs o.2 (List.mem_map.2 ⟨o, ho, rfl⟩))
  simp only [List.nil_append, List.map_nil] at hE
  rw [show dedupBy (Ty.semWith Dsl.base T m.key).2 [] = [] from rfl, List.nil_append] at hE
  let keys := Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ())))
  let O := keys.map fun k => (Step.reactKey m (instancesOf m tbl) dat tnow ev k).1
  let S := (Step.machineStep dat tnow ev m (instancesIn m tbl)).1
  have hO : S.1 = O := by
    simp [S, Step.machineStep, O, keys, List.map_map, instancesIn, Ty.eqWith_eq]
  have hentries : instEntries m O = keys.map fun k => (k, (Step.reactKey m (instancesOf m tbl) dat tnow ev k).1.state) := by
    simp only [instEntries, O, List.map_map]
    exact List.map_congr_left fun k _ => by simp [Function.comp_apply]
  have hsorted : O.Pairwise fun a b => keyLE m a b = true := by
    have trans : ∀ a b c : m.key.den0 T, (Ty.cmp m.key a b).isLE = true → (Ty.cmp m.key b c).isLE = true →
        (Ty.cmp m.key a c).isLE = true := fun _ _ _ h1 h2 => Std.TransCmp.isLE_trans (cmp := Ty.cmp m.key) h1 h2
    have total : ∀ a b : m.key.den0 T, ((Ty.cmp m.key a b).isLE || (Ty.cmp m.key b a).isLE) = true := by
      intro a b
      rw [Std.OrientedCmp.eq_swap (cmp := Ty.cmp m.key) (a := a) (b := b)]
      cases Ty.cmp m.key b a <;> rfl
    have := List.pairwise_mergeSort trans total (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ())))
    simp only [O, List.pairwise_map, keyLE, Step.reactKey_fst_key]
    exact this
  have hb : (ysB.map (Ty.down _ hkd)).Perm (m.instances.fn (dat, ())) := by
    have := hpB.map (Ty.down _ hkd)
    rw [Ty.up_bag _ hbagT hkd] at this
    erw [map_down_up m.key hkd] at this
    exact this
  have hEp : E.Perm keys := by
    rw [← hE]
    exact (dedupBy_perm (Ty.beq_isKeyable _ hpl) hb).trans
      (List.mergeSort_perm _ (fun a b => (Ty.cmp m.key a b).isLE)).symm
  refine ⟨⟨m.tableOf S, ?_, instancesOf_entries m S (hO ▸ hsorted)⟩, svX, E,
    by simpa [List.map_map, Function.comp_def, StartSlot.slot] using hX, hhX, hEp⟩
  obtain ⟨hf1, m1, hft1⟩ := collD_ok me.table.h
  have hpad := slotsDen_replicate (M := M) (ss := [L.sort m.key, L.sort m.state]) false
    (me.keyDefault.term, me.stateDefault.term, ()) rfl
    (me.table.n - me.instances.n)
  have hlS : (knownSlotsAll (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] bago).length = me.instances.n := by
    simp [knownSlotsAll]
  refine (RelWith_table (k := m.key) (w := m.state) L).2 ⟨me.table.d, me.table.n, me.table.dt,
    svN ++ List.replicate (me.table.n - me.instances.n) (false, [me.keyDefault.term.denote M, me.stateDefault.term.denote M]),
    Layout.coll?_of hf1 hft1, ?_,
    (by rw [← collD_dtOf me.table.h]; dsimp only; refine slotsTerm_den _ me.table.dt ?_; rw [List.map_append, List.map_replicate]; exact slotsDen_append hN hpad), ?_,
    E.map (entryUp m (instancesOf m tbl) dat tnow ev), ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, hlN, hlS]; omega
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hwN p hp
    · obtain ⟨-, rfl⟩ := List.mem_replicate.1 hp; rfl
  ·
    have hup : (Ty.up (T := T) _ m.table_isStructureFree (m.tableOf S)).1 =
        (instEntries m S.1).map fun p => (Ty.up (T := T) _ hkd p.1, Ty.up _ m.state_isStructureFree p.2) :=
      Ty.up_table (T := T) m.key m.state m.table_isStructureFree hkd m.state_isStructureFree (m.tableOf S)
    rw [hup, hO, hentries, List.map_map]
    exact hEp.map _
  · have hocc : occupied (svN ++ List.replicate (me.table.n - me.instances.n)
        (false, [me.keyDefault.term.denote M, me.stateDefault.term.denote M])) = occupied svN := by
      simp [occupied, List.filterMap_append]
    unfold Holds2; rw [hocc]; exact hhN

end

end Tazuna.Smt
