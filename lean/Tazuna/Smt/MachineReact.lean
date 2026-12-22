import Tazuna.Smt.MachineInvariants

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {M : SolverModel} {d e : Ty} {m : MachineV T d e} {t : TermTable}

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

theorem any_find? {α : Type} (p : α → Bool) (l : List α) : l.any p = (l.find? p).isSome := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.find?_isSome]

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

/-- A machine's timer context at an instance. -/
def timerContextT (F : Found L (Ty.timerContext d m.key m.state)) {t : TermTable} (key : TmIn t (L.sort m.key))
    (state : TmIn t (L.sort m.state)) (data : TmIn t (L.sort d)) :
    Grown t (TmIn · (L.sort (Ty.timerContext d m.key m.state))) :=
  (G.ctor F.d 0 (.cons data <| .cons key <| .cons state .nil)).bind fun _ c => .pure (F.termIn c)

theorem timerContextT_keeps (F : Found L (Ty.timerContext d m.key m.state)) {t : TermTable}
    (key : TmIn t (L.sort m.key)) (state : TmIn t (L.sort m.state)) (data : TmIn t (L.sort d)) :
    (timerContextT F key state data).Keeps fun X cx => ∀ M dat k0 e0,
      RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M key.id) →
      RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) (X.den M state.id) →
      RelV (T := T) L _ (Ty.up _ m.tctx_isStructureFree (.inl (dat, k0, e0, ()))) (X.den M cx.id) := by
  unfold timerContextT
  refine Grown.Keeps.bind (found_ctor_keeps (T := T) F ⟨0, by simp⟩ _) fun _ c hc X hX M dat k0 e0 hd hk he => ?_
  rw [up_tctx m]
  exact hc X hX M _ ⟨_, _, rfl, hd, _, _, rfl, hk, _, _, rfl, he, rfl⟩

theorem slotsDen_replicate {X : TermTable} {ss : List SmtSort} (b : Bool) {f : Tm .bool} (ts : SlotItems ss)
    (hb : X.den M f.id = .bool b) :
    (j : Nat) → SlotsDen X M (List.replicate j (f, ts)) (List.replicate j (b, ts.dens X M))
  | 0 => trivial
  | j + 1 => ⟨hb, rfl, slotsDen_replicate b ts hb j⟩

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

def keyFits (S : Ty → Nat) (m : MachineV T d e) (insts : List (Step.Instance m)) (dat : d.den0 T) (tnow : Int)
    (ev : e.den0 T) (k : m.key.den0 T) : Prop :=
  match insts.find? ((Ty.semWith Dsl.base T m.key).2 k ·.key) with
  | some i => m.on.appFits S (.inl (dat, i.key, i.state, tnow, ()), ev, ()) ∧
    match m.on.fn (.inl (dat, i.key, i.state, tnow, ()), ev, ()) with
    | .inr (.inl (s, ())) => m.entry.appFits S (.inl (dat, k, s, tnow, ()), ())
    | _ => True
  | none => m.entry.appFits S (.inl (dat, k, m.initial, tnow, ()), ())

theorem dedupBy_append_one {α : Type} {eq : α → α → Bool} (hsymm : ∀ a b, eq a b = eq b a) (xs : List α) (x : α) :
    dedupBy eq (xs ++ [x]) = if (dedupBy eq xs).any (eq x) then dedupBy eq xs else dedupBy eq xs ++ [x] := by
  have e : (fun k' => eq x k' || eq k' x) = eq x := funext fun k' => by rw [hsymm k' x, Bool.or_self]
  simp only [dedupBy, List.foldl_append, List.foldl_cons, List.foldl_nil, dedupStep, e]
  split <;> rename_i h <;> simp [h]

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

/-- Whether an instance of `So` has the key `key`, and its state, `dflt` where none has. -/
def instanceAt (eq : EqIn (L.sort m.key) t) (So : InstsIn L m t) (dflt : TmIn t (L.sort m.state))
    (key : TmIn t (L.sort m.key)) : Grown t fun u => TmIn u .bool × TmIn u (L.sort m.state) :=
  (G.keyQs eq (slotsBy So) key).bind fun h1 qs =>
  (G.anyBothT (slotsBy (So.lift h1)) qs).bind fun h2 found =>
  (G.pickT (ss := [L.sort m.key, L.sort m.state]) G.secondT (dflt.lift (h1.trans h2)) (So.val.map InstanceSlot.slot)
    (So.valid.le (h1.trans h2)) qs.val (Stays.le (V := AllIn (@Tm.Valid .bool)) qs.valid h2)).bind fun h3 old =>
  .pure (found.lift h3, old)

theorem instanceAt_keeps {eq : EqIn (L.sort m.key) t} (heq : ∀ M, EqMeans (T := T) M L m.key eq.val)
    (hpl : m.key.isKeyable T = true) (So : InstsIn L m t) (dflt : TmIn t (L.sort m.state))
    (key : TmIn t (L.sort m.key)) : (instanceAt eq So dflt key).Keeps fun X r => ∀ M (tbl : m.table.den0 T) sv ys k,
      SlotsDen X M (So.val.map InstanceSlot.slot) sv → ys.Perm (Ty.up _ m.table_isStructureFree tbl).1 →
      Holds2 (ETab L m.key m.state) ys sv → RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (X.den M key.id) →
      X.den M r.1.id = .bool ((instancesOf m tbl).find? fun i => (Ty.semWith Dsl.base T m.key).2 k i.key).isSome ∧
      ∀ i, (instancesOf m tbl).find? (fun i => (Ty.semWith Dsl.base T m.key).2 k i.key) = some i →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree i.state) (X.den M r.2.id) := by
  have hE : ∀ (y : m.key.den T × m.state.den T) vs, ETab L m.key m.state y vs →
      ∃ z rest, vs = z :: rest ∧ RelV L m.key y.1 z := fun _ _ ⟨z, _, h, hk, _⟩ => ⟨z, _, h, hk⟩
  refine .bind (Q' := fun {u} X (qs : TmsIn .bool u) => ∀ M (k : m.key.den T) sv ys, RelV L m.key k (X.den M key.id) →
      SlotsDen X M (So.val.map InstanceSlot.slot) sv → Holds2 (ETab L m.key m.state) ys sv → Aligned X M
        (ETab L m.key m.state) (fun y => Ty.deq T m.key y.1 k) (So.val.map InstanceSlot.slot) qs.val sv ys)
      (fun X hX M => G.keyQs_keeps (heq M) (slotsBy So) key Prod.fst hE X hX) fun h1 qs hqs =>
    .bind (G.anyBothT_keeps _ _) fun h2 found hf => .bind (Q' := fun {u} X (old : TmIn u (L.sort m.state)) => ∀ M (k : m.key.den T) sv ys,
      Aligned X M (ETab L m.key m.state) (fun y => Ty.deq T m.key y.1 k) (So.val.map InstanceSlot.slot) qs.val sv ys →
      ∀ y, ys.find? (fun y => Ty.deq T m.key y.1 k) = some y → RelV L m.state y.2 (X.den M old.id))
      (fun X hX M k => G.pickT_keeps (M := M) (E := ETab L m.key m.state) (P := fun y => Ty.deq T m.key y.1 k)
        (V := fun y v => RelV L m.state y.2 v) (fun _ sl _ y ⟨_, _, h, _, hv⟩ => by
          obtain ⟨f, a, b, ⟨⟩⟩ := sl
          simp only [SlotItems.dens, List.cons.injEq] at h
          exact h.2.1 ▸ hv) _ _ _ _ _ X hX) fun h3 old ho X hX M tbl sv ys k hS hp hy hk => ?_
  have hA := hqs X (h2.trans (h3.trans hX)) M _ sv ys hk hS hy
  refine ⟨?_, fun i hi => ho X hX M _ sv ys hA _ (by rw [lookup_eq m hpl tbl hp, hi]; rfl)⟩
  refine (hf X (h3.trans hX) M sv ys hA).trans ?_
  rw [any_find?, lookup_eq m hpl tbl hp k,
    Option.isSome_map]

/-- What `reactAt` claims for one bag slot `p` and its output `o` in one model. -/
def SlotReacts (X : TermTable) (M : SolverModel) (m : MachineV T d e) (tbl : m.table.den0 T) (dat : d.den0 T)
    (tnow : Int) (ev : e.den0 T) (p : Slot [L.sort m.key] × Tm .bool)
    (o : (InstanceSlot L m × Tm (L.sort (.list (.dsl .request [e])))) × Tm .bool) : Prop :=
  o.1.1.flag = p.2 ∧ o.1.1.key = p.1.2.1 ∧ (X.den M p.1.1.id = .bool false → X.Holds M o.2) ∧
    ∀ k, X.den M p.1.1.id = .bool true → RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (X.den M p.1.2.1.id) →
      (X.Holds M o.2 ↔ keyFits L.count m (instancesOf m tbl) dat tnow ev k) ∧
      (X.Holds M o.2 → RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree
          (Step.reactKey m (instancesOf m tbl) dat tnow ev k).1.state) (X.den M o.1.1.entry.id) ∧
        RelV L (.list (.dsl .request [e])) (startedOf m (instancesOf m tbl) dat tnow ev k) (X.den M o.1.2.id))

/-- What `reactAt` gives of a key: its slot, the requests its entry starts, and its condition, in one table. -/
abbrev ReactedIn (L : Layout) (m : MachineV T d e) (t : TermTable) :=
  In (BothIn (BothIn (SlotOf (InstanceSlot.slot (L := L) (m := m))) (@Tm.Valid (L.sort (.list (.dsl .request [e])))))
    (@Tm.Valid .bool)) t

/-- One reacting key's slot: the key's instance, if any, handles the event; the state it is in or enters, and the
requests its entry starts where it enters one. -/
def reactAt (eq : EqIn (L.sort m.key) t) {X0 : TermTable} {rc : ReactCode L m} (hrc : rc.Ok X0) (h0 : X0.Le t)
    (F : Found L (Ty.machineContext d m.key m.state)) (N : Found L (Ty.next m.state)) (So : InstsIn L m t)
    (init dflt : TmIn t (L.sort m.state)) (nilT : TmIn t (L.sort (.list (.dsl .request [e])))) (data : TmIn t (L.sort d))
    (now : TmIn t .int) (ev : TmIn t (L.sort e)) (f first : TmIn t .bool) (key : TmIn t (L.sort m.key)) :
    Grown t (ReactedIn L m) :=
  (instanceAt eq So dflt key).bind fun h1 r =>
  (instContextT F (key.lift h1) r.2 (data.lift h1) (now.lift h1)).bind fun h2 cx =>
  (HandlerDef.callOpenIn hrc.2.1 (h0.trans (h1.trans h2)) ⟨(cx.tm, ev.tm, ()), cx.valid, ev.valid.le (h1.trans h2), trivial⟩).bind fun h3 o =>
  (G.caseK (s := L.sort m.state) N.d 1 0 (N.viewIn o.1)).bind fun h4 g =>
  have l4 := h2.trans (h3.trans h4)
  (G.ite g.1 g.2 (r.2.lift l4)).bind fun h5 a =>
  (G.ite (r.1.lift (l4.trans h5)) a (init.lift (h1.trans (l4.trans h5)))).bind fun h6 st =>
  (G.not (r.1.lift (l4.trans (h5.trans h6)))).bind fun h7 nf =>
  (G.or nf (g.1.lift (h5.trans (h6.trans h7)))).bind fun h8 entered =>
  have l8 := h1.trans (l4.trans (h5.trans (h6.trans (h7.trans h8))))
  (instContextT F (key.lift l8) (st.lift (h7.trans h8)) (data.lift l8) (now.lift l8)).bind fun h9 cx2 =>
  (HandlerDef.callOpenIn hrc.2.2 (h0.trans (l8.trans h9)) ⟨(cx2.tm, ()), cx2.valid, trivial⟩).bind fun h10 x =>
  (G.lit true).bind fun h11 tt =>
  have l11 := h9.trans (h10.trans h11)
  (G.ite (entered.lift l11) (x.1.lift h11) (nilT.lift (l8.trans l11))).bind fun h12 rs =>
  have l12 := h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (l11.trans h12)))))
  (G.ite (r.1.lift (h2.trans (h3.trans l12))) (o.2.lift l12) (tt.lift h12)).bind fun h13 b1 =>
  (G.ite (entered.lift (l11.trans (h12.trans h13))) (x.2.lift (h11.trans (h12.trans h13))) (tt.lift (h12.trans h13))).bind
    fun h14 b2 =>
  (G.andT (b1.lift h14) b2).bind fun h15 b =>
  have l15 := h12.trans (h13.trans (h14.trans h15))
  (G.ite (f.lift (l8.trans (l11.trans l15))) b (tt.lift l15)).bind fun h16 c =>
  .pure ⟨((⟨first.tm, key.tm, st.tm⟩, rs.tm), c.tm),
    ⟨⟨first.valid.le (l8.trans (l11.trans (l15.trans h16))), key.valid.le (l8.trans (l11.trans (l15.trans h16))),
      st.valid.le (h7.trans (h8.trans (l11.trans (l15.trans h16)))), trivial⟩,
      rs.valid.le (h13.trans (h14.trans (h15.trans h16)))⟩, c.valid⟩

/-- One reacting key's slot: its instance is the key's after the event and its started requests are the entry's,
where the slot's condition holds; that condition is exact for the key's fittings (a free slot's holds). -/
theorem reactAt_keeps {eq : EqIn (L.sort m.key) t} (heq : ∀ M, EqMeans (T := T) M L m.key eq.val)
    (hpl : m.key.isKeyable T = true) {X0 : TermTable} {rc : ReactCode L m} (hrc : rc.Ok X0) (h0 : X0.Le t)
    (F : Found L (Ty.machineContext d m.key m.state)) (N : Found L (Ty.next m.state)) (So : InstsIn L m t)
    (init dflt : TmIn t (L.sort m.state)) (nilT : TmIn t (L.sort (.list (.dsl .request [e])))) (data : TmIn t (L.sort d))
    (now : TmIn t .int) (ev : TmIn t (L.sort e)) (f first : TmIn t .bool) (key : TmIn t (L.sort m.key)) :
    (reactAt eq hrc h0 F N So init dflt nilT data now ev f first key).Keeps fun X r =>
      ∀ M, (m.on.toClosure.fits L.count).1 → (m.entry.toClosure.fits L.count).1 →
      ∀ (dat : d.den0 T) (tnow : Int) (evv : e.den0 T) (tbl : m.table.den0 T) sv ys,
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L e (Ty.up _ m.event_isStructureFree evv) (X.den M ev.id) →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (X.den M init.id) →
        RelV (T := T) L (.list (.dsl .request [e])) [] (X.den M nilT.id) →
        SlotsDen X M (So.val.map InstanceSlot.slot) sv → ys.Perm (Ty.up _ m.table_isStructureFree tbl).1 →
        Holds2 (ETab L m.key m.state) ys sv → SlotReacts X M m tbl dat tnow evv ((f.tm, key.tm, ()), first.tm) r.val := by
  unfold reactAt
  refine .bind (instanceAt_keeps heq hpl So dflt key) fun h1 r hr => ?_
  refine .bind (instContextT_keeps F _ _ _ _) fun h2 cx hcx => ?_
  refine .bind (HandlerDef.callOpenIn_keeps hrc.2.1 m.next_isStructureFree _ _) fun h3 oc hoc => ?_
  refine .bind (G.caseK_keeps _) fun h4 gn hgn => ?_
  refine .bind (G.ite_keeps _ _ _) fun h5 a1 ha1 => ?_
  refine .bind (G.ite_keeps _ _ _) fun h6 stt hstt => ?_
  refine .bind (G.not_keeps _) fun h7 nf hnf => ?_
  refine .bind (G.or_keeps _ _) fun h8 ent hent => ?_
  refine .bind (instContextT_keeps F _ _ _ _) fun h9 cx2 hcx2 => ?_
  refine .bind (HandlerDef.callOpenIn_apply hrc.2.2 _ _) fun h10 xc hxc => ?_
  refine .bind (G.lit_keeps true) fun h11 t ht => ?_
  refine .bind (G.ite_keeps _ _ _) fun h12 fx hfx => ?_
  refine .bind (G.ite_keeps _ _ _) fun h13 b1 hb1 => ?_
  refine .bind (G.ite_keeps _ _ _) fun h14 b2 hb2 => ?_
  refine .bind (G.andT_holds _ _) fun h15 b hb => ?_
  refine .bind (G.ite_keeps _ _ _) fun h16 cj hcj X hX => ?_
  rename TmIn _ (L.sort e) => evT
  intro M hon hen dat tnow ev tbl sv ys hdat hnw hevr hini hnl hSd hp hy
  have l15 := h16.trans hX
  have l14 := h15.trans l15
  have l13 := h14.trans l14
  have l12 := h13.trans l13
  have l11 := h12.trans l12
  have l10 := h11.trans l11
  have l9 := h10.trans l10
  have l8 := h9.trans l9
  have l7 := h8.trans l8
  have l6 := h7.trans l7
  have l5 := h6.trans l6
  have l4 := h5.trans l5
  have l3 := h4.trans l4
  have l2 := h3.trans l3
  have l1 := h2.trans l2
  have htX : X.den M t.id = .bool true := ht X l11 M
  refine ⟨rfl, rfl, fun hf0 => ?_, fun k hf1 hk => ?_⟩
  · have hc := hcj X hX M
    rw [TmIn.lift_id, show X.den M f.id = _ from hf0] at hc
    show (X.den M cj.id).toBool = true
    simp only [hc, TmIn.lift_id, htX, Val.toBool]; rfl
  obtain ⟨hfd, hold⟩ := hr X l1 M tbl sv ys k hSd hp hy hk
  have hon' := fun e0 hold' => hoc X l3 M ((hrc.2.1.2 M).1.2 hon) (.inl (dat, k, e0, tnow, ()), ev, ())
    ⟨_, _, rfl, relV_up _ _ _ _ (hcx X l2 M dat k e0 tnow hdat hk hold' hnw), _, _, rfl, relV_up _ _ _ _ hevr, rfl⟩
  have hen' := fun e0 hs' => hxc X l10 M ((hrc.2.2.2 M).1.2 hen) (.inl (dat, k, e0, tnow, ()), ())
    ⟨_, _, rfl, relV_up _ _ _ _ (hcx2 X l9 M dat k e0 tnow hdat hk hs' hnw), rfl⟩
  have hK := hgn X l4 M
  have ha1X : X.den M a1.id = if (X.den M gn.1.id).toBool then X.den M gn.2.id else X.den M r.2.id := ha1 X l5 M
  have hstX : X.den M stt.id = if (X.den M r.1.id).toBool then X.den M a1.id else X.den M init.id := hstt X l6 M
  have hnfX : X.den M nf.id = .bool !(X.den M r.1.id).toBool := hnf X l7 M
  have hentX : X.den M ent.id = .bool ((X.den M nf.id).toBool || (X.den M gn.1.id).toBool) := hent X l8 M
  have hfxX : X.den M fx.id = if (X.den M ent.id).toBool then X.den M xc.1.id else X.den M nilT.id := hfx X l12 M
  have hb1X : X.den M b1.id = if (X.den M r.1.id).toBool then X.den M oc.2.id else X.den M t.id := hb1 X l13 M
  have hb2X : X.den M b2.id = if (X.den M ent.id).toBool then X.den M xc.2.id else X.den M t.id := hb2 X l14 M
  have hcjX : X.den M cj.id = if (X.den M f.id).toBool then X.den M b.id else X.den M t.id := hcj X hX M
  have hcjH : X.Holds M cj.tm ↔ X.Holds M b1.tm ∧ X.Holds M b2.tm := by
    have := hb X l15 M
    rw [TmIn.lift_tm] at this
    rw [← this]
    show (X.den M cj.id).toBool = true ↔ _
    simp only [hcjX, show X.den M f.id = _ from hf1, Val.toBool, ite_true]; rfl
  show (X.Holds M cj.tm ↔ _) ∧ (X.Holds M cj.tm → RelV L m.state _ (X.den M stt.id) ∧ RelV L _ _ (X.den M fx.id))
  rw [hcjH]
  have hoR := fun e0 hold' (hc1 : X.Holds M oc.2.tm) => (hon' e0 hold').2 hc1
  unfold keyFits
  cases hfind : (instancesOf m tbl).find? (fun i => (Ty.semWith Dsl.base T m.key).2 k i.key) with
  | none =>
    rw [hfind] at hfd
    have hreact : Step.reactKey m (instancesOf m tbl) dat tnow ev k = Step.enter m dat tnow k m.initial := by
      unfold Step.reactKey; rw [Ty.eqWith_eq, hfind]
    have hstarted : startedOf m (instancesOf m tbl) dat tnow ev k =
        m.entry.apply (.inl (dat, k, m.initial, tnow, ()), ()) := by
      unfold startedOf; rw [hfind]
    rw [hreact, hstarted]
    have hst : X.den M stt.id = X.den M init.id := by
      rw [hstX, hfd]; rfl
    have hentT : X.den M ent.id = .bool true := by
      rw [hentX, hnfX, hfd]; rfl
    have e1 : X.Holds M b1.tm := by
      simp only [TermTable.Holds, TmIn.tm, hb1X, hfd, Option.isSome_none, htX, Val.toBool]; rfl
    have e2 : X.Holds M b2.tm ↔ X.Holds M xc.2.tm := by
      simp only [TermTable.Holds, TmIn.tm, hb2X, hentT, Val.toBool, ite_true]
    obtain ⟨f2, r2⟩ := hen' m.initial (by show RelV L m.state _ (X.den M stt.id); rw [hst]; exact hini)
    refine ⟨⟨fun h => f2.1 (e2.1 h.2), fun h => ⟨e1, e2.2 (f2.2 h)⟩⟩, fun h => ⟨?_, ?_⟩⟩
    · show RelV L m.state _ (X.den M stt.id)
      rw [hst]; exact hini
    · show RelV L _ _ (X.den M fx.id)
      rw [hfxX, hentT]
      exact r2 (e2.1 h.2)
  | some i =>
    rw [hfind] at hfd
    have hki : i.key = k := by
      have := List.find?_some hfind
      exact ((Ty.beq_isKeyable _ hpl _ _).1 this).symm
    subst hki
    have hold' := hold i hfind
    obtain ⟨f1, -⟩ := hon' i.state hold'
    have e1 : X.Holds M b1.tm ↔ X.Holds M oc.2.tm := by
      simp only [TermTable.Holds, TmIn.tm, hb1X, hfd, Option.isSome_some, Val.toBool, ite_true]
    unfold Step.reactKey startedOf
    rw [Ty.eqWith_eq, hfind, e1]
    simp only
    cases hon2 : m.on.fn (.inl (dat, i.key, i.state, tnow, ()), ev, ()) with
    | inl u =>
      have hst : ∀ hc1 : X.Holds M oc.2.tm, X.den M ent.id = .bool false ∧ X.den M stt.id = X.den M r.2.id := fun hc1 => by
        have h := hoR i.state hold' hc1; rw [hon2] at h
        have ho0 : X.den M oc.1.id = .ctor N.d 0 [] := next_rel m N.h _ _ h
        have hg : X.den M gn.1.id = .bool false := hK.1.trans (by rw [show X.den M (N.viewIn oc.1).tm.id = _ from ho0]; simp [Val.is])
        refine ⟨by rw [hentX, hnfX, hfd, hg]; rfl, by rw [hstX, hfd, ha1X, hg]; rfl⟩
      have e2 : ∀ hc1 : X.Holds M oc.2.tm, X.Holds M b2.tm := fun hc1 => by
        simp only [TermTable.Holds, TmIn.tm, hb2X, (hst hc1).1, htX, Val.toBool]; rfl
      refine ⟨⟨fun h => ⟨f1.1 h.1, trivial⟩, fun h => ⟨f1.2 h.1, e2 (f1.2 h.1)⟩⟩, fun h => ⟨?_, ?_⟩⟩
      · show RelV L m.state _ (X.den M stt.id)
        rw [(hst h.1).2]; exact hold'
      · show RelV L _ _ (X.den M fx.id)
        rw [hfxX, (hst h.1).1]; exact hnl
    | inr x' =>
      match x' with
      | .inl (s', ()) =>
        have hst : ∀ hc1 : X.Holds M oc.2.tm, X.den M ent.id = .bool true ∧
            RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree s') (X.den M stt.id) := fun hc1 => by
          have h := hoR i.state hold' hc1; rw [hon2] at h
          obtain ⟨v, hv, hvr⟩ := next_rel m N.h _ _ h
          replace hv : X.den M oc.1.id = .ctor N.d 1 [v] := hv
          have hg : X.den M gn.1.id = .bool true := hK.1.trans (by rw [show X.den M (N.viewIn oc.1).tm.id = _ from hv]; simp [Val.is])
          refine ⟨by rw [hentX, hnfX, hfd, hg]; rfl, ?_⟩
          rw [hstX, hfd, ha1X, hg]
          simp only [Val.toBool, ite_true]
          rw [show X.den M gn.2.id = _ from hK.2 hg, show X.den M (N.viewIn oc.1).tm.id = _ from hv]
          simpa [SolverModel.sel] using hvr
        have e2 : ∀ hc1 : X.Holds M oc.2.tm, X.Holds M b2.tm ↔ X.Holds M xc.2.tm := fun hc1 => by
          simp only [TermTable.Holds, TmIn.tm, hb2X, (hst hc1).1, Val.toBool, ite_true]
        refine ⟨⟨fun h => ⟨f1.1 h.1, ((hen' s' (hst h.1).2).1).1 ((e2 h.1).1 h.2)⟩,
          fun h => ⟨f1.2 h.1, (e2 (f1.2 h.1)).2 (((hen' s' (hst (f1.2 h.1)).2).1).2 h.2)⟩⟩, fun h => ⟨?_, ?_⟩⟩
        · exact (hst h.1).2
        · show RelV L _ _ (X.den M fx.id)
          rw [hfxX, (hst h.1).1]
          exact (hen' s' (hst h.1).2).2 ((e2 h.1).1 h.2)
      | .inr y => nomatch y


/-- What `firstSlots` built from `prev` over `S` means: each slot's first flag is its flag and that no occupied slot
before it (in `prev`, then in `S`) holds its key. -/
def FirstsOk (X : TermTable) (M : SolverModel) (k : Ty) :
    List (Slot [L.sort k]) → List (Slot [L.sort k]) → List (Tm .bool) → Prop
  | _, [], [] => True
  | prev, (f, x, ()) :: rest, a :: fs => (X.den M f.id = .bool false → X.den M a.id = .bool false) ∧
    (∀ svP (ysP : List (k.den T)) key, SlotsDen X M prev svP →
      Holds2 (EBag L k) ysP svP → RelV L k key (X.den M x.id) →
      X.den M a.id = .bool ((X.den M f.id).toBool && !(ysP.any fun y => Ty.deq T k y key))) ∧
    FirstsOk X M k (prev ++ [(f, x, ())]) rest fs
  | _, _, _ => False

/-- One `prevEqs` entry: `false` at a free slot, and at any slot the slot's flag and the equality of its key with
`x`'s. -/
def PrevEq (X : TermTable) (M : SolverModel) {k : Ty} (x : Tm (L.sort k)) (sl : Slot [L.sort k]) (q : Tm .bool) : Prop :=
  (X.den M sl.1.id = .bool false → X.den M q.id = .bool false) ∧ ∀ (y key : k.den T), RelV L k y (X.den M sl.2.1.id) →
    RelV L k key (X.den M x.id) → X.den M q.id = .bool ((X.den M sl.1.id).toBool && Ty.deq T k y key)

/-- For each slot of `prev`, whether it is occupied by `x`. -/
def prevEqs {s : SmtSort} (eq : EqIn s t) (prev : SlotsIn t [s]) (x : TmIn t s) : Grown t (TmsIn .bool) :=
  G.mapT TmIn.plain prev.val fun h sl hsl =>
    have hv := Stays.le (V := SlotOf fun sl : Slot [s] => sl) (prev.valid sl hsl) h
    ((eq.lift h).app (G.firstT sl hv, x.lift h)).bind fun h1 q => G.and ⟨sl.1.id, hv.1.le h1⟩ q

theorem prevEqs_keeps {k : Ty} {eq : EqIn (L.sort k) t} (heq : ∀ M, EqMeans (T := T) M L k eq.val)
    (prev : SlotsIn t [L.sort k]) (x : TmIn t (L.sort k)) :
    (prevEqs eq prev x).Keeps fun X qs => ∀ M, Forall2 (PrevEq (T := T) X M x.tm) prev.val qs.val :=
  (G.mapT_keeps (R := fun (sl : Slot [L.sort k]) X q => ∀ M, PrevEq (T := T) X M x.tm sl q) _ _ fun sl hsl _ h =>
    .bind (Q' := fun {u} X (q : TmIn u .bool) => ∀ M (y z : k.den T), RelV L k y (X.den M sl.2.1.id) →
      RelV L k z (X.den M x.id) → X.den M q.id = .bool (Ty.deq T k y z)) (fun X hX M => heq M _ _ _ X hX) fun h1 q hq =>
    (G.and_keeps _ _).mono fun X hX ha M => by
      have ha : X.den M _ = .bool ((X.den M sl.1.id).toBool && (X.den M q.id).toBool) := ha M
      exact ⟨fun hf0 => ha.trans (by rw [hf0]; rfl), fun y z hy hz => ha.trans (by
        rw [hq X ((Grown.le _).trans hX) M y z hy hz]; rfl)⟩).mono fun X _ h M => forall2_imp (fun _ _ h => h M) h

theorem prev_nots {X : TermTable} {k : Ty} {x : Tm (L.sort k)} (key : k.den T)
    (hk : RelV L k key (X.den M x.id)) :
    {prev : List (Slot [L.sort k])} → {qs ns : List (Tm .bool)} → {svP : List (Bool × List Val)} → {ys : List (k.den T)} →
    Forall2 (PrevEq (T := T) X M x) prev qs → Forall2 (fun q n => X.den M n.id = .bool !(X.den M q.id).toBool) qs ns →
    SlotsDen X M prev svP → Holds2 (EBag L k) ys svP →
    ((∀ n ∈ ns, X.Holds M n) ↔ (ys.any fun y => Ty.deq T k y key) = false)
  | [], [], [], [], ys, _, _, _, hy => by
    cases ys with
    | nil => simp
    | cons _ _ => exact hy.elim
  | (f, x', ()) :: prev, q :: qs, n :: ns, (b, vs) :: svP, ys, ⟨hq, hqs⟩, ⟨hn, hns⟩, ⟨hf, hxs, hS⟩, hy => by
    simp only [List.mem_cons, forall_eq_or_imp]
    cases b with
    | false =>
      rw [prev_nots key hk hqs hns hS (by simpa [Holds2, occupied] using hy)]
      have : X.Holds M n := by simp only [TermTable.Holds, hn, hq.1 hf]; rfl
      exact and_iff_right this
    | true =>
      match ys, hy with
      | y :: ys, ⟨⟨z, hz, hyz⟩, hys⟩ =>
        subst hz
        simp only [SlotItems.dens, List.cons.injEq, and_true] at hxs
        rw [prev_nots key hk hqs hns hS hys, List.any_cons]
        have hqv := hq.2 y key (hxs ▸ hyz) hk
        simp only [TermTable.Holds, hn, hqv, hf, Val.toBool, Bool.true_and]
        cases Ty.deq T k y key <;> simp
  | [], _ :: _, _, _, _, h, _, _, _ | _ :: _, [], _, _, _, h, _, _, _ => h.elim
  | [], [], _ :: _, _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, h, _, _ => h.elim
  | [], [], [], _ :: _, _, _, _, h, _ | (_, _, ()) :: _, _ :: _, _ :: _, [], _, _, _, h, _ => h.elim

/-- Of each slot of `S`, whether it is occupied and no occupied slot before it, in `prev` or `S`, has its key. -/
def firstSlots {s : SmtSort} : {t : TermTable} → EqIn s t → (prev : List (Slot [s])) → SlotsValid t prev →
    (S : List (Slot [s])) → SlotsValid t S → Grown t (TmsIn .bool)
  | _, _, _, _, [], _ => .pure ⟨[], fun _ h => nomatch h⟩
  | _, eq, prev, hp, sl :: rest, hS =>
    have hv := (slotsValid_cons.1 hS).1
    (prevEqs eq ⟨prev, hp⟩ ⟨sl.2.1.id, hv.2.1⟩).bind fun h1 qs =>
    (G.mapT TmIn.plain qs.val fun h q hq => G.not ⟨q.id, (qs.valid q hq).le h⟩).bind fun h2 ns =>
    (G.allT ns.val ns.valid).bind fun h3 all =>
    (G.and ⟨sl.1.id, hv.1.le (h1.trans (h2.trans h3))⟩ all).bind fun h4 a =>
    have l4 := h1.trans (h2.trans (h3.trans h4))
    (firstSlots (eq.lift l4) (prev ++ [sl])
      (slotsValid_append.2 ⟨hp.le l4, slotsValid_cons.2 ⟨⟨hv.1.le l4, hv.2.le l4⟩, fun _ h => nomatch h⟩⟩) rest
      ((slotsValid_cons.1 hS).2.le l4)).bind fun h5 fs =>
    .pure ⟨a.tm :: fs.val, List.forall_mem_cons.2 ⟨a.valid.le h5, fs.valid⟩⟩

theorem firstSlots_keeps {k : Ty} : {t : TermTable} → {eq : EqIn (L.sort k) t} →
    (∀ M, EqMeans (T := T) M L k eq.val) → {prev : List (Slot [L.sort k])} → (hp : SlotsValid t prev) →
    (S : List (Slot [L.sort k])) → (hS : SlotsValid t S) →
    (firstSlots eq prev hp S hS).Keeps fun X fs => fs.val.length = S.length ∧ ∀ M, FirstsOk (T := T) X M k prev S fs.val
  | _, _, _, _, _, [], _ => by rw [firstSlots]; exact fun _ _ => ⟨rfl, fun _ => trivial⟩
  | _, eq, heq, prev, hp, (f, x, ()) :: rest, hS => by
    rw [firstSlots]
    refine .bind (prevEqs_keeps heq _ _) fun h1 qs hqs => ?_
    refine .bind (G.mapT_keeps (R := fun (q : Tm .bool) X n => ∀ M, X.den M n.id = .bool !(X.den M q.id).toBool) _ _
      fun q _ _ _ => G.not_keeps _) fun h2 ns hns => ?_
    refine .bind (G.allT_holds _ _) fun h3 all hall => ?_
    refine .bind (G.and_keeps _ _) fun h4 a ha => ?_
    refine .bind (Q' := fun {u} X (fs : TmsIn .bool u) => fs.val.length = rest.length ∧ ∀ M,
      FirstsOk (T := T) X M k (prev ++ [(f, x, ())]) rest fs.val) (by exact firstSlots_keeps (eq := In.lift eq (h1.trans (h2.trans (h3.trans h4)))) heq (prev := prev ++ [(f, x, ())]) _ rest _) fun h5 fs hfs X hX => ?_
    have l4 := h5.trans hX
    have l3 := h4.trans l4
    obtain ⟨hfl, hfo⟩ := hfs X hX
    refine ⟨congrArg (· + 1) hfl, fun M => ?_⟩
    have haX : X.den M a.id = .bool ((X.den M f.id).toBool && (X.den M all.id).toBool) := ha X l4 M
    refine ⟨fun hf0 => ?_, fun svP ysP key hd hy hk => ?_, hfo M⟩
    · show X.den M a.id = _; rw [haX, hf0]; rfl
    have hpn := prev_nots key hk (hqs X (h2.trans (h3.trans l3)) M)
      (forall2_imp (fun _ _ h => h M) (hns X (h3.trans l3))) hd hy
    show X.den M a.id = _
    rw [haX]
    congr 2
    rw [Bool.eq_iff_iff]
    show X.Holds M all.tm ↔ _
    rw [hall X l3 M, hpn]
    simp

theorem assemble (m : MachineV T d e) (hpl : m.key.isKeyable T = true) {X : TermTable} (tbl : m.table.den0 T)
    (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) :
    (SB : List (Slot [L.sort m.key])) → (svB : List (Bool × List Val)) → (ysB : List (m.key.den T)) →
    (prevS : List (Slot [L.sort m.key])) → (svP : List (Bool × List Val)) → (ysP : List (m.key.den T)) →
    {firsts : List (Tm .bool)} →
    {outs : List ((InstanceSlot L m × Tm (L.sort (.list (.dsl .request [e])))) × Tm .bool)} →
    SlotsDen X M SB svB → Holds2 (EBag L m.key) ysB svB →
    SlotsDen X M prevS svP → Holds2 (EBag L m.key) ysP svP →
    FirstsOk (T := T) X M m.key prevS SB firsts →
    Forall2 (SlotReacts X M m tbl dat tnow ev) (SB.zip firsts) outs →
    (∀ o ∈ outs, X.Holds M o.2) →
    ∃ svN svX E, SlotsDen X M ((outs.map (·.1.1)).map InstanceSlot.slot) svN ∧ svN.length = SB.length ∧
      (∀ p ∈ svN, p.2.length = 2) ∧
      dedupBy (Ty.semWith Dsl.base T m.key).2 ((ysP ++ ysB).map (Ty.down _ m.key_isStructureFree)) =
        dedupBy (Ty.semWith Dsl.base T m.key).2 (ysP.map (Ty.down _ m.key_isStructureFree)) ++ E ∧
      Holds2 (ETab L m.key m.state) (E.map (entryUp m (instancesOf m tbl) dat tnow ev)) svN ∧
      SlotsDen X M ((outs.map fun ((sl, x), _) => (⟨sl.flag, sl.key, x⟩ : StartSlot L m)).map StartSlot.slot) svX ∧
      Holds2 (EStart (L := L) m (instancesOf m tbl) dat tnow ev) E svX
  | [], [], ysB, prevS, svP, ysP, firsts, outs, _, hyB, _, _, hfs, ho, _ => by
    cases ysB with
    | cons _ _ => exact hyB.elim
    | nil =>
      cases firsts with
      | cons _ _ => exact hfs.elim
      | nil =>
        cases outs with
        | cons _ _ => exact ho.elim
        | nil => exact ⟨[], [], [], trivial, rfl, by simp, by simp, trivial, trivial, trivial⟩
  | (f, kt, ()) :: SB, (b, vs) :: svB, ysB, prevS, svP, ysP, firsts, outs, ⟨hf, hxs, hSB⟩, hyB, hSP, hyP, hfs,
      ho, hc => by
    match firsts, hfs, outs, ho with
    | first :: firsts, ⟨hfree0, hfirst, hfs⟩, o :: outs, ⟨ho1, hos⟩ =>
    have hc' : ∀ o ∈ outs, X.Holds M o.2 := fun o h => hc o (by simp [h])
    obtain ⟨⟨⟨fl, ky, et⟩, fx⟩, cj⟩ := o
    obtain ⟨hfl, hky, hfree, hocc⟩ := ho1
    dsimp only at hfl hky
    subst fl ky
    have hSP' : SlotsDen X M (prevS ++ [(f, kt, ())]) (svP ++ [(b, vs)]) := slotsDen_append hSP ⟨hf, hxs, trivial⟩
    have hden2 : (SlotItems.dens X M (ss := [L.sort m.key, L.sort m.state]) (kt, et, ())) =
        [X.den M kt.id, X.den M et.id] := rfl
    cases b with
    | false =>
      obtain ⟨svN, svX, E, hN, hl, hwN, hE, hhN, hX, hhX⟩ := assemble m hpl tbl dat tnow ev
        SB svB ysB _ _ ysP hSB (by simpa [Holds2, occupied] using hyB) hSP'
        (holds2_append_unoccupied hyP vs) hfs hos hc'
      have hf0 : X.den M first.id = .bool false := hfree0 hf
      refine ⟨(false, [X.den M kt.id, X.den M et.id]) :: svN, (false, [X.den M kt.id, X.den M fx.id]) :: svX, E,
        ⟨hf0, hden2, hN⟩, by simp [hl], ?_, hE, ?_, ⟨hf0, rfl, hX⟩, by simpa [Holds2, occupied] using hhX⟩
      · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact hwN p hp
      · simpa [Holds2, occupied] using hhN
    | true =>
      match ysB, hyB with
      | y :: ysB, ⟨⟨z, hz, hyz⟩, hys⟩ =>
      subst hz
      simp only [SlotItems.dens, List.cons.injEq, and_true] at hxs
      have hprev := hfirst svP ysP y hSP hyP (hxs ▸ hyz)
      obtain ⟨svN, svX, E, hN, hl, hwN, hE, hhN, hX, hhX⟩ := assemble m hpl tbl dat tnow ev
        SB svB ysB _ _ (ysP ++ [y]) hSB hys hSP' (holds2_append_occupied hyP ⟨z, rfl, hyz⟩) hfs hos hc'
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
      have hfirst' : X.den M first.id = .bool !(ysP.any fun y' => Ty.deq T m.key y' y) := by
        rw [hprev, hf]; rfl
      cases hb : ysP.any fun y' => Ty.deq T m.key y' y with
      | true =>
        have hf0 : X.den M first.id = .bool false := by rw [hfirst', hb]; rfl
        refine ⟨(false, [X.den M kt.id, X.den M et.id]) :: svN, (false, [X.den M kt.id, X.den M fx.id]) :: svX, E,
          ⟨hf0, hden2, hN⟩, by simp [hl], ?_, by simp, ?_, ⟨hf0, rfl, hX⟩, by simpa [Holds2, occupied] using hhX⟩
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hwN p hp
        · simpa [Holds2, occupied] using hhN
      | false =>
        have hk : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree (Ty.down _ m.key_isStructureFree y)) z := by
          rw [Ty.up_down]; exact hyz
        obtain ⟨het, hfxr⟩ := (hocc _ hf (by rw [hxs]; exact hk)).2 (hc _ List.mem_cons_self)
        have hf1 : X.den M first.id = .bool true := by rw [hfirst', hb]; rfl
        refine ⟨(true, [z, X.den M et.id]) :: svN, (true, [z, X.den M fx.id]) :: svX,
          Ty.down _ m.key_isStructureFree y :: E,
          ⟨hf1, by simp [SlotItems.dens, hxs], hN⟩, by simp [hl], ?_, by simp, ?_,
          ⟨hf1, by simp [SlotItems.dens, hxs], hX⟩, ⟨⟨z, X.den M fx.id, rfl, hk, hfxr⟩, hhX⟩⟩
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hwN p hp
        · exact ⟨⟨z, X.den M et.id, rfl, hk, het⟩, hhN⟩
  | [], _ :: _, _, _, _, _, _, _, h, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _, _, _ =>
    h.elim

/-- The slots of the reacting keys, each with whether it is the first occupied by its key. -/
def reactSlots (eq : EqIn (L.sort m.key) t) {X0 : TermTable} {rc : ReactCode L m} (hrc : rc.Ok X0) (h0 : X0.Le t)
    (F : Found L (Ty.machineContext d m.key m.state)) (N : Found L (Ty.next m.state)) (So : InstsIn L m t)
    (init dflt : TmIn t (L.sort m.state)) (nilT : TmIn t (L.sort (.list (.dsl .request [e])))) (data : TmIn t (L.sort d))
    (now : TmIn t .int) (ev : TmIn t (L.sort e)) (SB : SlotsIn t [L.sort m.key]) (firsts : TmsIn .bool t) :
    Grown t (In (AllIn (BothIn (BothIn (SlotOf (InstanceSlot.slot (L := L) (m := m)))
      (@Tm.Valid (L.sort (.list (.dsl .request [e]))))) (@Tm.Valid .bool)))) :=
  G.mapT (fun o => o) (SB.val.zip firsts.val) fun h p hp =>
    have hv := Stays.le (V := SlotOf fun sl : Slot [L.sort m.key] => sl) (SB.valid p.1 (List.of_mem_zip hp).1) h
    reactAt (eq.lift h) hrc (h0.trans h) F N (So.lift h) (init.lift h) (dflt.lift h) (nilT.lift h) (data.lift h)
      (now.lift h) (ev.lift h) ⟨p.1.1.id, hv.1⟩ ⟨p.2.id, (firsts.valid p.2 (List.of_mem_zip hp).2).le h⟩ (G.firstT p.1 hv)

/-- A machine's reaction to an event: the table after it, the requests each reacting key starts, and its condition. -/
def encodeReact {X0 : TermTable} {me : MachineEnv L m} (hme : me.Ok X0) {rc : ReactCode L m} (hrc : rc.Ok X0)
    (h0 : X0.Le t) (tbl : TmIn t (L.sort m.table)) (data : TmIn t (L.sort d)) (now : TmIn t .int)
    (ev : TmIn t (L.sort e)) : Grown t fun u => In (ReactOut.Valid (L := L) (m := m)) u × TmIn u .bool :=
  (HandlerDef.callOpenIn hrc.1 h0 ⟨(data.tm, ()), data.valid, trivial⟩).bind fun h1 b =>
  (G.knownSlotsAll (L.dtOf (.bag m.key)) me.instances.dt me.instances.n [L.sort m.key] b.1).bind fun h2 SB =>
  (instSlotsOf me (tbl.lift (h1.trans h2))).bind fun h3 So =>
  have l3 := h0.trans (h1.trans (h2.trans h3))
  (firstSlots ((MachineChecks.eqIn hme.2.1).lift l3) [] (fun _ h => nomatch h) SB.val (SB.valid.le h3)).bind
    fun h4 firsts =>
  have l4 := h1.trans (h2.trans (h3.trans h4))
  have l0 := h0.trans l4
  (reactSlots ((MachineChecks.eqIn hme.2.1).lift l0) hrc l0 me.checks.context.1 me.next (So.lift h4)
    ⟨me.checks.init.id, hme.2.1.2.2.2.1.le l0⟩ ⟨me.stateDefault.term.id, hme.2.2.1.le l0⟩
    ⟨me.checks.nil.1.id, hme.2.1.2.1.le l0⟩ (data.lift l4) (now.lift l4) (ev.lift l4) (SB.lift (h3.trans h4)) firsts).bind
    fun h5 slots =>
  (G.lit false).bind fun h6 ff =>
  have l6 := l0.trans (h5.trans h6)
  have hslots : SlotsValid _ ((slots.val.map (·.1.1)).map InstanceSlot.slot) := List.forall_mem_map.2
    (List.forall_mem_map.2 fun o ho => Stays.le (V := SlotOf InstanceSlot.slot) (slots.valid o ho).1.1 h6)
  (G.slotsTerm (L.dtOf m.table) me.table.dt ⟨(slots.val.map (·.1.1) ++ List.replicate (me.table.n - me.instances.n)
      (⟨ff.tm, me.keyDefault.term, me.stateDefault.term⟩ : InstanceSlot L m)).map InstanceSlot.slot, by
    rw [List.map_append, List.map_replicate, slotsValid_append]
    exact ⟨hslots, slotsValid_replicate (sl := InstanceSlot.slot (⟨ff.tm, _, _⟩ : InstanceSlot L m))
      ⟨ff.valid, hme.2.2.2.le l6, hme.2.2.1.le l6, trivial⟩ _⟩⟩).bind fun h7 tb =>
  (G.allT (slots.val.map (·.2)) (List.forall_mem_map.2 fun o ho => (slots.valid o ho).2.le (h6.trans h7))).bind
    fun h8 all =>
  (G.andT (b.2.lift (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))) all).bind fun h9 c =>
  have l9 := h6.trans (h7.trans (h8.trans h9))
  .pure (⟨⟨tb.tm, slots.val.map fun o => ⟨o.1.1.flag, o.1.1.key, o.1.2⟩⟩, tb.valid.le (h8.trans h9),
    fun sl hs => by
      obtain ⟨_, hi, rfl⟩ := List.mem_map.1 hs
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hi
      have hv := slots.valid o ho
      exact ⟨hv.1.1.1.le l9, hv.1.1.2.1.le l9, hv.1.2.le l9, trivial⟩⟩, c)

/-- A machine's reaction to an event: its condition is exact for the fittings of `instances` at the data and of each
reacting key; where it holds, the new table is the machine step's and the started requests are each key's. -/
theorem encodeReact_keeps (hor : m.key.orderable T = true) {X0 : TermTable} {me : MachineEnv L m} (hme : me.Ok X0)
    {rc : ReactCode L m} (hrc : rc.Ok X0) (h0 : X0.Le t) (tbl : TmIn t (L.sort m.table)) (data : TmIn t (L.sort d))
    (now : TmIn t .int) (ev : TmIn t (L.sort e)) :
    (encodeReact hme hrc h0 tbl data now ev).Keeps fun X r =>
      ∀ M, (m.instances.toClosure.fits L.count).1 → (m.on.toClosure.fits L.count).1 →
        (m.entry.toClosure.fits L.count).1 →
      ∀ (dat : d.den0 T) (tnow : Int) (evv : e.den0 T) (tblv : m.table.den0 T),
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L e (Ty.up _ m.event_isStructureFree evv) (X.den M ev.id) →
        RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tblv) (X.den M tbl.id) →
        (X.Holds M r.2.tm ↔ m.instances.appFits L.count (dat, ()) ∧
          allFit (m.instances.fn (dat, ())) (keyFits L.count m (instancesOf m tblv) dat tnow evv)) ∧
        (X.Holds M r.2.tm →
          (∃ tbl', RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl') (X.den M r.1.val.table.id) ∧
            instancesIn m tbl' = (Step.machineStep dat tnow evv m (instancesIn m tblv)).1) ∧
          ∃ svX E, SlotsDen X M (r.1.val.starts.map StartSlot.slot) svX ∧
            Holds2 (EStart (L := L) m (instancesOf m tblv) dat tnow evv) E svX ∧
            E.Perm (Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ()))))) := by
  have hpl := Ty.isKeyable_of_orderable _ hor
  have hkd := m.key_isStructureFree
  have hbagT : (Ty.bag m.key).isStructureFree T = true := by simp [hkd]
  have heq : ∀ M, EqMeans (T := T) M L m.key (MachineChecks.eqIn hme.2.1).val := eqIn_means hme.2.1.1
  unfold encodeReact
  refine .bind (HandlerDef.callOpenIn_keeps hrc.1 hbagT _ _) fun h1 b hbc => ?_
  refine .bind (G.knownSlotsAll_keeps _) fun h2 SB hSB => ?_
  refine .bind (instSlotsOf_keeps me _) fun h3 So hSo => ?_
  refine .bind (firstSlots_keeps (eq := In.lift _ _) heq _ _ _) fun h4 firsts hfs => ?_
  refine .bind (G.mapT_keeps (R := fun p X o => ∀ M, (m.on.toClosure.fits L.count).1 →
      (m.entry.toClosure.fits L.count).1 → ∀ (dat : d.den0 T) (tnow : Int) (evv : e.den0 T) (tbl : m.table.den0 T) sv ys,
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L e (Ty.up _ m.event_isStructureFree evv) (X.den M ev.id) →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (X.den M me.checks.init.id) →
        RelV (T := T) L (.list (.dsl .request [e])) [] (X.den M me.checks.nil.1.id) →
        SlotsDen X M (So.val.map InstanceSlot.slot) sv → ys.Perm (Ty.up _ m.table_isStructureFree tbl).1 →
        Holds2 (ETab L m.key m.state) ys sv → SlotReacts X M m tbl dat tnow evv p o) _ _
    fun p hp _ h => reactAt_keeps (eq := In.lift _ _) heq hpl hrc _ _ _ _ _ _ _ _ _ _ _ _ _) fun h5 slots hsl => ?_
  refine .bind (G.lit_keeps false) fun h6 ff hff => ?_
  refine .bind (G.slotsTerm_keeps _) fun h7 tb ht => ?_
  refine .bind (G.allT_holds _ _) fun h8 all hall => ?_
  refine .bind (G.andT_holds _ _) fun h9 cond hcond X hX => ?_
  intro M hfi hon hen dat tnow evv tblv hdat hnw hevr htb
  have l8 := h9.trans hX
  have l7 := h8.trans l8
  have l6 := h7.trans l7
  have l5 := h6.trans l6
  have l4 := h5.trans l5
  have l3 := h4.trans l4
  have l2 := h3.trans l3
  have l1 := h2.trans l2
  have lX : X0.Le X := h0.trans (h1.trans l1)
  obtain ⟨SB, hSBv⟩ := SB
  obtain ⟨firsts, hfv⟩ := firsts
  obtain ⟨slots, hslv⟩ := slots
  obtain ⟨hc0x, hbagR⟩ := hbc X l1 M ((hrc.1.2 M).1.2 hfi) (dat, ()) ⟨_, _, rfl, relV_up _ _ _ _ hdat, rfl⟩
  have hcondX : X.Holds M cond.tm ↔ X.Holds M b.2.tm ∧ ∀ a ∈ slots.map (·.2), X.Holds M a := by
    rw [hcond X hX M, hall X l8 M]; rfl
  have hbagF : X.Holds M b.2.tm → ∃ svB ysB, SlotsDen X M SB svB ∧ Holds2 (EBag L m.key) ysB svB ∧
      ysB.Perm (Ty.up _ hbagT (m.instances.fn (dat, ()))) := by
    intro hc0
    obtain ⟨sv, ys, hv, hl, hw, hp, hh⟩ := bag_view (b := b.1.tm) ⟨b.1.valid.le l1, hbagR hc0⟩ me.instances.h
    obtain ⟨svB, hSd, hHy⟩ := SlotsDen.holds2 (slotReads_den ((hSB X l2).2 M sv hv hl hw)) hh
    exact ⟨svB, ys, hSd, hHy, hp⟩
  obtain ⟨svT, ysT, hSoX, -, -, hpT, hhT⟩ := hSo X l3 M tblv htb
  have hini := hme.2.1.2.2.2.2 M
  rw [← TermTable.den_le lX M hme.2.1.2.2.2.1.1] at hini
  have hreacts : Forall2 (SlotReacts X M m tblv dat tnow evv) (SB.zip firsts) slots :=
    forall2_imp (fun p o h => h M hon hen dat tnow evv tblv svT ysT hdat hnw hevr hini
      ((hme.2.1.2.2.1 M).le lX).2 hSoX hpT hhT) (hsl X l5)
  have Q : X.Holds M b.2.tm → ((∀ a ∈ slots.map (·.2), X.Holds M a) ↔
      allFit (m.instances.fn (dat, ())) (keyFits L.count m (instancesOf m tblv) dat tnow evv)) := by
    intro hc0
    obtain ⟨svB, ysB, hSd, hHy, hpB⟩ := hbagF hc0
    have hF := forall2_zip_left (Nat.le_of_eq (hfs X l4).1.symm) hreacts
    rw [slots_holds2 (P := fun y => keyFits L.count m (instancesOf m tblv) dat tnow evv (Ty.down _ hkd y)) SB svB hSd
      ysB hHy _ (forall2_imp ?_ hF)]
    · rw [Ty.up_bag _ hbagT hkd] at hpB
      constructor
      · intro h k hk
        have := h _ (hpB.mem_iff.2 (List.mem_map.2 ⟨k, hk, rfl⟩))
        rwa [Ty.down_up] at this
      · intro h y hy
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (hpB.mem_iff.1 hy)
        rw [Ty.down_up]; exact h k hk
    · rintro ⟨f, kt, ⟨⟩⟩ c ⟨b, q, hq, rfl⟩
      refine ⟨hq.2.2.1, fun y hf hey => ?_⟩
      obtain ⟨z, hz, hyz⟩ := hey
      simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
      exact (hq.2.2.2 (Ty.down _ hkd y) hf (by rw [Ty.up_down, hz]; exact hyz)).1
  refine ⟨⟨fun h => ⟨hc0x.1 (hcondX.1 h).1, (Q (hcondX.1 h).1).1 (hcondX.1 h).2⟩,
    fun h => hcondX.2 ⟨hc0x.2 h.1, (Q (hc0x.2 h.1)).2 h.2⟩⟩, fun hc => ?_⟩
  obtain ⟨hc0, hcs⟩ := hcondX.1 hc
  obtain ⟨svB, ysB, hSd, hHy, hpB⟩ := hbagF hc0
  obtain ⟨svN, svX, E, hN, hlN, hwN, hE, hhN, hXs, hhX⟩ := assemble m hpl tblv dat tnow evv SB svB ysB [] [] []
    hSd hHy trivial trivial ((hfs X l4).2 M) hreacts
    (fun o ho => hcs _ (List.mem_map_of_mem (f := (·.2)) ho))
  simp only [List.nil_append, List.map_nil] at hE
  rw [show dedupBy (Ty.semWith Dsl.base T m.key).2 [] = [] from rfl, List.nil_append] at hE
  let keys := Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ())))
  let O := keys.map fun k => (Step.reactKey m (instancesOf m tblv) dat tnow evv k).1
  let S := (Step.machineStep dat tnow evv m (instancesIn m tblv)).1
  have hO : S.1 = O := by
    simp [S, Step.machineStep, O, keys, List.map_map, instancesIn, Ty.eqWith_eq]
  have hentries : instEntries m O = keys.map fun k => (k, (Step.reactKey m (instancesOf m tblv) dat tnow evv k).1.state) := by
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
    by simpa only [Grown.pure, List.map_map, Function.comp_def, StartSlot.slot] using hXs, hhX, hEp⟩
  have hpad := slotsDen_replicate (X := X) (M := M) (ss := [L.sort m.key, L.sort m.state]) false
    (me.keyDefault.term, me.stateDefault.term, ()) (f := ff.tm) (hff X l6 M) (me.table.n - me.instances.n)
  have hlS : svN.length = me.instances.n := hlN.trans (hSB X l2).1
  have hden := ht X l7 M _ (by
    dsimp only
    rw [List.map_append, List.map_replicate]; exact slotsDen_append hN hpad)
  have hocc : occupied (svN ++ List.replicate (me.table.n - me.instances.n)
      (false, SlotItems.dens X M (ss := [L.sort m.key, L.sort m.state]) (me.keyDefault.term, me.stateDefault.term, ()))) =
      occupied svN := by
    simp [occupied, List.filterMap_append]
  have hup : (Ty.up (T := T) _ m.table_isStructureFree (m.tableOf S)).1 =
      (instEntries m S.1).map fun p => (Ty.up (T := T) _ hkd p.1, Ty.up _ m.state_isStructureFree p.2) :=
    Ty.up_table (T := T) m.key m.state m.table_isStructureFree hkd m.state_isStructureFree (m.tableOf S)
  refine (table_mk me.table.h (tb.valid.le l7 : Tm.Valid X tb.tm) hden ?_ ?_ (ys := E.map (entryUp m (instancesOf m tblv) dat tnow evv))
    ?_ ?_).2
  · simp only [List.length_append, List.length_replicate, hlS]; have := me.hslots; omega
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hwN p hp
    · obtain ⟨-, rfl⟩ := List.mem_replicate.1 hp; rfl
  · rw [hup, hO, hentries, List.map_map]
    exact hEp.map _
  · unfold Holds2; rw [hocc]; exact hhN

end

end Tazuna.Smt
