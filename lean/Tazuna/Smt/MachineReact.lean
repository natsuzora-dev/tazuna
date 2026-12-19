import Tazuna.Smt.MachineInvariants

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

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

theorem timerContextT_made (m : MachineV T d e) (F : Found L (Ty.timerContext d m.key m.state)) {st : Interning}
    {key : Tm (L.sort m.key)} {state : Tm (L.sort m.state)} {data : Tm (L.sort d)}
    (hv : st.tab.AllValid [⟨_, data⟩, ⟨_, key⟩, ⟨_, state⟩]) :
    Made st (timerContextT L m F key state data st) fun X cx => Code.Valid X _ cx ∧ ∀ M dat k0 e0,
      RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) →
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M key.id) →
      RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0) (X.den M state.id) →
      Smt.Rel (T := T) M L X _ (Ty.up _ m.tctx_isStructureFree (.inl (dat, k0, e0, ()))) cx := by
  simp only [timerContextT]
  refine Made.bind' (found_ctor_made (T := T) F ⟨0, by simp⟩ hv) fun c st1 h1 hc => Made.pure' fun X hX =>
    ⟨Code.Valid.ofSorted (t := Ty.timerContext d m.key m.state) rfl (hc X hX).1, fun M dat k0 e0 hd hk he => ?_⟩
  refine (rel_ofSorted? (t := Ty.timerContext d m.key m.state) (x := F.term c) rfl _).2 ⟨(hc X hX).1, ?_⟩
  rw [up_tctx m]
  exact (hc X hX).2 M _ ⟨_, _, rfl, hd, _, _, rfl, hk, _, _, rfl, he, rfl⟩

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

/-- One hit of `hitAt`: the slot's flag and entry, and the equality of its key with `kt`. -/
def HitOk (M : SolverModel) (m : MachineV T d e) (kt : Tm (L.sort m.key)) (X : TermTable) (sl : InstanceSlot L m)
    (h : Tm .bool × Tm .bool × Tm (L.sort m.state)) : Prop :=
  h = (sl.flag, h.2.1, sl.entry) ∧ h.2.1.Valid X ∧ ∀ (key y : m.key.den T), RelV L m.key key (X.den M kt.id) →
    RelV L m.key y (X.den M sl.key.id) → X.den M h.2.1.id = .bool (Ty.deq T m.key y key)

theorem hits_shape {m : MachineV T d e} {kt : Tm (L.sort m.key)} {X : TermTable} :
    {So : List (InstanceSlot L m)} → {hits : List (Tm .bool × Tm .bool × Tm (L.sort m.state))} →
    Forall2 (fun sl h => ∀ M, HitOk M m kt X sl h) So hits →
    hits = List.zipWith (fun sl q => (sl.1, q, sl.2.2.1)) (So.map InstanceSlot.slot) (hits.map (·.2.1))
  | [], [], _ => rfl
  | sl :: So, h :: hits, ⟨hh, hr⟩ => by
    simp only [List.map_cons, List.zipWith_cons_cons, ← hits_shape hr]
    rw [(hh SolverModel.arbitrary).1]
    rfl

theorem hits_aligned {m : MachineV T d e} {kt : Tm (L.sort m.key)} {X : TermTable} (key : m.key.den T)
    (hk : RelV L m.key key (X.den M kt.id)) {So : List (InstanceSlot L m)}
    {hits : List (Tm .bool × Tm .bool × Tm (L.sort m.state))} (h : Forall2 (fun sl h => ∀ M, HitOk M m kt X sl h) So hits)
    {sv : List (Bool × List Val)} {ys : List (m.key.den T × m.state.den T)}
    (hS : SlotsDen X M (So.map InstanceSlot.slot) sv) (hy : Holds2 (ETab L m.key m.state) ys sv) :
    Aligned X M (ETab L m.key m.state) (fun y => Ty.deq T m.key y.1 key) (So.map InstanceSlot.slot)
      (hits.map (·.2.1)) sv ys := by
  refine aligned_forall2 (fun sl q => ∃ i h, sl = InstanceSlot.slot i ∧ q = h.2.1 ∧ HitOk M m kt X i h) ?_ hS hy
    (forall2_map_right (·.2.1) (R := fun sl h' => ∃ i, sl = InstanceSlot.slot i ∧ HitOk M m kt X i h')
      (fun _ b ⟨i, hi, hb⟩ => ⟨i, b, hi, rfl, hb⟩)
      (forall2_map InstanceSlot.slot (fun a _ hb => ⟨a, rfl, hb⟩) (forall2_imp (fun _ _ h => h M) h)))
  rintro sl q y ⟨i, h, rfl, rfl, hok⟩ _ he
  obtain ⟨zk, zv, hz, hyk, -⟩ := he
  simp only [InstanceSlot.slot, SlotItems.dens, List.cons.injEq] at hz
  exact hok.2.2 key y.1 hk (hz.1 ▸ hyk)

theorem hitAt_made (m : MachineV T d e) {X0 : TermTable} {eq : EqT (L.sort m.key)} (heq : ∀ M, EqOk T M L X0 m.key eq)
    {kt : Tm (L.sort m.key)} {st : Interning} (h0 : X0.Le st.tab) (hkt : kt.Valid st.tab) {So : List (InstanceSlot L m)}
    (hS : SlotsValid st.tab (So.map InstanceSlot.slot)) :
    Made st (So.mapM (hitAt L m eq kt) st) fun X hits => Forall2 (fun sl h => ∀ M, HitOk M m kt X sl h) So hits := by
  refine Made.mapM So fun sl hsl st' h' => ?_
  obtain ⟨g, key, entry⟩ := sl
  have hv := hS _ (List.mem_map_of_mem hsl)
  have hkey : key.Valid st'.tab := hv.2.1.le h'
  simp only [hitAt]
  refine Made.bind' (Made.forall_models fun M => heq M st' key kt (h0.trans h') hkey (hkt.le h')) fun q st1 _ hq =>
    Made.pure' fun X hX M => ⟨rfl, (hq X hX SolverModel.arbitrary).1, fun key' y hk hy => (hq X hX M).2 y key' hy hk⟩

theorem anyHits_den {ss : List SmtSort} {s : SmtSort} {α : Type} {E : α → List Val → Prop} {P : α → Bool}
    (R : SlotItems ss → Tm s) {X : TermTable} :
    {S : List (Slot ss)} → {qs : List (Tm .bool)} → {sv : List (Bool × List Val)} → {ys : List α} → {as : List (Tm .bool)} →
    Forall2 (fun (gh : Tm .bool × Tm .bool × Tm s) (a : Tm .bool) => X.den M a.id =
      .bool ((X.den M gh.1.id).toBool && (X.den M gh.2.1.id).toBool)) (List.zipWith (fun sl q => (sl.1, q, R sl.2)) S qs) as →
    Aligned X M E P S qs sv ys → as.any (fun a => (X.den M a.id).toBool) = ys.any P
  | [], [], [], [], [], _, _ => rfl
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, a :: as, ⟨ha, hr⟩, ⟨hf, _, hA⟩ => by
    rw [List.any_cons, ← anyHits_den R hr hA, ha, hf]; rfl
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y :: ys, a :: as, ⟨ha, hr⟩, ⟨hf, _, _, hq, hA⟩ => by
    rw [List.any_cons, List.any_cons, ← anyHits_den R hr hA, ha, hf, hq]; rfl
  | [], [], _ :: _, _, _, _, h | [], [], [], _ :: _, _, _, h => h.elim
  | [], [], [], [], _ :: _, h, _ => h.elim
  | [], _ :: _, _, _, _, _, h => by cases ‹List (Bool × List Val)› <;> cases ‹List α› <;> exact h.elim
  | (_, _) :: _, [], _, _, _, _, h => by cases ‹List (Bool × List Val)› <;> cases ‹List α› <;> exact h.elim
  | (_, _) :: _, _ :: _, [], _, _, _, h => h.elim
  | (_, _) :: _, _ :: _, (true, _) :: _, [], _, _, h => h.elim
  | (_, _) :: _, _ :: _, (_, _) :: _, _, [], h, _ => h.elim

theorem on_exact (m : MachineV T d e) {X0 : TermTable} {rc : ReactCode L m} (hrc : rc.Ok X0) {st : Interning}
    (hX : X0.Le st.tab) {cx : Code L (Ty.machineContext d m.key m.state)} {evc : Code L e}
    (hcx : Code.Valid st.tab _ cx) (hev : Code.Valid st.tab e evc) :
    Made st (rc.on.callOpen (cx, evc, ()) st) fun X oc => Code.Valid X _ oc.1 ∧ oc.2.Valid X ∧
      ∀ M, (m.on.toClosure.fits L.count).1 → ∀ x ev,
        Smt.Rel (T := T) M L st.tab _ (Ty.up _ m.ctx_isStructureFree x) cx →
        Smt.Rel (T := T) M L st.tab e (Ty.up _ m.event_isStructureFree ev) evc →
        (X.Holds M oc.2 ↔ m.on.appFits L.count (x, ev, ())) ∧
        (X.Holds M oc.2 → Smt.Rel (T := T) M L X _ (Ty.up _ m.next_isStructureFree (m.on.fn (x, ev, ()))) oc.1) := by
  refine (HandlerDef.callOpen_exact hrc.2.1 hX (cs := (cx, evc, ())) ⟨hcx, hev, trivial⟩).mono
    fun X oc _ h => ⟨h.1, h.2.1, fun M hf x ev hx he => ?_⟩
  have hargs : (Ty.tuple [Ty.machineContext d m.key m.state, e]).isStructureFree T = true := m.on.args_isStructureFree
  obtain ⟨e1, e2⟩ := h.2.2 M (((hrc.2.1.2 M).1).2 hf) _ (rels2 m.ctx_isStructureFree m.event_isStructureFree hargs hx he)
  refine ⟨e1, fun hc => ?_⟩
  have hr := e2 hc
  have e0 : m.on.eval = Ty.up _ m.on.ht m.on.fn := by unfold Fun.fn; rw [Ty.up_down]
  erw [e0, Ty.up_fn _ _ _ hargs m.next_isStructureFree] at hr
  exact hr

theorem instances_exact (m : MachineV T d e) (hbag : (Ty.bag m.key).isStructureFree T = true) {X0 : TermTable} {rc : ReactCode L m} (hrc : rc.Ok X0) {st : Interning}
    (hX : X0.Le st.tab) {dc : Code L d} (hdc : Code.Valid st.tab d dc) :
    Made st (rc.instances.callOpen (dc, ()) st) fun X oc => Code.Valid X _ oc.1 ∧ oc.2.Valid X ∧
      ∀ M, (m.instances.toClosure.fits L.count).1 → ∀ dat,
        Smt.Rel (T := T) M L st.tab d (Ty.up _ m.data_isStructureFree dat) dc →
        (X.Holds M oc.2 ↔ m.instances.appFits L.count (dat, ())) ∧
        (X.Holds M oc.2 → Smt.Rel (T := T) M L X _
          (Ty.up (.bag m.key) hbag (m.instances.fn (dat, ()))) oc.1) := by
  refine (HandlerDef.callOpen_exact hrc.1 hX (cs := (dc, ())) ⟨hdc, trivial⟩).mono
    fun X oc _ h => ⟨h.1, h.2.1, fun M hf dat hx => ?_⟩
  have hargs : (Ty.tuple [d]).isStructureFree T = true := m.instances.args_isStructureFree
  obtain ⟨e1, e2⟩ := h.2.2 M (((hrc.1.2 M).1).2 hf) _ (rels1 m.data_isStructureFree hargs hx)
  refine ⟨e1, fun hc => ?_⟩
  have hr := e2 hc
  have e0 : m.instances.eval = Ty.up _ m.instances.ht m.instances.fn := by unfold Fun.fn; rw [Ty.up_down]
  erw [e0, Ty.up_fn _ _ _ hargs hbag] at hr
  exact hr

theorem entry_exact (m : MachineV T d e) {X0 : TermTable}
    {fx : HandlerDef L [Ty.machineContext d m.key m.state] (.list (.dsl .request [e]))}
    (hfx : fx.Ok X0 m.entry.toClosure) {st : Interning}
    (hX : X0.Le st.tab) {cx : Code L (Ty.machineContext d m.key m.state)} (hcx : Code.Valid st.tab _ cx) :
    Made st (fx.callOpen (cx, ()) st) fun X oc => Code.Valid X _ oc.1 ∧ oc.2.Valid X ∧
      ∀ M, (m.entry.toClosure.fits L.count).1 → ∀ x,
        Smt.Rel (T := T) M L st.tab _ (Ty.up _ m.ctx_isStructureFree x) cx →
        (X.Holds M oc.2 ↔ m.entry.appFits L.count (x, ())) ∧
        (X.Holds M oc.2 → Smt.Rel (T := T) M L X _ (m.entry.apply (x, ())) oc.1) := by
  refine (HandlerDef.callOpen_exact hfx hX (cs := (cx, ())) ⟨hcx, trivial⟩).mono
    fun X oc _ h => ⟨h.1, h.2.1, fun M hf x hx => ?_⟩
  exact h.2.2 M (((hfx.2 M).1).2 hf) _ (rels1 m.ctx_isStructureFree m.entry.hps hx)

theorem allValid4 {X : TermTable} {s1 s2 s3 s4 : SmtSort} {a : Tm s1} {b : Tm s2} {c : Tm s3} {x : Tm s4}
    (ha : a.Valid X) (hb : b.Valid X) (hc : c.Valid X) (hx : x.Valid X) : X.AllValid [⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩, ⟨_, x⟩] := by
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> assumption

/-- One reacting key's slot: its instance is the key's after the event and its started requests are the entry's,
where the slot's condition holds; that condition is exact for the key's fittings (a free slot's holds). -/
theorem reactAt_made (m : MachineV T d e) (hpl : m.key.isKeyable T = true) {X0 : TermTable} {eq : EqT (L.sort m.key)}
    (heq : ∀ M, EqOk T M L X0 m.key eq) {rc : ReactCode L m} (hrc : rc.Ok X0)
    (F : Found L (Ty.machineContext d m.key m.state)) (N : Found L (Ty.next m.state))
    {So : List (InstanceSlot L m)} {init dflt : Tm (L.sort m.state)} {nilT : Tm (L.sort (.list (.dsl .request [e])))}
    {data : Tm (L.sort d)} {now : Tm .int} {evc : Code L e} {f first : Tm .bool} {kt : Tm (L.sort m.key)}
    {st : Interning} (h0 : X0.Le st.tab) (hS : SlotsValid st.tab (So.map InstanceSlot.slot)) (hinit : init.Valid st.tab)
    (hdflt : dflt.Valid st.tab) (hnil : nilT.Valid st.tab) (hdata : data.Valid st.tab) (hnow : now.Valid st.tab)
    (hev : Code.Valid st.tab e evc) (hf : f.Valid st.tab) (hkt : kt.Valid st.tab) :
    Made st (reactAt L m eq F rc N So init dflt nilT data now evc ((f, kt, ()), first) st) fun X r =>
      r.1.1.flag = first ∧ r.1.1.key = kt ∧ r.1.1.entry.Valid X ∧ r.1.2.Valid X ∧ r.2.Valid X ∧
      ∀ M, (m.on.toClosure.fits L.count).1 → (m.entry.toClosure.fits L.count).1 →
      ∀ (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) (tbl : m.table.den0 T) sv ys,
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        Smt.Rel (T := T) M L st.tab e (Ty.up _ m.event_isStructureFree ev) evc →
        RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree m.initial) (X.den M init.id) →
        RelV (T := T) L (.list (.dsl .request [e])) [] (X.den M nilT.id) →
        SlotsDen X M (So.map InstanceSlot.slot) sv → ys.Perm (Ty.up _ m.table_isStructureFree tbl).1 →
        Holds2 (ETab L m.key m.state) ys sv →
        (X.den M f.id = .bool false → X.Holds M r.2) ∧
        ∀ k, X.den M f.id = .bool true → RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (X.den M kt.id) →
          (X.Holds M r.2 ↔ keyFits L.count m (instancesOf m tbl) dat tnow ev k) ∧
          (X.Holds M r.2 → RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree
              (Step.reactKey m (instancesOf m tbl) dat tnow ev k).1.state) (X.den M r.1.1.entry.id) ∧
            RelV L (.list (.dsl .request [e])) (startedOf m (instancesOf m tbl) dat tnow ev k) (X.den M r.1.2.id)) := by
  simp only [reactAt]
  refine Made.bind' (hitAt_made m heq h0 hkt hS) fun hits st1 h1 hhits => ?_
  have hh1 := hhits _ (TermTable.Le.refl _)
  have hshape := hits_shape hh1
  have hq1 : QsValid st1.tab (hits.map (·.2.1)) := fun q hq => by
    obtain ⟨h, hm, rfl⟩ := List.mem_map.1 hq
    obtain ⟨sl, _, hok⟩ := forall2_mem_right hh1 h hm
    exact (hok SolverModel.arbitrary).2.1
  refine Made.bind' (Made.mapM (R := fun (gh : Tm .bool × Tm .bool × Tm (L.sort m.state)) X a => a.Valid X ∧ ∀ M,
      X.den M a.id = .bool ((X.den M gh.1.id).toBool && (X.den M gh.2.1.id).toBool)) hits
      fun gh hgh st' h' => ?_) fun as st2 h2 has => ?_
  · obtain ⟨sl, hsl, hok⟩ := forall2_mem_right hh1 gh hgh
    have hok := hok SolverModel.arbitrary
    obtain ⟨g0, q0, x0⟩ := gh
    simp only [HitOk, Prod.mk.injEq] at hok
    obtain ⟨⟨rfl, -, rfl⟩, hq0, -⟩ := hok
    exact B.and_made ((hS _ (List.mem_map_of_mem hsl)).1.le (h1.trans h')) (hq0.le h')
  have has2 := has _ (TermTable.Le.refl _)
  have hv2 : ∀ a ∈ as, a.Valid st2.tab := fun a ha => by
    obtain ⟨_, _, h⟩ := forall2_mem_right has2 a ha; exact h.1
  refine Made.bind' (B.anyT_made hv2) fun found st3 h3 hfound => ?_
  have hfv := (hfound _ (TermTable.Le.refl _)).1
  have hS3 : SlotsValid st3.tab (So.map InstanceSlot.slot) := hS.le (h1.trans (h2.trans h3))
  have hR3 : ∀ sl ∈ So.map InstanceSlot.slot, (sl.2.2.1 : Tm (L.sort m.state)).Valid st3.tab := fun sl hsl => (hS3 sl hsl).2.2.1
  have hP0 := pickT_made (M := SolverModel.arbitrary) (E := ETab (T := T) L m.key m.state) (P := fun _ => true)
    (fun (xs : SlotItems [L.sort m.key, L.sort m.state]) => xs.2.1) (fun _ _ => True) (hdflt.le (h1.trans (h2.trans h3)))
    hS3 (hq1.le (h2.trans h3)) hR3
  have hP := fun (p : SolverModel × m.key.den T) => pickT_made (M := p.1) (E := ETab (T := T) L m.key m.state)
    (P := fun y => Ty.deq T m.key y.1 p.2)
    (fun (xs : SlotItems [L.sort m.key, L.sort m.state]) => xs.2.1) (fun y v => RelV L m.state y.2 v)
    (hdflt.le (h1.trans (h2.trans h3))) hS3 (hq1.le (h2.trans h3)) hR3
  rw [hshape]
  refine Made.bind' (Made.forall hP0 hP) fun old st4 h4 hold => ?_
  have hov := (hold _ (TermTable.Le.refl _)).1.1
  have l04 : X0.Le st4.tab := h0.trans (h1.trans (h2.trans (h3.trans h4)))
  have l14 : st.tab.Le st4.tab := h1.trans (h2.trans (h3.trans h4))
  refine Made.bind' (instContextT_made m F (allValid4 (hdata.le l14) (hkt.le l14) hov (hnow.le l14)))
    fun cx st5 h5 hcx => ?_
  have hcx5 := hcx _ (TermTable.Le.refl _)
  refine Made.bind' (on_exact m hrc (l04.trans h5) hcx5.1 (hev.le (l14.trans h5))) fun oc st6 h6 hoc => ?_
  obtain ⟨o, c1⟩ := oc
  have ho6 := hoc _ (TermTable.Le.refl _)
  have hov6 := ho6.1.sorted (Code.sorted?_eq (h := rfl))
  refine Made.bind' (B.caseK_made (s := L.sort m.state) (d := N.d) (k := 1) (j := 0) (N.view o) (found_view_valid N hov6))
    fun gn st7 h7 hgn => ?_
  obtain ⟨g, nx⟩ := gn
  have hg7 := (hgn _ (TermTable.Le.refl _)).1
  have l47 : st4.tab.Le st7.tab := h5.trans (h6.trans h7)
  refine Made.bind' (B.ite_made hg7.1 hg7.2 (hov.le l47)) fun a1 st8 h8 ha1 => ?_
  have l38 : st3.tab.Le st8.tab := h4.trans (l47.trans h8)
  refine Made.bind' (B.ite_made (hfv.le l38) (ha1 _ (TermTable.Le.refl _)).1 (hinit.le ((h1.trans (h2.trans h3)).trans l38)))
    fun stt st9 h9 hstt => ?_
  refine Made.bind' (B.not_made (hfv.le (l38.trans h9))) fun nf st10 h10 hnf => ?_
  refine Made.bind' (B.or_made (hnf _ (TermTable.Le.refl _)).1 (hg7.1.le (h8.trans (h9.trans h10)))) fun ent st11 h11 hent => ?_
  have l1411 : st.tab.Le st11.tab := l14.trans (l47.trans (h8.trans (h9.trans (h10.trans h11))))
  refine Made.bind' (instContextT_made m F (allValid4 (hdata.le l1411) (hkt.le l1411)
      ((hstt _ (TermTable.Le.refl _)).1.le (h10.trans h11)) (hnow.le l1411))) fun cx2 st12 h12 hcx2 => ?_
  have hcx12 := hcx2 _ (TermTable.Le.refl _)
  refine Made.bind' (entry_exact m hrc.2.2 ((h0.trans l1411).trans h12) hcx12.1) fun xc st13 h13 hxc => ?_
  obtain ⟨x, c2⟩ := xc
  have hx13 := hxc _ (TermTable.Le.refl _)
  have hxv := hx13.1.sorted (Code.sorted?_eq (h := rfl))
  refine Made.bind' tt_made fun t st14 h14 ht => ?_
  have l1114 : st11.tab.Le st14.tab := h12.trans (h13.trans h14)
  refine Made.bind' (B.ite_made ((hent _ (TermTable.Le.refl _)).1.le l1114) (hxv.le h14)
    (hnil.le (l1411.trans l1114))) fun fx st15 h15 hfx => ?_
  have l615 : st6.tab.Le st15.tab := h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (l1114.trans h15)))))
  refine Made.bind' (B.ite_made (hfv.le ((h4.trans (h5.trans h6)).trans l615)) (ho6.2.1.le l615)
    ((ht _ (TermTable.Le.refl _)).1.le h15)) fun b1 st16 h16 hb1 => ?_
  refine Made.bind' (B.ite_made ((hent _ (TermTable.Le.refl _)).1.le (l1114.trans (h15.trans h16)))
    (hx13.2.1.le (h14.trans (h15.trans h16))) ((ht _ (TermTable.Le.refl _)).1.le (h15.trans h16))) fun b2 st17 h17 hb2 => ?_
  refine Made.bind' (B.andT_holds ((hb1 _ (TermTable.Le.refl _)).1.le h17) (hb2 _ (TermTable.Le.refl _)).1)
    fun b st18 h18 hb => ?_
  refine Made.bind' (B.ite_made (hf.le (l1411.trans (l1114.trans (h15.trans (h16.trans (h17.trans h18))))))
    (hb _ (TermTable.Le.refl _)).1 ((ht _ (TermTable.Le.refl _)).1.le (h15.trans (h16.trans (h17.trans h18)))))
    fun cj st19 h19 hcj => Made.pure' fun X hX => ?_
  have tr : ∀ {s : SmtSort} {u : Tm s} {S : TermTable} (M : SolverModel), u.Valid S → S.Le X →
      X.den M u.id = S.den M u.id := fun M hu hle => TermTable.den_le hle M hu.1
  refine ⟨rfl, rfl, (hstt X (by le_chain)).1, (hfx X (by le_chain)).1, (hcj X hX).1,
    fun M hon hen dat tnow ev tbl sv ys hdat hnw hevr hini hnl hSd hp hy => ⟨fun hf0 => ?_, fun k hf1 hk => ?_⟩⟩
  · simp only [TermTable.Holds, (hcj X hX).2 M, hf0, Val.toBool, Bool.false_eq_true, ite_false,
      (ht X (by le_chain)).2 M]
  have hal := hits_aligned (Ty.up _ m.key_isStructureFree k) hk (hhits X (by le_chain)) hSd hy
  have hz := has X (by le_chain)
  rw [hshape] at hz
  have hfd : X.den M found.id = .bool ((instancesOf m tbl).find?
      (fun i => (Ty.semWith Dsl.base T m.key).2 k i.key)).isSome := by
    rw [(hfound X (by le_chain)).2 M, anyHits_den (fun (xs : SlotItems [L.sort m.key, L.sort m.state]) => xs.2.1)
      (forall2_imp (fun _ _ h => h.2 M) hz) hal, any_find?, lookup_eq m hpl tbl hp k, Option.isSome_map]
  have hpick := (hold X (by le_chain)).2 (M, Ty.up _ m.key_isStructureFree k) |>.2 sv ys hal
    (fun y xs ⟨zk, zv, hz', _, hv⟩ => by
      obtain ⟨a, b, ⟨⟩⟩ := xs
      simp only [SlotItems.dens, List.cons.injEq] at hz'
      rw [hz'.2.1]; exact hv)
  have hcxR := fun (e0 : m.state.den0 T) (hold' : RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0)
      (X.den M old.id)) => hcx5.2 M dat k e0 tnow
    (by rw [← tr M (hdata.le l14 |>.le h5) (by le_chain)]; exact hdat)
    (by rw [← tr M (hkt.le l14 |>.le h5) (by le_chain)]; exact hk)
    (by rw [← tr M (hov.le h5) (by le_chain)]; exact hold')
    (by rw [← tr M (hnow.le l14 |>.le h5) (by le_chain)]; exact hnw)
  have hon' := fun e0 hold' => (hoc X (by le_chain)).2.2 M hon (.inl (dat, k, e0, tnow, ())) ev (hcxR e0 hold')
    (hevr.le (l14.trans h5))
  have hcx2R := fun (e0 : m.state.den0 T) (hs' : RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree e0)
      (X.den M stt.id)) => hcx12.2 M dat k e0 tnow
    (by rw [← tr M (hdata.le (l1411.trans h12)) (by le_chain)]; exact hdat)
    (by rw [← tr M (hkt.le (l1411.trans h12)) (by le_chain)]; exact hk)
    (by rw [← tr M ((hstt _ (TermTable.Le.refl _)).1.le (h10.trans (h11.trans h12))) (by le_chain)]; exact hs')
    (by rw [← tr M (hnow.le (l1411.trans h12)) (by le_chain)]; exact hnw)
  have hen' := fun e0 hs' => (hxc X (by le_chain)).2.2 M hen (.inl (dat, k, e0, tnow, ())) (hcx2R e0 hs')
  have hK := (hgn X (by le_chain)).2 M
  have hstX := (hstt X (by le_chain)).2 M
  have ha1X := (ha1 X (by le_chain)).2 M
  have hentX := (hent X (by le_chain)).2 M
  have hnfX := (hnf X (by le_chain)).2 M
  have hfxX := (hfx X (by le_chain)).2 M
  have hb1X := (hb1 X (by le_chain)).2 M
  have hb2X := (hb2 X (by le_chain)).2 M
  have htX := (ht X (by le_chain)).2 M
  have hcjH : X.Holds M cj ↔ X.Holds M b1 ∧ X.Holds M b2 := by
    rw [← (hb X (by le_chain)).2 M]; simp only [TermTable.Holds, (hcj X hX).2 M, hf1, Val.toBool, ite_true]
  rw [hcjH]
  have hvo : X.den M (N.view o).id = X.den M o.id := rfl
  have hoR := fun e0 hold' (hc1 : X.Holds M c1) =>
    ((rel_sorted (h := rfl) _).1 ((hon' e0 hold').2 hc1)).2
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
    have e1 : X.Holds M b1 := by
      simp only [TermTable.Holds, hb1X, hfd, Option.isSome_none, htX, Val.toBool]; rfl
    have e2 : X.Holds M b2 ↔ X.Holds M c2 := by
      simp only [TermTable.Holds, hb2X, hentT, Val.toBool, ite_true]
    obtain ⟨f2, r2⟩ := hen' m.initial (by rw [hst]; exact hini)
    refine ⟨⟨fun h => f2.1 (e2.1 h.2), fun h => ⟨e1, e2.2 (f2.2 h)⟩⟩, fun h => ⟨?_, ?_⟩⟩
    · show RelV L m.state _ (X.den M stt.id)
      rw [hst]; exact hini
    · show RelV L _ _ (X.den M fx.id)
      rw [hfxX, hentT]
      exact ((rel_sorted (h := rfl) _).1 (r2 (e2.1 h.2))).2
  | some i =>
    rw [hfind] at hfd
    have hki : i.key = k := by
      have := List.find?_some hfind
      exact ((Ty.beq_isKeyable _ hpl _ _).1 this).symm
    subst hki
    have hold' := hpick _ (by rw [lookup_eq m hpl tbl hp, hfind]; rfl)
    obtain ⟨f1, -⟩ := hon' i.state hold'
    have e1 : X.Holds M b1 ↔ X.Holds M c1 := by
      simp only [TermTable.Holds, hb1X, hfd, Option.isSome_some, Val.toBool, ite_true]
    unfold Step.reactKey startedOf
    rw [Ty.eqWith_eq, hfind, e1]
    simp only
    cases hon2 : m.on.fn (.inl (dat, i.key, i.state, tnow, ()), ev, ()) with
    | inl u =>
      have hst : ∀ hc1 : X.Holds M c1, X.den M ent.id = .bool false ∧ X.den M stt.id = X.den M old.id := fun hc1 => by
        have h := hoR i.state hold' hc1; rw [hon2] at h
        have ho0 : X.den M o.id = .ctor N.d 0 [] := next_rel m N.h _ _ h
        have hg : X.den M g.id = .bool false := by rw [hK.1, hvo, ho0]; simp [Val.is]
        refine ⟨by rw [hentX, hnfX, hfd, hg]; rfl, by rw [hstX, hfd, ha1X, hg]; rfl⟩
      have e2 : ∀ hc1 : X.Holds M c1, X.Holds M b2 := fun hc1 => by
        simp only [TermTable.Holds, hb2X, (hst hc1).1, htX, Val.toBool]; rfl
      refine ⟨⟨fun h => ⟨f1.1 h.1, trivial⟩, fun h => ⟨f1.2 h.1, e2 (f1.2 h.1)⟩⟩, fun h => ⟨?_, ?_⟩⟩
      · show RelV L m.state _ (X.den M stt.id)
        rw [(hst h.1).2]; exact hold'
      · show RelV L _ _ (X.den M fx.id)
        rw [hfxX, (hst h.1).1]; exact hnl
    | inr x' =>
      match x' with
      | .inl (s', ()) =>
        have hst : ∀ hc1 : X.Holds M c1, X.den M ent.id = .bool true ∧
            RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree s') (X.den M stt.id) := fun hc1 => by
          have h := hoR i.state hold' hc1; rw [hon2] at h
          obtain ⟨v, hv, hvr⟩ := next_rel m N.h _ _ h
          replace hv : X.den M o.id = .ctor N.d 1 [v] := hv
          have hg : X.den M g.id = .bool true := by rw [hK.1, hvo, hv]; simp [Val.is]
          refine ⟨by rw [hentX, hnfX, hfd, hg]; rfl, ?_⟩
          rw [hstX, hfd, ha1X, hg]
          simp only [Val.toBool, ite_true]
          rw [hK.2 hg, hvo, hv]
          simpa [SolverModel.sel] using hvr
        have e2 : ∀ hc1 : X.Holds M c1, X.Holds M b2 ↔ X.Holds M c2 := fun hc1 => by
          simp only [TermTable.Holds, hb2X, (hst hc1).1, Val.toBool, ite_true]
        refine ⟨⟨fun h => ⟨f1.1 h.1, ((hen' s' (hst h.1).2).1).1 ((e2 h.1).1 h.2)⟩,
          fun h => ⟨f1.2 h.1, (e2 (f1.2 h.1)).2 (((hen' s' (hst (f1.2 h.1)).2).1).2 h.2)⟩⟩, fun h => ⟨?_, ?_⟩⟩
        · exact (hst h.1).2
        · show RelV L _ _ (X.den M fx.id)
          rw [hfxX, (hst h.1).1]
          exact ((rel_sorted (h := rfl) _).1 ((hen' s' (hst h.1).2).2 ((e2 h.1).1 h.2))).2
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

theorem prevEqs_made {X0 : TermTable} {k : Ty} {eq : EqT (L.sort k)} (heq : ∀ M, EqOk T M L X0 k eq)
    {x : Tm (L.sort k)} {st : Interning} (h0 : X0.Le st.tab) (hx : x.Valid st.tab) :
    {prev : List (Slot [L.sort k])} → SlotsValid st.tab prev →
    Made st (prevEqs eq prev x st) fun X qs => (∀ q ∈ qs, q.Valid X) ∧ ∀ M, Forall2 (PrevEq (T := T) X M x) prev qs
  | prev, hp => by
    unfold prevEqs
    refine (Made.mapM (R := fun (sl : Slot [L.sort k]) X q => ∀ M, q.Valid X ∧ PrevEq (T := T) X M x sl q) prev
      fun sl hsl st' h' => ?_).mono fun X qs _ h =>
      ⟨fun q hq => by obtain ⟨_, _, h'⟩ := forall2_mem_right h q hq; exact (h' SolverModel.arbitrary).1,
        fun M => forall2_imp (fun _ _ h' => (h' M).2) h⟩
    obtain ⟨f', x', ⟨⟩⟩ := sl
    have hv := hp _ hsl
    refine Made.bind' (Made.forall_models fun M => heq M st' x' x (h0.trans h') (hv.2.1.le h') (hx.le h'))
      fun q st1 h1 hq => ?_
    refine (B.and_made (hv.1.le (h'.trans h1)) (hq _ (TermTable.Le.refl _) SolverModel.arbitrary).1).mono
      fun X a hX ha M => ⟨ha.1, fun hf0 => by rw [ha.2 M, hf0]; rfl, fun y key hy hk => ?_⟩
    rw [ha.2 M, (hq X ((B.and_made (hv.1.le (h'.trans h1)) (hq _ (TermTable.Le.refl _) SolverModel.arbitrary).1).le.trans hX) M).2 y key hy hk]
    rfl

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

theorem firstSlots_made {X0 : TermTable} {k : Ty} {eq : EqT (L.sort k)} (heq : ∀ M, EqOk T M L X0 k eq) :
    {S : List (Slot [L.sort k])} → {prev : List (Slot [L.sort k])} → {st : Interning} → X0.Le st.tab →
    SlotsValid st.tab prev → SlotsValid st.tab S →
    Made st (firstSlots eq prev S st) fun X fs => (∀ a ∈ fs, a.Valid X) ∧ fs.length = S.length ∧
      ∀ M, FirstsOk (T := T) X M k prev S fs
  | [], _, _, _, _, _ => by
    simp only [firstSlots]
    exact Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), rfl, fun _ => trivial⟩
  | (f, x, ()) :: rest, prev, st, h0, hp, hS => by
    have hS' := slotsValid_cons.1 hS
    simp only [firstSlots]
    refine Made.bind' (prevEqs_made heq h0 hS'.1.2.1 hp) fun qs st1 h1 hqs => ?_
    have hq1 := hqs _ (TermTable.Le.refl _)
    refine Made.bind' (Made.mapM (R := fun q X n => n.Valid X ∧ ∀ M, X.den M n.id = .bool !(X.den M q.id).toBool) qs
      fun q hq st' h' => B.not_made ((hq1.1 q hq).le h')) fun ns st2 h2 hns => ?_
    have hn2 := hns _ (TermTable.Le.refl _)
    have hnv : ∀ n ∈ ns, n.Valid st2.tab := fun n hn => by
      obtain ⟨_, _, h⟩ := forall2_mem_right hn2 n hn; exact h.1
    refine Made.bind' (B.allT_made hnv) fun all st3 h3 hall => ?_
    refine Made.bind' (B.and_made (hS'.1.1.le (h1.trans (h2.trans h3))) (hall _ (TermTable.Le.refl _)).1)
      fun a st4 h4 ha => ?_
    have l4 := h1.trans (h2.trans (h3.trans h4))
    refine Made.bind' (firstSlots_made heq (h0.trans l4)
      (slotsValid_append.2 ⟨hp.le l4, slotsValid_cons.2 ⟨⟨hS'.1.1.le l4, hS'.1.2.le l4⟩, fun _ h => nomatch h⟩⟩) (hS'.2.le l4))
      fun fs st5 h5 hfs => Made.pure' fun X hX => ?_
    obtain ⟨hfv, hfl, hfo⟩ := hfs X hX
    refine ⟨fun a' h' => ?_, by simp [hfl], fun M => ⟨fun hf0 => ?_, fun svP ysP key hd hy hk => ?_, hfo M⟩⟩
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact (ha _ (TermTable.Le.refl _)).1.le (h5.trans hX)
      · exact hfv a' h'
    · rw [(ha X (h5.trans hX)).2 M, hf0]; rfl
    have lX : st3.tab.Le X := h4.trans (h5.trans hX)
    have hpn := prev_nots key hk ((hqs X (h2.trans (h3.trans lX))).2 M)
      (forall2_imp (fun _ _ h => h.2 M) (hns X (h3.trans lX))) hd hy
    rw [(ha X (h5.trans hX)).2 M]
    congr 2
    rw [Bool.eq_iff_iff, ← TermTable.Holds, (hall X lX).2 M, hpn]
    simp

/-- What `reactAt` claims for one bag slot `p` and its output `o` in one model (`reactAt_made`). -/
def SlotReacts (X : TermTable) (M : SolverModel) (m : MachineV T d e) (tbl : m.table.den0 T) (dat : d.den0 T)
    (tnow : Int) (ev : e.den0 T) (p : Slot [L.sort m.key] × Tm .bool)
    (o : (InstanceSlot L m × Tm (L.sort (.list (.dsl .request [e])))) × Tm .bool) : Prop :=
  o.1.1.flag = p.2 ∧ o.1.1.key = p.1.2.1 ∧ (X.den M p.1.1.id = .bool false → X.Holds M o.2) ∧
    ∀ k, X.den M p.1.1.id = .bool true → RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k) (X.den M p.1.2.1.id) →
      (X.Holds M o.2 ↔ keyFits L.count m (instancesOf m tbl) dat tnow ev k) ∧
      (X.Holds M o.2 → RelV (T := T) L m.state (Ty.up _ m.state_isStructureFree
          (Step.reactKey m (instancesOf m tbl) dat tnow ev k).1.state) (X.den M o.1.1.entry.id) ∧
        RelV L (.list (.dsl .request [e])) (startedOf m (instancesOf m tbl) dat tnow ev k) (X.den M o.1.2.id))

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

/-- What `reactAt_made` claims of one bag slot `p` and its output `o` (`encodeReact_made`'s per-slot claim). -/
def ReactAtOk (m : MachineV T d e) (So : List (InstanceSlot L m)) (data : Tm (L.sort d)) (now : Tm .int)
    (ev : Tm (L.sort e)) (p : Slot [L.sort m.key] × Tm .bool) (X : TermTable)
    (o : (InstanceSlot L m × Tm (L.sort (.list (.dsl .request [e])))) × Tm .bool) : Prop :=
  o.1.1.flag = p.2 ∧ o.1.1.key = p.1.2.1 ∧ o.1.1.entry.Valid X ∧ o.1.2.Valid X ∧ o.2.Valid X ∧
  ∀ M, (m.on.toClosure.fits L.count).1 → (m.entry.toClosure.fits L.count).1 →
  ∀ (dat : d.den0 T) (tnow : Int) (evv : e.den0 T) (tbl : m.table.den0 T) sv ys,
    RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
    RelV (T := T) L e (Ty.up _ m.event_isStructureFree evv) (X.den M ev.id) →
    SlotsDen X M (So.map InstanceSlot.slot) sv → ys.Perm (Ty.up _ m.table_isStructureFree tbl).1 →
    Holds2 (ETab L m.key m.state) ys sv → SlotReacts X M m tbl dat tnow evv p o

/-- A machine's reaction to an event: its condition is exact for the fittings of `instances` at the data and of each
reacting key; where it holds, the new table is the machine step's and the started requests are each key's. -/
theorem encodeReact_made (m : MachineV T d e) (hor : m.key.orderable T = true) {X0 : TermTable} {me : MachineEnv L m}
    (hme : me.Ok X0) {rc : ReactCode L m} (hrc : rc.Ok X0) {hd : d.termCoded = true} {he : e.termCoded = true}
    {tbl : Tm (L.sort m.table)} {data : Tm (L.sort d)} {now : Tm .int} {ev : Tm (L.sort e)} {st : Interning}
    (h0 : X0.Le st.tab) (htv : tbl.Valid st.tab) (hdv : data.Valid st.tab) (hnv : now.Valid st.tab)
    (hev : ev.Valid st.tab) :
    Made st (encodeReact L hd he m me rc tbl data now ev st) fun X r =>
      r.1.table.Valid X ∧ SlotsValid X (r.1.starts.map StartSlot.slot) ∧ r.2.Valid X ∧
      ∀ M, (m.instances.toClosure.fits L.count).1 → (m.on.toClosure.fits L.count).1 →
        (m.entry.toClosure.fits L.count).1 →
      ∀ (dat : d.den0 T) (tnow : Int) (evv : e.den0 T) (tblv : m.table.den0 T),
        RelV (T := T) L d (Ty.up _ m.data_isStructureFree dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L e (Ty.up _ m.event_isStructureFree evv) (X.den M ev.id) →
        RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tblv) (X.den M tbl.id) →
        (X.Holds M r.2 ↔ m.instances.appFits L.count (dat, ()) ∧
          allFit (m.instances.fn (dat, ())) (keyFits L.count m (instancesOf m tblv) dat tnow evv)) ∧
        (X.Holds M r.2 →
          (∃ tbl', RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl') (X.den M r.1.table.id) ∧
            instancesIn m tbl' = (Step.machineStep dat tnow evv m (instancesIn m tblv)).1) ∧
          ∃ svX E, SlotsDen X M (r.1.starts.map StartSlot.slot) svX ∧
            Holds2 (EStart (L := L) m (instancesOf m tblv) dat tnow evv) E svX ∧
            E.Perm (Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ()))))) := by
  have hpl := Ty.isKeyable_of_orderable _ hor
  have hkd := m.key_isStructureFree
  have hbagT : (Ty.bag m.key).isStructureFree T = true := by simp [hkd]
  have heq : ∀ M, EqOk T M L X0 m.key me.checks.keyEq := hme.2.1.1
  simp only [encodeReact]
  refine Made.bind' (instances_exact m hbagT hrc h0 (Code.Valid.ofSorted hd hdv)) fun bc st1 h1 hbc => ?_
  obtain ⟨bag, c0⟩ := bc
  have hb1 := hbc _ (TermTable.Le.refl _)
  have hbagv : Tm.Valid st1.tab (s := L.sort (.bag m.key)) bag := hb1.1.sorted (Code.sorted?_eq (h := rfl))
  refine Made.bind' (knownSlotsAll_made hbagv) fun SB st2 h2 hSB => ?_
  have hSB2 := hSB _ (TermTable.Le.refl _)
  refine Made.bind' (instSlotsOf_made (L := L) m (dt := me.table.dt) (n := me.table.n) (htv.le (h1.trans h2)))
    fun So st3 h3 hSo => ?_
  have hSo3 := hSo _ (TermTable.Le.refl _)
  refine Made.bind' (firstSlots_made heq (h0.trans (h1.trans (h2.trans h3))) (prev := []) (fun _ h => nomatch h)
    (hSB2.1.le h3)) fun firsts st4 h4 hfs => ?_
  have hfs4 := hfs _ (TermTable.Le.refl _)
  have l4 : st.tab.Le st4.tab := h1.trans (h2.trans (h3.trans h4))
  refine Made.bind' (Made.mapM (R := ReactAtOk m So data now ev) (SB.zip firsts) fun p hp st' h' => ?_)
    fun slots st5 h5 hsl => ?_
  · obtain ⟨⟨f, kt, ⟨⟩⟩, first⟩ := p
    have hv := hSB2.1 _ (List.of_mem_zip hp).1
    have l' : st.tab.Le st'.tab := l4.trans h'
    have hra := reactAt_made m hpl heq hrc me.checks.context.1 me.next (So := So) (init := me.checks.init)
      (dflt := me.stateDefault.term) (nilT := me.checks.nil.1) (evc := Code.ofSorted e ev he) (first := first)
      (h0.trans l') (hSo3.1.le (h4.trans h')) (hme.2.1.2.2.2.1.le (h0.trans l')) (hme.2.2.1.le (h0.trans l'))
      (hme.2.1.2.1.le (h0.trans l')) (hdv.le l') (hnv.le l') (Code.Valid.ofSorted he (hev.le l'))
      (hv.1.le ((h3.trans h4).trans h')) (hv.2.1.le ((h3.trans h4).trans h'))
    refine hra.mono fun X r hX h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      fun M hon hen dat tnow evv tblv sv ys hdat hnw hevr hSd hp hy => ?_⟩
    have lX : st'.tab.Le X := hra.le.trans hX
    have hevR : Smt.Rel (T := T) M L st'.tab e (Ty.up _ m.event_isStructureFree evv) (Code.ofSorted e ev he) :=
      (rel_ofSorted _).2 ⟨hev.le l', by rw [← TermTable.den_le lX M (hev.le l').1]; exact hevr⟩
    have hini := (hme.2.1.2.2.2.2 M)
    rw [← TermTable.den_le (h0.trans (l'.trans lX)) M hme.2.1.2.2.2.1.1] at hini
    have hnl := ((hme.2.1.2.2.1 M).le (h0.trans (l'.trans lX))).2
    obtain ⟨hfree, hocc⟩ := h.2.2.2.2.2 M hon hen dat tnow evv tblv sv ys hdat hnw hevR hini hnl hSd hp hy
    exact ⟨h.1, h.2.1, hfree, hocc⟩
  have hsl5 := hsl _ (TermTable.Le.refl _)
  have hR5 : ∀ o ∈ slots, ∃ p ∈ SB.zip firsts, ReactAtOk m So data now ev p st5.tab o :=
    fun o ho => forall2_mem_right hsl5 o ho
  have l15 : st1.tab.Le st5.tab := h2.trans (h3.trans (h4.trans h5))
  refine Made.bind' (B.lit_made false) fun ff st6 h6 hff => ?_
  have hpadV : SlotsValid st6.tab ((slots.map (·.1.1) ++ List.replicate (me.table.n - me.instances.n)
      (⟨ff, me.keyDefault.term, me.stateDefault.term⟩ : InstanceSlot L m)).map InstanceSlot.slot) := by
    rw [List.map_append, slotsValid_append]
    refine ⟨fun sl hs => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hi
      obtain ⟨⟨⟨f, kt, ⟨⟩⟩, first⟩, hp, hr⟩ := hR5 o ho
      obtain ⟨hfl, hky, hent, -⟩ := hr
      have hmem := List.of_mem_zip hp
      refine ⟨?_, ?_, hent.le h6, trivial⟩
      · show o.1.1.flag.Valid _; rw [hfl]; exact (hfs4.1 _ hmem.2).le (h5.trans h6)
      · show o.1.1.key.Valid _; rw [hky]; exact (hSB2.1 _ hmem.1).2.1.le ((h3.trans h4).trans (h5.trans h6))
    · rw [List.map_replicate]
      exact slotsValid_replicate (sl := InstanceSlot.slot (⟨ff, me.keyDefault.term, me.stateDefault.term⟩ : InstanceSlot L m)) ⟨(hff _ (TermTable.Le.refl _)).1,
        hme.2.2.2.le (h0.trans (h1.trans (l15.trans h6))), hme.2.2.1.le (h0.trans (h1.trans (l15.trans h6))), trivial⟩ _
  refine Made.bind' (slotsTerm_made hpadV) fun t st7 h7 ht => ?_
  have hc7 : ∀ a ∈ slots.map (·.2), a.Valid st7.tab := by
    intro a ha
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p, -, hr⟩ := hR5 o ho
    exact hr.2.2.2.2.1.le (h6.trans h7)
  refine Made.bind' (B.allT_made hc7) fun all st8 h8 hall => ?_
  refine Made.bind' (B.andT_holds (hb1.2.1.le (l15.trans (h6.trans (h7.trans h8)))) (hall _ (TermTable.Le.refl _)).1)
    fun cond st9 h9 hcond => Made.pure' fun X hX => ?_
  have hslX := hsl X (by le_chain)
  refine ⟨(ht X (by le_chain)).1, fun sl hs => ?_, (hcond X hX).1,
    fun M hfi hon hen dat tnow evv tblv hdat hnw hevr htb => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hi
    obtain ⟨⟨⟨f, kt, ⟨⟩⟩, first⟩, hp, hr⟩ := forall2_mem_right hslX o ho
    obtain ⟨hfl, hky, -, hfx, -⟩ := hr
    have hmem := List.of_mem_zip hp
    refine ⟨?_, ?_, hfx, trivial⟩
    · show o.1.1.flag.Valid _; rw [hfl]; exact (hfs4.1 _ hmem.2).le (by le_chain)
    · show o.1.1.key.Valid _; rw [hky]; exact (hSB2.1 _ hmem.1).2.1.le (by le_chain)
  have tr : ∀ {s : SmtSort} {u : Tm s} {S : TermTable}, u.Valid S → S.Le X → X.den M u.id = S.den M u.id :=
    fun hu hle => TermTable.den_le hle M hu.1
  have hdc : Smt.Rel (T := T) M L st.tab d (Ty.up _ m.data_isStructureFree dat) (Code.ofSorted d data hd) :=
    (rel_ofSorted _).2 ⟨hdv, by rw [← tr hdv (by le_chain)]; exact hdat⟩
  obtain ⟨hc0x, hbagR⟩ := (hbc X (by le_chain)).2.2 M hfi dat hdc
  have hcondX : X.Holds M cond ↔ X.Holds M c0 ∧ ∀ a ∈ slots.map (·.2), X.Holds M a := by
    rw [(hcond X hX).2 M, (hall X (by le_chain)).2 M]
  have hbagF : X.Holds M c0 → ∃ svB ysB, SlotsDen X M SB svB ∧ Holds2 (EBag L m.key) ysB svB ∧
      ysB.Perm (Ty.up _ hbagT (m.instances.fn (dat, ()))) := by
    intro hc0
    obtain ⟨sv, ys, hv, hl, hw, hp, hh⟩ := bag_view (hbagR hc0) me.instances.h
    obtain ⟨svB, hSd, hHy⟩ := SlotsDen.holds2 (slotReads_den ((hSB X (by le_chain)).2.2 M sv hv hl hw)) hh
    exact ⟨svB, ys, hSd, hHy, hp⟩
  have htR : Smt.Rel (T := T) M L X (.table m.key m.state) (Ty.up _ m.table_isStructureFree tblv) tbl :=
    ⟨htv.le (by le_chain), htb⟩
  obtain ⟨svT, ysT, hvT, hlT, hwT, hpT, hhT⟩ := table_view htR me.table.h
  have hSoX := (hSo X (by le_chain)).2.2 M svT hvT hlT hwT
  have hreacts : Forall2 (SlotReacts X M m tblv dat tnow evv) (SB.zip firsts) slots :=
    forall2_imp (fun p o h => h.2.2.2.2.2 M hon hen dat tnow evv tblv svT ysT hdat hnw hevr hSoX hpT hhT) hslX
  have Q : X.Holds M c0 → ((∀ a ∈ slots.map (·.2), X.Holds M a) ↔
      allFit (m.instances.fn (dat, ())) (keyFits L.count m (instancesOf m tblv) dat tnow evv)) := by
    intro hc0
    obtain ⟨svB, ysB, hSd, hHy, hpB⟩ := hbagF hc0
    have hF := forall2_zip_left (Nat.le_of_eq hfs4.2.1.symm) hreacts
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
    hSd hHy trivial trivial ((hfs X (by le_chain)).2.2 M) hreacts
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
    by simpa [List.map_map, Function.comp_def, StartSlot.slot] using hXs, hhX, hEp⟩
  have hpad := slotsDen_replicate (X := X) (M := M) (ss := [L.sort m.key, L.sort m.state]) false
    (me.keyDefault.term, me.stateDefault.term, ()) ((hff X (by le_chain)).2 M) (me.table.n - me.instances.n)
  have hlS : svN.length = me.instances.n := by rw [hlN, hSB2.2.1]
  have hden := (ht X (by le_chain)).2 M _ (by
    rw [List.map_append, List.map_replicate]; exact slotsDen_append hN hpad)
  have hocc : occupied (svN ++ List.replicate (me.table.n - me.instances.n)
      (false, SlotItems.dens X M (ss := [L.sort m.key, L.sort m.state]) (me.keyDefault.term, me.stateDefault.term, ()))) =
      occupied svN := by
    simp [occupied, List.filterMap_append]
  have hup : (Ty.up (T := T) _ m.table_isStructureFree (m.tableOf S)).1 =
      (instEntries m S.1).map fun p => (Ty.up (T := T) _ hkd p.1, Ty.up _ m.state_isStructureFree p.2) :=
    Ty.up_table (T := T) m.key m.state m.table_isStructureFree hkd m.state_isStructureFree (m.tableOf S)
  refine (table_mk me.table.h (ht X (by le_chain)).1 hden ?_ ?_ (ys := E.map (entryUp m (instancesOf m tblv) dat tnow evv))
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
