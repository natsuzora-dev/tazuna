import Tazuna.Smt.Shown

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {e : Ty}

def entryIds (d : Nat) {t : TermTable} (entry : TmIn t (.dt d)) : List (PendingShape T e) → Nat → Grown t (PairsIn L)
  | [], _ => .pure .nil
  | sh :: shs, k =>
    (idsT L T sh.payload ((Read.of entry).field k 1)).bind fun h1 ps =>
    (guardIds ((Read.of (entry.lift h1)).test k) ps).bind fun h2 qs =>
    (entryIds d (entry.lift (h1.trans h2)) shs (k + 1)).bind fun h3 rs =>
    .pure ((qs.lift h3).append rs)

def newsIdsT {v : ServiceV T} (lf : LayoutFacts v) {t : TermTable}
    (news : SlotsIn t [L.sort (.dsl .fresh []), L.sort (pendingEntry T)]) : Grown t (PairsIn L) :=
  match L.find? (pendingEntry T) with
  | some _ => slotsIds news fun xs => entryIds L (L.dtOf (pendingEntry T)) xs.snd lf.shapes 0
  | none => .pure .nil

end

section
variable {M : SolverModel} {L : Layout} {e : Ty}

theorem mem_flatMap_of_forall2 {α β γ : Type} {R : α → β → Prop} {g : β → List γ} {c : γ}
    (hu : ∀ a b b', R a b → R a b' → (c ∈ g b ↔ c ∈ g b')) : {as : List α} → {bs : List β} → Forall2 R as bs →
    (c ∈ bs.flatMap g ↔ ∃ a ∈ as, ∃ b, R a b ∧ c ∈ g b)
  | [], [], _ => by simp
  | a :: as, b :: bs, ⟨h1, h2⟩ => by
    rw [List.flatMap_cons, List.mem_append, mem_flatMap_of_forall2 hu h2]
    constructor
    · rintro (h | ⟨a', ha', b', hr, hc⟩)
      · exact ⟨a, List.mem_cons_self, b, h1, h⟩
      · exact ⟨a', List.mem_cons_of_mem _ ha', b', hr, hc⟩
    · rintro ⟨a', ha', b', hr, hc⟩
      rcases List.mem_cons.1 ha' with rfl | ha'
      · exact .inl ((hu _ _ _ hr h1).1 hc)
      · exact .inr ⟨a', ha', b', hr, hc⟩

theorem writes_one {ds : List (String × (ExternalDeclaredV T))} {x : (Requester T × RequestV T e) × Nat} {p p' : Step.Pending T e}
    (h : Step.Writes ds x p) (h' : Step.Writes ds x p') : p = p' := by
  obtain ⟨r, o, h1, h2, rfl⟩ := h
  obtain ⟨r', o', h1', h2', rfl⟩ := h'
  rw [h1] at h1'
  cases h1'
  rw [h2] at h2'
  cases h2'
  rfl

abbrev linesIds (ps : List (Step.Pending T e)) : List IdV :=
  ps.flatMap fun p => Ir.idsOf p.request.payload p.request.value

theorem down_snd_fst {a b : Ty} {rest : List Ty} (h : (Ty.tuple (a :: b :: rest)).isStructureFree T = true)
    (hb : b.isStructureFree T = true) (x : Ty.dens T (a :: b :: rest)) : (Ty.down _ h x).2.1 = Ty.down b hb x.2.1 := by
  have ha : a.isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).1
  have hbr : (Ty.tuple (b :: rest)).isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).2
  have hr : (Ty.tuple rest).isStructureFree T = true := (Bool.and_eq_true _ _ ▸ hbr).2
  have e1 := congrArg (fun p => p.2.1) (Ty.up_tuple (T := T) a (b :: rest) h ha hbr (Ty.down _ h x))
  have e2 := congrArg (fun p => p.1) (Ty.up_tuple (T := T) b rest hbr hb hr (Ty.down _ h x).2)
  have h0 : (Ty.up _ h (Ty.down _ h x)).2.1 = x.2.1 := congrArg (fun p => p.2.1) (Ty.up_down _ h x)
  have h1 : x.2.1 = Ty.up b hb (Ty.down _ h x).2.1 := h0.symm.trans (e1.trans e2)
  exact (Ty.down_up b hb _).symm.trans (congrArg (Ty.down b hb) h1.symm)

theorem pending_ids {sh : PendingShape T e} (id : Nat) (fx : Ty.dens T sh.fields) (i : IdV) :
    i ∈ Ir.idsOf (sh.pending id fx).request.payload (sh.pending id fx).request.value ↔ i ∈ idsV sh.payload fx.2.1 := by
  have hr : (Ty.tuple sh.toExternalShape.fields).isStructureFree T = true := sh.hfields
  have hin : sh.payload.isStructureFree T = true := by
    simp only [ExternalShape.fields, Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hr; exact hr.1
  show i ∈ Ir.idsOf sh.payload (Ty.down (.tuple (.tuple sh.ks :: sh.payload :: [.tuple sh.ensuresΓ,
    .tuple sh.responseΓ])) sh.hStructureFree fx).2.1 ↔ _
  rw [down_snd_fst sh.hStructureFree hin fx]
  exact idsOf_down hin _ i

end

section
variable {L : Layout} {e : Ty}
open TermTable

theorem AdmitIn.admitted_keeps {t : TermTable} (a : AdmitIn t) :
    a.admitted.Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.val.callerOk ∧ ∀ p ∈ a.val.rules, X.Holds M p.2) := by
  unfold AdmitIn.admitted
  refine Grown.Keeps.bind (G.allT_holds _ _) fun h1 al hal => ?_
  refine (G.andT_holds _ _).mono fun X hX hc M => ?_
  rw [hc M, TmIn.tm_mk, hal X ((G.andT _ _).le.trans hX) M, List.forall_mem_map]

theorem entryIds_keeps {d : Nat} : (shs : List (PendingShape T e)) → (k0 : Nat) → {t : TermTable} → (entry : TmIn t (.dt d)) →
    (entryIds L d entry shs k0).Keeps fun X ps => ∀ M,
      (∀ j vals, X.den M entry.id = .ctor d j vals → j < k0 → IdsExact (T := T) X M L ps.val []) ∧
      ∀ (id : Nat) (x : Ty.alts T (pendingAlts k0 shs)),
        RelAlts (T := T) L d k0 (pendingAlts k0 shs) x (X.den M entry.id) →
        IdsExact (T := T) X M L ps.val (Ir.idsOf (pendingOf shs id x).request.payload (pendingOf shs id x).request.value)
  | [], _, _, _ => fun _ _ _ => ⟨fun _ _ _ _ => .nil, fun _ x => nomatch x⟩
  | sh :: shs, k0, t, entry => by
    unfold entryIds
    refine Grown.Keeps.bind (ids_keeps sh.payload (Read.When.field (Read.when_of entry fun _ => True) k0 1)) fun h1 ps hps => ?_
    refine Grown.Keeps.bind (guardIds_keeps (T := T) _ _ (C := fun _ M => (entry.den M).is d k0 = true)
      (E := fun _ => True) fun X hX M hE => ?_) fun h2 qs hqs => ?_
    · rw [← TmIn.den_lift entry h1]
      exact (Read.When.test (Read.when_of (entry.lift h1) fun _ => True) k0 (.refl _)) X hX M hE
    refine Grown.Keeps.bind (entryIds_keeps shs (k0 + 1) _) fun h3 rs hrs X hX M => ?_
    have hden : X.den M entry.id = entry.den M := entry.den_at (by le_chain) M
    have hqs := hqs X (h3.trans hX) M trivial
    have hrs := hrs X hX M
    refine ⟨fun j vals hw hj => ?_, fun id x hv => ?_⟩
    · exact (hqs.1 (by rw [← hden, hw]; simp [Val.is]; omega)).append (hrs.1 j vals hw (by omega))
    · cases x with
      | inl fx =>
        obtain ⟨vals, hx, hvs⟩ := hv
        obtain ⟨w0, ws0, h0, -, hws⟩ := hvs
        obtain ⟨w1, ws1, h1', hw1, -⟩ := hws
        subst h0 h1'
        have hx' := hden.symm.trans hx
        have h := (hqs.2 _ (by simp [hx', Val.is])
          (hps X (h2.trans (h3.trans hX)) M ⟨trivial, by simp [hx', Val.is]⟩ _ (by
            show RelV _ _ _ (M.sel d k0 1 (entry.den M)); rw [hx']; simpa using hw1))).append
          (hrs.1 k0 _ hx (by omega))
        simp only [List.append_nil] at h
        exact h.congr fun i => (pending_ids id fx i).symm
      | inr y =>
        obtain ⟨j, _, hx, hj⟩ := relAlts_index d (k0 + 1) _ y _ hv
        have h := (hqs.1 (by rw [← hden, hx]; simp [Val.is]; omega)).append (hrs.2 id y hv)
        show IdsExact X M L (qs.val ++ rs.val) _
        simpa [pendingOf] using h

theorem eventIds_keeps {v : ServiceV T} {t : TermTable} (S : SlotsIn t [L.sort v.event]) :
    (slotsIds S fun xs => idsT L T v.event (.of xs.fst)).Keeps fun X ps =>
      ∀ M evs, EventsRel X M L S.val evs → IdsExact (T := T) X M L ps.val (evs.flatMap (Ir.idsOf v.event)) :=
  (idsSlots1_keeps S (ids_keeps v.event)).mono fun _ _ h M evs ⟨sv, hd, hh⟩ => (h M sv _ hd hh).congr fun i =>
    (mem_flatMap_map (Ty.up v.event v.event_isStructureFree)
      (fun y => idsOf_up v.event v.event_isStructureFree y i) evs).symm

theorem newsIdsT_keeps {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} {news : List (PendingSlot L T)}
    (hn : SlotsValid t (news.map PendingSlot.slot)) :
    (newsIdsT L lf ⟨news.map PendingSlot.slot, hn⟩).Keeps fun X ps => ∀ M ds reqs n0 written,
      NewsRel X M L lf ds news reqs n0 → Forall2 (Step.Writes ds) (reqs.zipIdx n0) written →
      IdsExact (T := T) X M L ps.val (linesIds written) := by
  let f := fun z : (Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table =>
    Ir.idsOf (pendingOf lf.shapes z.1 (lf.entry z.2)).request.payload (pendingOf lf.shapes z.1 (lf.entry z.2)).request.value
  have hex : (newsIdsT L lf ⟨news.map PendingSlot.slot, hn⟩).Keeps fun X ps => ∀ M sv zs,
      SlotsDen X M (news.map PendingSlot.slot) sv →
      Holds2 (ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T)) zs sv →
      IdsExact (T := T) X M L ps.val (zs.flatMap f) := by
    unfold newsIdsT
    rcases hf : L.find? (pendingEntry T) with _ | ⟨dP, nP⟩
    · intro X _ M sv zs _ hh
      cases zs with
      | nil => exact .nil
      | cons z zs =>
        exfalso
        unfold Holds2 at hh
        match h : occupied sv, hh with
        | o :: os, ⟨⟨zk, zv, _, _, hr⟩, _⟩ =>
          obtain ⟨dP, nP, hf', _⟩ := (lf.relV_entry _ _).1 hr
          exact absurd (hf.symm.trans hf') (by simp)
    have e := Layout.dtOf_eq hf
    refine slotsIds_keeps _ _ fun xs => (entryIds_keeps lf.shapes 0 _).mono fun X _ h M z ⟨zk, zv, hz, _, hrv⟩ => ?_
    simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
    obtain ⟨dP', nP', hf', hra⟩ := (lf.relV_entry _ _).1 hrv
    obtain ⟨rfl, -⟩ : dP = dP' ∧ nP = nP' := by simpa using hf.symm.trans hf'
    rw [← e, ← hz.2] at hra
    exact (h M).2 z.1 (lf.entry z.2) hra
  refine hex.mono fun X _ h M ds reqs n0 written hnr hw => ?_
  obtain ⟨sv, zs, hS, -, hh, xs, hp, hq⟩ := hnr
  refine (h M sv zs hS hh).congr fun i => ?_
  have hu : ∀ (x : (Requester T × RequestV T v.event) × Nat) (p p' : Step.Pending T v.event), Step.Writes ds x p →
      Step.Writes ds x p' → (i ∈ Ir.idsOf p.request.payload p.request.value ↔ i ∈ Ir.idsOf p'.request.payload p'.request.value) :=
    fun x p p' h h' => by rw [writes_one h h']
  rw [mem_flatMap_of_forall2 (R := fun x z => Step.Writes ds x (pendingOf lf.shapes z.1 (lf.entry z.2)))
      (fun x z z' h h' => hu x _ _ h h') (forall2_imp (fun _ _ h => h.2) hq),
    mem_flatMap_of_forall2 (R := Step.Writes ds) (fun x p p' h h' => hu x p p' h h') hw]
  have hq' := forall2_imp (fun _ _ h => h.2) hq
  constructor
  · rintro ⟨x, hx, z, hz, hi⟩
    obtain ⟨p, -, hpw⟩ := forall2_mem_left hw x (hp.mem_iff.1 hx)
    exact ⟨x, hp.mem_iff.1 hx, p, hpw, (hu x _ _ hz hpw).1 hi⟩
  · rintro ⟨x, hx, p, hpw, hi⟩
    obtain ⟨z, -, hz⟩ := forall2_mem_left hq' x (hp.mem_iff.2 hx)
    exact ⟨x, hp.mem_iff.2 hx, z, hz, (hu x _ _ hpw hz).1 hi⟩

/-- An event line's step's first event slot, which holds, holds the event its `wrap` makes. -/
theorem eventsRel_wrapped {v : ServiceV T} {X : TermTable} {M : SolverModel} {i : Fin v.subscriptions.length}
    {value : (v.subscriptions.get i).event.den0 T} {f : Tm .bool} {y : SlotItems [L.sort v.event]}
    {rest : List (Slot [L.sort v.event])} {evs : List (v.event.den0 T)} (hf : X.den M f.id = .bool true)
    (h : EventsRel X M L ((f, y) :: rest) evs) :
    EventsRel X M L (((f, y) :: rest).drop 1) ((Input.event i value).shownEvents evs) := by
  obtain ⟨sv, hS, hh⟩ := h
  match sv, evs, hS with
  | (b, vs) :: sv', e :: evs', ⟨hb, _, hS'⟩ =>
    have hb : b = true := by rw [hf] at hb; simpa using hb.symm
    subst hb
    simp only [Holds2, occupied, List.filterMap_cons, ite_true, List.map_cons, Forall2] at hh
    exact ⟨sv', hS', hh.2⟩
  | (b, vs) :: sv', [], ⟨hb, _, _⟩ =>
    have hb : b = true := by rw [hf] at hb; simpa using hb.symm
    subst hb
    simp [Holds2, occupied, Forall2] at hh

/-- The ids a step's end shows: those of the event slots `S` that are out lines, and of the requests it sends. -/
def FinishIn.shownT {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (S : List (Slot [L.sort v.event]))
    (fo : FinishIn L v lf t) (hS : SlotsValid t S) : Grown t (PairsIn L) :=
  (slotsIds ⟨S, hS⟩ fun xs => idsT L T v.event (.of xs.fst)).bind fun h1 ps =>
  (newsIdsT L lf ⟨fo.val.news.map PendingSlot.slot, fo.valid.2.2.2.1.le h1⟩).bind fun h2 qs =>
  .pure ((ps.lift h2).append qs)

/-- The ids a step's end shows, of the event slots `S` that hold the events the input `x` writes. -/
theorem FinishIn.shownT_keeps {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (S : List (Slot [L.sort v.event]))
    (fo : FinishIn L v lf t) (hS : SlotsValid t S) :
    (fo.shownT S hS).Keeps fun X ps => ∀ M (s0 : State v) a r, Finished X M L lf fo.val s0 a r →
      (∀ f, r.outcome ≠ .halted (.fault f)) → a.events = [] → a.out = [] → ∀ x : Input v,
      (∀ evs, EventsRel X M L fo.val.events evs → EventsRel X M L S (x.shownEvents evs)) →
      IdsExact (T := T) X M L ps.val (r.shownIds x) := by
  unfold FinishIn.shownT
  refine Grown.Keeps.bind (eventIds_keeps ⟨S, hS⟩) fun h1 ps hps => ?_
  refine Grown.Keeps.bind (newsIdsT_keeps _) fun h2 qs hqs => ?_
  intro X hX M s0 a r hF hnf ha ho x hSx
  obtain ⟨-, hF⟩ := hF
  split at hF
  · subst hF; exact absurd rfl (hnf _)
  · split at hF
    · subst hF; exact absurd rfl (hnf _)
    · obtain ⟨e, hE⟩ := hF
      obtain ⟨reqs, hn, hw⟩ := hE.news
      rw [hE.result]
      refine ((hps X (h2.trans hX) M _ (hSx _ hE.events)).append (hqs X hX M _ _ _ _ hn hw)).congr fun i => ?_
      simp [Stepped.shownIds, EndVals.result, ha, ho, List.flatMap_map, Step.Pending.line]

/-- The ids the step's output shows. Every guard is built only where there are ids to show under it. -/
def StepOutIn.shownT {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable} (inp : SymInput L v lf n)
    (o : StepOutIn L v lf inp.stepKind t) : Grown t (PairsIn L) :=
  match inp, o.val, o.valid with
  | .command i _ _, .command co, ho =>
    (AdmitIn.admitted ⟨co.toAdmitOut, ho.1⟩).bind fun h1 ad =>
    (idsT L T (v.commands.get i).rejection (.of ⟨co.decided.rejection.id, ho.2.1.2.1.le h1⟩)).bind fun h2 rp =>
    (guardIds ⟨fun h => (G.not ⟨co.decided.ok.id, ho.2.1.1.le (by le_chain)⟩).bind fun h3 nk =>
      G.andT (ad.lift (by le_chain)) nk⟩ rp).bind fun h3 rej =>
    (FinishIn.shownT co.finish.events ⟨co.finish, ho.2.2.le (by le_chain)⟩ (ho.2.2.2.2.1.le (by le_chain))).bind fun h4 fp =>
    (guardIds ⟨fun h => (G.allT (co.decided.ensures.map (·.2)) fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact (ho.2.1.2.2.2 p hp).le (by le_chain)).bind fun h5 al =>
      (G.andT ⟨co.decided.ok.id, ho.2.1.1.le (by le_chain)⟩ al).bind fun h6 b =>
      G.andT (ad.lift (by le_chain)) b⟩ fp).bind fun h5 fin =>
    .pure ((rej.lift (by le_chain)).append fin)
  | .query i _ _, .query qo, ho =>
    (idsT L T (v.queries.get i).result (.of ⟨qo.result.id, ho.2⟩)).bind fun h1 rp =>
    guardIds ⟨fun h => AdmitIn.admitted ⟨qo.toAdmitOut, ho.1.le (h1.trans h)⟩⟩ rp
  | .response .., .response ao, ho =>
    (FinishIn.shownT ao.finish.events ⟨ao.finish, ho.2.2⟩ ho.2.2.2.2.1).bind fun h1 fp =>
    guardIds (.of ⟨ao.holds.id, ho.2.1.le h1⟩) fp
  | .event .., .event fo, ho => FinishIn.shownT (fo.events.drop 1) ⟨fo, ho⟩ fun sl hsl => ho.2.2.1 sl (List.mem_of_mem_drop hsl)
  | .clock .., .clock co, ho | .timer .., .clock co, ho =>
    (FinishIn.shownT co.finish.events ⟨co.finish, ho.2.2⟩ ho.2.2.2.2.1).bind fun h1 fp =>
    guardIds ⟨fun h => ClockIn.taken ⟨co, ClockOut.Valid.le ho (h1.trans h)⟩⟩ fp

theorem StepOutIn.shownT_keeps {v : ServiceV T} {lf : LayoutFacts v} [Runnable v] {n : Nat} {t : TermTable}
    (hc : v.caller.isStructureFree T = true) (inp : SymInput L v lf n) (o : StepOutIn L v lf inp.stepKind t) :
    (o.shownT inp).Keeps fun X ps => ∀ M (x : Input v) (s : State v),
      inp.decode M L hc = some x → o.val.Rel X M L lf s x (step v s x) →
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) → IdsExact (T := T) X M L ps.val ((step v s x).shownIds x) := by
  obtain ⟨o, ho⟩ := o
  cases inp with
  | command i ci ii =>
    cases o
    rename_i co
    unfold StepOutIn.shownT
    dsimp only
    refine Grown.Keeps.bind (AdmitIn.admitted_keeps _) fun h1 ad had => ?_
    refine Grown.Keeps.bind (ids_keeps _ (Read.when_of _ fun _ => True)) fun h2 rp hrp => ?_
    refine Grown.Keeps.bind (Q' := fun X (rej : PairsIn L _) => ∀ M,
        (¬ ((X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧ ¬ X.Holds M co.decided.ok) →
          IdsExact (T := T) X M L rej.val []) ∧
        ∀ l, ((X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧ ¬ X.Holds M co.decided.ok) →
          IdsExact (T := T) X M L rp.val l → IdsExact (T := T) X M L rej.val l) ?_ fun h5 rej hrej => ?_
    · refine (guardIds_keeps (E := fun _ => True) (C := fun X M => (X.Holds M co.callerOk ∧
        ∀ p ∈ co.rules, X.Holds M p.2) ∧ ¬ X.Holds M co.decided.ok) _ _ ?_).mono fun X _ h M => h M trivial
      dsimp only
      refine Grown.Keeps.bind (G.not_holds _) fun h3 nk hnk X hX M _ => ?_
      have x3 := (Grown.le _).trans hX
      rw [G.andT_holds _ _ X hX M, TmIn.lift_tm, had X (h2.trans (h3.trans x3)) M, hnk X x3 M]
      rfl
    refine Grown.Keeps.bind (FinishIn.shownT_keeps _ _ _) fun h6 fp hfp => ?_
    refine Grown.Keeps.bind (Q' := fun X (fin : PairsIn L _) => ∀ M,
        (¬ ((X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧ X.Holds M co.decided.ok ∧
          ∀ p ∈ co.decided.ensures, X.Holds M p.2) → IdsExact (T := T) X M L fin.val []) ∧
        ∀ l, ((X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧ X.Holds M co.decided.ok ∧
          ∀ p ∈ co.decided.ensures, X.Holds M p.2) →
          IdsExact (T := T) X M L fp.val l → IdsExact (T := T) X M L fin.val l) ?_ fun h10 fin hfin => ?_
    · refine (guardIds_keeps (E := fun _ => True) (C := fun X M => (X.Holds M co.callerOk ∧
        ∀ p ∈ co.rules, X.Holds M p.2) ∧ X.Holds M co.decided.ok ∧ ∀ p ∈ co.decided.ensures, X.Holds M p.2) _ _ ?_).mono
        fun X _ h M => h M trivial
      dsimp only
      refine Grown.Keeps.bind (G.allT_holds _ _) fun h7 al hal => ?_
      refine Grown.Keeps.bind (G.andT_holds _ _) fun h8 b hb X hX M _ => ?_
      have x8 := (Grown.le _).trans hX
      rw [G.andT_holds _ _ X hX M, TmIn.lift_tm, had X (h2.trans (h5.trans (h6.trans (h7.trans (h8.trans x8))))) M,
        hb X x8 M, hal X (h8.trans x8) M, List.forall_mem_map]
      rfl
    intro X hX M x s hdec hrel hnf
    have l : t.Le X := h1.trans (h2.trans (h5.trans (h6.trans (h10.trans hX))))
    have R1 := hrej X (h6.trans (h10.trans hX)) M
    have R2 := hfin X hX M
    simp only [SymInput.decode] at hdec
    obtain ⟨c, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
    obtain ⟨xi, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
    simp only [StepOut.Rel, CommandOut.Rel] at hrel
    generalize hr : step v s (.command i (Ty.down _ hc c) (Ty.down _ (v.commands.get i).payload_isStructureFree xi)) = r
      at hrel hnf ⊢
    split at hrel
    · rename_i hco
      split at hrel
      · rename_i n ns hb
        subst hrel
        have hbr : ¬ ∀ p ∈ co.rules, X.Holds M p.2 := fun h => by
          rw [← brokenIn_nil, hb] at h; cases h
        exact ((R1.1 fun h => hbr h.1.2).append (R2.1 fun h => hbr h.1.2)).congr
          (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
      · rename_i hb
        have hrs' : ∀ p ∈ co.rules, X.Holds M p.2 := (brokenIn_nil _ _ _).1 hb
        split at hrel
        · rename_i hok
          split at hrel
          · subst hrel; exact absurd rfl (hnf _)
          · rename_i he
            have he' := (brokenIn_nil _ _ _).1 he
            exact ((R1.1 fun h => h.2 hok).append (R2.2 _ ⟨⟨hco, hrs'⟩, hok, he'⟩
              (hfp X (h10.trans hX) M _ _ _ hrel hnf rfl rfl
                (.command i (Ty.down _ hc c) (Ty.down _ (v.commands.get i).payload_isStructureFree xi))
                fun _ h => h))).congr (by simp)
        · rename_i hok
          obtain ⟨-, j, hout, hj⟩ := hrel
          have hq : r.events = [] ∧ r.out = [] := by
            rw [← hr]; exact Step.step_quiet (by rw [hr, hout]; nofun)
          refine ((R1.2 _ ⟨⟨hco, hrs'⟩, hok⟩ (hrp X (h5.trans (h6.trans (h10.trans hX))) M trivial _ (by
              rw [← TmIn.den_at _ (h2.trans (h5.trans (h6.trans (h10.trans hX)))) M]; exact hj))).append
            (R2.1 fun h => hok h.2.1)).congr fun i => ?_
          simp only [Stepped.shownIds, Input.shownEvents, Input.wraps, Bool.false_eq_true, ↓reduceIte, hout, hq.1, hq.2,
            List.flatMap_nil, List.append_nil]
          exact (idsOf_up _ _ j i).symm
    · rename_i hco
      subst hrel
      exact ((R1.1 fun h => hco h.1.1).append (R2.1 fun h => hco h.1.1)).congr
        (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
  | query i ci ii =>
    cases o
    rename_i qo
    unfold StepOutIn.shownT
    dsimp only
    refine Grown.Keeps.bind (ids_keeps _ (Read.when_of _ fun _ => True)) fun h1 rp hrp => ?_
    refine Grown.Keeps.mono (Q := fun X (qs : PairsIn L _) => ∀ M,
        (¬ (X.Holds M qo.callerOk ∧ ∀ p ∈ qo.rules, X.Holds M p.2) → IdsExact (T := T) X M L qs.val []) ∧
        ∀ l, (X.Holds M qo.callerOk ∧ ∀ p ∈ qo.rules, X.Holds M p.2) → IdsExact (T := T) X M L rp.val l →
          IdsExact (T := T) X M L qs.val l) ?_ fun X hX hgs M x s hdec hrel hnf => ?_
    · exact (guardIds_keeps (E := fun _ => True) (C := fun X M => X.Holds M qo.callerOk ∧ ∀ p ∈ qo.rules, X.Holds M p.2)
        _ _ ((AdmitIn.admitted_keeps _).mono fun _ _ h M _ => h M)).mono fun X _ h M => h M trivial
    have l1 := (Grown.le _).trans hX
    have l : t.Le X := h1.trans l1
    have R := hgs M
    simp only [SymInput.decode] at hdec
    obtain ⟨c, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
    obtain ⟨xi, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
    simp only [StepOut.Rel] at hrel
    obtain ⟨_, -, hqs⟩ := Step.query_done s i (Ty.down _ hc c) (Ty.down _ (v.queries.get i).payload_isStructureFree xi)
    have hq1 := congrArg Stepped.events hqs
    have hq2 := congrArg Stepped.out hqs
    obtain ⟨-, hrel⟩ := hrel
    generalize hout : (step v s _).outcome = out at hrel
    cases out with
    | accepted => simp [QueryOut.Rel] at hrel
    | halted out =>
      cases out with
      | invalid ns =>
        have hg : ¬ (X.Holds M qo.callerOk ∧ ∀ p ∈ qo.rules, X.Holds M p.2) := fun h => by
          simp only [QueryOut.Rel, AdmitOut.invalid, show (X.den M qo.callerOk.id).toBool = true from h.1,
            (brokenIn_nil _ _ _).2 h.2, ite_true] at hrel
          cases hrel
        exact (R.1 hg).congr fun i => by
          simp only [Stepped.shownIds, Input.shownEvents, Input.wraps, Bool.false_eq_true, ↓reduceIte]
          rw [hout, hq1, hq2]; simp
      | resolved w =>
        obtain ⟨t', y⟩ := w
        obtain ⟨hinv, ht, hy⟩ := hrel
        subst ht
        have hg : X.Holds M qo.callerOk ∧ ∀ p ∈ qo.rules, X.Holds M p.2 := by
          simp only [AdmitOut.invalid] at hinv
          split at hinv
          · rename_i hco
            split at hinv
            · rename_i hb; exact ⟨hco, (brokenIn_nil _ _ _).1 hb⟩
            · cases hinv
          · cases hinv
        refine (R.2 _ hg (hrp X l1 M trivial _ (by
            show RelV _ _ _ (t.den M qo.result.id); rw [← den_le l M ho.2.1]; exact hy))).congr fun i => ?_
        simp only [Stepped.shownIds, Input.shownEvents, Input.wraps, Bool.false_eq_true, ↓reduceIte]
        rw [hout, hq1, hq2]
        simp only [List.flatMap_nil, List.append_nil]
        exact (idsOf_up _ _ y i).symm
      | _ => simp [QueryOut.Rel] at hrel
  | response k j to value =>
    cases o
    rename_i ao
    unfold StepOutIn.shownT
    dsimp only
    refine Grown.Keeps.bind (FinishIn.shownT_keeps _ _ _) fun h1 fp hfp => ?_
    refine (guardIds_keeps (T := T) (E := fun _ => True) (C := fun X M => X.Holds M ao.holds) _ _
      fun X hX M _ => Iff.rfl).mono fun X hX hgs M x s hdec hrel hnf => ?_
    have R := hgs M trivial
    simp only [SymInput.decode, decodeResponse] at hdec
    split at hdec
    · obtain ⟨w, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      split at hrel
      · rename_i hb
        exact R.2 _ hb (hfp X ((Grown.le _).trans hX) M _ _ _ hrel hnf rfl rfl _ fun _ h => h)
      · rename_i hb
        rw [hrel] at hnf ⊢
        exact (R.1 hb).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · cases hdec
  | event i value =>
    cases o
    rename_i fo
    unfold StepOutIn.shownT
    dsimp only
    refine (FinishIn.shownT_keeps _ _ _).mono fun X _ h M x s hdec hrel hnf => ?_
    simp only [SymInput.decode] at hdec
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
    simp only [StepOut.Rel] at hrel
    obtain ⟨⟨f, y, rest, he, hf⟩, hrel⟩ := hrel
    exact h M _ _ _ hrel hnf rfl rfl _ fun _ h => by rw [he] at h ⊢; exact eventsRel_wrapped hf h
  | clock a =>
    cases o
    rename_i co
    unfold StepOutIn.shownT
    dsimp only
    refine Grown.Keeps.bind (FinishIn.shownT_keeps _ _ _) fun h1 fp hfp => ?_
    refine Grown.Keeps.mono (Q := fun X (qs : PairsIn L _) => ∀ M,
        (¬ (X.Holds M co.timely ∧ X.Holds M co.found) → IdsExact (T := T) X M L qs.val []) ∧
        ∀ l, (X.Holds M co.timely ∧ X.Holds M co.found) → IdsExact (T := T) X M L fp.val l →
          IdsExact (T := T) X M L qs.val l) ?_ fun X hX hgs M x s hdec hrel hnf => ?_
    · exact (guardIds_keeps (E := fun _ => True) (C := fun X M => X.Holds M co.timely ∧ X.Holds M co.found)
        _ _ ((ClockIn.taken_holds _).mono fun _ _ h M _ => h M)).mono fun X _ h M => h M trivial
    have R := hgs M
    obtain ⟨_, rfl, -⟩ := decode_clock hdec
    simp only [StepOut.Rel, ClockOut.Rel] at hrel
    split at hrel
    · rename_i hti
      split at hrel
      · rename_i hfd
        exact R.2 _ ⟨hti, hfd⟩ (hfp X ((Grown.le _).trans hX) M _ _ _ hrel hnf rfl rfl _ fun _ h => h)
      · rename_i hfd
        rw [hrel] at hnf ⊢
        exact (R.1 fun h => hfd h.2).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · rename_i hti
      rw [hrel] at hnf ⊢
      exact (R.1 fun h => hti h.1).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
  | timer j k =>
    cases o
    rename_i co
    unfold StepOutIn.shownT
    dsimp only
    refine Grown.Keeps.bind (FinishIn.shownT_keeps _ _ _) fun h1 fp hfp => ?_
    refine Grown.Keeps.mono (Q := fun X (qs : PairsIn L _) => ∀ M,
        (¬ (X.Holds M co.timely ∧ X.Holds M co.found) → IdsExact (T := T) X M L qs.val []) ∧
        ∀ l, (X.Holds M co.timely ∧ X.Holds M co.found) → IdsExact (T := T) X M L fp.val l →
          IdsExact (T := T) X M L qs.val l) ?_ fun X hX hgs M x s hdec hrel hnf => ?_
    · exact (guardIds_keeps (E := fun _ => True) (C := fun X M => X.Holds M co.timely ∧ X.Holds M co.found)
        _ _ ((ClockIn.taken_holds _).mono fun _ _ h M _ => h M)).mono fun X _ h M => h M trivial
    have R := hgs M
    obtain ⟨_, rfl, -⟩ := decode_timer hdec
    simp only [StepOut.Rel, ClockOut.Rel] at hrel
    split at hrel
    · rename_i hti
      split at hrel
      · rename_i hfd
        exact R.2 _ ⟨hti, hfd⟩ (hfp X ((Grown.le _).trans hX) M _ _ _ hrel hnf rfl rfl _ fun _ h => h)
      · rename_i hfd
        rw [hrel] at hnf ⊢
        exact (R.1 fun h => hfd h.2).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · rename_i hti
      rw [hrel] at hnf ⊢
      exact (R.1 fun h => hti h.1).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])

end

end Tazuna.Smt
