import Tazuna.Smt.Shown

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {e : Ty}

def entryIds (d : Nat) (entry : Tm (.dt d)) : List (PendingShape T e) → Nat → B (List (Tm .bool × Tm (L.sort .id)))
  | [], _ => pure []
  | sh :: shs, k => do
    pure ((← guardIds (B.testK d k entry) (← idsT L T sh.payload (do pure (← B.caseK d k 1 entry).2))) ++
      (← entryIds d entry shs (k + 1)))

def newsIdsT {v : ServiceV T} (lf : LayoutFacts v) (news : List (PendingSlot L T)) :
    B (List (Tm .bool × Tm (L.sort .id))) :=
  match L.find? (pendingEntry T) with
  | some _ => news.flatMapM fun ps => do guardIds (pure ps.flag) (← entryIds L (L.dtOf (pendingEntry T)) ps.entry lf.shapes 0)
  | none => pure []

/-- The ids a step's end shows: those of the event slots `S` that are out lines, and of the requests it sends. -/
def FinishOut.shownT {v : ServiceV T} (lf : LayoutFacts v) (S : List (Slot [L.sort v.event]))
    (fo : FinishOut L v lf) : B (List (Tm .bool × Tm (L.sort .id))) := do
  pure ((← S.flatMapM fun sl => do guardIds (pure sl.1) (← idsT L T v.event (pure sl.2.1))) ++ (← newsIdsT L lf fo.news))

def StepOut.shownT {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} :
    (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind → B (List (Tm .bool × Tm (L.sort .id)))
  | .command i _ _, .command o => do
    let admitted ← o.admitted
    let rej ← guardIds (do B.andT admitted (← B.not o.decided.ok))
      (← idsT L T (v.commands.get i).rejection (pure o.decided.rejection))
    let fin ← guardIds (do B.andT admitted (← B.andT o.decided.ok (← B.allT (o.decided.ensures.map (·.2)))))
      (← o.finish.shownT L lf o.finish.events)
    pure (rej ++ fin)
  | .query i _ _, .query o => do
    guardIds o.admitted (← idsT L T (v.queries.get i).result (pure o.result))
  | .response .., .response o => do guardIds (pure o.holds) (← o.finish.shownT L lf o.finish.events)
  | .event .., .event o => o.shownT L lf (o.events.drop 1)
  | .clock .., .clock o | .timer .., .clock o => do guardIds o.taken (← o.finish.shownT L lf o.finish.events)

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

theorem AdmitOut.admitted_made {a : AdmitOut} {st : Interning} (hok : a.callerOk.Valid st.tab)
    (hrs : ∀ p ∈ a.rules, p.2.Valid st.tab) :
    Made st (a.admitted st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔
      X.Holds M a.callerOk ∧ ∀ p ∈ a.rules, X.Holds M p.2) := by
  unfold AdmitOut.admitted
  refine Made.bind' (allT_rules_made hrs) fun al st1 h1 hal => ?_
  have vo := B.andT_holds (hok.le h1) (hal _ (Le.refl _)).1
  refine vo.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
  rw [hr.2 M, (hal X (vo.le.trans hX)).2 M]

theorem entryIds_exact {d : Nat} {entry : Tm (.dt d)} {st : Interning} (he : entry.Valid st.tab) :
    (shs : List (PendingShape T e)) → (k0 : Nat) →
    Made st (entryIds L d entry shs k0 st) fun X ps => PairsValid X ps ∧ ∀ M,
      (∀ j vals, X.den M entry.id = .ctor d j vals → j < k0 → IdsExact (T := T) X M L ps []) ∧
      ∀ (id : Nat) (x : Ty.alts T (pendingAlts k0 shs)),
        RelAlts (T := T) L d k0 (pendingAlts k0 shs) x (X.den M entry.id) →
        IdsExact (T := T) X M L ps (Ir.idsOf (pendingOf shs id x).request.payload (pendingOf shs id x).request.value)
  | [], k0 => by
    simp only [entryIds]
    exact Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), fun _ => ⟨fun _ _ _ _ => .nil, fun _ x => nomatch x⟩⟩
  | sh :: shs, k0 => by
    simp only [entryIds]
    have hb : BuildsValWhen st (do pure (← B.caseK (s := L.sort sh.payload) d k0 1 entry).2)
        (fun M => True ∧ (st.tab.den M entry.id).is d k0 = true) fun M => M.sel d k0 1 (st.tab.den M entry.id) :=
      ((buildsVal_pure he).when fun _ => True).caseSnd
    refine Made.bind' (ids_exact sh.payload hb) fun ps st1 h1 hps => ?_
    have hg : ∀ st', st1.tab.Le st'.tab → Made st' (B.testK d k0 entry st') fun X c => c.Valid X ∧
        ∀ M, True → (X.Holds M c ↔ (st.tab.den M entry.id).is d k0 = true) := fun st' h' => by
      have hm := B.testK_made (k := k0) entry (he.le (h1.trans h'))
      refine hm.mono fun X c hX hc => ⟨hc.1, fun M _ => ?_⟩
      rw [TermTable.Holds, hc.2 M, den_le (h1.trans (h'.trans (hm.le.trans hX))) M he.1]
      simp [Val.toBool]
    refine Made.bind' (guardIds_made (T := T) hg (hps _ (Le.refl _)).1) fun qs st2 h2 hqs => ?_
    refine Made.bind' (entryIds_exact (he.le (h1.trans h2)) shs (k0 + 1)) fun rs st3 h3 hrs => ?_
    refine Made.pure' fun X hX => ⟨(hqs X (h3.trans hX)).1.append (hrs X hX).1, fun M => ⟨fun j vals hw hj => ?_,
      fun id x hv => ?_⟩⟩
    · have hden : st.tab.den M entry.id = .ctor d j vals := by
        rw [← den_le (h1.trans (h2.trans (h3.trans hX))) M he.1, hw]
      simpa using (((hqs X (h3.trans hX)).2 M trivial).1 (by simp [hden, Val.is]; omega)).append
        (((hrs X hX).2 M).1 j vals hw (by omega))
    · have hden : X.den M entry.id = st.tab.den M entry.id := den_le (h1.trans (h2.trans (h3.trans hX))) M he.1
      cases x with
      | inl fx =>
        obtain ⟨vals, hx, hvs⟩ := hv
        obtain ⟨w0, ws0, h0, -, hws⟩ := hvs
        obtain ⟨w1, ws1, h1', hw1, -⟩ := hws
        subst h0 h1'
        rw [hden] at hx
        have h := (((hqs X (h3.trans hX)).2 M trivial).2 _ (by simp [hx, Val.is])
          ((hps X (h2.trans (h3.trans hX))).2 M ⟨trivial, by simp [hx, Val.is]⟩ _ (by
            show RelV _ _ _ (M.sel d k0 1 (st.tab.den M entry.id)); rw [hx]; simpa using hw1))).append
          (((hrs X hX).2 M).1 k0 _ (by rw [hden, hx]) (by omega))
        simp only [List.append_nil] at h
        exact h.congr fun i => (pending_ids id fx i).symm
      | inr y =>
        obtain ⟨j, _, hx, hj⟩ := relAlts_index d (k0 + 1) _ y _ hv
        have h := (((hqs X (h3.trans hX)).2 M trivial).1 (by rw [← hden, hx]; simp [Val.is]; omega)).append
          (((hrs X hX).2 M).2 id y hv)
        simpa [pendingOf] using h

theorem events_exact {v : ServiceV T} {S : List (Slot [L.sort v.event])} {st : Interning} (hS : SlotsValid st.tab S) :
    Made st ((S.flatMapM fun (sl : Slot [L.sort v.event]) => do guardIds (pure sl.1) (← idsT L T v.event (pure sl.2.1))) st)
      fun X ps =>
      PairsValid X ps ∧ ∀ M evs, EventsRel X M L S evs → IdsExact (T := T) X M L ps (evs.flatMap (Ir.idsOf v.event)) := by
  have hm := Made.flatMapM (R := SlotIds (T := T) (EBag (T := T) L v.event) (idsV v.event)) S
    fun (sl : Slot [L.sort v.event]) (hsl : sl ∈ S) (st' : Interning) (h' : st.tab.Le st'.tab) =>
    idsSlot1_made sl ((hS sl hsl).1.le h') ((hS sl hsl).2.le h') fun hy => ids_exact _ hy
  refine hm.mono fun X qs hX ⟨yss, hf, he⟩ => ?_
  subst he
  refine ⟨PairsValid.flatten fun qs hqs => ?_, fun M evs ⟨sv, hd, hh⟩ =>
    (slots_ids S yss (Ir.forall2_imp (fun _ _ h => h.2 M) hf) sv hd _ hh).congr fun i => ?_⟩
  · obtain ⟨sl, -, hr⟩ := forall2_mem_right hf qs hqs
    exact hr.1
  · exact (mem_flatMap_map (Ty.up v.event v.event_isStructureFree)
      (fun y => idsOf_up v.event v.event_isStructureFree y i) evs).symm

theorem news_exact {v : ServiceV T} {lf : LayoutFacts v} {news : List (PendingSlot L T)} {st : Interning}
    (hn : SlotsValid st.tab (news.map PendingSlot.slot)) :
    Made st (newsIdsT L lf news st) fun X ps => PairsValid X ps ∧ ∀ M ds reqs n0 written,
      NewsRel X M L lf ds news reqs n0 → Forall2 (Step.Writes ds) (reqs.zipIdx n0) written →
      IdsExact (T := T) X M L ps (linesIds written) := by
  let f := fun z : (Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table =>
    Ir.idsOf (pendingOf lf.shapes z.1 (lf.entry z.2)).request.payload (pendingOf lf.shapes z.1 (lf.entry z.2)).request.value
  have hex : Made st (newsIdsT L lf news st) fun X ps => PairsValid X ps ∧ ∀ M sv zs,
      SlotsDen X M (news.map PendingSlot.slot) sv →
      Holds2 (ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T)) zs sv → IdsExact (T := T) X M L ps (zs.flatMap f) := by
    unfold newsIdsT
    rcases hf : L.find? (pendingEntry T) with _ | ⟨dP, nP⟩
    · refine Made.pure' fun X _ => ⟨fun _ h => (nomatch h), fun M sv zs _ hh => ?_⟩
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
    have hm := Made.flatMapM (R := fun (ps : PendingSlot L T) => SlotIds (T := T)
        (ETab (T := lf.table) L (.dsl .fresh []) (pendingEntry T)) f ps.slot)
        (f := fun ps => do guardIds (pure ps.flag) (← entryIds L (L.dtOf (pendingEntry T)) ps.entry lf.shapes 0)) news
      fun (ps : PendingSlot L T) (hps : ps ∈ news) (st' : Interning) (h' : st.tab.Le st'.tab) => by
        have hv := hn ps.slot (List.mem_map_of_mem hps)
        refine Made.bind' (entryIds_exact (hv.2.2.1.le h') lf.shapes 0) fun es st2 h2 hes =>
          guardSlot_made (hv.1.le (h'.trans h2)) (hes _ (Le.refl _)).1 fun X hX M z ⟨zk, zv, hz, _, hrv⟩ => ?_
        simp only [PendingSlot.slot, SlotItems.dens, List.cons.injEq, and_true] at hz
        obtain ⟨dP', nP', hf', hra⟩ := (lf.relV_entry _ _).1 hrv
        obtain ⟨rfl, -⟩ : dP = dP' ∧ nP = nP' := by simpa using hf.symm.trans hf'
        rw [← e, ← hz.2] at hra
        exact ((hes X hX).2 M).2 z.1 (lf.entry z.2) hra
    refine hm.mono fun X qs hX ⟨yss, hf2, he⟩ => ?_
    subst he
    refine ⟨PairsValid.flatten fun qs hqs => ?_, fun M sv zs hd hh => ?_⟩
    · obtain ⟨sl, -, hr⟩ := forall2_mem_right hf2 qs hqs
      exact hr.1
    · exact slots_ids (news.map PendingSlot.slot) yss (forall2_map PendingSlot.slot (fun _ _ h => h.2 M) hf2) sv hd zs hh
  refine hex.mono fun X ps _ h => ⟨h.1, fun M ds reqs n0 written hnr hw => ?_⟩
  obtain ⟨sv, zs, hS, -, hh, xs, hp, hq⟩ := hnr
  refine (h.2 M sv zs hS hh).congr fun i => ?_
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

/-- The ids a step's end shows, of the event slots `S` that hold the events the input `x` writes. -/
theorem finish_exact {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf} {S : List (Slot [L.sort v.event])}
    {st : Interning} (hfo : fo.Valid st.tab) (hS : SlotsValid st.tab S) :
    Made st (fo.shownT L lf S st) fun X ps => PairsValid X ps ∧ ∀ M (s0 : State v) a r, Finished X M L lf fo s0 a r →
      (∀ f, r.outcome ≠ .halted (.fault f)) → a.events = [] → a.out = [] → ∀ x : Input v,
      (∀ evs, EventsRel X M L fo.events evs → EventsRel X M L S (x.shownEvents evs)) →
      IdsExact (T := T) X M L ps (r.shownIds x) := by
  unfold FinishOut.shownT
  refine Made.bind' (events_exact hS) fun ps st1 h1 hps => Made.bind' (news_exact (hfo.2.2.2.1.le h1))
    fun qs st2 h2 hqs => Made.pure' fun X hX => ⟨(hps X (h2.trans hX)).1.append (hqs X hX).1,
      fun M s0 a r hF hnf ha ho x hSx => ?_⟩
  obtain ⟨-, hF⟩ := hF
  split at hF
  · subst hF; exact absurd rfl (hnf _)
  · split at hF
    · subst hF; exact absurd rfl (hnf _)
    · obtain ⟨e, hE⟩ := hF
      obtain ⟨reqs, hn, hw⟩ := hE.news
      rw [hE.result]
      refine (((hps X (h2.trans hX)).2 M _ (hSx _ hE.events)).append ((hqs X hX).2 M _ _ _ _ hn hw)).congr fun i => ?_
      simp [Stepped.shownIds, EndVals.result, ha, ho, List.flatMap_map, Step.Pending.line]


/-- A guard on a term built in `st`: it holds where the term holds in `st`. -/
theorem guard_pure {c : Tm .bool} {st : Interning} (hc : c.Valid st.tab) :
    ∀ st', st.tab.Le st'.tab → Made st' ((pure c : B (Tm .bool)) st') fun X c' => c'.Valid X ∧
      ∀ M, True → (X.Holds M c' ↔ st.tab.Holds M c) := fun _ h' =>
  Made.pure' fun _ hX => ⟨hc.le (h'.trans hX), fun _ _ => Holds.le (h'.trans hX) hc.1⟩

theorem AdmitOut.admitted_guard {a : AdmitOut} {st : Interning} (hok : a.callerOk.Valid st.tab)
    (hrs : ∀ p ∈ a.rules, p.2.Valid st.tab) :
    ∀ st', st.tab.Le st'.tab → Made st' (a.admitted st') fun X c => c.Valid X ∧
      ∀ M, True → (X.Holds M c ↔ st.tab.Holds M a.callerOk ∧ ∀ p ∈ a.rules, st.tab.Holds M p.2) := fun _ h' => by
  have hm := AdmitOut.admitted_made (hok.le h') fun p hp => (hrs p hp).le h'
  refine hm.mono fun X c hX hc => ⟨hc.1, fun M _ => ?_⟩
  have l := h'.trans (hm.le.trans hX)
  rw [hc.2 M, Holds.le l hok.1]
  exact and_congr Iff.rfl (forall₂_congr fun p hp => Holds.le l (hrs p hp).1)

theorem shown_exact {v : ServiceV T} {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {o : StepOut L v lf inp.stepKind} {st : Interning} (ho : o.Valid st.tab) :
    Made st (o.shownT L inp st) fun X ps => PairsValid X ps ∧ ∀ M (x : Input v) (s : State v),
      inp.decode M L hc = some x → o.Rel X M L lf s x (step v s x) →
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) → IdsExact (T := T) X M L ps ((step v s x).shownIds x) := by
  cases inp with
  | command i ci ii =>
    cases o
    rename_i co
    obtain ⟨vok, vrs, vdok, vrej, vens, -, vfin⟩ := ho
    simp only [StepOut.shownT]
    refine Made.bind' (AdmitOut.admitted_made (a := co.toAdmitOut) vok vrs) fun adm st1 h1 hadm => ?_
    have vadm := (hadm _ (Le.refl _)).1
    refine Made.bind' (ids_exact (v.commands.get i).rejection ((buildsVal_pure (vrej.le h1)).when fun _ => True))
      fun rp st2 h2 hrp => ?_
    have hg1 : ∀ st', st2.tab.Le st'.tab → Made st' ((do B.andT adm (← B.not co.decided.ok)) st') fun X c =>
        c.Valid X ∧ ∀ M, True → (X.Holds M c ↔ (st.tab.Holds M co.callerOk ∧ ∀ p ∈ co.rules, st.tab.Holds M p.2) ∧
          ¬ st.tab.Holds M co.decided.ok) := fun st' h' => by
      refine Made.bind' (B.not_made (vdok.le (h1.trans (h2.trans h')))) fun nt st'' h'' hnt => ?_
      have hm := B.andT_holds (vadm.le (h2.trans (h'.trans h''))) (hnt _ (Le.refl _)).1
      refine hm.mono fun X c hX hc => ⟨hc.1, fun M _ => ?_⟩
      have l1 := h2.trans (h'.trans (h''.trans (hm.le.trans hX)))
      rw [hc.2 M, (hadm X l1).2 M, Holds.le (h1.trans l1) vok.1,
        forall₂_congr fun p hp => Holds.le (h1.trans l1) (vrs p hp).1]
      refine and_congr Iff.rfl ?_
      rw [TermTable.Holds, (hnt X (hm.le.trans hX)).2 M, ← Holds.le (h1.trans l1) vdok.1]
      simp [TermTable.Holds, Val.toBool]
    refine Made.bind' (guardIds_made (T := T) hg1 (hrp _ (Le.refl _)).1) fun rej st3 h3 hrej => ?_
    refine Made.bind' (finish_exact (vfin.le (h1.trans (h2.trans h3))) (vfin.2.2.1.le (h1.trans (h2.trans h3))))
      fun fp st4 h4 hfp => ?_
    have hg2 : ∀ st', st4.tab.Le st'.tab → Made st'
        ((do B.andT adm (← B.andT co.decided.ok (← B.allT (co.decided.ensures.map Prod.snd)))) st') fun X c =>
        c.Valid X ∧ ∀ M, True → (X.Holds M c ↔ (st.tab.Holds M co.callerOk ∧ ∀ p ∈ co.rules, st.tab.Holds M p.2) ∧
          st.tab.Holds M co.decided.ok ∧ ∀ p ∈ co.decided.ensures, st.tab.Holds M p.2) := fun st' h' => by
      have l0 := h1.trans (h2.trans (h3.trans (h4.trans h')))
      refine Made.bind' (allT_rules_made fun p hp => (vens p hp).le l0) fun al st5 h5 hal => ?_
      refine Made.bind' (B.andT_holds (vdok.le (l0.trans h5)) (hal _ (Le.refl _)).1) fun b st6 h6 hb => ?_
      have hm := B.andT_holds (vadm.le ((h2.trans (h3.trans (h4.trans h'))).trans (h5.trans h6))) (hb _ (Le.refl _)).1
      refine hm.mono fun X c hX hc => ⟨hc.1, fun M _ => ?_⟩
      have l6 := hm.le.trans hX
      have l := l0.trans (h5.trans (h6.trans l6))
      rw [hc.2 M, (hadm X ((h2.trans (h3.trans (h4.trans h'))).trans (h5.trans (h6.trans l6)))).2 M,
        (hb X l6).2 M, (hal X (h6.trans l6)).2 M, Holds.le l vok.1, Holds.le l vdok.1,
        forall₂_congr fun p hp => Holds.le l (vrs p hp).1, forall₂_congr fun p hp => Holds.le l (vens p hp).1]
    refine Made.bind' (guardIds_made (T := T) hg2 (hfp _ (Le.refl _)).1) fun fin st5 h5 hfin => ?_
    refine Made.pure' fun X hX => ⟨(hrej X (h4.trans (h5.trans hX))).1.append (hfin X hX).1,
      fun M x s hdec hrel hnf => ?_⟩
    have l := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans hX))))
    have eok := Holds.le l vok.1 (M := M)
    have edok := Holds.le l vdok.1 (M := M)
    have ers : (∀ p ∈ co.rules, X.Holds M p.2) ↔ ∀ p ∈ co.rules, st.tab.Holds M p.2 :=
      forall₂_congr fun p hp => Holds.le l (vrs p hp).1
    have eens : (∀ p ∈ co.decided.ensures, X.Holds M p.2) ↔ ∀ p ∈ co.decided.ensures, st.tab.Holds M p.2 :=
      forall₂_congr fun p hp => Holds.le l (vens p hp).1
    have R1 := (hrej X (h4.trans (h5.trans hX))).2 M trivial
    have R2 := (hfin X hX).2 M trivial
    simp only [SymInput.decode] at hdec
    obtain ⟨c, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
    obtain ⟨xi, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
    simp only [StepOut.Rel, CommandOut.Rel] at hrel
    generalize hr : step v s (.command i (Ty.down _ hc c) (Ty.down _ (v.commands.get i).payload_isStructureFree xi)) = r
      at hrel hnf ⊢
    split at hrel
    · rename_i hco
      have hco' : st.tab.Holds M co.callerOk := eok.1 hco
      split at hrel
      · rename_i n ns hb
        subst hrel
        have hbr : ¬ ∀ p ∈ co.rules, st.tab.Holds M p.2 := fun h => by
          rw [← ers, ← brokenIn_nil, hb] at h; cases h
        exact ((R1.1 fun h => hbr h.1.2).append (R2.1 fun h => hbr h.1.2)).congr
          (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
      · rename_i hb
        have hrs' : ∀ p ∈ co.rules, st.tab.Holds M p.2 := ers.1 ((brokenIn_nil _ _ _).1 hb)
        split at hrel
        · rename_i hok
          have hok' : st.tab.Holds M co.decided.ok := edok.1 hok
          split at hrel
          · subst hrel; exact absurd rfl (hnf _)
          · rename_i he
            have he' := eens.1 ((brokenIn_nil _ _ _).1 he)
            exact ((R1.1 fun h => h.2 hok').append (R2.2 _ ⟨⟨hco', hrs'⟩, hok', he'⟩
              ((hfp X (h5.trans hX)).2 M _ _ _ hrel hnf rfl rfl
                (.command i (Ty.down _ hc c) (Ty.down _ (v.commands.get i).payload_isStructureFree xi))
                fun _ h => h))).congr (by simp)
        · rename_i hok
          obtain ⟨-, j, hout, hj⟩ := hrel
          have hq : r.events = [] ∧ r.out = [] := by
            rw [← hr]; exact Step.step_quiet (by rw [hr, hout]; nofun)
          have hok' : ¬ st.tab.Holds M co.decided.ok := fun h => hok (edok.2 h)
          refine ((R1.2 _ ⟨⟨hco', hrs'⟩, hok'⟩ ((hrp X (h3.trans (h4.trans (h5.trans hX)))).2 M trivial _ (by
              show RelV _ _ _ (st1.tab.den M co.decided.rejection.id)
              rw [← den_le (h2.trans (h3.trans (h4.trans (h5.trans hX)))) M (vrej.le h1).1]; exact hj))).append
            (R2.1 fun h => hok' h.2.1)).congr fun i => ?_
          simp only [Stepped.shownIds, Input.shownEvents, Input.wraps, Bool.false_eq_true, ↓reduceIte, hout, hq.1, hq.2,
            List.flatMap_nil, List.append_nil]
          exact (idsOf_up _ _ j i).symm
    · rename_i hco
      subst hrel
      have hco' : ¬ st.tab.Holds M co.callerOk := fun h => hco (eok.2 h)
      exact ((R1.1 fun h => hco' h.1.1).append (R2.1 fun h => hco' h.1.1)).congr
        (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
  | query i ci ii =>
    cases o
    rename_i qo
    obtain ⟨vok, vrs, vres⟩ := ho
    simp only [StepOut.shownT]
    refine Made.bind' (ids_exact (v.queries.get i).result ((buildsVal_pure vres).when fun _ => True))
      fun rp st1 h1 hrp => ?_
    have hm := guardIds_made (T := T) (fun st' h' => AdmitOut.admitted_guard (a := qo.toAdmitOut) vok vrs st'
      (h1.trans h')) (hrp _ (Le.refl _)).1
    refine hm.mono fun X gs hX hgs => ⟨hgs.1, fun M x s hdec hrel hnf => ?_⟩
    have l := h1.trans (hm.le.trans hX)
    have eok := Holds.le l vok.1 (M := M)
    have ers : (∀ p ∈ qo.rules, X.Holds M p.2) ↔ ∀ p ∈ qo.rules, st.tab.Holds M p.2 :=
      forall₂_congr fun p hp => Holds.le l (vrs p hp).1
    have R := hgs.2 M trivial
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
        have hg : ¬ ((st.tab.Holds M qo.callerOk ∧ ∀ p ∈ qo.rules, st.tab.Holds M p.2)) := fun h => by
          simp only [QueryOut.Rel, AdmitOut.invalid, show (X.den M qo.callerOk.id).toBool = true from eok.2 h.1,
            (brokenIn_nil _ _ _).2 (ers.2 h.2), ite_true] at hrel
          cases hrel
        exact (R.1 hg).congr fun i => by
          simp only [Stepped.shownIds, Input.shownEvents, Input.wraps, Bool.false_eq_true, ↓reduceIte]
          rw [hout, hq1, hq2]; simp
      | resolved w =>
        obtain ⟨t, y⟩ := w
        obtain ⟨hinv, ht, hy⟩ := hrel
        subst ht
        have hg : st.tab.Holds M qo.callerOk ∧ ∀ p ∈ qo.rules, st.tab.Holds M p.2 := by
          simp only [AdmitOut.invalid] at hinv
          split at hinv
          · rename_i hco
            split at hinv
            · rename_i hb; exact ⟨eok.1 hco, ers.1 ((brokenIn_nil _ _ _).1 hb)⟩
            · cases hinv
          · cases hinv
        refine (R.2 _ hg ((hrp X (hm.le.trans hX)).2 M trivial _ (by
            show RelV _ _ _ (st.tab.den M qo.result.id); rw [← den_le l M vres.1]; exact hy))).congr fun i => ?_
        simp only [Stepped.shownIds, Input.shownEvents, Input.wraps, Bool.false_eq_true, ↓reduceIte]
        rw [hout, hq1, hq2]
        simp only [List.flatMap_nil, List.append_nil]
        exact (idsOf_up _ _ y i).symm
      | _ => simp [QueryOut.Rel] at hrel
  | response k j to value =>
    cases o
    rename_i ao
    obtain ⟨-, vh, vfin⟩ := ho
    simp only [StepOut.shownT]
    refine Made.bind' (finish_exact vfin vfin.2.2.1) fun fp st1 h1 hfp => ?_
    have hm := guardIds_made (T := T) (fun st' h' => guard_pure vh st' (h1.trans h')) (hfp _ (Le.refl _)).1
    refine hm.mono fun X gs hX hgs => ⟨hgs.1, fun M x s hdec hrel hnf => ?_⟩
    have eh := Holds.le (h1.trans (hm.le.trans hX)) vh.1 (M := M)
    have R := hgs.2 M trivial
    simp only [SymInput.decode, decodeResponse] at hdec
    split at hdec
    · obtain ⟨w, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      split at hrel
      · rename_i hb
        exact R.2 _ (eh.1 hb) ((hfp X (hm.le.trans hX)).2 M _ _ _ hrel hnf rfl rfl _ fun _ h => h)
      · rename_i hb
        rw [hrel] at hnf ⊢
        exact (R.1 fun h => hb (eh.2 h)).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · cases hdec
  | event i value =>
    cases o
    rename_i fo
    simp only [StepOut.shownT]
    refine (finish_exact ho fun sl hsl => ho.2.2.1 sl (List.mem_of_mem_drop hsl)).mono fun X ps _ h =>
      ⟨h.1, fun M x s hdec hrel hnf => ?_⟩
    simp only [SymInput.decode] at hdec
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
    simp only [StepOut.Rel] at hrel
    obtain ⟨⟨f, y, rest, he, hf⟩, hrel⟩ := hrel
    exact h.2 M _ _ _ hrel hnf rfl rfl _ fun _ h => by rw [he] at h ⊢; exact eventsRel_wrapped hf h
  | clock a =>
    cases o
    rename_i co
    obtain ⟨vti, vfd, vfin⟩ := ho
    simp only [StepOut.shownT]
    refine Made.bind' (finish_exact vfin vfin.2.2.1) fun fp st1 h1 hfp => ?_
    have hg : ∀ st', st1.tab.Le st'.tab → Made st' (ClockOut.taken L co st') fun X c => c.Valid X ∧
        ∀ M, True → (X.Holds M c ↔ st.tab.Holds M co.timely ∧ st.tab.Holds M co.found) := fun st' h' => by
      have hm := B.andT_holds (vti.le (h1.trans h')) (vfd.le (h1.trans h'))
      refine hm.mono fun X c hX hc => ⟨hc.1, fun M _ => ?_⟩
      rw [hc.2 M, Holds.le (h1.trans (h'.trans (hm.le.trans hX))) vti.1,
        Holds.le (h1.trans (h'.trans (hm.le.trans hX))) vfd.1]
    have hm := guardIds_made (T := T) hg (hfp _ (Le.refl _)).1
    refine hm.mono fun X gs hX hgs => ⟨hgs.1, fun M x s hdec hrel hnf => ?_⟩
    have eti := Holds.le (h1.trans (hm.le.trans hX)) vti.1 (M := M)
    have efd := Holds.le (h1.trans (hm.le.trans hX)) vfd.1 (M := M)
    have R := hgs.2 M trivial
    obtain ⟨_, rfl, -⟩ := decode_clock hdec
    simp only [StepOut.Rel, ClockOut.Rel] at hrel
    split at hrel
    · rename_i hti
      split at hrel
      · rename_i hfd
        exact R.2 _ ⟨eti.1 hti, efd.1 hfd⟩ ((hfp X (hm.le.trans hX)).2 M _ _ _ hrel hnf rfl rfl _ fun _ h => h)
      · rename_i hfd
        rw [hrel] at hnf ⊢
        exact (R.1 fun h => hfd (efd.2 h.2)).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · rename_i hti
      rw [hrel] at hnf ⊢
      exact (R.1 fun h => hti (eti.2 h.1)).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
  | timer j k =>
    cases o
    rename_i co
    obtain ⟨vti, vfd, vfin⟩ := ho
    simp only [StepOut.shownT]
    refine Made.bind' (finish_exact vfin vfin.2.2.1) fun fp st1 h1 hfp => ?_
    have hg : ∀ st', st1.tab.Le st'.tab → Made st' (ClockOut.taken L co st') fun X c => c.Valid X ∧
        ∀ M, True → (X.Holds M c ↔ st.tab.Holds M co.timely ∧ st.tab.Holds M co.found) := fun st' h' => by
      have hm := B.andT_holds (vti.le (h1.trans h')) (vfd.le (h1.trans h'))
      refine hm.mono fun X c hX hc => ⟨hc.1, fun M _ => ?_⟩
      rw [hc.2 M, Holds.le (h1.trans (h'.trans (hm.le.trans hX))) vti.1,
        Holds.le (h1.trans (h'.trans (hm.le.trans hX))) vfd.1]
    have hm := guardIds_made (T := T) hg (hfp _ (Le.refl _)).1
    refine hm.mono fun X gs hX hgs => ⟨hgs.1, fun M x s hdec hrel hnf => ?_⟩
    have eti := Holds.le (h1.trans (hm.le.trans hX)) vti.1 (M := M)
    have efd := Holds.le (h1.trans (hm.le.trans hX)) vfd.1 (M := M)
    have R := hgs.2 M trivial
    obtain ⟨_, rfl, -⟩ := decode_timer hdec
    simp only [StepOut.Rel, ClockOut.Rel] at hrel
    split at hrel
    · rename_i hti
      split at hrel
      · rename_i hfd
        exact R.2 _ ⟨eti.1 hti, efd.1 hfd⟩ ((hfp X (hm.le.trans hX)).2 M _ _ _ hrel hnf rfl rfl _ fun _ h => h)
      · rename_i hfd
        rw [hrel] at hnf ⊢
        exact (R.1 fun h => hfd (efd.2 h.2)).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · rename_i hti
      rw [hrel] at hnf ⊢
      exact (R.1 fun h => hti (eti.2 h.1)).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])


end

end Tazuna.Smt
