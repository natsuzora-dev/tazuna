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

theorem AdmitOut.admitted_keeps {t : TermTable} (a : AdmitOut) (hok : a.callerOk.Valid t)
    (hrs : ∀ p ∈ a.rules, p.2.Valid t) :
    (a.admitted hok hrs).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.callerOk ∧ ∀ p ∈ a.rules, X.Holds M p.2) := by
  unfold AdmitOut.admitted
  refine Grown.Keeps.bind (G.allT_holds _ _) fun h1 al hal => ?_
  refine (G.andT_holds _ _).mono fun X hX hc M => ?_
  rw [hc M, TmIn.tm_mk, hal X ((G.andT _ _).le.trans hX) M, List.forall_mem_map]

theorem entryIds_exact {d : Nat} {entry : Tm (.dt d)} {st : TermTable} (he : entry.Valid st) :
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
        (fun M => True ∧ (st.den M entry.id).is d k0 = true) fun M => M.sel d k0 1 (st.den M entry.id) :=
      ((buildsVal_pure he).when fun _ => True).caseSnd
    refine Made.bind' (ids_exact sh.payload hb) fun ps st1 h1 hps => ?_
    have hg : ∀ st', st1.Le st' → Made st' (B.testK d k0 entry st') fun X c => c.Valid X ∧
        ∀ M, True → (X.Holds M c ↔ (st.den M entry.id).is d k0 = true) := fun st' h' => by
      have hm := B.testK_made (k := k0) entry (he.le (h1.trans h'))
      refine hm.mono fun X c hX hc => ⟨hc.1, fun M _ => ?_⟩
      rw [TermTable.Holds, hc.2 M, den_le (h1.trans (h'.trans (hm.le.trans hX))) M he.1]
      simp [Val.toBool]
    refine Made.bind' (guardIds_made (T := T) hg (hps _ (Le.refl _)).1) fun qs st2 h2 hqs => ?_
    refine Made.bind' (entryIds_exact (he.le (h1.trans h2)) shs (k0 + 1)) fun rs st3 h3 hrs => ?_
    refine Made.pure' fun X hX => ⟨(hqs X (h3.trans hX)).1.append (hrs X hX).1, fun M => ⟨fun j vals hw hj => ?_,
      fun id x hv => ?_⟩⟩
    · have hden : st.den M entry.id = .ctor d j vals := by
        rw [← den_le (h1.trans (h2.trans (h3.trans hX))) M he.1, hw]
      simpa using (((hqs X (h3.trans hX)).2 M trivial).1 (by simp [hden, Val.is]; omega)).append
        (((hrs X hX).2 M).1 j vals hw (by omega))
    · have hden : X.den M entry.id = st.den M entry.id := den_le (h1.trans (h2.trans (h3.trans hX))) M he.1
      cases x with
      | inl fx =>
        obtain ⟨vals, hx, hvs⟩ := hv
        obtain ⟨w0, ws0, h0, -, hws⟩ := hvs
        obtain ⟨w1, ws1, h1', hw1, -⟩ := hws
        subst h0 h1'
        rw [hden] at hx
        have h := (((hqs X (h3.trans hX)).2 M trivial).2 _ (by simp [hx, Val.is])
          ((hps X (h2.trans (h3.trans hX))).2 M ⟨trivial, by simp [hx, Val.is]⟩ _ (by
            show RelV _ _ _ (M.sel d k0 1 (st.den M entry.id)); rw [hx]; simpa using hw1))).append
          (((hrs X hX).2 M).1 k0 _ (by rw [hden, hx]) (by omega))
        simp only [List.append_nil] at h
        exact h.congr fun i => (pending_ids id fx i).symm
      | inr y =>
        obtain ⟨j, _, hx, hj⟩ := relAlts_index d (k0 + 1) _ y _ hv
        have h := (((hqs X (h3.trans hX)).2 M trivial).1 (by rw [← hden, hx]; simp [Val.is]; omega)).append
          (((hrs X hX).2 M).2 id y hv)
        simpa [pendingOf] using h

theorem events_exact {v : ServiceV T} {S : List (Slot [L.sort v.event])} {st : TermTable} (hS : SlotsValid st S) :
    Made st ((S.flatMapM fun (sl : Slot [L.sort v.event]) => do guardIds (pure sl.1) (← idsT L T v.event (pure sl.2.1))) st)
      fun X ps =>
      PairsValid X ps ∧ ∀ M evs, EventsRel X M L S evs → IdsExact (T := T) X M L ps (evs.flatMap (Ir.idsOf v.event)) := by
  have hm := Made.flatMapM (R := SlotIds (T := T) (EBag (T := T) L v.event) (idsV v.event)) S
    fun (sl : Slot [L.sort v.event]) (hsl : sl ∈ S) (st' : TermTable) (h' : st.Le st') =>
    idsSlot1_made sl ((hS sl hsl).1.le h') ((hS sl hsl).2.le h') fun hy => ids_exact _ hy
  refine hm.mono fun X qs hX ⟨yss, hf, he⟩ => ?_
  subst he
  refine ⟨PairsValid.flatten fun qs hqs => ?_, fun M evs ⟨sv, hd, hh⟩ =>
    (slots_ids S yss (Ir.forall2_imp (fun _ _ h => h.2 M) hf) sv hd _ hh).congr fun i => ?_⟩
  · obtain ⟨sl, -, hr⟩ := forall2_mem_right hf qs hqs
    exact hr.1
  · exact (mem_flatMap_map (Ty.up v.event v.event_isStructureFree)
      (fun y => idsOf_up v.event v.event_isStructureFree y i) evs).symm

theorem news_exact {v : ServiceV T} {lf : LayoutFacts v} {news : List (PendingSlot L T)} {st : TermTable}
    (hn : SlotsValid st (news.map PendingSlot.slot)) :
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
      fun (ps : PendingSlot L T) (hps : ps ∈ news) (st' : TermTable) (h' : st.Le st') => by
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

/-- A guard on a term built in `st`: it holds where the term holds in `st`. -/
theorem guard_pure {c : Tm .bool} {st : TermTable} (hc : c.Valid st) :
    ∀ st', st.Le st' → Made st' ((pure c : B (Tm .bool)) st') fun X c' => c'.Valid X ∧
      ∀ M, True → (X.Holds M c' ↔ st.Holds M c) := fun _ h' =>
  Made.pure' fun _ hX => ⟨hc.le (h'.trans hX), fun _ _ => Holds.le (h'.trans hX) hc.1⟩

/-- The pairs `ps` under the guard `g`. -/
def guardPairs {t : TermTable} (g : TmIn t .bool) (ps : PairsIn L t) : Grown t (PairsIn L) :=
  (B.grown _ (guardIds_made (T := T) (guard_pure g.valid) ps.valid)).bind fun _ qs =>
  .pure ⟨qs.val, (qs.holds _ (.refl _)).1⟩

theorem guardPairs_keeps {t : TermTable} (g : TmIn t .bool) (ps : PairsIn L t) :
    (guardPairs (T := T) g ps).Keeps fun X qs => ∀ M, (¬ X.Holds M g.tm → IdsExact (T := T) X M L qs.val []) ∧
      ∀ l, X.Holds M g.tm → IdsExact (T := T) X M L ps.val l → IdsExact (T := T) X M L qs.val l := by
  unfold guardPairs
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 qs hqs X hX M => ?_
  have hq := (hqs X hX).2 M trivial
  have e := Holds.le (h1.trans hX) g.valid.1 (M := M)
  exact ⟨fun hn => hq.1 fun h => hn (e.2 h), fun l hg h => hq.2 l (e.1 hg) h⟩

/-- No pairs, for pairs `ps` that are none: what a guard on them claims. -/
theorem nilGuard_keeps {t : TermTable} {ps : List (Tm .bool × Tm (L.sort .id))} (G : TermTable → SolverModel → Prop)
    (h : ps = []) :
    (Grown.pure (t := t) (F := PairsIn L) ⟨[], nofun⟩).Keeps fun X qs => ∀ M,
      (¬ G X M → IdsExact (T := T) X M L qs.val []) ∧
      ∀ l, G X M → IdsExact (T := T) X M L ps l → IdsExact (T := T) X M L qs.val l :=
  fun _ _ _ => ⟨fun _ => .nil, fun _ _ hl => h ▸ hl⟩

/-- The ids a step's end shows: those of the event slots `S` that are out lines, and of the requests it sends. -/
def FinishOut.shownT {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (S : List (Slot [L.sort v.event]))
    (fo : FinishOut L v lf) (hfo : fo.Valid t) (hS : SlotsValid t S) : Grown t (PairsIn L) :=
  (B.grown _ (events_exact (T := T) hS)).bind fun h1 ps =>
  (B.grown _ (news_exact (lf := lf) (hfo.2.2.2.1.le h1))).bind fun h2 qs =>
  .pure ⟨ps.val ++ qs.val, ((ps.holds _ h2).1).append (qs.holds _ (.refl _)).1⟩

/-- The ids a step's end shows, of the event slots `S` that hold the events the input `x` writes. -/
theorem FinishOut.shownT_keeps {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (S : List (Slot [L.sort v.event]))
    (fo : FinishOut L v lf) (hfo : fo.Valid t) (hS : SlotsValid t S) :
    (fo.shownT S hfo hS).Keeps fun X ps => ∀ M (s0 : State v) a r, Finished X M L lf fo s0 a r →
      (∀ f, r.outcome ≠ .halted (.fault f)) → a.events = [] → a.out = [] → ∀ x : Input v,
      (∀ evs, EventsRel X M L fo.events evs → EventsRel X M L S (x.shownEvents evs)) →
      IdsExact (T := T) X M L ps.val (r.shownIds x) := by
  unfold FinishOut.shownT
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 ps hps => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 qs hqs => ?_
  intro X hX M s0 a r hF hnf ha ho x hSx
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

/-- The ids a step's out lines show, each under the condition that the step gets that far. A guard is built only for
pairs it guards. -/
def StepOutIn.shownT {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {t : TermTable} (inp : SymInput L v lf n)
    (o : StepOutIn L v lf inp.stepKind t) : Grown t (PairsIn L) :=
  match inp, o.val, o.valid with
  | .command i _ _, .command co, ho =>
    (co.admitted ho.1 ho.2.1).bind fun h1 ad =>
    (B.grown _ (ids_exact (T := T) (v.commands.get i).rejection
      (((buildsVal_pure ho.2.2.2.1).when fun _ => True).le h1))).bind fun h2 rp =>
    (match rp.val with
      | [] => Grown.pure ⟨[], nofun⟩
      | _ :: _ =>
        (G.not ⟨co.decided.ok.id, ho.2.2.1.le (h1.trans h2)⟩).bind fun h3 nk =>
        (G.andT (ad.lift (h2.trans h3)) nk).bind fun h4 g =>
        guardPairs (T := T) g ⟨rp.val, (rp.holds _ (h3.trans h4)).1⟩ : Grown _ (PairsIn L)).bind fun h5 rej =>
    have l5 := h1.trans (h2.trans h5)
    (FinishOut.shownT co.finish.events co.finish (ho.2.2.2.2.2.2.le l5) (ho.2.2.2.2.2.2.2.2.1.le l5)).bind
      fun h6 fp =>
    (match fp.val with
      | [] => Grown.pure ⟨[], nofun⟩
      | _ :: _ =>
        (G.allT (co.decided.ensures.map (·.2)) fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact (ho.2.2.2.2.1 p hp).le (l5.trans h6)).bind fun h7 al =>
        (G.andT ⟨co.decided.ok.id, ho.2.2.1.le (l5.trans (h6.trans h7))⟩ al).bind fun h8 b =>
        (G.andT (ad.lift (h2.trans (h5.trans (h6.trans (h7.trans h8))))) b).bind fun h9 g =>
        guardPairs (T := T) g (fp.lift (h7.trans (h8.trans h9))) : Grown _ (PairsIn L)).bind fun h10 fin =>
    .pure ⟨rej.val ++ fin.val, (rej.valid.le (h6.trans h10)).append fin.valid⟩
  | .query i _ _, .query qo, ho =>
    (B.grown _ (ids_exact (T := T) (v.queries.get i).result ((buildsVal_pure ho.2.2).when fun _ => True))).bind fun h1 rp =>
    match rp.val with
    | [] => Grown.pure ⟨[], nofun⟩
    | _ :: _ =>
      (qo.admitted (ho.1.le h1) fun p hp => (ho.2.1 p hp).le h1).bind fun h2 ad =>
      guardPairs (T := T) ad ⟨rp.val, (rp.holds _ h2).1⟩
  | .response .., .response ao, ho =>
    (FinishOut.shownT ao.finish.events ao.finish ho.2.2 ho.2.2.2.2.1).bind fun h1 fp =>
    guardPairs (T := T) ⟨ao.holds.id, ho.2.1.le h1⟩ fp
  | .event .., .event fo, ho => FinishOut.shownT (fo.events.drop 1) fo ho fun sl hsl => ho.2.2.1 sl (List.mem_of_mem_drop hsl)
  | .clock .., .clock co, ho | .timer .., .clock co, ho =>
    (FinishOut.shownT co.finish.events co.finish ho.2.2 ho.2.2.2.2.1).bind fun h1 fp =>
    match fp.val with
    | [] => Grown.pure ⟨[], nofun⟩
    | _ :: _ =>
      (B.grown co.taken (B.andT_holds (ho.1.le h1) (ho.2.1.le h1))).bind fun h2 tk =>
      guardPairs (T := T) ⟨tk.val.id, (tk.holds _ (.refl _)).1⟩ (fp.lift h2)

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
    refine Grown.Keeps.bind (AdmitOut.admitted_keeps _ _ _) fun h1 ad had => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 rp hrp => ?_
    refine Grown.Keeps.bind (Q' := fun X (rej : PairsIn L _) => ∀ M,
        (¬ ((X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧ ¬ X.Holds M co.decided.ok) →
          IdsExact (T := T) X M L rej.val []) ∧
        ∀ l, ((X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧ ¬ X.Holds M co.decided.ok) →
          IdsExact (T := T) X M L rp.val l → IdsExact (T := T) X M L rej.val l) ?_ fun h5 rej hrej => ?_
    · split
      · rename_i heq; exact nilGuard_keeps _ heq
      · refine Grown.Keeps.bind (G.not_holds _) fun h3 nk hnk => ?_
        refine Grown.Keeps.bind (G.andT_holds _ _) fun h4 g hg => ?_
        refine (guardPairs_keeps _ _).mono fun X hX hq M => ?_
        have x4 := (guardPairs _ _).le.trans hX
        have e : X.Holds M g.tm ↔ (X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧
            ¬ X.Holds M co.decided.ok := by
          rw [hg X x4 M, TmIn.lift_tm, had X (h2.trans (h3.trans (h4.trans x4))) M, hnk X (h4.trans x4) M, TmIn.tm_mk]
        exact ⟨fun hn => (hq M).1 fun h => hn (e.1 h), fun l hG h => (hq M).2 l (e.2 hG) h⟩
    refine Grown.Keeps.bind (FinishOut.shownT_keeps _ _ _ _) fun h6 fp hfp => ?_
    refine Grown.Keeps.bind (Q' := fun X (fin : PairsIn L _) => ∀ M,
        (¬ ((X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧ X.Holds M co.decided.ok ∧
          ∀ p ∈ co.decided.ensures, X.Holds M p.2) → IdsExact (T := T) X M L fin.val []) ∧
        ∀ l, ((X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧ X.Holds M co.decided.ok ∧
          ∀ p ∈ co.decided.ensures, X.Holds M p.2) →
          IdsExact (T := T) X M L fp.val l → IdsExact (T := T) X M L fin.val l) ?_ fun h10 fin hfin => ?_
    · split
      · rename_i heq; exact nilGuard_keeps _ heq
      · refine Grown.Keeps.bind (G.allT_holds _ _) fun h7 al hal => ?_
        refine Grown.Keeps.bind (G.andT_holds _ _) fun h8 b hb => ?_
        refine Grown.Keeps.bind (G.andT_holds _ _) fun h9 g hg => ?_
        refine (guardPairs_keeps _ _).mono fun X hX hq M => ?_
        have x9 := (guardPairs _ _).le.trans hX
        have e : X.Holds M g.tm ↔ (X.Holds M co.callerOk ∧ ∀ p ∈ co.rules, X.Holds M p.2) ∧
            X.Holds M co.decided.ok ∧ ∀ p ∈ co.decided.ensures, X.Holds M p.2 := by
          rw [hg X x9 M, TmIn.lift_tm, had X (h2.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans x9)))))) M,
            hb X (h9.trans x9) M, TmIn.tm_mk, hal X (h8.trans (h9.trans x9)) M, List.forall_mem_map]
        exact ⟨fun hn => (hq M).1 fun h => hn (e.1 h), fun l hG h => (hq M).2 l (e.2 hG) h⟩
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
          refine ((R1.2 _ ⟨⟨hco, hrs'⟩, hok⟩ ((hrp X (h5.trans (h6.trans (h10.trans hX)))).2 M trivial _ (by
              show RelV _ _ _ (t.den M co.decided.rejection.id)
              rw [← den_le l M ho.2.2.2.1.1]; exact hj))).append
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
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 rp hrp => ?_
    refine Grown.Keeps.mono (Q := fun X (qs : PairsIn L _) => ∀ M,
        (¬ (X.Holds M qo.callerOk ∧ ∀ p ∈ qo.rules, X.Holds M p.2) → IdsExact (T := T) X M L qs.val []) ∧
        ∀ l, (X.Holds M qo.callerOk ∧ ∀ p ∈ qo.rules, X.Holds M p.2) → IdsExact (T := T) X M L rp.val l →
          IdsExact (T := T) X M L qs.val l) ?_ fun X hX hgs M x s hdec hrel hnf => ?_
    · split
      · rename_i heq; exact nilGuard_keeps _ heq
      · refine Grown.Keeps.bind (AdmitOut.admitted_keeps _ _ _) fun h2 ad had => ?_
        refine (guardPairs_keeps _ _).mono fun X hX hq M => ?_
        have e := had X ((guardPairs _ _).le.trans hX) M
        exact ⟨fun hn => (hq M).1 fun h => hn (e.1 h), fun l hG h => (hq M).2 l (e.2 hG) h⟩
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
        refine (R.2 _ hg ((hrp X l1).2 M trivial _ (by
            show RelV _ _ _ (t.den M qo.result.id); rw [← den_le l M ho.2.2.1]; exact hy))).congr fun i => ?_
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
    refine Grown.Keeps.bind (FinishOut.shownT_keeps _ _ _ _) fun h1 fp hfp => ?_
    refine (guardPairs_keeps _ _).mono fun X hX hgs M x s hdec hrel hnf => ?_
    have R := hgs M
    simp only [SymInput.decode, decodeResponse] at hdec
    split at hdec
    · obtain ⟨w, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      split at hrel
      · rename_i hb
        exact R.2 _ hb (hfp X ((guardPairs _ _).le.trans hX) M _ _ _ hrel hnf rfl rfl _ fun _ h => h)
      · rename_i hb
        rw [hrel] at hnf ⊢
        exact (R.1 hb).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · cases hdec
  | event i value =>
    cases o
    rename_i fo
    unfold StepOutIn.shownT
    dsimp only
    refine (FinishOut.shownT_keeps _ _ _ _).mono fun X _ h M x s hdec hrel hnf => ?_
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
    refine Grown.Keeps.bind (FinishOut.shownT_keeps _ _ _ _) fun h1 fp hfp => ?_
    refine Grown.Keeps.mono (Q := fun X (qs : PairsIn L _) => ∀ M,
        (¬ (X.Holds M co.timely ∧ X.Holds M co.found) → IdsExact (T := T) X M L qs.val []) ∧
        ∀ l, (X.Holds M co.timely ∧ X.Holds M co.found) → IdsExact (T := T) X M L fp.val l →
          IdsExact (T := T) X M L qs.val l) ?_ fun X hX hgs M x s hdec hrel hnf => ?_
    · split
      · rename_i heq; exact nilGuard_keeps _ heq
      · refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 tk htk => ?_
        refine (guardPairs_keeps _ _).mono fun X hX hq M => ?_
        have e := (htk X ((guardPairs _ _).le.trans hX)).2 M
        exact ⟨fun hn => (hq M).1 fun h => hn (e.1 h), fun l hG h => (hq M).2 l (e.2 hG) h⟩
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
    refine Grown.Keeps.bind (FinishOut.shownT_keeps _ _ _ _) fun h1 fp hfp => ?_
    refine Grown.Keeps.mono (Q := fun X (qs : PairsIn L _) => ∀ M,
        (¬ (X.Holds M co.timely ∧ X.Holds M co.found) → IdsExact (T := T) X M L qs.val []) ∧
        ∀ l, (X.Holds M co.timely ∧ X.Holds M co.found) → IdsExact (T := T) X M L fp.val l →
          IdsExact (T := T) X M L qs.val l) ?_ fun X hX hgs M x s hdec hrel hnf => ?_
    · split
      · rename_i heq; exact nilGuard_keeps _ heq
      · refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 tk htk => ?_
        refine (guardPairs_keeps _ _).mono fun X hX hq M => ?_
        have e := (htk X ((guardPairs _ _).le.trans hX)).2 M
        exact ⟨fun hn => (hq M).1 fun h => hn (e.1 h), fun l hG h => (hq M).2 l (e.2 hG) h⟩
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
