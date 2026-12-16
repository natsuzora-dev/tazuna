import Tazuna.Smt.Shown

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable (L : Layout) {e : Ty}

def entryIds (d : Nat) (entry : Term (.dt d)) : List (PendingShape T e) → Nat → List (Term .bool × Term (L.sort .id))
  | [], _ => []
  | sh :: shs, k => guardIds (Term.is d k entry) (idsT L T sh.payload (.sel d k 1 entry)) ++ entryIds d entry shs (k + 1)

def newsIdsT {v : ServiceV T} (lf : LayoutFacts v) (news : List (PendingSlot L T)) : List (Term .bool × Term (L.sort .id)) :=
  match L.find? (pendingEntry T) with
  | some _ => news.flatMap fun ps => guardIds ps.flag (entryIds L (L.dtOf (pendingEntry T)) ps.entry lf.shapes 0)
  | none => []

/-- The ids a step's end shows: those of the event slots `S` that are out lines, and of the requests it sends. -/
def FinishOut.shownT {v : ServiceV T} (lf : LayoutFacts v) (S : List (Slot [L.sort v.event]))
    (fo : FinishOut L v lf) : List (Term .bool × Term (L.sort .id)) :=
  S.flatMap (fun sl => guardIds sl.1 (idsT L T v.event sl.2.1)) ++ newsIdsT L lf fo.news

def StepOut.shownT {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} : (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind → List (Term .bool × Term (L.sort .id))
  | .command i _ _, .command o =>
    let admitted := o.admitted
    guardIds (andT admitted (.not o.decided.ok)) (idsT L T (v.commands.get i).rejection o.decided.rejection) ++
      guardIds (andT admitted (andT o.decided.ok (allT (o.decided.ensures.map (·.2))))) (o.finish.shownT L lf o.finish.events)
  | .query i _ _, .query o =>
    guardIds (o.admitted) (idsT L T (v.queries.get i).result o.result)
  | .response .., .response o => guardIds o.holds (o.finish.shownT L lf o.finish.events)
  | .unmatched .., .unmatched _ => []
  -- The first event slot holds the event `wrap` makes, which no out line shows (`Input.shownEvents`).
  | .event .., .event o => o.shownT L lf (o.events.drop 1)
  | .clock .., .clock o | .timer .., .clock o => guardIds o.taken (o.finish.shownT L lf o.finish.events)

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

theorem entryIds_exact {d' : Nat} {entry : Term (.dt d')} (id : Nat) :
    (shs : List (PendingShape T e)) → (k0 : Nat) → (x : Ty.alts T (shs.map PendingShape.alt)) →
    RelAlts L d' k0 (shs.map PendingShape.alt) x (entry.denote M) →
    IdsExact (T := T) M L (entryIds L d' entry shs k0)
      (Ir.idsOf (pendingOf shs id x).request.payload (pendingOf shs id x).request.value)
  | sh :: shs, k0, .inl fx, ⟨vals, hx, hvs⟩ => by
    obtain ⟨w0, ws0, h0, -, hws⟩ := hvs
    obtain ⟨w1, ws1, h1, hw1, -⟩ := hws
    subst h0 h1
    have hsel : (Term.sel (s := L.sort sh.payload) d' k0 1 entry).denote M = w1 := by simp [sel_ctorT 1 hx]
    have h := (IdsExact.guard (g := Term.is d' k0 entry) (by simp [Holds, Term.denote, hx, Val.toBool])
      (ids_exact sh.payload _ (hsel ▸ hw1))).append (entryIds_none hx (k0 + 1) (by omega) shs)
    simp only [List.append_nil] at h
    exact h.congr fun i => (pending_ids id fx i).symm
  | sh :: shs, k0, .inr y, hv => by
    obtain ⟨j, _, hx, hj⟩ := relAlts_index d' (k0 + 1) _ y _ hv
    have h := (IdsExact.guard_neg (M := M) (L := L) (g := Term.is d' k0 entry)
      (by simp [Holds, Term.denote, hx, Val.toBool, show j ≠ k0 by omega]) (idsT L T sh.payload (.sel d' k0 1 entry))).append
      (entryIds_exact id shs (k0 + 1) y hv)
    simpa [entryIds, pendingOf] using h
where
  entryIds_none {d' j : Nat} {entry : Term (.dt d')} {vals : List Val} (hx : entry.denote M = .ctor d' j vals) :
      (k : Nat) → j < k → (shs : List (PendingShape T e)) → IdsExact M L (entryIds L d' entry shs k) []
    | _, _, [] => .nil
    | k, hk, sh :: shs => by
      have h := (IdsExact.guard_neg (M := M) (L := L) (g := Term.is d' k entry)
        (by simp [Holds, Term.denote, hx, Val.toBool, show j ≠ k by omega])
        (idsT L T sh.payload (.sel d' k 1 entry))).append (entryIds_none hx (k + 1) (by omega) shs)
      simpa [entryIds] using h

theorem news_exact {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))}
    {news : List (PendingSlot L T)} {reqs : List (Requester T × RequestV T v.event)} {n0 : Nat} {written : List (Step.Pending T v.event)}
    (hn : NewsRel M L lf ds news reqs n0) (hw : Forall2 (Step.Writes ds) (reqs.zipIdx n0) written) :
    IdsExact (T := T) M L (newsIdsT L lf news) (linesIds written) := by
  obtain ⟨sv, zs, hS, -, hh, xs, hp, hq⟩ := hn
  let f := fun z : (Ty.dsl .fresh []).den (layoutTable v) × (pendingEntry T).den (layoutTable v) =>
    Ir.idsOf (pendingOf lf.shapes z.1 (lf.entry z.2)).request.payload (pendingOf lf.shapes z.1 (lf.entry z.2)).request.value
  have hex : IdsExact (T := T) M L (newsIdsT L lf news) (zs.flatMap f) := by
    unfold newsIdsT
    split
    · rename_i pr hf
      obtain ⟨dP, nP⟩ := pr
      have e := Layout.dtOf_eq hf
      subst e
      have := slots_ids (M := M) (L := L)
        (g := fun xs : SlotItems [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] =>
          entryIds L (L.dtOf (pendingEntry T)) xs.2.1 lf.shapes 0)
        (E := ETab (T := layoutTable v) L (.dsl .fresh []) (pendingEntry T)) (f := f)
        (fun xs z ⟨zk, zv, hz, _, hv⟩ => by
          obtain ⟨x0, x1, ⟨⟩⟩ := xs
          have hx1 : x1.denote M = zv := by
            simp only [SlotItems.denotes, List.cons.injEq] at hz; exact hz.2.1
          obtain ⟨dP', nP', hf', hra⟩ := (lf.relV_entry _ _).1 hv
          obtain ⟨rfl, -⟩ : L.dtOf (pendingEntry T) = dP' ∧ _ := by simpa using hf.symm.trans hf'
          simpa using entryIds_exact z.1 lf.shapes 0 (lf.entry z.2) (hx1 ▸ hra)) (news.map PendingSlot.slot) sv hS zs hh
      simpa [List.flatMap_map, PendingSlot.slot] using this
    · rename_i hf
      cases zs with
      | nil => exact .nil
      | cons z zs =>
        exfalso
        unfold Holds2 at hh
        match h : occupied sv, hh with
        | o :: os, ⟨⟨zk, zv, _, _, hr⟩, _⟩ =>
          obtain ⟨dP, nP, hf', _⟩ := (lf.relV_entry _ _).1 hr
          exact absurd (hf.symm.trans hf') (by simp)
  refine hex.congr fun i => ?_
  have hu : ∀ (x : (Requester T × RequestV T v.event) × Nat) (p p' : Step.Pending T v.event), Step.Writes ds x p → Step.Writes ds x p' →
      (i ∈ Ir.idsOf p.request.payload p.request.value ↔ i ∈ Ir.idsOf p'.request.payload p'.request.value) :=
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

theorem events_exact {v : ServiceV T} {S : List (Slot [L.sort v.event])} {evs : List (v.event.den0 T)}
    (h : EventsRel M L S evs) :
    IdsExact (T := T) M L (S.flatMap fun sl => guardIds sl.1 (idsT L T v.event sl.2.1)) (evs.flatMap (Ir.idsOf v.event)) := by
  obtain ⟨sv, hS, hh⟩ := h
  refine (slots_ids (g := fun xs : SlotItems [L.sort v.event] => idsT L T v.event xs.1) (f := idsV v.event)
    (fun xs y ⟨z, hz, hyz⟩ => by
      obtain ⟨x0, ⟨⟩⟩ := xs
      have hx0 : x0.denote M = z := by simpa [SlotItems.denotes, Term.denotes] using hz
      exact ids_exact v.event x0 (hx0 ▸ hyz)) S sv hS _ hh).congr fun i => ?_
  exact (mem_flatMap_map (Ty.up v.event v.event_isStructureFree) (fun y => idsOf_up v.event v.event_isStructureFree y i) evs).symm

/-- An event line's step's first event slot, which always holds, holds the event its `wrap` makes. -/
theorem eventsRel_wrapped {v : ServiceV T} {i : Fin v.subscriptions.length} {value : (v.subscriptions.get i).event.den0 T}
    {y : SlotItems [L.sort v.event]} {rest : List (Slot [L.sort v.event])} {evs : List (v.event.den0 T)}
    (h : EventsRel M L ((.bool true, y) :: rest) evs) :
    EventsRel M L (((.bool true, y) :: rest).drop 1) ((Input.event i value).shownEvents evs) := by
  obtain ⟨sv, hS, hh⟩ := h
  match sv, evs, hS with
  | (b, vs) :: sv', e :: evs', ⟨hb, _, hS'⟩ =>
    have hb : b = true := by simpa [Term.denote] using hb.symm
    subst hb
    simp only [Holds2, occupied, List.filterMap_cons, ite_true, List.map_cons, Forall2] at hh
    exact ⟨sv', hS', hh.2⟩
  | (b, vs) :: sv', [], ⟨hb, _, _⟩ =>
    have hb : b = true := by simpa [Term.denote] using hb.symm
    subst hb
    simp [Holds2, occupied, Forall2] at hh

/-- The ids a step's end shows, of the event slots `S` that hold the events the input `x` writes. -/
theorem finish_exact {v : ServiceV T} {lf : LayoutFacts v}
    {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v} {r : Stepped v} (hF : Finished M L lf fo s0 a r)
    (hnf : ∀ f, r.outcome ≠ .halted (.fault f)) (ha : a.events = []) (ho : a.out = []) {x : Input v}
    {S : List (Slot [L.sort v.event])} (hS : ∀ evs, EventsRel M L fo.events evs → EventsRel M L S (x.shownEvents evs)) :
    IdsExact (T := T) M L (fo.shownT L lf S) (r.shownIds x) := by
  obtain ⟨-, hF⟩ := hF
  split at hF
  · subst hF; exact absurd rfl (hnf _)
  · split at hF
    · subst hF; exact absurd rfl (hnf _)
    · obtain ⟨e, hE⟩ := hF
      obtain ⟨reqs, hn, hw⟩ := hE.news
      rw [hE.result]
      refine ((events_exact (hS _ hE.events)).append (news_exact hn hw)).congr fun i => ?_
      simp [Stepped.shownIds, EndVals.result, ha, ho, List.flatMap_map, Step.Pending.line]

theorem shown_exact {v : ServiceV T} {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {o : StepOut L v lf inp.stepKind} {x : Input v} {s : State v}
    (hdec : inp.decode M L hc = some x) (hrel : o.Rel M L lf s x (step v s x))
    (hnf : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) :
    IdsExact (T := T) M L (o.shownT L inp) ((step v s x).shownIds x) := by
  have neg := fun (g : Term .bool) (h : ¬ Holds M g) (ps : List (Term .bool × Term (L.sort .id))) => IdsExact.guard_neg (T := T) (M := M) (L := L) h ps
  cases inp with
  | command i ci ii =>
    simp only [SymInput.decode] at hdec
    obtain ⟨c, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
    obtain ⟨xi, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
    cases o
    simp only [StepOut.Rel, CommandOut.Rel] at hrel
    rename_i co
    simp only [StepOut.shownT]
    generalize hr : step v s (.command i (Ty.down _ hc c) (Ty.down _ (v.commands.get i).payload_isStructureFree xi)) = r at hrel hnf
    split at hrel
    · rename_i hco
      split at hrel
      · rename_i n ns hb
        subst hrel
        have hadm : ¬ Holds M (co.admitted) := fun h => by
          rw [holds_andT, holds_allT_rules, hb] at h; cases h.2
        exact ((neg _ (fun h => hadm ((holds_andT _ _).1 h).1) _).append
          (neg _ (fun h => hadm ((holds_andT _ _).1 h).1) _)).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
      · rename_i hb
        have hadm : Holds M (co.admitted) :=
          (holds_andT _ _).2 ⟨hco, (holds_allT_rules _).2 hb⟩
        split at hrel
        · rename_i hok
          split at hrel
          · subst hrel; exact absurd rfl (hnf _)
          · rename_i he
            have hg : Holds M (andT (co.admitted)
                (andT co.decided.ok (allT (co.decided.ensures.map (·.2))))) :=
              (holds_andT _ _).2 ⟨hadm, (holds_andT _ _).2 ⟨hok, (holds_allT_rules _).2 he⟩⟩
            exact ((neg _ (fun h => ((holds_not _).1 ((holds_andT _ _).1 h).2) hok) _).append
              ((finish_exact hrel hnf rfl rfl (x := .command i (Ty.down _ hc c) (Ty.down _ (v.commands.get i).payload_isStructureFree xi)) fun _ h => h).guard hg)).congr (by simp)
        · rename_i hok
          obtain ⟨-, j, hout, hj⟩ := hrel
          have hq : r.events = [] ∧ r.out = [] := by
            rw [← hr]; exact Step.step_quiet (by rw [hr, hout]; nofun)
          have hg : Holds M (andT (co.admitted) (.not co.decided.ok)) :=
            (holds_andT _ _).2 ⟨hadm, (holds_not _).2 (by simpa [Holds] using hok)⟩
          refine (((ids_exact _ _ hj).guard hg).append
            (neg _ (fun h => hok ((holds_andT _ _).1 ((holds_andT _ _).1 h).2).1) _)).congr fun i => ?_
          simp only [Stepped.shownIds, Input.shownEvents, Input.wraps, Bool.false_eq_true, ↓reduceIte, hout, hq.1, hq.2, List.flatMap_nil, List.append_nil]
          exact (idsOf_up _ _ j i).symm
    · subst hrel
      have hadm : ¬ Holds M (co.admitted) := fun h => by
        rename_i hco; exact hco ((holds_andT _ _).1 h).1
      exact ((neg _ (fun h => hadm ((holds_andT _ _).1 h).1) _).append
        (neg _ (fun h => hadm ((holds_andT _ _).1 h).1) _)).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
  | query i ci ii =>
    simp only [SymInput.decode] at hdec
    obtain ⟨c, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
    obtain ⟨xi, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
    cases o
    simp only [StepOut.Rel] at hrel
    rename_i qo
    simp only [StepOut.shownT]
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
        have hg : ¬ Holds M (qo.admitted) := fun h => by
          rw [holds_andT, holds_allT_rules] at h
          simp only [QueryOut.Rel, AdmitOut.invalid, show (qo.callerOk.denote M).toBool = true from h.1, h.2, ite_true] at hrel
          cases hrel
        exact (neg _ hg _).congr fun i => by simp only [Stepped.shownIds, Input.shownEvents, Input.wraps, Bool.false_eq_true, ↓reduceIte]; rw [hout, hq1, hq2]; simp
      | resolved w =>
        obtain ⟨t, y⟩ := w
        obtain ⟨hinv, ht, hy⟩ := hrel
        subst ht
        have hg : Holds M (qo.admitted) := by
          simp only [AdmitOut.invalid] at hinv
          split at hinv
          · rename_i hco
            split at hinv
            · exact (holds_andT _ _).2 ⟨hco, (holds_allT_rules _).2 (by assumption)⟩
            · cases hinv
          · cases hinv
        refine ((ids_exact _ _ hy).guard hg).congr fun i => ?_
        simp only [Stepped.shownIds, Input.shownEvents, Input.wraps, Bool.false_eq_true, ↓reduceIte]
        rw [hout, hq1, hq2]
        simp only [List.flatMap_nil, List.append_nil]
        exact (idsOf_up _ _ y i).symm
      | _ => simp [QueryOut.Rel] at hrel
  | response k j to value =>
    simp only [SymInput.decode, decodeResponse] at hdec
    split at hdec
    · obtain ⟨w, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
      cases o with | response ao => ?_
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      simp only [StepOut.shownT]
      split at hrel
      · rename_i hb
        exact (finish_exact hrel hnf rfl rfl fun _ h => h).guard hb
      · rename_i hb
        rw [hrel] at hnf ⊢
        exact (neg _ hb _).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · cases hdec
  | unmatched t to value =>
    simp only [SymInput.decode, decodeResponse] at hdec
    split at hdec
    · obtain ⟨w, -, hdec⟩ := Option.bind_eq_some_iff.1 hdec
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
      cases o with | unmatched => ?_
      simp only [StepOut.Rel] at hrel
      rw [hrel]; constructor <;> simp [StepOut.shownT, Stepped.shownIds, Input.shownEvents, Input.wraps]
    · cases hdec
  | event i value =>
    simp only [SymInput.decode] at hdec
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hdec
    cases o
    simp only [StepOut.Rel] at hrel
    obtain ⟨⟨y, rest, he⟩, hrel⟩ := hrel
    exact finish_exact hrel hnf rfl rfl fun _ h => by rw [he] at h ⊢; exact eventsRel_wrapped h
  | clock a =>
    obtain ⟨_, rfl, -⟩ := decode_clock hdec
    cases o
    simp only [StepOut.Rel, ClockOut.Rel] at hrel
    rename_i co
    simp only [StepOut.shownT]
    have htk : Holds M co.taken ↔ Holds M co.timely ∧ Holds M co.found := by
      simp only [ClockOut.taken, holds_andT]
    split at hrel
    · rename_i hti
      split at hrel
      · rename_i hfd
        exact (finish_exact hrel hnf rfl rfl fun _ h => h).guard (htk.2 ⟨hti, hfd⟩)
      · rename_i hfd
        rw [hrel] at hnf ⊢
        exact (neg _ (fun h => hfd (htk.1 h).2) _).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · rename_i hti
      rw [hrel] at hnf ⊢
      exact (neg _ (fun h => hti (htk.1 h).1) _).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
  | timer j k =>
    obtain ⟨_, rfl, -⟩ := decode_timer hdec
    cases o
    simp only [StepOut.Rel, ClockOut.Rel] at hrel
    rename_i co
    simp only [StepOut.shownT]
    have htk : Holds M co.taken ↔ Holds M co.timely ∧ Holds M co.found := by
      simp only [ClockOut.taken, holds_andT]
    split at hrel
    · rename_i hti
      split at hrel
      · rename_i hfd
        exact (finish_exact hrel hnf rfl rfl fun _ h => h).guard (htk.2 ⟨hti, hfd⟩)
      · rename_i hfd
        rw [hrel] at hnf ⊢
        exact (neg _ (fun h => hfd (htk.1 h).2) _).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])
    · rename_i hti
      rw [hrel] at hnf ⊢
      exact (neg _ (fun h => hti (htk.1 h).1) _).congr (by simp [Stepped.shownIds, Input.shownEvents, Input.wraps])

end

end Tazuna.Smt
