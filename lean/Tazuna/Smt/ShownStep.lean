import Tazuna.Smt.Shown
import Tazuna.Smt.Shows

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

section
variable (L : Layout T) {ds : List (String × ExternalHandle)} {e : Ty}

def entryIds (d : Nat) {t : TermTable} (entry : TmIn t (.dt d)) : List (PendingShape T ds e) → Nat → Build t (PairsIn L)
  | [], _ => .pure .nil
  | sh :: shs, k =>
    (idsT L T sh.payload ((Read.of entry).field k 1)).bind fun h1 ps =>
    (guardIds ((Read.of (entry.lift h1)).is k) ps).bind fun h2 qs =>
    (entryIds d (entry.lift (by le_chain)) shs (k + 1)).bind fun h3 rs =>
    .pure ((qs.lift h3).append rs)

def newsIdsT {v : ServiceV T} (lf : LayoutFacts v) {t : TermTable}
    (news : SlotsIn t [L.sort (.dsl .fresh []), L.sort pendingEntry]) : Build t (PairsIn L) :=
  match L.find? pendingEntry with
  | some _ => slotsIds news fun xs => entryIds L (L.dtOf pendingEntry) xs.snd lf.shapes 0
  | none => .pure .nil

end

section
variable {M : SolverModel} {L : Layout T} {ds : List (String × ExternalHandle)} {e : Ty}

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

theorem pending_ids {sh : PendingShape T ds e} (id : Nat) (fx : Ty.dens T sh.fields) (i : IdV) :
    i ∈ Ir.idsOf (sh.pending id fx).request.payload (sh.pending id fx).request.value ↔ i ∈ idsV sh.payload fx.2.1 := by
  have hr : (Ty.tuple sh.toExternalKind.fields).isStructureFree T = true := sh.toExternalKind.fields_isStructureFree
  have hin : sh.payload.isStructureFree T = true := by
    simp only [ExternalKind.fields, Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hr; exact hr.1
  show i ∈ Ir.idsOf sh.payload (Ty.down (.tuple (.tuple sh.requester.fields :: sh.payload :: [.tuple sh.ensuresΓ,
    .tuple sh.responseΓ])) sh.fields_isStructureFree fx).2.1 ↔ _
  rw [down_snd_fst sh.fields_isStructureFree hin fx]
  exact idsOf_down hin _ i

end

section
variable {L : Layout T} {ds : List (String × ExternalHandle)} {e : Ty}
open TermTable

theorem entryIds_keeps {d : Nat} : (shs : List (PendingShape T ds e)) → (k0 : Nat) → {t : TermTable} → (entry : TmIn t (.dt d)) →
    (entryIds L d entry shs k0).Keeps fun X ps => ∀ M,
      (∀ j vals, X.den M entry.id = .ctor d j vals → j < k0 → IdsExact (T := T) X M L ps.val []) ∧
      ∀ (id : Nat) (x : Ty.alts T (pendingAlts k0 shs)),
        RelAlts (T := T) L d k0 (pendingAlts k0 shs) x (X.den M entry.id) →
        IdsExact (T := T) X M L ps.val (Ir.idsOf (pendingOf shs id x).request.payload (pendingOf shs id x).request.value)
  | [], _, _, _ => fun _ _ _ => ⟨fun _ _ _ _ => .nil, fun _ x => nomatch x⟩
  | sh :: shs, k0, t, entry => by
    unfold entryIds
    refine Build.Keeps.bind (ids_keeps sh.payload ((Read.when_of entry fun _ => True).field k0 1)) fun h1 ps hps => ?_
    refine Build.Keeps.bind (guardIds_keeps (T := T) _ _ (C := fun _ M => (entry.den M).is d k0 = true)
      (E := fun _ => True) fun X hX M hE => ?_) fun h2 qs hqs => ?_
    · rw [← TmIn.den_lift entry h1]
      exact ((Read.when_of (entry.lift h1) fun _ => True).is_holds k0 (.refl _)) X hX M hE
    refine Build.Keeps.bind (entryIds_keeps shs (k0 + 1) _) fun h3 rs hrs X hX M => ?_
    have hden : X.den M entry.id = entry.den M := entry.den_at (by le_chain) M
    have hqs := hqs X (by le_chain) M trivial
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
          (hps X (by le_chain) M ⟨trivial, by simp [hx', Val.is]⟩ _ (by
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
    (hn : AllIn (SlotOf PendingSlot.slot) t news) :
    (newsIdsT L lf (slotsBy ⟨news, hn⟩)).Keeps fun X ps => ∀ M reqs n0 written,
      NewsRel X M L lf news reqs n0 → Forall2 (Step.Writes v.declared) (reqs.zipIdx n0) written →
      IdsExact (T := T) X M L ps.val (linesIds written) := by
  let f := fun z : (Ty.dsl .fresh []).den lf.table × pendingEntry.den lf.table =>
    Ir.idsOf (pendingOf lf.shapes z.1 (lf.entry z.2)).request.payload (pendingOf lf.shapes z.1 (lf.entry z.2)).request.value
  have hex : (newsIdsT L lf (slotsBy ⟨news, hn⟩)).Keeps fun X ps => ∀ M sv zs,
      SlotsDen X M (news.map PendingSlot.slot) sv →
      Holds2 (ETab (L.toLayoutTypes.bare (T := lf.table)) (.dsl .fresh []) pendingEntry) zs sv →
      IdsExact (T := T) X M L ps.val (zs.flatMap f) := by
    unfold newsIdsT
    rcases hf : L.find? pendingEntry with _ | ⟨dP, nP⟩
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
    have e := LayoutTypes.dtOf_eq hf
    refine slotsIds_keeps _ _ fun xs => (entryIds_keeps lf.shapes 0 _).mono fun X _ h M z ⟨zk, zv, hz, _, hrv⟩ => ?_
    simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
    obtain ⟨dP', nP', hf', hra⟩ := (lf.relV_entry _ _).1 hrv
    obtain ⟨rfl, -⟩ : dP = dP' ∧ nP = nP' := by simpa using hf.symm.trans hf'
    rw [← e, ← hz.2] at hra
    exact (h M).2 z.1 (lf.entry z.2) hra
  refine hex.mono fun X _ h M reqs n0 written hnr hw => ?_
  obtain ⟨sv, zs, hS, -, hh, xs, hp, hq⟩ := hnr
  refine (h M sv zs hS hh).congr fun i => ?_
  have hu : ∀ (x : (Requester T × RequestV T v.event) × Nat) (p p' : Step.Pending T v.event), Step.Writes v.declared x p →
      Step.Writes v.declared x p' → (i ∈ Ir.idsOf p.request.payload p.request.value ↔ i ∈ Ir.idsOf p'.request.payload p'.request.value) :=
    fun x p p' h h' => by rw [writes_det h h']
  rw [mem_flatMap_of_forall2 (R := fun x z => Step.Writes v.declared x (pendingOf lf.shapes z.1 (lf.entry z.2)))
      (fun x z z' h h' => hu x _ _ h h') (forall2_imp (fun _ _ h => h.2) hq),
    mem_flatMap_of_forall2 (R := Step.Writes v.declared) (fun x p p' h h' => hu x p p' h h') hw]
  have hq' := forall2_imp (fun _ _ h => h.2) hq
  constructor
  · rintro ⟨x, hx, z, hz, hi⟩
    obtain ⟨p, -, hpw⟩ := forall2_mem_left hw x (hp.mem_iff.1 hx)
    exact ⟨x, hp.mem_iff.1 hx, p, hpw, (hu x _ _ hz hpw).1 hi⟩
  · rintro ⟨x, hx, p, hpw, hi⟩
    obtain ⟨z, -, hz⟩ := forall2_mem_left hq' x (hp.mem_iff.2 hx)
    exact ⟨x, hp.mem_iff.2 hx, z, hz, (hu x _ _ hpw hz).1 hi⟩

/-- The ids a step's end shows: those of the event slots `S` that are out lines, and of the requests it sends. -/
def FinishIn.shownT {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (S : List (Slot [L.sort v.event]))
    (fo : FinishIn L v lf t) (hS : SlotsValid t S) : Build t (PairsIn L) :=
  (slotsIds ⟨S, hS⟩ fun xs => idsT L T v.event (.of xs.fst)).bind fun h1 ps =>
  (newsIdsT L lf (slotsBy ⟨fo.val.news, fo.valid.news.le h1⟩)).bind fun h2 qs =>
  .pure ((ps.lift h2).append qs)

/-- The ids a step's end shows, of the event slots `S` that hold the events the input `x` writes. -/
theorem FinishIn.shownT_keeps {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (S : List (Slot [L.sort v.event]))
    (fo : FinishIn L v lf t) (hS : SlotsValid t S) :
    (fo.shownT S hS).Keeps fun X ps => ∀ M (s0 : State v) a r, Finished X M L lf fo.val s0 a r →
      (∀ f, r.outcome ≠ .halted (.fault f)) → a.events = [] → a.out = [] → ∀ x : Input v,
      (∀ evs, EventsRel X M L fo.val.events evs → EventsRel X M L S (x.shownEvents evs)) →
      IdsExact (T := T) X M L ps.val (r.shownIds x) := by
  unfold FinishIn.shownT
  refine Build.Keeps.bind (eventIds_keeps ⟨S, hS⟩) fun h1 ps hps => ?_
  refine Build.Keeps.bind (newsIdsT_keeps _) fun h2 qs hqs => ?_
  intro X hX M s0 a r hF hnf ha ho x hSx
  rcases hF.ends with ⟨-, e, hE⟩ | ⟨-, f, rfl⟩
  · obtain ⟨reqs, hn, hw⟩ := hE.news
    rw [hE.result]
    refine ((hps X (by le_chain) M _ (hSx _ hE.events)).append (hqs X hX M _ _ _ hn hw)).congr fun i => ?_
    simp [Stepped.shownIds, EndVals.result, ha, ho, List.flatMap_map, Step.Pending.line]
  · exact absurd rfl (hnf _)

/-- The ids of the step's answer. The guard is built only where there are ids to show under it. -/
def ProgressIn.answerIdsT {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind v} {t : TermTable}
    (o : ProgressIn L v lf k t) : Build t (PairsIn L) :=
  match h : o.val.answer? with
  | some ⟨s, a, _⟩ => (idsT L T s (.of ⟨a.id, StepOut.answer?_valid o.valid h⟩)).bind fun h1 ps =>
    guardIds ⟨fun h => (o.lift (h1.trans h)).answers⟩ ps
  | none => .pure .nil

/-- The ids the step's output shows: its answer's, or its end's. -/
def ProgressIn.shownT {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind v} {t : TermTable}
    (o : ProgressIn L v lf k t) : Build t (PairsIn L) :=
  o.answerIdsT.bind fun h1 ans =>
  match h : o.val.finish? with
  | some fo =>
    have hf := (StepOut.finish?_valid o.valid h).le h1
    (FinishIn.shownT (o.val.shown fo) ⟨fo, hf⟩ (o.val.shown_valid hf)).bind fun h2 fp =>
    (guardIds (.of (o.progress.reached.lift (h1.trans h2))) fp).bind fun h3 fin =>
    .pure ((ans.lift (h2.trans h3)).append fin)
  | none => .pure ans

theorem ProgressIn.answerIdsT_keeps {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind v} {t : TermTable}
    (o : ProgressIn L v lf k t) : o.answerIdsT.Keeps fun X ps => ∀ M,
      (¬ (o.val.Admitted X M ∧ ¬ o.val.Decided X M) → IdsExact (T := T) X M L ps.val []) ∧
      (o.val.Admitted X M ∧ ¬ o.val.Decided X M →
        ∀ (s : Ty) (a : Tm (L.sort s)) (halt : WireVal T → Halt T) (y : s.den0 T) (hf : s.isStructureFree T = true),
        o.val.answer? = some ⟨s, a, halt⟩ → RelV (T := T) L s (Ty.up _ hf y) (X.den M a.id) →
        IdsExact (T := T) X M L ps.val (Ir.idsOf s y)) := by
  unfold ProgressIn.answerIdsT
  split
  · rename_i s a _ ha
    refine Build.Keeps.bind (ids_keeps _ (Read.when_of _ fun _ => True)) fun h1 ps hps => ?_
    refine (guardIds_keeps (T := T) (E := fun _ => True) (C := fun X M => o.val.Admitted X M ∧ ¬ o.val.Decided X M) _ _
      ((ProgressIn.answers_keeps _).mono fun X _ h M _ => h M)).mono fun X hX h M => ?_
    refine ⟨(h M trivial).1, fun hc s' a' _ y hf ha' hr => ?_⟩
    cases ha.symm.trans ha'
    have l1 := (Build.le _).trans hX
    refine ((h M trivial).2 _ hc (hps X l1 M trivial _ ?_)).congr fun i => (idsOf_up _ hf y i).symm
    rw [← TmIn.den_at _ (h1.trans l1) M]; exact hr
  · rename_i ha
    exact fun X _ M => ⟨fun _ => .nil, fun _ _ _ _ _ _ ha' => by rw [ha] at ha'; cases ha'⟩

theorem ProgressIn.shownT_keeps {v : ServiceV T} {lf : LayoutFacts v} [Runnable v] {n : Nat} {t : TermTable}
    (hc : v.caller.isStructureFree T = true) (inp : SymInput lf n) (o : ProgressIn L v lf inp.kind t) :
    o.shownT.Keeps fun X ps => ∀ M (x : Input v) (s : State v),
      inp.decode M L hc = some x → o.val.Rel X M L lf s x (step v s x) →
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) → IdsExact (T := T) X M L ps.val ((step v s x).shownIds x) := by
  have quiet {s : State v} {x : Input v} (hq : (step v s x).outcome ≠ .accepted)
      (ha : ∀ a, (step v s x).outcome ≠ .halted (.resolved a) ∧ (step v s x).outcome ≠ .halted (.rejected a)) :
      (step v s x).shownIds x = [] := by
    obtain ⟨h1, h2⟩ := Step.step_quiet hq
    have h3 : x.shownEvents (step v s x).events = [] := by rw [h1]; cases x <;> rfl
    unfold Stepped.shownIds
    rw [h2, h3]
    split
    · rename_i h; exact absurd h (ha _).1
    · rename_i h; exact absurd h (ha _).2
    · rfl
  have answered {s : State v} {x : Input v} {k : StepKind v} {out : StepOut L v lf k} {t : Ty} {y : t.den0 T}
      {a : Tm (L.sort t)} {halt : WireVal T → Halt T} (ha : out.answer? = some ⟨t, a, halt⟩)
      (ho : (step v s x).outcome = .halted (halt ⟨t, y⟩)) : (step v s x).shownIds x = Ir.idsOf t y := by
    obtain ⟨h1, h2⟩ := Step.step_quiet (s := s) (x := x) (by rw [ho]; nofun)
    have h3 : x.shownEvents (step v s x).events = [] := by rw [h1]; cases x <;> rfl
    unfold Stepped.shownIds
    rw [h2, h3, ho, StepOut.answer?_halt ha]
    cases out.finish?.isSome <;> simp
  unfold ProgressIn.shownT
  refine Build.Keeps.bind (ProgressIn.answerIdsT_keeps _) fun h1 ans hans => ?_
  split
  · rename_i fo hfo
    refine Build.Keeps.bind (FinishIn.shownT_keeps _ _ _) fun h2 fp hfp => ?_
    refine Build.Keeps.bind (guardIds_keeps (T := T) (E := fun _ => True) (C := fun X M => o.val.Reached X M) _ _
      fun X hX M _ => o.progress.reached_iff X (by le_chain) M) fun h3 fin hfin X hX M x s hx hrel hno => ?_
    have R1 := hans X (by le_chain) M
    have R2 := hfin X hX M trivial
    show IdsExact X M L (ans.val ++ fin.val) _
    cases StepOut.ends hx hrel with
    | refused hn _ ho =>
      rw [quiet (by rw [ho]; nofun) fun a => by rw [ho]; exact ⟨nofun, nofun⟩]
      exact (R1.1 fun h => hn h.1).append (R2.1 fun h => hn h.1.1)
    | answered ha hn _ ho hans' hf hr =>
      rw [answered hans' ho]
      simpa using (R1.2 ⟨ha, hn⟩ _ _ _ _ hf hans' hr).append (R2.1 fun h => hn h.1)
    | stopped hd hn _ ht =>
      rw [quiet (fun h => by rw [h] at ht; cases ht) fun a =>
        ⟨(fun h => by rw [h] at ht; cases ht), (fun h => by rw [h] at ht; cases ht)⟩]
      exact (R1.1 fun h => h.2 hd).append (R2.1 hn)
    | finished hre hfo' _ _ _ he hout hf =>
      cases hfo.symm.trans hfo'
      exact (R1.1 fun h => h.2 hre.1).append
        (R2.2 _ hre (hfp X (by le_chain) M _ _ _ hf hno he hout x fun _ h => shown_rel hx hrel hfo h))
  · rename_i hfo
    intro X hX M x s hx hrel _
    have R1 := hans X hX M
    cases StepOut.ends hx hrel with
    | refused hn _ ho =>
      rw [quiet (by rw [ho]; nofun) fun a => by rw [ho]; exact ⟨nofun, nofun⟩]
      exact R1.1 fun h => hn h.1
    | answered ha hn _ ho hans' hf hr => rw [answered hans' ho]; exact R1.2 ⟨ha, hn⟩ _ _ _ _ hf hans' hr
    | stopped hd => exact absurd hd (StepOut.not_decided hfo)
    | finished hre => exact absurd hre.1 (StepOut.not_decided hfo)

end

end Tazuna.Smt
