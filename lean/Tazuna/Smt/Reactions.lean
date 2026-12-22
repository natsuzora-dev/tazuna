import Tazuna.Smt.PendingStarts

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {d e : Ty}

def reactionContextT (F : Found L (Ty.reactionContext d)) {t : TermTable} (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    Grown t (TmIn · (L.sort (Ty.reactionContext d))) :=
  (G.ctor F.d 0 (.cons data <| .cons now .nil)).bind fun _ c => .pure (F.termIn c)

def applyContextT (F : Found L (Ty.applyContext d)) {t : TermTable} (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    Grown t (TmIn · (L.sort (Ty.applyContext d))) :=
  (G.ctor F.d 0 (.cons data <| .cons now .nil)).bind fun _ c => .pure (F.termIn c)

/-- What the reactions send, called on the context `cx` and the event `ev`, and their fitting condition. -/
def reactionSlots {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))}
    (os : Owners L v.event ds) (senv : StepEnv L lf) (E : ReactionsEnv L T d v.event) {heT : v.event.termCoded = true}
    {X0 : TermTable} : (xs : List (ReactionV T d v.event)) → (rcs : PerItem (ReactionDef L heT) xs) →
    (∀ p ∈ rcs.toSigma, HandlerDef.Ok X0 p.1.react.toClosure p.2) → {t : TermTable} → X0.Le t →
    TmIn t (L.sort (Ty.reactionContext d)) → TmIn t (L.sort v.event) → TmIn t (L.sort (pendingEntry T)) →
    (n q : TmIn t .int) → Grown t (fun u => SendsIn L T v.event u × TmIn u .bool)
  | [], .nil, _, _, _, _, _, _, n, q => (G.lit true).bind fun h c => .pure (.none (n.lift h) (q.lift h), c)
  | x :: xs, .cons rc rcs, hcs, _, h0, cx, ev, dflt, n, q =>
    have hrc : HandlerDef.Ok X0 x.react.toClosure rc := hcs ⟨x, rc⟩ (by simp [PerItem.toSigma])
    (HandlerDef.callOpenIn hrc h0 ⟨(cx.tm, ev.tm, ()), cx.valid, ev.valid, trivial⟩).bind fun h1 l =>
    (G.knownSlots (L.dtOf (.list (.dsl .request [v.event]))) E.requests.dt E.requests.n [L.sort (.dsl .request [v.event])]
      l.1).bind fun h2 LS =>
    (splitItems senv.requests LS).bind fun h3 SP =>
    have l3 := h1.trans (h2.trans h3)
    (externalSlots L senv E.unit.d (shapeIdxs lf.shapes os ⟨[], .reaction x.name⟩) (dflt.lift l3) .nil SP.1.val SP.1.valid
      (n.lift l3)).bind fun h4 N =>
    (ownSlots SP.2.val (SP.2.valid.le h4) (q.lift (l3.trans h4))).bind fun h5 O =>
    have l5 := l3.trans (h4.trans h5)
    (reactionSlots lf os senv E xs rcs (fun p hp => hcs p (by simp [PerItem.toSigma, hp])) (h0.trans l5) (cx.lift l5)
      (ev.lift l5) (dflt.lift l5) (N.2.lift h5) O.2).bind fun h6 r =>
    (G.andT (l.2.lift (h2.trans (h3.trans (h4.trans (h5.trans h6))))) r.2).bind fun h7 c =>
    (G.andT ⟨rc.fits.id, hrc.1.2.1.le (h0.trans (l5.trans (h6.trans h7)))⟩ c).bind fun h8 c' =>
    .pure ((SendsIn.append ⟨N.1.lift h5, N.2.lift h5, O.1, O.2⟩ h6 r.1).lift (h7.trans h8), c')

/-- `reactionSlots` from the step's data, time and event. -/
def encodeReactions {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))}
    (os : Owners L v.event ds) (senv : StepEnv L lf) {heT : v.event.termCoded = true} {X0 : TermTable} :
    (xs : List (ReactionV T d v.event)) → (rcs : PerItem (ReactionDef L heT) xs) →
    (∀ p ∈ rcs.toSigma, HandlerDef.Ok X0 p.1.react.toClosure p.2) → (xs ≠ [] → ReactionsEnv L T d v.event) →
    {t : TermTable} → X0.Le t → TmIn t (L.sort d) → TmIn t .int → TmIn t (L.sort v.event) →
    TmIn t (L.sort (pendingEntry T)) → (n q : TmIn t .int) → Grown t (fun u => SendsIn L T v.event u × TmIn u .bool)
  | [], _, _, _, _, _, _, _, _, _, n, q => (G.lit true).bind fun h c => .pure (.none (n.lift h) (q.lift h), c)
  | x :: xs, rcs, hcs, R, _, h0, data, now, ev, dflt, n, q =>
    let E := R (List.cons_ne_nil x xs)
    (reactionContextT L E.context data now).bind fun h1 cx =>
    reactionSlots L lf os senv E (x :: xs) rcs hcs (h0.trans h1) cx (ev.lift h1) (dflt.lift h1) (n.lift h1) (q.lift h1)

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem up_rctx (hrd : d.isStructureFree T = true) (h : (Ty.reactionContext d).isStructureFree T = true) (dat : d.den0 T)
    (now : Int) :
    Ty.up (T := T) _ h (.inl (dat, now, ()) : (Ty.reactionContext d).den0 T) =
      Adt.ofAlts (D := Dsl.val T) (i := 8) (args := [d]) (Alts.inj (T := T) ⟨0, by simp⟩ (Ty.up _ hrd dat, now, ())) := by
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp [hrd, Ty.instFields, Ty.inst]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  refine (Ty.up_tuple _ _ _ hrd (by simp [Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ rfl rfl _)

theorem up_actx (hrd : d.isStructureFree T = true) (h : (Ty.applyContext d).isStructureFree T = true) (dat : d.den0 T)
    (now : Int) :
    Ty.up (T := T) _ h (.inl (dat, now, ()) : (Ty.applyContext d).den0 T) =
      Adt.ofAlts (D := Dsl.val T) (i := 12) (args := [d]) (Alts.inj (T := T) ⟨0, by simp⟩ (Ty.up _ hrd dat, now, ())) := by
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp [hrd, Ty.instFields, Ty.inst]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  refine (Ty.up_tuple _ _ _ hrd (by simp [Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ rfl rfl _)

abbrev reactionRequests (xs : List (ReactionV T d e)) (ev : e.den0 T) (dat : d.den0 T) (tnow : Int) :
    List (Requester T × RequestV T e) :=
  xs.flatMap fun x => (x.requestsAt ev dat tnow).map (.reaction x.name, ·)

theorem reactionContextT_keeps (hrd : d.isStructureFree T = true) (h : (Ty.reactionContext d).isStructureFree T = true)
    (F : Found L (Ty.reactionContext d)) {t : TermTable} (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    (reactionContextT L F data now).Keeps fun X c => ∀ M (dat : d.den0 T) (tnow : Int),
      RelV (T := T) L d (Ty.up _ hrd dat) (X.den M data.id) → X.den M now.id = .int tnow →
      RelV (T := T) L (Ty.reactionContext d) (Ty.up _ h (.inl (dat, tnow, ()))) (X.den M c.id) :=
  .bind (found_ctor_keeps (T := T) F ⟨0, by simp⟩ _) fun _ c hc X hX M dat tnow hd hn => by
    rw [up_rctx hrd h dat tnow]
    exact hc X hX M _ ⟨_, _, rfl, hd, _, _, rfl, (RelWith_point L).2 hn, rfl⟩

theorem applyContextT_keeps (hrd : d.isStructureFree T = true) (h : (Ty.applyContext d).isStructureFree T = true)
    (F : Found L (Ty.applyContext d)) {t : TermTable} (data : TmIn t (L.sort d)) (now : TmIn t .int) :
    (applyContextT L F data now).Keeps fun X c => ∀ M (dat : d.den0 T) (tnow : Int),
      RelV (T := T) L d (Ty.up _ hrd dat) (X.den M data.id) → X.den M now.id = .int tnow →
      RelV (T := T) L (Ty.applyContext d) (Ty.up _ h (.inl (dat, tnow, ()))) (X.den M c.id) :=
  .bind (found_ctor_keeps (T := T) F ⟨0, by simp⟩ _) fun _ c hc X hX M dat tnow hd hn => by
    rw [up_actx hrd h dat tnow]
    exact hc X hX M _ ⟨_, _, rfl, hd, _, _, rfl, (RelWith_point L).2 hn, rfl⟩

/-- What the reactions' slots and their condition claim, called on the data `dat`, the time and the event: the
condition is exact for every reaction fitting there and, where it holds, the reactions' requests are sent. -/
def ReactionsAt (X : TermTable) (M : SolverModel) (P : List (AnySite T)) {v : ServiceV T} (lf : LayoutFacts v)
    (ds : List (String × (ExternalDeclaredV T))) (xs : List (ReactionV T d v.event)) {t u : TermTable} (n q : TmIn t .int)
    (r : SendsIn L T v.event u × TmIn u .bool) (dat : d.den0 T) (tnow : Int) (ev : v.event.den0 T) : Prop :=
  (X.Holds M r.2.tm ↔ ∀ x ∈ xs, (x.react.fits L.count).1 ∧ x.react.appFits L.count (.inl (dat, tnow, ()), ev, ())) ∧
  ((∀ x ∈ xs, x.Reach P) →
    (∀ x ∈ xs, ∀ req, req.Reach (x.react.uses sitesC) → ShapedFrom lf.shapes ds (.reaction x.name) req) →
    ∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 → X.Holds M r.2.tm →
      SentAt X M lf ds r.1 (reactionRequests xs ev dat tnow) n0 q0)

theorem ReactionsAt.nil {X : TermTable} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}
    {ds : List (String × (ExternalDeclaredV T))} {t u : TermTable} {n q : TmIn t .int} {h : t.Le u} {c : TmIn u .bool}
    (hc : X.den M c.id = .bool true) {dat : d.den0 T} {tnow : Int} {ev : v.event.den0 T} :
    ReactionsAt (L := L) X M P lf ds [] n q (.none (n.lift h) (q.lift h), c) dat tnow ev :=
  ⟨by simp [TermTable.Holds, show X.den M c.tm.id = .bool true from hc, Val.toBool], fun _ _ _ _ hn hq _ => .none hn hq⟩

theorem reactionSlots_keeps {v : ServiceV T} {P : List (AnySite T)} (hP : SitesUnique P) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) (E : ReactionsEnv L T d v.event) {heT : v.event.termCoded = true} {X0 : TermTable}
    (hctx : (Ty.reactionContext d).isStructureFree T = true) (hed : v.event.isStructureFree T = true) :
    (xs : List (ReactionV T d v.event)) → (rcs : PerItem (ReactionDef L heT) xs) →
    (hcs : ∀ p ∈ rcs.toSigma, HandlerDef.Ok X0 p.1.react.toClosure p.2) → {t : TermTable} → (h0 : X0.Le t) →
    (cx : TmIn t (L.sort (Ty.reactionContext d))) → (evT : TmIn t (L.sort v.event)) →
    (dflt : TmIn t (L.sort (pendingEntry T))) → (n q : TmIn t .int) →
    (reactionSlots L lf os senv E xs rcs hcs h0 cx evT dflt n q).Keeps fun X r =>
      ∀ M (dat : d.den0 T) (tnow : Int) (ev : v.event.den0 T),
        RelV (T := T) L _ (Ty.up _ hctx (.inl (dat, tnow, ()))) (X.den M cx.id) →
        RelV (T := T) L v.event (Ty.up _ hed ev) (X.den M evT.id) → ReactionsAt X M P lf ds xs n q r dat tnow ev
  | [], .nil, _, _, _, _, _, _, _, _ => .bind (G.lit_keeps _) fun _ _ hc X hX M _ _ _ _ _ => .nil (hc X hX M)
  | x :: xs, .cons rc rcs, hcs, _, h0, cx, evT, dflt, n, q => by
    rw [reactionSlots]
    have hrc : HandlerDef.Ok X0 x.react.toClosure rc := hcs ⟨x, rc⟩ (by simp [PerItem.toSigma])
    refine .bind (HandlerDef.callOpenIn_apply hrc h0 _) fun h1 l hl => ?_
    refine .bind (G.knownList_keeps E.requests.h _) fun h2 LS hLS => ?_
    refine .bind (splitItems_keeps (T := T) senv.requests senv.hE _) fun h3 SP hSP => ?_
    refine .bind (externalSlots_keeps senv hP (.reaction x.name) hshs rfl _ _ _ _ _ _) fun h4 N hN => ?_
    refine .bind (ownSlots_keeps (T := T) _ _ _) fun h5 O hO => ?_
    refine .bind (reactionSlots_keeps hP hshs os senv E hctx hed xs rcs _ _ _ _ _ _ _) fun h6 r hr => ?_
    refine .bind (G.andT_holds _ _) fun h7 c hc => .bind (G.andT_holds _ _) fun h8 c' hc' X hX => ?_
    intro M dat tnow ev hcx hev
    have x8 := (Grown.le _).trans hX
    have x7 := h8.trans x8
    have x6 := h7.trans x7
    have x5 := h6.trans x6
    have x4 := h5.trans x5
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    have x1 := h2.trans x2
    have hf0 : X0.Holds M rc.fits ↔ (x.react.fits L.count).1 := (hrc.2 M).1
    have hfX : X.Holds M rc.fits ↔ X0.Holds M rc.fits :=
      TermTable.Holds.le (h0.trans (h1.trans x1)) hrc.1.2.1.1
    have IH := hr X x6 M dat tnow ev hcx hev
    have hl' := fun hf => hl X x1 M hf (.inl (dat, tnow, ()), ev, ()) 
      ⟨_, _, rfl, relV_up _ _ _ _ hcx, _, _, rfl, relV_up _ _ _ _ hev, rfl⟩
    have hcH : X.Holds M c'.tm ↔ X.Holds M rc.fits ∧ X.Holds M l.2.tm ∧ X.Holds M r.2.tm := by
      rw [hc' X x8 M]; exact and_congr_right fun _ => hc X x7 M
    refine ⟨?_, fun hreach hshaped n0 q0 hn0 hq0 hc => ?_⟩
    · refine hcH.trans ?_
      rw [IH.1, hfX, hf0, List.forall_mem_cons]
      constructor
      · rintro ⟨p0, p1, p2⟩
        exact ⟨⟨p0, (hl' (hf0.2 p0)).1.1 p1⟩, p2⟩
      · rintro ⟨⟨p0, p1⟩, p2⟩
        exact ⟨p0, (hl' (hf0.2 p0)).1.2 p1, p2⟩
    obtain ⟨hc0, hc1, hc2⟩ := hcH.1 hc
    obtain ⟨sv, hSd, hh⟩ := hLS X x2 M (x.requestsAt ev dat tnow) ((hl' (hfX.1 hc0)).2 hc1)
    have hr1 := ReactionV.reach_requestsAt P x (hreach x (by simp)).used ev dat tnow
    have hat1 : ∀ req ∈ x.requestsAt ev dat tnow, ShapedFrom lf.shapes ds (.reaction x.name) req := fun req he =>
      hshaped x (by simp) req (ReactionV.reach_requestsAt _ x (fun _ h => h) ev dat tnow req he)
    obtain ⟨sv1, hd1, hh1⟩ := hSP X x3 M sv _ hSd hh false
    obtain ⟨sv2, hd2, hh2⟩ := hSP X x3 M sv _ hSd hh true
    obtain ⟨hn1, hnews1⟩ := hN X x4 M (.reaction x.name) sv1 _ n0 hd1 hh1
      (fun y hy => hr1 y (List.mem_filter.1 hy).1) (fun y hy => hat1 y (List.mem_filter.1 hy).1)
      (fun y hy => by simpa using (List.mem_filter.1 hy).2)
      (fun _ => ⟨(), rfl, (RelWith_tuple L).2 ⟨E.unit.d, E.unit.n, [], E.unit.h, rfl, rfl⟩⟩) (fun _ => hn0)
    obtain ⟨hq1, hown1⟩ := hO X x5 M sv2 _ q0 hd2 hh2 (fun _ => hq0)
    simp only [reactionRequests, List.flatMap_cons]
    exact SentAt.append (.of_sides ⟨hn1 hn0, hnews1⟩ ⟨hq1 hq0, hown1⟩) fun n1 q1 hn1 hq1 =>
      IH.2 (fun y hy => hreach y (by simp [hy])) (fun y hy => hshaped y (by simp [hy])) n1 q1 hn1 hq1 hc2

theorem encodeReactions_keeps {v : ServiceV T} {P : List (AnySite T)} (hP : SitesUnique P) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) {heT : v.event.termCoded = true} {X0 : TermTable} (hrd : d.isStructureFree T = true)
    (hed : v.event.isStructureFree T = true) :
    (xs : List (ReactionV T d v.event)) → (rcs : PerItem (ReactionDef L heT) xs) →
    (hcs : ∀ p ∈ rcs.toSigma, HandlerDef.Ok X0 p.1.react.toClosure p.2) → (R : xs ≠ [] → ReactionsEnv L T d v.event) →
    {t : TermTable} → (h0 : X0.Le t) → (data : TmIn t (L.sort d)) → (now : TmIn t .int) → (evT : TmIn t (L.sort v.event)) →
    (dflt : TmIn t (L.sort (pendingEntry T))) → (n q : TmIn t .int) →
    (encodeReactions L lf os senv xs rcs hcs R h0 data now evT dflt n q).Keeps fun X r =>
      ∀ M (dat : d.den0 T) (tnow : Int) (ev : v.event.den0 T),
        RelV (T := T) L d (Ty.up _ hrd dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L v.event (Ty.up _ hed ev) (X.den M evT.id) → ReactionsAt X M P lf ds xs n q r dat tnow ev
  | [], .nil, _, _, _, _, _, _, _, _, _, _ => by
    rw [encodeReactions]
    exact .bind (G.lit_keeps _) fun _ _ hc X hX M _ _ _ _ _ _ => .nil (hc X hX M)
  | x :: xs, rcs, hcs, R, _, h0, data, now, evT, dflt, n, q => by
    have hps := x.react.hps
    have hctx : (Ty.reactionContext d).isStructureFree T = true := by
      simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hps; exact hps.1
    rw [encodeReactions]
    refine .bind (reactionContextT_keeps hrd hctx _ _ _) fun h1 cx hcx => fun X hX M dat tnow ev hd hn he => ?_
    exact reactionSlots_keeps hP hshs os senv _ hctx hed (x :: xs) rcs hcs _ _ _ _ _ _ X hX M dat tnow ev
      (hcx X ((Grown.le _).trans hX) M dat tnow hd hn) he

end

end Tazuna.Smt
