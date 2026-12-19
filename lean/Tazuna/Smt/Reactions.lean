import Tazuna.Smt.PendingStarts

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {d e : Ty}

def reactionContextT (F : Found L (Ty.reactionContext d)) (data : Tm (L.sort d)) (now : Tm .int) :
    B (Tm (L.sort (Ty.reactionContext d))) := do
  pure (F.term (← B.ctor F.d 0 [⟨_, data⟩, ⟨_, now⟩]))

def applyContextT (F : Found L (Ty.applyContext d)) (data : Tm (L.sort d)) (now : Tm .int) :
    B (Tm (L.sort (Ty.applyContext d))) := do
  pure (F.term (← B.ctor F.d 0 [⟨_, data⟩, ⟨_, now⟩]))

def reactionSlots {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds) (senv : StepEnv L lf)
    (E : ReactionsEnv L T d v.event) (cx : Code L (Ty.reactionContext d)) (evc : Code L v.event) {heT : v.event.termCoded = true} :
    (xs : List (ReactionV T d v.event)) → PerItem (ReactionDef L heT) xs → (n q : Tm .int) →
    B (List (PendingSlot L T) × Tm .int × List (OwnSlot L v.event) × Tm .int × Tm .bool)
  | [], .nil, n, q => do pure ([], n, [], q, ← tt)
  | x :: xs, .cons rc rcs, n, q => do
    let (l, c1) ← rc.callOpen (cx, evc, ())
    let js := shapeIdxs lf.shapes os ⟨[], .reaction x.name⟩
    let LS ← knownSlots (L.dtOf (.list (.dsl .request [v.event]))) E.requests.dt E.requests.n [L.sort (.dsl .request [v.event])] l
    let SP ← splitItems senv.requests LS
    let (S, n') ← externalSlots L T senv.requests senv.dE senv.dP E.unit.d (Layout.dtOf_eq senv.hE) (Layout.dtOf_eq senv.hPE)
      senv.pdflt js [] SP.1 n
    let (O, q') ← ownSlots SP.2 q
    let (rest, n'', orest, q'', c2) ← reactionSlots lf os senv E cx evc xs rcs n' q'
    pure (S ++ rest, n'', O ++ orest, q'', ← B.andT rc.fits (← B.andT c1 c2))

def encodeReactions {v : ServiceV T} (lf : LayoutFacts v) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds) (senv : StepEnv L lf)
    (he : v.event.termCoded = true) :
    (xs : List (ReactionV T d v.event)) → PerItem (ReactionDef L he) xs → (xs ≠ [] → ReactionsEnv L T d v.event) →
    (data : Tm (L.sort d)) → (now : Tm .int) → (ev : Tm (L.sort v.event)) → (n q : Tm .int) →
    B (List (PendingSlot L T) × Tm .int × List (OwnSlot L v.event) × Tm .int × Tm .bool)
  | [], _, _, _, _, _, n, q => do pure ([], n, [], q, ← tt)
  | x :: xs, rcs, R, data, now, ev, n, q => do
    let E := R (List.cons_ne_nil x xs)
    reactionSlots L lf os senv E (Code.ofSorted (Ty.reactionContext d) (← reactionContextT L E.context data now))
      (Code.ofSorted v.event ev he) (x :: xs) rcs n q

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

theorem reactionContextT_made (hrd : d.isStructureFree T = true) (h : (Ty.reactionContext d).isStructureFree T = true)
    (F : Found L (Ty.reactionContext d)) {data : Tm (L.sort d)} {now : Tm .int} {st : Interning}
    (hv : st.tab.AllValid [⟨_, data⟩, ⟨_, now⟩]) :
    Made st (reactionContextT L F data now st) fun X c => c.Valid X ∧ ∀ M (dat : d.den0 T) (tnow : Int),
      RelV (T := T) L d (Ty.up _ hrd dat) (X.den M data.id) → X.den M now.id = .int tnow →
      RelV (T := T) L (Ty.reactionContext d) (Ty.up _ h (.inl (dat, tnow, ()))) (X.den M c.id) := by
  simp only [reactionContextT]
  refine Made.bind' (found_ctor_made (T := T) F ⟨0, by simp⟩ hv) fun c st1 h1 hc => Made.pure' fun X hX =>
    ⟨(hc X hX).1, fun M dat tnow hd hn => ?_⟩
  rw [up_rctx hrd h dat tnow]
  exact (hc X hX).2 M _ ⟨_, _, rfl, hd, _, _, rfl, (RelWith_point L).2 hn, rfl⟩

theorem applyContextT_made (hrd : d.isStructureFree T = true) (h : (Ty.applyContext d).isStructureFree T = true)
    (F : Found L (Ty.applyContext d)) {data : Tm (L.sort d)} {now : Tm .int} {st : Interning}
    (hv : st.tab.AllValid [⟨_, data⟩, ⟨_, now⟩]) :
    Made st (applyContextT L F data now st) fun X c => c.Valid X ∧ ∀ M (dat : d.den0 T) (tnow : Int),
      RelV (T := T) L d (Ty.up _ hrd dat) (X.den M data.id) → X.den M now.id = .int tnow →
      RelV (T := T) L (Ty.applyContext d) (Ty.up _ h (.inl (dat, tnow, ()))) (X.den M c.id) := by
  simp only [applyContextT]
  refine Made.bind' (found_ctor_made (T := T) F ⟨0, by simp⟩ hv) fun c st1 h1 hc => Made.pure' fun X hX =>
    ⟨(hc X hX).1, fun M dat tnow hd hn => ?_⟩
  rw [up_actx hrd h dat tnow]
  exact (hc X hX).2 M _ ⟨_, _, rfl, hd, _, _, rfl, (RelWith_point L).2 hn, rfl⟩

/-- The reactions' fittings and the requests they send: the condition is exact for every reaction fitting at the
context and event; where it holds, the new pending entries and own requests are the reactions' requests. -/
theorem reactionSlots_made {v : ServiceV T} {P : List (AnySite T)} (hP : SitesUnique P) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) (E : ReactionsEnv L T d v.event) {cx : Code L (Ty.reactionContext d)}
    {evc : Code L v.event} {heT : v.event.termCoded = true} {X0 : TermTable}
    (hctx : (Ty.reactionContext d).isStructureFree T = true) (hed : v.event.isStructureFree T = true) :
    (xs : List (ReactionV T d v.event)) → (rcs : PerItem (ReactionDef L heT) xs) →
    (∀ p ∈ rcs.toSigma, HandlerDef.Ok X0 p.1.react.toClosure p.2) → {st : Interning} → X0.Le st.tab →
    Code.Valid st.tab _ cx → Code.Valid st.tab v.event evc → senv.pdflt.Valid st.tab → {n q : Tm .int} →
    n.Valid st.tab → q.Valid st.tab →
    Made st (reactionSlots L lf os senv E cx evc xs rcs n q st) fun X r =>
      SlotsValid X (r.1.map PendingSlot.slot) ∧ r.2.1.Valid X ∧ SlotsValid X (r.2.2.1.map OwnSlot.slot) ∧
      r.2.2.2.1.Valid X ∧ r.2.2.2.2.Valid X ∧
      ∀ M (dat : d.den0 T) (tnow : Int) (ev : v.event.den0 T),
        Smt.Rel (T := T) M L st.tab _ (Ty.up _ hctx (.inl (dat, tnow, ()))) cx →
        Smt.Rel (T := T) M L st.tab v.event (Ty.up _ hed ev) evc →
        (X.Holds M r.2.2.2.2 ↔ ∀ x ∈ xs, (x.react.fits L.count).1 ∧
          x.react.appFits L.count (.inl (dat, tnow, ()), ev, ())) ∧
        ((∀ x ∈ xs, x.Reach P) →
          (∀ x ∈ xs, ∀ req, req.Reach (x.react.uses sitesC) → ShapedFrom lf.shapes ds (.reaction x.name) req) →
          ∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 → X.Holds M r.2.2.2.2 →
          X.den M r.2.1.id = .int ((n0 + (Step.externalRequests (reactionRequests xs ev dat tnow)).length : Nat) : Int) ∧
          NewsRel X M L lf ds r.1 (Step.externalRequests (reactionRequests xs ev dat tnow)) n0 ∧
          X.den M r.2.2.2.1.id = .int ((q0 + (Step.queuedOf (reactionRequests xs ev dat tnow)).length : Nat) : Int) ∧
          OwnRel X M L r.2.2.1 (Step.queuedOf (reactionRequests xs ev dat tnow)) q0)
  | [], .nil, _, st, _, _, _, _, n, q, hn, hq => by
    simp only [reactionSlots]
    refine Made.bind' tt_made fun t st1 h1 ht => Made.pure' fun X hX => ⟨fun _ h => (nomatch h), hn.le (h1.trans hX),
      fun _ h => (nomatch h), hq.le (h1.trans hX), (ht X hX).1, fun M dat tnow ev _ _ =>
        ⟨by simp [TermTable.Holds, (ht X hX).2 M, Val.toBool], fun _ _ n0 q0 hn0 hq0 _ => ⟨by simpa using hn0,
          ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩, by simpa using hq0,
          ownRel_nil _⟩⟩⟩
  | x :: xs, .cons rc rcs, hcode, st, h0, hcx, hev, hpd, n, q, hn, hq => by
    simp only [reactionSlots]
    have hrc : HandlerDef.Ok X0 x.react.toClosure rc := hcode ⟨x, rc⟩ (by simp [PerItem.toSigma])
    have hcs : Codes.Valid st.tab [Ty.reactionContext d, v.event] (cx, evc, ()) := ⟨hcx, hev, trivial⟩
    refine Made.bind' (HandlerDef.callOpen_exact hrc h0 hcs) fun lc st1 h1 hlc => ?_
    obtain ⟨l, c1⟩ := lc
    have hl1 := hlc _ (TermTable.Le.refl _)
    have hlv : Tm.Valid st1.tab (s := L.sort (.list (.dsl .request [v.event]))) l :=
      hl1.1.sorted (Code.sorted?_eq (h := rfl))
    refine Made.bind' (knownSlots_made hlv) fun LS st2 h2 hLS => ?_
    refine Made.bind' (splitItems_made (T := T) senv.requests senv.hE (hLS _ (TermTable.Le.refl _)).1)
      fun SP st3 h3 hSP => ?_
    have l03 := h1.trans (h2.trans h3)
    have hSP3 := hSP _ (TermTable.Le.refl _)
    refine Made.bind' (externalSlots_made (dk := E.unit.d) senv.requests hP (.reaction x.name) hshs rfl senv.hE
      senv.hPE senv.pdflt [] SP.1 (hpd.le l03) (by simp [TermTable.AllValid]) hSP3.1 (hn.le l03))
      fun Sn st4 h4 hSn => ?_
    obtain ⟨S, n'⟩ := Sn
    refine Made.bind' (ownSlots_made (T := T) SP.2 (hSP3.2.1.le h4) (hq.le (l03.trans h4))) fun Oq st5 h5 hOq => ?_
    obtain ⟨O, q'⟩ := Oq
    have l05 := l03.trans (h4.trans h5)
    have hn' := (hSn _ h5).2.1
    have hq' := (hOq _ (TermTable.Le.refl _)).2.1
    refine Made.bind' (reactionSlots_made hP hshs os senv E hctx hed xs rcs (fun p hp => hcode p (by simp [PerItem.toSigma, hp]))
      (h0.trans l05) (hcx.le l05) (hev.le l05) (hpd.le l05) hn' hq') fun r st6 h6 hr => ?_
    obtain ⟨rest, n'', orest, q'', c2⟩ := r
    have hfits := (hrc.le (h0.trans (l05.trans h6))).1.2.1
    refine Made.bind' (B.andT_holds (hl1.2.1.le (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
      (hr _ (TermTable.Le.refl _)).2.2.2.2.1) fun c12 st7 h7 hc12 => ?_
    refine Made.bind' (B.andT_holds (hfits.le h7) (hc12 _ (TermTable.Le.refl _)).1) fun c st8 h8 hc =>
      Made.pure' fun X hX => ?_
    have l8 : st8.tab.Le X := hX
    have l7 : st7.tab.Le X := h8.trans l8
    have l6 : st6.tab.Le X := h7.trans l7
    have l5 : st5.tab.Le X := h6.trans l6
    have l4 : st4.tab.Le X := h5.trans l5
    have l3 : st3.tab.Le X := h4.trans l4
    have l1 : st1.tab.Le X := h2.trans (h3.trans l3)
    obtain ⟨hSv, -, hSrel⟩ := hSn X l4
    obtain ⟨hOv, -, hOrel⟩ := hOq X l5
    obtain ⟨hrv1, hrv2, hrv3, hrv4, -, hrr⟩ := hr X l6
    refine ⟨?_, hrv2, ?_, hrv4, (hc X hX).1, fun M dat tnow ev hcxr hevr => ?_⟩
    · rw [List.map_append]; intro sl hsl
      rcases List.mem_append.1 hsl with hsl | hsl
      · exact hSv sl hsl
      · exact hrv1 sl hsl
    · rw [List.map_append]; intro sl hsl
      rcases List.mem_append.1 hsl with hsl | hsl
      · exact hOv sl hsl
      · exact hrv3 sl hsl
    have hargs := rels2 hctx hed x.react.hps hcxr hevr
    have hf0 : X0.Holds M rc.fits ↔ (x.react.fits L.count).1 := (hrc.2 M).1
    have hfX : X.Holds M rc.fits ↔ X0.Holds M rc.fits :=
      TermTable.Holds.le (h0.trans (l05.trans (h6.trans l6))) hrc.1.2.1.1
    have IH := hrr M dat tnow ev (Rel.le l05 hcxr) (Rel.le l05 hevr)
    have hc1E : X0.Holds M rc.fits → (X.Holds M c1 ↔ x.react.appFits L.count (.inl (dat, tnow, ()), ev, ())) ∧
        (X.Holds M c1 → Smt.Rel M L X (.list (.dsl .request [v.event])) (x.requestsAt ev dat tnow) l) :=
      fun hf => (hlc X l1).2.2 M hf _ hargs
    have hcH : X.Holds M c ↔ X.Holds M rc.fits ∧ X.Holds M c1 ∧ X.Holds M c2 := by
      rw [(hc X hX).2 M, (hc12 X l7).2 M]
    refine ⟨?_, fun hreach hshaped n0 q0 hn0 hq0 hc => ?_⟩
    · rw [hcH, IH.1, hfX, hf0, List.forall_mem_cons]
      constructor
      · rintro ⟨p0, p1, p2⟩
        exact ⟨⟨p0, (hc1E (hf0.2 p0)).1.1 p1⟩, p2⟩
      · rintro ⟨⟨p0, p1⟩, p2⟩
        exact ⟨p0, (hc1E (hf0.2 p0)).1.2 p1, p2⟩
    obtain ⟨hc0, hc1, hc2⟩ := hcH.1 hc
    have hl := (hc1E (hfX.1 hc0)).2 hc1
    obtain ⟨sv, hS, hlen, hw, hh⟩ := list_view hl E.requests.h
    obtain ⟨sv', hSd, hocc⟩ := (hLS X (h3.trans l3)).2 M sv hS hlen hw
    have hh' : Holds2 (EBag L (.dsl .request [v.event])) (x.requestsAt ev dat tnow) sv' := by
      unfold Holds2; rw [hocc]; exact hh
    obtain ⟨sv1, sv2, hd1, hh1, hd2, hh2⟩ := (hSP X l3).2.2 M sv' _ hSd hh'
    have hr1 := ReactionV.reach_requestsAt P x (hreach x (by simp)).used ev dat tnow
    have hat1 : ∀ req ∈ x.requestsAt ev dat tnow, ShapedFrom lf.shapes ds (.reaction x.name) req := fun req he =>
      hshaped x (by simp) req (ReactionV.reach_requestsAt _ x (fun _ h => h) ev dat tnow req he)
    obtain ⟨hn1, hnews1⟩ := hSrel M (.reaction x.name) sv1 _ n0 hd1 hh1
      (fun y hy => hr1 y (List.mem_filter.1 hy).1) (fun y hy => hat1 y (List.mem_filter.1 hy).1)
      (fun y hy => by simpa using (List.mem_filter.1 hy).2)
      (fun _ => ⟨(), rfl, (RelWith_tuple L).2 ⟨E.unit.d, E.unit.n, [], E.unit.h, rfl, rfl⟩⟩) (fun _ => hn0)
    obtain ⟨hq1, hown1⟩ := hOrel M sv2 _ q0 hd2 hh2 (fun _ => hq0)
    have hreq : Step.externalRequests ((x.requestsAt ev dat tnow).map (.reaction x.name, ·)) =
        ((x.requestsAt ev dat tnow).filter (·.isExternal)).map (.reaction x.name, ·) := by
      simp only [Step.externalRequests, List.filter_map]; rfl
    have hqd : (Step.queuedOf ((x.requestsAt ev dat tnow).map (.reaction x.name, ·))).map RequestV.own =
        (x.requestsAt ev dat tnow).filter (!·.isExternal) := by
      rw [Step.queuedOf_request]
      simp only [List.filter_map, List.map_map]
      exact List.map_id'' (fun _ => rfl) _
    have hlenR : (Step.externalRequests ((x.requestsAt ev dat tnow).map (.reaction x.name, ·))).length =
        ((x.requestsAt ev dat tnow).filter (·.isExternal)).length := by rw [hreq, List.length_map]
    have hlenO : (Step.queuedOf ((x.requestsAt ev dat tnow).map (.reaction x.name, ·))).length =
        ((x.requestsAt ev dat tnow).filter (!·.isExternal)).length := by rw [← hqd, List.length_map]
    have hnews1' : NewsRel X M L lf ds S (Step.externalRequests ((x.requestsAt ev dat tnow).map (.reaction x.name, ·))) n0 := by
      rw [hreq]; exact hnews1
    have hown1' : OwnRel X M L O (Step.queuedOf ((x.requestsAt ev dat tnow).map (.reaction x.name, ·))) q0 := by
      unfold OwnRel; rw [hqd]; exact hown1
    obtain ⟨hn2, hnews2, hq2, hown2⟩ := IH.2 (fun y hy => hreach y (by simp [hy]))
      (fun y hy => hshaped y (by simp [hy]))
      (n0 + (Step.externalRequests ((x.requestsAt ev dat tnow).map (.reaction x.name, ·))).length)
      (q0 + (Step.queuedOf ((x.requestsAt ev dat tnow).map (.reaction x.name, ·))).length)
      (by rw [hn1 hn0, hlenR]; rfl) (by rw [hq1 hq0, hlenO]; rfl) hc2
    have hfl : ∀ a b : List (Requester T × RequestV T v.event),
        Step.externalRequests (a ++ b) = Step.externalRequests a ++ Step.externalRequests b ∧
        Step.queuedOf (a ++ b) = Step.queuedOf a ++ Step.queuedOf b := fun _ _ => by
      simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
    simp only [reactionRequests, List.flatMap_cons] at hn2 hnews2 hq2 hown2 ⊢
    rw [(hfl _ _).1, (hfl _ _).2]
    refine ⟨?_, newsRel_append hnews1' hnews2, ?_, ownRel_append hown1' hown2⟩
    · rw [hn2, List.length_append]; congr 2; omega
    · rw [hq2, List.length_append]; congr 2; omega


/-- `reactionSlots_made` from the step's data, time and event. -/
theorem encodeReactions_made {v : ServiceV T} {P : List (AnySite T)} (hP : SitesUnique P) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds)
    (senv : StepEnv L lf) {heT : v.event.termCoded = true} {X0 : TermTable} (hrd : d.isStructureFree T = true)
    (hed : v.event.isStructureFree T = true) {data : Tm (L.sort d)} {now : Tm .int} {ev : Tm (L.sort v.event)} :
    (xs : List (ReactionV T d v.event)) → (rcs : PerItem (ReactionDef L heT) xs) →
    (R : xs ≠ [] → ReactionsEnv L T d v.event) →
    (∀ p ∈ rcs.toSigma, HandlerDef.Ok X0 p.1.react.toClosure p.2) → {st : Interning} → X0.Le st.tab →
    data.Valid st.tab → now.Valid st.tab → ev.Valid st.tab → senv.pdflt.Valid st.tab → {n q : Tm .int} →
    n.Valid st.tab → q.Valid st.tab →
    Made st (encodeReactions L lf os senv heT xs rcs R data now ev n q st) fun X r =>
      SlotsValid X (r.1.map PendingSlot.slot) ∧ r.2.1.Valid X ∧ SlotsValid X (r.2.2.1.map OwnSlot.slot) ∧
      r.2.2.2.1.Valid X ∧ r.2.2.2.2.Valid X ∧
      ∀ M (dat : d.den0 T) (tnow : Int) (evv : v.event.den0 T),
        RelV (T := T) L d (Ty.up _ hrd dat) (X.den M data.id) → X.den M now.id = .int tnow →
        RelV (T := T) L v.event (Ty.up _ hed evv) (X.den M ev.id) →
        (X.Holds M r.2.2.2.2 ↔ ∀ x ∈ xs, (x.react.fits L.count).1 ∧
          x.react.appFits L.count (.inl (dat, tnow, ()), evv, ())) ∧
        ((∀ x ∈ xs, x.Reach P) →
          (∀ x ∈ xs, ∀ req, req.Reach (x.react.uses sitesC) → ShapedFrom lf.shapes ds (.reaction x.name) req) →
          ∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 → X.Holds M r.2.2.2.2 →
          X.den M r.2.1.id = .int ((n0 + (Step.externalRequests (reactionRequests xs evv dat tnow)).length : Nat) : Int) ∧
          NewsRel X M L lf ds r.1 (Step.externalRequests (reactionRequests xs evv dat tnow)) n0 ∧
          X.den M r.2.2.2.1.id = .int ((q0 + (Step.queuedOf (reactionRequests xs evv dat tnow)).length : Nat) : Int) ∧
          OwnRel X M L r.2.2.1 (Step.queuedOf (reactionRequests xs evv dat tnow)) q0)
  | [], .nil, _, _, st, _, _, _, _, _, n, q, hn, hq => by
    simp only [encodeReactions]
    refine Made.bind' tt_made fun t st1 h1 ht => Made.pure' fun X hX => ⟨fun _ h => (nomatch h), hn.le (h1.trans hX),
      fun _ h => (nomatch h), hq.le (h1.trans hX), (ht X hX).1, fun M dat tnow ev _ _ _ =>
        ⟨by simp [TermTable.Holds, (ht X hX).2 M, Val.toBool], fun _ _ n0 q0 hn0 hq0 _ => ⟨by simpa using hn0,
          ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩, by simpa using hq0,
          ownRel_nil _⟩⟩⟩
  | x :: xs, rcs, R, hcode, st, h0, hdv, hnv, hev, hpd, n, q, hn, hq => by
    simp only [encodeReactions]
    have hps := x.react.hps
    have hctx : (Ty.reactionContext d).isStructureFree T = true := by
      simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hps; exact hps.1
    refine Made.bind' (reactionContextT_made hrd hctx (R (List.cons_ne_nil x xs)).context
      (by simp [TermTable.AllValid, hdv, hnv])) fun c st1 h1 hc => ?_
    have hc1 := hc _ (TermTable.Le.refl _)
    have hs := reactionSlots_made hP hshs os senv (R (List.cons_ne_nil x xs)) hctx hed (x :: xs) rcs hcode
      (h0.trans h1) (Code.Valid.ofSorted (t := Ty.reactionContext d) rfl hc1.1) (Code.Valid.ofSorted heT (hev.le h1))
      (hpd.le h1) (hn.le h1) (hq.le h1)
    refine hs.mono fun X r hX hr => ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, fun M dat tnow evv hd hnw he => ?_⟩
    have l1 : st1.tab.Le X := hs.le.trans hX
    refine hr.2.2.2.2.2 M dat tnow evv ((rel_ofSorted? (t := Ty.reactionContext d) rfl _).2 ⟨hc1.1, ?_⟩)
      ((rel_ofSorted? Code.ofSorted?_some _).2 ⟨hev.le h1, ?_⟩)
    · refine hc1.2 M dat tnow ?_ ?_
      · rw [← TermTable.den_le l1 M (hdv.le h1).1]; exact hd
      · rw [← TermTable.den_le l1 M (hnv.le h1).1]; exact hnw
    · rw [← TermTable.den_le l1 M (hev.le h1).1]; exact he

end

end Tazuna.Smt
