import Tazuna.Smt.PendingStarts
import Tazuna.Smt.MachineReactExact

/-! The effects an event's reactions start. A reaction returns a list of effects, coded as list slots in order. The
step starts them after the machines' effects, reactions in order and each reaction's effects in list order: a request
takes the next wire id, an own command or query the next place in the own queue. So a request slot's id is the id
after the requests before it, and an own slot's place the place after the own effects before it: running counts over
the slots gated by the variant test (`requestSlots`, `ownSlots`, `splitItems`), linear in the slots. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable (L : Layout) {r e : Ty}

/-- The context a reaction reads: the records and the time. -/
def reactionContextT (records : TTerm (L.sort r)) (now : TTerm .int) : Except EncodeGap (TTerm (L.sort (Ty.reactionContext r))) :=
  ctorOf L (Ty.reactionContext r) 0 [⟨_, records⟩, ⟨_, now⟩]

/-- The context `apply` reads: the records and the time. -/
def applyContextT (records : TTerm (L.sort r)) (now : TTerm .int) : Except EncodeGap (TTerm (L.sort (Ty.applyContext r))) :=
  ctorOf L (Ty.applyContext r) 0 [⟨_, records⟩, ⟨_, now⟩]

/-- Every reaction's effects, reactions in order, applied to the codes `cx` of its context and `evc` of the event:
the pending table slots of the requests from the wire id `n` and the id after them, the own slots of the own commands
and queries from the queue place `q` and the place after them, and the condition. `(d, nl, dt)` is the effect list's
datatype, slot count and slots' datatype, and `dU` the empty tuple's, a reaction's key. With no own kinds every effect is a request, and the list's slots are used
as they are. -/
def reactionSlots (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (senv : StepEnv L shs)
    (nl dt dU : Nat) (cx : Code L (Ty.reactionContext r)) (evc : Code L e) :
    List (ReactionV r e) → (n q : TTerm .int) →
    Except EncodeGap (List (PendingSlot L shs) × TTerm .int × List (OwnSlot L e) × TTerm .int × TTerm .bool)
  | [], n, q => pure ([], n, [], q, tt)
  | x :: xs, n, q => do
    let (rc, c0) ← x.react.code L
    let (l, c1) ← rc (cx, evc, ())
    let js ← shapeIdxs shs ds ⟨[], .reaction x.name⟩ (L.effectsOf e)
    let LS := slotsOf (L.dtOf (.list (.dsl .effect [e]))) dt nl [L.sort (.dsl .effect [e])] l
    let SP := splitItems L e (L.effectsOf e).length (L.ownsOf e).length (L.ownsOf e).isEmpty LS
    let (S, n') := requestSlots L shs senv.dE senv.dP dU (Layout.dtOf_eq senv.hE) (Layout.dtOf_eq senv.hPE) senv.pdflt js [] SP.1 n
    let (O, q') := ownSlots SP.2 q
    let (rest, n'', orest, q'', c2) ← reactionSlots shs ds senv nl dt dU cx evc xs n' q'
    pure (S ++ rest, n'', O ++ orest, q'', andT c0 (andT c1 c2))

/-- Every reaction's effects on the event `ev` from the records and the time (`reactionSlots`); the context, the
event, the effect list and the empty tuple are looked up once, and only when some reaction reads them. -/
def encodeReactions (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (senv : StepEnv L shs)
    (he : e.termCoded = true) :
    List (ReactionV r e) → (records : TTerm (L.sort r)) → (now : TTerm .int) → (ev : TTerm (L.sort e)) → (n q : TTerm .int) →
    Except EncodeGap (List (PendingSlot L shs) × TTerm .int × List (OwnSlot L e) × TTerm .int × TTerm .bool)
  | [], _, _, _, n, q => pure ([], n, [], q, tt)
  | x :: xs, records, now, ev, n, q => do
    let cx := Code.ofSorted (Ty.reactionContext r) (← reactionContextT (r := r) L records now)
    let evc := Code.ofSorted e ev he
    let (_, nl, dt) ← collD L (.list (.dsl .effect [e])) [.dsl .effect [e]]
    let (dU, _) ← L.findE (.tuple [])
    reactionSlots L shs ds senv nl dt dU cx evc (x :: xs) n q

end

section
variable {L : Layout} {M : Model} {r e : Ty}

/-- A context of the records and the time (a reaction's, `apply`'s), read at the level codes relate to. -/
theorem up_rctx {i : Nat} (h : (Ty.adt i [r] [[r, .point .ms]]).isData = true) (hrd : r.isData = true) (recs : r.den0)
    (now : Int) :
    Ty.up _ h (.inl (recs, now, ()) : (Ty.adt i [r] [[r, .point .ms]]).den0) =
      Alts.inj (vs := [[r, .point .ms]]) ⟨0, by simp⟩ (Ty.up _ hrd recs, now, ()) := by
  refine (Ty.up_inl i [r] [r, .point .ms] [] h (by simp [Ty.isData, Ty.isDatas, hrd]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  refine (Ty.up_tuple _ _ _ hrd (by simp [Ty.isData, Ty.isDatas]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ rfl rfl _)

/-- The term of a context of the records and the time denotes it. -/
theorem rctx_rel {i : Nat} (h : (Ty.adt i [r] [[r, .point .ms]]).isData = true) (hrd : r.isData = true) {recs : r.den0}
    {tnow : Int} {records : TTerm (L.sort r)} {now : TTerm .int} {ctxT : TTerm (L.sort (Ty.adt i [r] [[r, .point .ms]]))}
    (hrec : RelV L r (Ty.up _ hrd recs) (records.raw.denote M))
    (hnow : now.raw.denote M = .int tnow) (h2 : adtCtor L i [r] [[r, .point .ms]] 0 [⟨_, records⟩, ⟨_, now⟩] = .ok ctxT) :
    RelV L (Ty.adt i [r] [[r, .point .ms]]) (Ty.up _ h (.inl (recs, tnow, ()))) (ctxT.raw.denote M) := by
  have hctx := ctorOf_rel (L := L) (M := M) (vs := [[r, .point .ms]]) ⟨0, by simp⟩ _ _ h2
    (Ty.up _ hrd recs, tnow, ()) ⟨_, _, rfl, hrec, _, _, rfl, hnow, rfl⟩
  rw [← up_rctx h hrd recs tnow] at hctx
  exact hctx

/-- The effects the reactions start on the event `ev`, reactions in order. -/
abbrev reactionEffects (xs : List (ReactionV r e)) (ev : e.den0) (recs : r.den0) (tnow : Int) :
    List (Requester × EffectV e) :=
  xs.flatMap fun x => (x.effectsAt ev recs tnow).map (.reaction x.name, ·)

/-- The arguments a reaction is applied to: its context and the event. -/
theorem react_args (x : ReactionV r e) (recs : r.den0) (tnow : Int) (ev : e.den0) (hrd : r.isData = true)
    (hed : e.isData = true) {records : TTerm (L.sort r)} {now : TTerm .int} {evT : TTerm (L.sort e)} {ctxT : TTerm (L.sort (Ty.reactionContext r))} (hrec : RelV L r (Ty.up _ hrd recs) (records.raw.denote M))
    (hnow : now.raw.denote M = .int tnow) (hev : RelV L e (Ty.up _ hed ev) (evT.raw.denote M))
    (h2 : reactionContextT (r := r) L records now = .ok ctxT) {cx : Code L (Ty.reactionContext r)} {evc : Code L e}
    (h3 : Code.ofTerm? _ ctxT.raw = some cx) (h4 : Code.ofTerm? e evT.raw = some evc) :
    Smt.Rels M L [Ty.reactionContext r, e] (Ty.up _ x.react.hps (.inl (recs, tnow, ()), ev, ())) (cx, evc, ()) := by
  have hps := x.react.hps
  have hcd : (Ty.reactionContext r).isData = true := by
    simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at hps; exact hps.1
  have hctx := rctx_rel hcd hrd hrec hnow h2
  erw [Ty.up_tuple _ _ _ hcd (by simp [Ty.isData, Ty.isDatas, hed]), Ty.up_tuple _ _ _ hed rfl]
  exact ⟨(rel_ofTerm h3 _).2 hctx, (rel_ofTerm h4 _).2 hev, trivial⟩

/-- The reactions' effects from their codes' arguments: the condition holds exactly when every reaction's kept source
fits and its application to the event fits, and wherever it holds the pending slots hold, where occupied, the requests
among the reactions' effects in the step's order at the ids from `n0`, and the own slots the own commands and queries
at the places from `q0`; each term after them denotes the id or place after them. -/
theorem reactionSlots_encode {P : List AnySite} (hP : SitesUnique P) {shs : List (PendingShape e)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × ExternalDeclaredV)}
    (senv : StepEnv L shs) (recs : r.den0) (tnow : Int) (ev : e.den0) (hrd : r.isData = true) (hed : e.isData = true)
    {records : TTerm (L.sort r)} {now : TTerm .int} {evT : TTerm (L.sort e)} (hrec : RelV L r (Ty.up _ hrd recs) (records.raw.denote M)) (hnow : now.raw.denote M = .int tnow)
    (hev : RelV L e (Ty.up _ hed ev) (evT.raw.denote M)) {ctxT : TTerm (L.sort (Ty.reactionContext r))}
    (h2 : reactionContextT (r := r) L records now = .ok ctxT)
    {cx : Code L (Ty.reactionContext r)} (h3 : Code.ofTerm? _ ctxT.raw = some cx) {evc : Code L e}
    (h4 : Code.ofTerm? e evT.raw = some evc)
    {d nl dt : Nat} (h7 : collD L (.list (.dsl .effect [e])) [.dsl .effect [e]] = .ok (d, nl, dt)) {dU nU : Nat}
    (h8 : L.find? (.tuple []) = some (dU, nU)) :
    (xs : List (ReactionV r e)) → (∀ x ∈ xs, x.Reach P) →
    (∀ x ∈ xs, ∀ eff, eff.Reach (x.react.uses sitesC) → ShapedFrom shs ds (.reaction x.name) eff) →
    {n q : TTerm .int} → {news : List (PendingSlot L shs)} → {n' : TTerm .int} →
    {owns : List (OwnSlot L e)} → {q' : TTerm .int} → {c : TTerm .bool} →
    reactionSlots L shs ds senv nl dt dU cx evc xs n q = .ok (news, n', owns, q', c) →
    (Holds M c ↔ ∀ x ∈ xs, (x.react.fits L.count).1 ∧ x.react.appFits L.count (.inl (recs, tnow, ()), ev, ())) ∧
    (∀ {n0 q0 : Nat}, n.raw.denote M = .int n0 → q.raw.denote M = .int q0 → Holds M c →
      n'.raw.denote M = .int ((n0 + (Step.reqsOf (reactionEffects xs ev recs tnow)).length : Nat) : Int) ∧
      NewsRel M L shs ds news (Step.reqsOf (reactionEffects xs ev recs tnow)) n0 ∧
      q'.raw.denote M = .int ((q0 + (Step.queuedOf (reactionEffects xs ev recs tnow)).length : Nat) : Int) ∧
      OwnRel M L owns (Step.queuedOf (reactionEffects xs ev recs tnow)) q0)
  | [], _, _, n, q, news, n', owns, q', c, henc => by
    simp only [reactionSlots, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := henc
    exact ⟨by simp [holds_tt], fun hn hq _ => ⟨by simpa using hn,
      ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩, by simpa using hq,
      ownRel_nil _⟩⟩
  | x :: xs, hreach, hshaped, n, q, news, n', owns, q', c, henc => by
    obtain ⟨⟨rc, c0⟩, h1, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨l, c1⟩, h5, henc⟩ := bind_ok.1 henc
    obtain ⟨js, h9, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, n'', orest, q'', c2⟩, h10, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have IH := reactionSlots_encode hP hshs senv recs tnow ev hrd hed hrec hnow hev h2 h3 h4 h7 h8 xs
      (fun y hy => hreach y (by simp [hy])) (fun y hy => hshaped y (by simp [hy])) h10
    refine ⟨?_, fun {n0 q0} hn hq hc => ?_⟩
    · have e0 := (x.react.code_exact (M := M) h1).1
      have e1 : ∀ hc0 : Holds M c0, (Holds M c1 ↔ x.react.appFits L.count (.inl (recs, tnow, ()), ev, ())) := fun hc0 =>
        x.react.app_exact h1 hc0 (fun t ht => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ofTerm_notFn h3
          · exact ofTerm_notFn h4) _ _
          (react_args x recs tnow ev hrd hed hrec hnow hev h2 h3 h4) h5
      rw [holds_andT, holds_andT, e0, IH.1]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨p0, p1, p2⟩
        exact ⟨⟨p0, (e1 (e0.2 p0)).1 p1⟩, p2⟩
      · rintro ⟨⟨p0, p1⟩, p2⟩
        exact ⟨p0, (e1 (e0.2 p0)).2 p1, p2⟩
    obtain ⟨hc0, hc12⟩ := (holds_andT _ _).1 hc
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc12
    have hl := x.react.code_apply h1 hc0 _ _ (react_args x recs tnow ev hrd hed hrec hnow hev h2 h3
      h4) h5 hc1
    obtain ⟨sv, hS, -, -, hh⟩ := list_view hl h7
    have hr1 := ReactionV.reach_effectsAt P x (hreach x (by simp)).used ev recs tnow
    have hat1 : ∀ eff ∈ x.effectsAt ev recs tnow, ShapedFrom shs ds (.reaction x.name) eff := fun eff he =>
      hshaped x (by simp) eff (ReactionV.reach_effectsAt _ x (fun _ h => h) ev recs tnow eff he)
    obtain ⟨hn1, hnews1, hq1, hown1⟩ := list_parts hP (.reaction x.name) (.reaction x.name) hshs h9 senv.hE senv.hPE
      senv.pdflt [] (effs := x.effectsAt ev recs tnow) hS hh hr1 hat1 (fun _ => ⟨(), rfl, dU, nU, [], h8, rfl, rfl⟩) hn hq
    obtain ⟨hn2, hnews2, hq2, hown2⟩ := IH.2 hn1 hq1 hc2
    have hfl : ∀ a b : List (Requester × EffectV e), Step.reqsOf (a ++ b) = Step.reqsOf a ++ Step.reqsOf b ∧
        Step.queuedOf (a ++ b) = Step.queuedOf a ++ Step.queuedOf b := fun _ _ => by
      simp [Step.reqsOf, Step.queuedOf, List.filter_append, List.filterMap_append]
    simp only [reactionEffects, List.flatMap_cons] at hn2 hnews2 hq2 hown2 ⊢
    rw [(hfl _ _).1, (hfl _ _).2]
    refine ⟨?_, newsRel_append hnews1 hnews2, ?_, ownRel_append hown1 hown2⟩
    · rw [hn2, List.length_append]; congr 2; omega
    · rw [hq2, List.length_append]; congr 2; omega

/-- The reactions' effects: the condition holds exactly when every reaction's kept source fits and its application
to the event fits, and wherever it holds the pending slots hold, where occupied, the requests among the reactions'
effects in the step's order at the ids from `n0`, and the own slots the own commands and queries at the places from
`q0`; each term after them denotes the id or place after them. -/
theorem reactions_encode {P : List AnySite} (hP : SitesUnique P) {shs : List (PendingShape e)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × ExternalDeclaredV)}
    (senv : StepEnv L shs) (recs : r.den0) (tnow : Int) (ev : e.den0) (hrd : r.isData = true) (hed : e.isData = true)
    {records : TTerm (L.sort r)} {now : TTerm .int} {evT : TTerm (L.sort e)} (hrec : RelV L r (Ty.up _ hrd recs) (records.raw.denote M)) (hnow : now.raw.denote M = .int tnow)
    (hev : RelV L e (Ty.up _ hed ev) (evT.raw.denote M)) {heT : e.termCoded = true} :
    (xs : List (ReactionV r e)) → (∀ x ∈ xs, x.Reach P) →
    (∀ x ∈ xs, ∀ eff, eff.Reach (x.react.uses sitesC) → ShapedFrom shs ds (.reaction x.name) eff) →
    {n q : TTerm .int} → {news : List (PendingSlot L shs)} → {n' : TTerm .int} →
    {owns : List (OwnSlot L e)} → {q' : TTerm .int} → {c : TTerm .bool} →
    encodeReactions L shs ds senv heT xs records now evT n q = .ok (news, n', owns, q', c) →
    (Holds M c ↔ ∀ x ∈ xs, (x.react.fits L.count).1 ∧ x.react.appFits L.count (.inl (recs, tnow, ()), ev, ())) ∧
    (∀ {n0 q0 : Nat}, n.raw.denote M = .int n0 → q.raw.denote M = .int q0 → Holds M c →
      n'.raw.denote M = .int ((n0 + (Step.reqsOf (reactionEffects xs ev recs tnow)).length : Nat) : Int) ∧
      NewsRel M L shs ds news (Step.reqsOf (reactionEffects xs ev recs tnow)) n0 ∧
      q'.raw.denote M = .int ((q0 + (Step.queuedOf (reactionEffects xs ev recs tnow)).length : Nat) : Int) ∧
      OwnRel M L owns (Step.queuedOf (reactionEffects xs ev recs tnow)) q0)
  | [], _, _, n, q, news, n', owns, q', c, henc => by
    simp only [encodeReactions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := henc
    exact ⟨by simp [holds_tt], fun hn hq _ => ⟨by simpa using hn,
      ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩, by simpa using hq,
      ownRel_nil _⟩⟩
  | x :: xs, hreach, hshaped, n, q, news, n', owns, q', c, henc => by
    obtain ⟨ctxT, h2, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨d, nl, dt⟩, h7, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨dU, nU⟩, h8, henc⟩ := bind_ok.1 henc
    exact reactionSlots_encode hP hshs senv recs tnow ev hrd hed hrec hnow hev h2
      (Code.ofTerm?_ofSorted (t := Ty.reactionContext r)) Code.ofTerm?_ofSorted h7 (need_ok.1 h8) (x :: xs) hreach
      hshaped henc

end

end Tazuna.Smt
