import Tazuna.Smt.PendingStarts
import Tazuna.Smt.MachineReactExact

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable (L : Layout) {d e : Ty}

def reactionContextT (data : Term (L.sort d)) (now : Term .int) : Except EncodeGap (Term (L.sort (Ty.reactionContext d))) :=
  ctorOf L (Ty.reactionContext d) 0 [⟨_, data⟩, ⟨_, now⟩]

def applyContextT (data : Term (L.sort d)) (now : Term .int) : Except EncodeGap (Term (L.sort (Ty.applyContext d))) :=
  ctorOf L (Ty.applyContext d) 0 [⟨_, data⟩, ⟨_, now⟩]

def reactionSlots (shs : List (PendingShape T e)) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L e ds) (senv : StepEnv L shs)
    (nl dt dU : Nat) (cx : Code L (Ty.reactionContext d)) (evc : Code L e) :
    List (ReactionV T d e) → (n q : Term .int) →
    Except EncodeGap (List (PendingSlot L shs) × Term .int × List (OwnSlot L e) × Term .int × Term .bool)
  | [], n, q => pure ([], n, [], q, tt)
  | x :: xs, n, q => do
    let (rc, c0) ← x.react.code L
    let (l, c1) ← rc (cx, evc, ())
    let js := shapeIdxs shs os ⟨[], .reaction x.name⟩
    let LS := slotsOf (L.dtOf (.list (.dsl .request [e]))) dt nl [L.sort (.dsl .request [e])] l
    let SP := splitItems senv.requests LS
    let (S, n') := externalSlots L shs senv.requests senv.dE senv.dP dU (Layout.dtOf_eq senv.hE) (Layout.dtOf_eq senv.hPE) senv.pdflt js [] SP.1 n
    let (O, q') := ownSlots SP.2 q
    let (rest, n'', orest, q'', c2) ← reactionSlots shs os senv nl dt dU cx evc xs n' q'
    pure (S ++ rest, n'', O ++ orest, q'', andT c0 (andT c1 c2))

def encodeReactions (shs : List (PendingShape T e)) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L e ds) (senv : StepEnv L shs)
    (he : e.termCoded = true) :
    List (ReactionV T d e) → (data : Term (L.sort d)) → (now : Term .int) → (ev : Term (L.sort e)) → (n q : Term .int) →
    Except EncodeGap (List (PendingSlot L shs) × Term .int × List (OwnSlot L e) × Term .int × Term .bool)
  | [], _, _, _, n, q => pure ([], n, [], q, tt)
  | x :: xs, data, now, ev, n, q => do
    let cx := Code.ofSorted (Ty.reactionContext d) (← reactionContextT (d := d) L data now)
    let evc := Code.ofSorted e ev he
    let (_, nl, dt) ← collD L (.list (.dsl .request [e])) [.dsl .request [e]]
    let (dU, _) ← L.findE (.tuple [])
    reactionSlots L shs os senv nl dt dU cx evc (x :: xs) n q

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem up_rctx {i : Nat} {n : String} {l1 l2 : Option String} (h : (Ty.adt i [d] [⟨n, [⟨l1, d⟩, ⟨l2, .point .ms⟩]⟩]).isStructureFree = true) (hrd : d.isStructureFree = true) (dat : d.den0)
    (now : Int) :
    Ty.up (T := T) _ h (.inl (dat, now, ()) : (Ty.adt i [d] [⟨n, [⟨l1, d⟩, ⟨l2, .point .ms⟩]⟩]).den0) =
      Alts.inj (T := T) (vs := [⟨n, [⟨l1, d⟩, ⟨l2, .point .ms⟩]⟩]) ⟨0, by simp⟩ (Ty.up _ hrd dat, now, ()) := by
  refine (Ty.up_inl i [d] [⟨l1, d⟩, ⟨l2, .point .ms⟩] [] h (by simp [Ty.isStructureFree, Ty.isStructureFrees, hrd]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  congr 1
  refine (Ty.up_tuple _ _ _ hrd (by simp [Ty.isStructureFree, Ty.isStructureFrees]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ rfl rfl _)

theorem rctx_rel {i : Nat} {n : String} {l1 l2 : Option String} (h : (Ty.adt i [d] [⟨n, [⟨l1, d⟩, ⟨l2, .point .ms⟩]⟩]).isStructureFree = true) (hrd : d.isStructureFree = true) {dat : d.den0}
    {tnow : Int} {data : Term (L.sort d)} {now : Term .int} {ctxT : Term (L.sort (Ty.adt i [d] [⟨n, [⟨l1, d⟩, ⟨l2, .point .ms⟩]⟩]))}
    (hdata : RelV (T := T) L d (Ty.up _ hrd dat) (data.denote M))
    (hnow : now.denote M = .int tnow) (h2 : adtCtor L i [d] [⟨n, [⟨l1, d⟩, ⟨l2, .point .ms⟩]⟩] 0 [⟨_, data⟩, ⟨_, now⟩] = .ok ctxT) :
    RelV (T := T) L (Ty.adt i [d] [⟨n, [⟨l1, d⟩, ⟨l2, .point .ms⟩]⟩]) (Ty.up _ h (.inl (dat, tnow, ()))) (ctxT.denote M) := by
  have hctx := ctorOf_rel (L := L) (M := M) (vs := [⟨n, [⟨l1, d⟩, ⟨l2, .point .ms⟩]⟩]) ⟨0, by simp⟩ _ _ h2
    (Ty.up _ hrd dat, tnow, ()) ⟨_, _, rfl, hdata, _, _, rfl, hnow, rfl⟩
  rw [← up_rctx h hrd dat tnow] at hctx
  exact hctx

abbrev reactionRequests (xs : List (ReactionV T d e)) (ev : e.den0) (dat : d.den0) (tnow : Int) :
    List (Requester × RequestV T e) :=
  xs.flatMap fun x => (x.requestsAt ev dat tnow).map (.reaction x.name, ·)

theorem react_args (x : ReactionV T d e) (dat : d.den0) (tnow : Int) (ev : e.den0) (hrd : d.isStructureFree = true)
    (hed : e.isStructureFree = true) {data : Term (L.sort d)} {now : Term .int} {evT : Term (L.sort e)} {ctxT : Term (L.sort (Ty.reactionContext d))} (hdata : RelV (T := T) L d (Ty.up _ hrd dat) (data.denote M))
    (hnow : now.denote M = .int tnow) (hev : RelV (T := T) L e (Ty.up _ hed ev) (evT.denote M))
    (h2 : reactionContextT (d := d) L data now = .ok ctxT) {cx : Code L (Ty.reactionContext d)} {evc : Code L e}
    (h3 : Code.ofSorted? _ ctxT = some cx) (h4 : Code.ofSorted? e evT = some evc) :
    Smt.Rels (T := T) M L [Ty.reactionContext d, e] (Ty.up _ x.react.hps (.inl (dat, tnow, ()), ev, ())) (cx, evc, ()) := by
  have hps := x.react.hps
  have hcd : (Ty.reactionContext d).isStructureFree = true := by
    simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at hps; exact hps.1
  have hctx := rctx_rel hcd hrd hdata hnow h2
  erw [Ty.up_tuple _ _ _ hcd (by simp [Ty.isStructureFree, Ty.isStructureFrees, hed]), Ty.up_tuple _ _ _ hed rfl]
  exact ⟨(rel_ofSorted? h3 _).2 hctx, (rel_ofSorted? h4 _).2 hev, trivial⟩

theorem reactionSlots_encode {P : List (AnySite T)} (hP : SitesUnique P) {shs : List (PendingShape T e)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L e ds)
    (senv : StepEnv L shs) (dat : d.den0) (tnow : Int) (ev : e.den0) (hrd : d.isStructureFree = true) (hed : e.isStructureFree = true)
    {data : Term (L.sort d)} {now : Term .int} {evT : Term (L.sort e)} (hdata : RelV (T := T) L d (Ty.up _ hrd dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    (hev : RelV (T := T) L e (Ty.up _ hed ev) (evT.denote M)) {ctxT : Term (L.sort (Ty.reactionContext d))}
    (h2 : reactionContextT (d := d) L data now = .ok ctxT)
    {cx : Code L (Ty.reactionContext d)} (h3 : Code.ofSorted? _ ctxT = some cx) {evc : Code L e}
    (h4 : Code.ofSorted? e evT = some evc)
    {dx nl dt : Nat} (h7 : collD L (.list (.dsl .request [e])) [.dsl .request [e]] = .ok (dx, nl, dt)) {dU nU : Nat}
    (h8 : L.find? (.tuple []) = some (dU, nU)) :
    (xs : List (ReactionV T d e)) → (∀ x ∈ xs, x.Reach P) →
    (∀ x ∈ xs, ∀ req, req.Reach (x.react.uses sitesC) → ShapedFrom shs ds (.reaction x.name) req) →
    {n q : Term .int} → {news : List (PendingSlot L shs)} → {n' : Term .int} →
    {owns : List (OwnSlot L e)} → {q' : Term .int} → {c : Term .bool} →
    reactionSlots L shs os senv nl dt dU cx evc xs n q = .ok (news, n', owns, q', c) →
    (Holds M c ↔ ∀ x ∈ xs, (x.react.fits L.count).1 ∧ x.react.appFits L.count (.inl (dat, tnow, ()), ev, ())) ∧
    (∀ {n0 q0 : Nat}, n.denote M = .int n0 → q.denote M = .int q0 → Holds M c →
      n'.denote M = .int ((n0 + (Step.externalRequests (reactionRequests xs ev dat tnow)).length : Nat) : Int) ∧
      NewsRel M L shs ds news (Step.externalRequests (reactionRequests xs ev dat tnow)) n0 ∧
      q'.denote M = .int ((q0 + (Step.queuedOf (reactionRequests xs ev dat tnow)).length : Nat) : Int) ∧
      OwnRel M L owns (Step.queuedOf (reactionRequests xs ev dat tnow)) q0)
  | [], _, _, n, q, news, n', owns, q', c, henc => by
    simp only [reactionSlots, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := henc
    exact ⟨by simp [holds_tt], fun hn hq _ => ⟨by simpa using hn,
      ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩, by simpa using hq,
      ownRel_nil _⟩⟩
  | x :: xs, hreach, hshaped, n, q, news, n', owns, q', c, henc => by
    obtain ⟨⟨rc, c0⟩, h1, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨l, c1⟩, h5, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rest, n'', orest, q'', c2⟩, h10, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have IH := reactionSlots_encode hP hshs os senv dat tnow ev hrd hed hdata hnow hev h2 h3 h4 h7 h8 xs
      (fun y hy => hreach y (by simp [hy])) (fun y hy => hshaped y (by simp [hy])) h10
    refine ⟨?_, fun {n0 q0} hn hq hc => ?_⟩
    · have e0 := (x.react.code_exact (M := M) h1).1
      have e1 : ∀ hc0 : Holds M c0, (Holds M c1 ↔ x.react.appFits L.count (.inl (dat, tnow, ()), ev, ())) := fun hc0 =>
        x.react.app_exact h1 hc0 (fun t ht => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ofSorted_notFn h3
          · exact ofSorted_notFn h4) _ _
          (react_args x dat tnow ev hrd hed hdata hnow hev h2 h3 h4) h5
      rw [holds_andT, holds_andT, e0, IH.1]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨p0, p1, p2⟩
        exact ⟨⟨p0, (e1 (e0.2 p0)).1 p1⟩, p2⟩
      · rintro ⟨⟨p0, p1⟩, p2⟩
        exact ⟨p0, (e1 (e0.2 p0)).2 p1, p2⟩
    obtain ⟨hc0, hc12⟩ := (holds_andT _ _).1 hc
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc12
    have hl := x.react.code_apply h1 hc0 _ _ (react_args x dat tnow ev hrd hed hdata hnow hev h2 h3
      h4) h5 hc1
    obtain ⟨sv, hS, -, -, hh⟩ := list_view hl h7
    have hr1 := ReactionV.reach_requestsAt P x (hreach x (by simp)).used ev dat tnow
    have hat1 : ∀ req ∈ x.requestsAt ev dat tnow, ShapedFrom shs ds (.reaction x.name) req := fun req he =>
      hshaped x (by simp) req (ReactionV.reach_requestsAt _ x (fun _ h => h) ev dat tnow req he)
    obtain ⟨hn1, hnews1, hq1, hown1⟩ := list_parts senv.requests hP (.reaction x.name) (.reaction x.name) hshs rfl senv.hE senv.hPE
      senv.pdflt [] (reqs := x.requestsAt ev dat tnow) hS hh hr1 hat1 (fun _ => ⟨(), rfl, dU, nU, [], h8, rfl, rfl⟩) hn hq
    obtain ⟨hn2, hnews2, hq2, hown2⟩ := IH.2 hn1 hq1 hc2
    have hfl : ∀ a b : List (Requester × RequestV T e), Step.externalRequests (a ++ b) = Step.externalRequests a ++ Step.externalRequests b ∧
        Step.queuedOf (a ++ b) = Step.queuedOf a ++ Step.queuedOf b := fun _ _ => by
      simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
    simp only [reactionRequests, List.flatMap_cons] at hn2 hnews2 hq2 hown2 ⊢
    rw [(hfl _ _).1, (hfl _ _).2]
    refine ⟨?_, newsRel_append hnews1 hnews2, ?_, ownRel_append hown1 hown2⟩
    · rw [hn2, List.length_append]; congr 2; omega
    · rw [hq2, List.length_append]; congr 2; omega

theorem reactions_encode {P : List (AnySite T)} (hP : SitesUnique P) {shs : List (PendingShape T e)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × (ExternalDeclaredV T))} (os : Owners L e ds)
    (senv : StepEnv L shs) (dat : d.den0) (tnow : Int) (ev : e.den0) (hrd : d.isStructureFree = true) (hed : e.isStructureFree = true)
    {data : Term (L.sort d)} {now : Term .int} {evT : Term (L.sort e)} (hdata : RelV (T := T) L d (Ty.up _ hrd dat) (data.denote M)) (hnow : now.denote M = .int tnow)
    (hev : RelV (T := T) L e (Ty.up _ hed ev) (evT.denote M)) {heT : e.termCoded = true} :
    (xs : List (ReactionV T d e)) → (∀ x ∈ xs, x.Reach P) →
    (∀ x ∈ xs, ∀ req, req.Reach (x.react.uses sitesC) → ShapedFrom shs ds (.reaction x.name) req) →
    {n q : Term .int} → {news : List (PendingSlot L shs)} → {n' : Term .int} →
    {owns : List (OwnSlot L e)} → {q' : Term .int} → {c : Term .bool} →
    encodeReactions L shs os senv heT xs data now evT n q = .ok (news, n', owns, q', c) →
    (Holds M c ↔ ∀ x ∈ xs, (x.react.fits L.count).1 ∧ x.react.appFits L.count (.inl (dat, tnow, ()), ev, ())) ∧
    (∀ {n0 q0 : Nat}, n.denote M = .int n0 → q.denote M = .int q0 → Holds M c →
      n'.denote M = .int ((n0 + (Step.externalRequests (reactionRequests xs ev dat tnow)).length : Nat) : Int) ∧
      NewsRel M L shs ds news (Step.externalRequests (reactionRequests xs ev dat tnow)) n0 ∧
      q'.denote M = .int ((q0 + (Step.queuedOf (reactionRequests xs ev dat tnow)).length : Nat) : Int) ∧
      OwnRel M L owns (Step.queuedOf (reactionRequests xs ev dat tnow)) q0)
  | [], _, _, n, q, news, n', owns, q', c, henc => by
    simp only [encodeReactions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := henc
    exact ⟨by simp [holds_tt], fun hn hq _ => ⟨by simpa using hn,
      ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩, by simpa using hq,
      ownRel_nil _⟩⟩
  | x :: xs, hreach, hshaped, n, q, news, n', owns, q', c, henc => by
    obtain ⟨ctxT, h2, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨dx, nl, dt⟩, h7, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨dU, nU⟩, h8, henc⟩ := bind_ok.1 henc
    exact reactionSlots_encode hP hshs os senv dat tnow ev hrd hed hdata hnow hev h2
      (Code.ofSorted?_some (t := Ty.reactionContext d)) Code.ofSorted?_some h7 (need_ok.1 h8) (x :: xs) hreach
      hshaped henc

end

end Tazuna.Smt
