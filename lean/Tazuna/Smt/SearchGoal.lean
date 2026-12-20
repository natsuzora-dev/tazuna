import Tazuna.Smt.UnrollCover
import Tazuna.Semantics.BehaviorTarget

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- The disjunction of what `f` builds of each of `ks`. -/
def G.anyMap {α : Type} {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u (TmIn · .bool)) : Grown t (TmIn · .bool) :=
  (G.mapT ks f).bind fun _ r => G.anyT r.ids r.valid

def invalidT {t : TermTable} (callerOk : TmIn t .bool) (rules : List (String × Tm .bool))
    (hr : ∀ p ∈ rules, p.2.Valid t) (r : String) : Grown t (TmIn · .bool) :=
  (B.grown (brokenT r rules) (brokenT_made hr)).bind fun hl b =>
    G.andT (callerOk.lift hl) ⟨b.val.id, (b.holds _ (.refl _)).1⟩

def variantT (L : Layout) (T : TypeTable) {t : TermTable} :
    (ty : Ty) → Option String → TmIn t (L.sort ty) → Grown t (TmIn · .bool)
  | .bool, V, x => G.anyMap ((List.range 2).filter fun k => variantName Ty.boolAlts k == V) fun hle k _ =>
    (G.lit (k == 0)).bind fun hl l => G.eq ((x.lift hle).lift hl) l
  | .adt i a, V, x => match L.find? (.adt i a) with
    | some (_, _) => G.anyMap ((List.range (TypeDecl.altsAt T i a).length).filter fun k =>
        variantName (TypeDecl.altsAt T i a) k == V) fun hle k _ => G.testK (L.dtOf (.adt i a)) k (x.lift hle)
    | none => G.lit false
  | _, V, _ => G.lit (V == none)

section
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

/-- The term paired with the first kind whose pick holds, `dflt` where none does. -/
def UnrollStep.pickedT {L : Layout} {t : TermTable} (dflt : TmIn t .bool) :
    (ps : List (KindStep L v lf n × Tm .bool)) → (∀ p ∈ ps, p.1.picks.Valid t ∧ p.2.Valid t) → Grown t (TmIn · .bool)
  | [], _ => .pure dflt
  | (k, c) :: ps, h => (UnrollStep.pickedT dflt ps fun p hp => h p (.tail _ hp)).bind fun hl r =>
    G.ite ⟨k.picks.id, (h _ (.head _)).1.le hl⟩ ⟨c.id, (h _ (.head _)).2.le hl⟩ r

/-- What `h` builds of the kind the step takes, false where it takes none. -/
def UnrollStep.takenT {L : Layout} {t : TermTable} (st : UnrollStep L v lf n) (hk : ∀ k ∈ st.kinds, k.picks.Valid t)
    (h : {u : TermTable} → t.Le u → (k : KindStep L v lf n) → k ∈ st.kinds → Grown u (TmIn · .bool)) :
    Grown t (TmIn · .bool) :=
  (G.lit false).bind fun h0 d => (G.mapT st.kinds fun hle k hk' => h (h0.trans hle) k hk').bind fun h1 hs =>
    UnrollStep.pickedT (d.lift h1) (st.kinds.zip hs.ids) fun _ hp =>
      ⟨(hk _ (List.of_mem_zip hp).1).le (h0.trans h1), hs.valid _ (List.of_mem_zip hp).2⟩

end

def eventsHitT (L : Layout) (v : ServiceV T) {t : TermTable} (S : List (Slot [L.sort v.event])) (hS : SlotsValid t S)
    (V : Option String) : Grown t (TmIn · .bool) :=
  G.anyMap S fun hle sl hsl => (variantT L T v.event V ⟨sl.2.1.id, (hS sl hsl).2.1.le hle⟩).bind fun hl c =>
    G.andT ⟨sl.1.id, (hS sl hsl).1.le (hle.trans hl)⟩ c

def shapeIsT (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) (e n : String) {t : TermTable}
    (x : TmIn t (L.sort (pendingEntry T))) : Grown t (TmIn · .bool) :=
  match L.find? (pendingEntry T) with
  | some (_, _) => G.anyMap ((List.range lf.shapes.length).filter fun k => match lf.shapes[k]? with
    | some sh => sh.external == e && sh.name == n
    | none => false) fun hle k _ => G.is (L.dtOf (pendingEntry T)) k (x.lift hle)
  | none => G.lit false

def requestHitT (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) {t : TermTable} (news : List (PendingSlot L T))
    (hN : SlotsValid t (news.map PendingSlot.slot)) (e n : String) : Grown t (TmIn · .bool) :=
  G.anyMap (news.map PendingSlot.slot) fun hle sl hsl =>
    (shapeIsT L lf e n ⟨sl.2.2.1.id, (hN sl hsl).2.2.1.le hle⟩).bind fun hl c =>
    G.andT ⟨sl.1.id, (hN sl hsl).1.le (hle.trans hl)⟩ c

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T} (g : BehaviorTarget)

def responseHitT {lf : LayoutFacts v} {n : Nat} {t : TermTable} : (inp : SymInput L v lf n) →
    StepOutIn L v lf inp.stepKind t → Grown t (TmIn · .bool)
  | .command i _ _, ⟨.command o, ho⟩ =>
    let x := v.commands.get i
    match g with
    | .accepted c => if c == x.name then
        (B.grown o.admitted (AdmitOut.admitted_made (a := o.toAdmitOut) ho.1 ho.2.1)).bind fun h1 ad =>
        (G.allT (o.decided.ensures.map (·.2)) fun _ hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
          exact (ho.2.2.2.2.1 p hp).le h1).bind fun h2 al =>
        (G.andT ⟨o.decided.ok.id, ho.2.2.1.le (h1.trans h2)⟩ al).bind fun h3 b =>
        G.andT ⟨ad.val.id, (ad.holds _ (h2.trans h3)).1⟩ b
      else G.lit false
    | .rejected c V =>
      if c == x.name then
        (B.grown o.admitted (AdmitOut.admitted_made (a := o.toAdmitOut) ho.1 ho.2.1)).bind fun h1 ad =>
        (G.not ⟨o.decided.ok.id, ho.2.2.1.le h1⟩).bind fun h2 nk =>
        (variantT L T x.rejection V ⟨o.decided.rejection.id, ho.2.2.2.1.le (h1.trans h2)⟩).bind fun h3 va =>
        (G.andT (nk.lift h3) va).bind fun h4 b =>
        G.andT ⟨ad.val.id, (ad.holds _ (h2.trans (h3.trans h4))).1⟩ b
      else G.lit false
    | .invalidCallers .command c => if c == x.name then G.not ⟨o.callerOk.id, ho.1⟩ else G.lit false
    | .invalidRules .command c r =>
      if c == x.name then invalidT ⟨o.callerOk.id, ho.1⟩ o.rules ho.2.1 r else G.lit false
    | _ => G.lit false
  | .query i _ _, ⟨.query o, ho⟩ =>
    let q := v.queries.get i
    match g with
    | .resolved c => if c == q.name then
        (B.grown o.admitted (AdmitOut.admitted_made (a := o.toAdmitOut) ho.1 ho.2.1)).bind fun _ ad =>
        .pure ⟨ad.val.id, (ad.holds _ (.refl _)).1⟩
      else G.lit false
    | .invalidCallers .query c => if c == q.name then G.not ⟨o.callerOk.id, ho.1⟩ else G.lit false
    | .invalidRules .query c r =>
      if c == q.name then invalidT ⟨o.callerOk.id, ho.1⟩ o.rules ho.2.1 r else G.lit false
    | _ => G.lit false
  | _, _ => G.lit false

variable {L} in
/-- The event slots of a step's end whose events are out lines: all but the first of an event line's step, which holds
the event its `wrap` makes, as `Input.shownEvents` drops it. -/
def StepOut.shown {lf : LayoutFacts v} {k : StepKind} (out : StepOut L v lf k) (fo : FinishOut L v lf) :
    List (Slot [L.sort v.event]) :=
  match out with
  | .event _ => fo.events.drop 1
  | _ => fo.events

variable {L} in
theorem StepOut.shown_valid {lf : LayoutFacts v} {k : StepKind} (out : StepOut L v lf k) {fo : FinishOut L v lf}
    {X : TermTable} (hf : fo.Valid X) : SlotsValid X (out.shown fo) := by
  cases out with
  | event => exact fun sl h => hf.2.2.1 sl (List.mem_of_mem_drop h)
  | _ => exact hf.2.2.1

variable {L} in
/-- That the step got past its admission and decision, and what `hit` builds of its end; false where it has none. -/
def endHitT {lf : LayoutFacts v} {k : StepKind} {t : TermTable} (out : StepOutIn L v lf k t)
    (hit : {u : TermTable} → t.Le u → (fo : FinishOut L v lf) → fo.Valid u → Grown u (TmIn · .bool)) :
    Grown t (TmIn · .bool) :=
  match hfo : out.val.finish? with
  | some fo => (B.grown out.val.reached (StepOut.reached_made out.valid)).bind fun h1 re =>
    (hit h1 fo ((StepOut.finish?_valid out.valid hfo).le h1)).bind fun h2 c =>
    G.andT ⟨re.val.id, (re.holds _ h2).1⟩ c
  | none => G.lit false

def kindHitT {lf : LayoutFacts v} {n : Nat} {t : TermTable} (inp : SymInput L v lf n)
    (out : StepOutIn L v lf inp.stepKind t) : Grown t (TmIn · .bool) :=
  match g with
  | .event V => endHitT out fun _ fo hf => eventsHitT L v (out.val.shown fo) (out.val.shown_valid hf) V
  | .request e n => endHitT out fun _ fo hf => requestHitT L lf fo.news hf.2.2.2.1 e n
  | _ => responseHitT L g inp out

def searchGoal {lf : LayoutFacts v} {n : Nat} {t : TermTable} (sts : List (UnrollStep L v lf n))
    (hv : ∀ stp ∈ sts, stp.Valid t) : Grown t (TmIn · .bool) :=
  match h : sts.getLast? with
  | some st =>
    have hs := hv st (List.mem_of_getLast? h)
    st.takenT (fun k hk => (hs.2 k hk).1) fun hle k hk => kindHitT L g k.inp ⟨k.step.out, (hs.2 k hk).2.le hle⟩
  | none => G.lit false

end


section
variable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}
open TermTable

theorem UnrollStep.pickedT_keeps {t : TermTable} (dflt : TmIn t .bool) :
    (ps : List (KindStep L v lf n × Tm .bool)) → (h : ∀ p ∈ ps, p.1.picks.Valid t ∧ p.2.Valid t) →
    (UnrollStep.pickedT dflt ps h).Keeps fun X c => ∀ M,
      X.den M c.id = match ps.find? fun p => (X.den M p.1.picks.id).toBool with
        | some p => X.den M p.2.id
        | none => X.den M dflt.id
  | [], _ => fun _ _ _ => rfl
  | (k, c) :: ps, h => fun X hX M => by
    let R := UnrollStep.pickedT dflt ps fun p hp => h p (.tail _ hp)
    have ih := UnrollStep.pickedT_keeps dflt ps (fun p hp => h p (.tail _ hp))
    let I := G.ite (t := R.tab) ⟨k.picks.id, (h _ (.head _)).1.le R.le⟩ ⟨c.id, (h _ (.head _)).2.le R.le⟩ R.val
    show X.den M I.val.id = _
    rw [G.ite_den_at _ _ _ hX, List.find?_cons]
    dsimp only
    cases (X.den M k.picks.id).toBool with
    | true => rfl
    | false => exact ih X (I.le.trans hX) M

theorem find?_forall2 {α : Type} {R : KindStep L v lf n → α → Prop} {f : KindStep L v lf n → Bool} :
    {ks : List (KindStep L v lf n)} → {ps : List (KindStep L v lf n × α)} →
    Forall2 (fun k p => p.1 = k ∧ R k p.2) ks ps →
    ((ps.find? fun p => f p.1).map (·.1) = ks.find? f) ∧ ∀ p, ps.find? (fun p => f p.1) = some p → R p.1 p.2
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | k :: ks, p :: ps, ⟨⟨he, hr⟩, h⟩ => by
    subst he
    have ih := find?_forall2 (f := f) h
    simp only [List.find?_cons]
    cases f p.1 with
    | true => exact ⟨rfl, fun q hq => by cases hq; exact hr⟩
    | false => exact ih

theorem forall2_zip_pairs {α β : Type} {R : α → β → Prop} : {xs : List α} → {ys : List β} → Forall2 R xs ys →
    Forall2 (fun x p => p.1 = x ∧ R x p.2) xs (xs.zip ys)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hr⟩ => ⟨⟨rfl, h⟩, forall2_zip_pairs hr⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The goal of the step's taken kind: false where the step takes no kind. -/
theorem UnrollStep.takenT_keeps (stp : UnrollStep L v lf n) {t : TermTable} (hk : ∀ k ∈ stp.kinds, k.picks.Valid t)
    {h : {u : TermTable} → t.Le u → (k : KindStep L v lf n) → k ∈ stp.kinds → Grown u (TmIn · .bool)}
    {R : KindStep L v lf n → TermTable → Tm .bool → Prop}
    (hh : ∀ k (hk' : k ∈ stp.kinds) {u : TermTable} (hle : t.Le u), (h hle k hk').Keeps fun X c => R k X c.tm) :
    (stp.takenT hk h).Keeps fun X c => ∀ M, (stp.taken X M = none → ¬ X.Holds M c.tm) ∧
      ∀ k, stp.taken X M = some k → ∃ c', R k X c' ∧ (X.Holds M c.tm ↔ X.Holds M c') := by
  let D := G.lit (t := t) false
  let H := G.mapT stp.kinds fun hle k hk' => h (D.le.trans hle) k hk'
  let P := UnrollStep.pickedT (D.val.lift H.le) (stp.kinds.zip H.val.ids) fun p hp =>
    ⟨(hk _ (List.of_mem_zip hp).1).le (D.le.trans H.le), H.val.valid _ (List.of_mem_zip hp).2⟩
  refine Grown.keeps_bind (Grown.keeps_bind ?_)
  show P.Keeps _
  intro X hX M
  have hP := UnrollStep.pickedT_keeps _ _ _ X hX M
  have hf := find?_forall2 (R := fun k c => R k X c) (f := fun k => (X.den M k.picks.id).toBool)
    (forall2_zip_pairs (G.mapT_keeps stp.kinds _ (fun k hk' _ hle => hh k hk' (D.le.trans hle)) X (P.le.trans hX)))
  have hd : X.den M D.val.id = .bool false := by
    rw [TmIn.den_at _ (H.le.trans (P.le.trans hX)), Grown.val_den, G.lit_den]
  refine ⟨fun hn => ?_, fun k hk' => ?_⟩
  · have e : (stp.kinds.zip H.val.ids).find? (fun p => (X.den M p.1.picks.id).toBool) = none := by
      have := hf.1; simp only [UnrollStep.taken, TermTable.denOf_eq] at hn; rw [hn] at this
      exact Option.map_eq_none_iff.1 this
    show ¬ (X.den M P.val.id).toBool = true
    rw [hP, e]
    simp [hd, Val.toBool]
  · have e := hf.1; simp only [UnrollStep.taken, TermTable.denOf_eq] at hk'; rw [hk'] at e
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨p.2, hf.2 p hp, ?_⟩
    show (X.den M P.val.id).toBool = true ↔ (X.den M p.2.id).toBool = true
    have hp' : (stp.kinds.zip H.val.ids).find? (fun p => (X.den M p.1.picks.id).toBool) = some p := hp
    rw [hP, hp']

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem altIndex_rel {d : Nat} : (k0 : Nat) → (vs : List (Alt Ty)) →
    (h : Ty.isStructureFreess T vs = true) → (x : (Ty.semAltsWith Dsl.base T vs).1) → {w : Val} →
    RelAlts (T := T) L d k0 vs (Ty.upAlts vs h x) w → ∃ vals, w = .ctor d (k0 + altIndex vs x) vals
  | _, [], _, x, _, _ => nomatch x
  | k0, a :: vs, h, .inl x, w, hr => by
    have ha : (Ty.tuple a.tys).isStructureFree T = true := by
      rw [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact h.1
    rw [Ty.upAlts_inl a vs h ha x] at hr
    obtain ⟨vals, rfl, -⟩ := hr
    exact ⟨vals, by simp [altIndex]⟩
  | k0, a :: vs, h, .inr y, w, hr => by
    have hvs : Ty.isStructureFreess T vs = true := by
      rw [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact h.2
    rw [Ty.upAlts_inr a vs h hvs y] at hr
    obtain ⟨vals, hv⟩ := altIndex_rel (k0 + 1) vs hvs y hr
    exact ⟨vals, by rw [hv]; simp [altIndex]; omega⟩

open TermTable in
/-- The disjunction of what `f` builds of a list holds where one element meets what its term's claim needs. -/
theorem G.anyMap_holds {α : Type} {Q : TermTable → SolverModel → α → Prop} {t : TermTable} (ks : List α)
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Grown u (TmIn · .bool))
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u),
      (f hle k hk).Keeps fun X c => ∀ M, Q X M k → X.Holds M c.tm) :
    (G.anyMap ks f).Keeps fun X c => ∀ M, (∃ k ∈ ks, Q X M k) → X.Holds M c.tm := by
  intro X hX M ⟨k, hk, hq⟩
  have hle := (G.anyT (G.mapT ks f).val.ids (G.mapT ks f).val.valid).le
  obtain ⟨x, hx, h⟩ := forall2_mem_left (G.mapT_keeps (R := fun k X c => ∀ M, Q X M k → X.Holds M c) ks f hf X
    (hle.trans hX)) k hk
  exact (G.anyT_holds (G.mapT ks f).val.ids (G.mapT ks f).val.valid X hX M).2 ⟨x, hx, h M hq⟩

open TermTable in
/-- The variant test holds of a value of the variant. -/
theorem variantT_hits (ty : Ty) (V : Option String) {t : TermTable} (x : TmIn t (L.sort ty)) :
    (variantT L T ty V x).Keeps fun X c => ∀ M (h : ty.isStructureFree T = true) (y : ty.den0 T),
      RelV (T := T) L ty (Ty.up _ h y) (X.den M x.id) → variantOf ty y = V → X.Holds M c.tm := by
  match ty, x with
  | .adt i a, x =>
    simp only [variantT]
    rcases hf : L.find? (.adt i a) with _ | ⟨d0, n0⟩
    · simp only
      intro X _ M h y hr _
      obtain ⟨d, n, hf', -⟩ := (RelWith_adt L).1 hr
      rw [hf] at hf'; cases hf'
    · simp only
      refine (G.anyMap_holds (Q := fun X M k => (X.den M x.id).is (L.dtOf (.adt i a)) k = true) _ _
        fun k _ u hle X hX M hq => ?_).mono fun X _ hc M h y hr hV => ?_
      · rw [TmIn.holds_at _ hX, Grown.val_den, G.testK_den, TmIn.den_lift,
          ← TmIn.den_at x (hle.trans ((G.testK _ k (x.lift hle)).le.trans hX))]
        simpa [Val.toBool] using hq
      obtain ⟨d, n, hf', hra⟩ := (RelWith_adt L).1 hr
      rw [Ty.up_adt i a h y, Adt.toAlts_ofAlts] at hra
      obtain ⟨vals, hv⟩ := altIndex_rel 0 _ _ (Adt.toAlts y) hra
      refine hc M ⟨altIndex _ (Adt.toAlts y), List.mem_filter.2 ⟨List.mem_range.2 (altIndex_lt _ _), ?_⟩, ?_⟩
      · rw [← hV]; simp [variantOf]
      · simp [hv, Val.is, Layout.dtOf_eq hf']
  | .bool, x =>
    simp only [variantT]
    refine (G.anyMap_holds (Q := fun X M k => (X.den M x.id == .bool (k == 0)) = true) _ _
      fun k _ u hle X hX M hq => ?_).mono fun X _ hc M h y hr hV => ?_
    · rw [TmIn.holds_at _ hX, Grown.val_den, Grown.bind_den, G.eq_den, TmIn.den_lift, TmIn.den_lift, Grown.val_den,
        G.lit_den, ← TmIn.den_at x (hle.trans (((G.lit (k == 0)).bind fun hl l => G.eq ((x.lift hle).lift hl) l).le.trans hX))]
      simpa [Val.toBool] using hq
    · have hr' : X.den M x.id = .bool y := (RelWith_bool (D := Dsl.val T) (dsl := RelDsl.val L) L).1 hr
      refine hc M ⟨cond y 0 1, List.mem_filter.2 ⟨List.mem_range.2 (by cases y <;> decide), ?_⟩, ?_⟩
      · rw [← hV]; simp [variantOf]
      · cases y <;> simp [hr', BEq.beq, Val.beq]
  | .int, x | .str, x | .point _, x | .id, x | .list _, x | .tuple _, x | .fn _ _, x
  | .param _, x | .bag _, x | .table _ _, x | .dsl _ _, x | .span, x =>
    exact (G.lit_holds _).mono fun X _ hc M _ y _ hV => by
      simp only [variantOf] at hV; subst hV; exact (hc M).2 rfl

open TermTable in
theorem invalidT_holds {t : TermTable} (callerOk : TmIn t .bool) {rules : List (String × Tm .bool)}
    (hr : ∀ p ∈ rules, p.2.Valid t) (r : String) :
    (invalidT callerOk rules hr r).Keeps fun X c =>
      ∀ M, (X.Holds M c.tm ↔ X.Holds M callerOk.tm ∧ ∃ p ∈ rules, p.1 = r ∧ ¬ X.Holds M p.2) := by
  let E := B.grown (brokenT r rules) (brokenT_made hr)
  let F := G.andT (t := E.tab) (callerOk.lift E.le) ⟨E.val.val.id, (E.val.holds _ (.refl _)).1⟩
  refine Grown.keeps_bind ?_
  show F.Keeps _
  intro X hX M
  exact ((G.andT_holds _ _) X hX M).trans (and_congr_right fun _ => (E.val.holds X (F.le.trans hX)).2 M)

def ResponseHits (v : ServiceV T) (g : BehaviorTarget) (x : Input v) (r : Stepped v) : Prop :=
  ∃ c ∈ responseClasses v x r.outcome, g = c

def Hits (v : ServiceV T) (g : BehaviorTarget) (x : Input v) (r : Stepped v) : Prop :=
  ∃ c ∈ classes v x r, g = c

theorem hits_response {g : BehaviorTarget} (hev : ∀ V, g ≠ .event V) (hrq : ∀ e n, g ≠ .request e n)
    {x : Input v} {r : Stepped v} : Hits v g x r ↔ ResponseHits v g x r := by
  simp only [Hits, ResponseHits, classes, List.mem_append, List.mem_map]
  refine ⟨fun ⟨c, hc, hcov⟩ => ?_, fun ⟨c, hc, hcov⟩ => ⟨c, .inl (.inl hc), hcov⟩⟩
  rcases hc with (hc | ⟨ev, -, rfl⟩) | ⟨o, -, rfl⟩
  · exact ⟨c, hc, hcov⟩
  · cases g <;> simp at hcov
    exact absurd rfl (hev _)
  · cases g <;> simp at hcov
    exact absurd rfl (hrq _ _)

theorem hits_event {V : Option String} {x : Input v} {r : Stepped v} :
    Hits v (.event V) x r ↔ ∃ ev ∈ x.shownEvents r.events, variantOf v.event ev = V := by
  simp only [Hits, classes, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨c, (hc | ⟨ev, hev, rfl⟩) | ⟨o, -, rfl⟩, hcov⟩
    · cases x <;> rcases hr : r.outcome with _ | _ | _ | (_ | _) | _ | _ <;> simp [responseClasses, hr] at hc <;>
        first | (subst hc; simp at hcov) | (obtain ⟨_, -, rfl⟩ := hc; simp at hcov)
    · exact ⟨ev, hev, (by simpa using hcov : V = _).symm⟩
    · simp at hcov
  · rintro ⟨ev, hev, rfl⟩
    exact ⟨_, .inl (.inr ⟨ev, hev, rfl⟩), rfl⟩

theorem hits_request {e n : String} {x : Input v} {r : Stepped v} :
    Hits v (.request e n) x r ↔ ∃ o ∈ r.out, o.external = e ∧ o.name = n := by
  simp only [Hits, classes, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨c, (hc | ⟨ev, -, rfl⟩) | ⟨o, ho, rfl⟩, hcov⟩
    · cases x <;> rcases hr : r.outcome with _ | _ | _ | (_ | _) | _ | _ <;> simp [responseClasses, hr] at hc <;>
        first | (subst hc; simp at hcov) | (obtain ⟨_, -, rfl⟩ := hc; simp at hcov)
    · simp at hcov
    · cases hcov
      exact ⟨o, ho, rfl, rfl⟩
  · rintro ⟨o, ho, rfl, rfl⟩
    exact ⟨_, .inr ⟨o, ho, rfl⟩, rfl⟩

theorem writes_det {ds : List (String × (ExternalDeclaredV T))} {e : Ty} {x : (Requester T × RequestV T e) × Nat} {p q : Step.Pending T e}
    (hp : Step.Writes ds x p) (hq : Step.Writes ds x q) : p = q := by
  have := writes_unique (xs := [x]) (ps := [p]) (qs := [q]) ⟨hp, trivial⟩ ⟨hq, trivial⟩
  simpa using this

theorem entry_shape {lf : LayoutFacts v} {z : (Ty.dsl .fresh []).den lf.table × (pendingEntry T).den lf.table} {zv : Val}
    (hz : RelV (T := lf.table) L (pendingEntry T) z.2 zv) :
    ∃ dP nP j sh fx vals, L.find? (pendingEntry T) = some (dP, nP) ∧ lf.shapes[j]? = some sh ∧
      zv = .ctor dP j vals ∧ pendingOf lf.shapes z.1 (lf.entry z.2) = sh.pending z.1 fx := by
  obtain ⟨d, n, hf, hra⟩ := (lf.relV_entry _ _).1 hz
  obtain ⟨j, sh, fx, vals, hj, hzv, -, hpo⟩ := relAlts_pending (L := L) z.1 lf.shapes 0 (lf.entry z.2) zv hra
  exact ⟨d, n, j, sh, fx, vals, hf, hj, by simpa using hzv, hpo⟩

end

section
variable {L : Layout} {v : ServiceV T} {X : TermTable} {M : SolverModel}
open TermTable

theorem finished_outcome {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished X M L lf fo s0 a r) (hno : ∀ f, r.outcome ≠ .halted (.fault f)) :
    r.outcome = .accepted := by
  obtain ⟨-, hm⟩ := hf
  split at hm
  · subst hm; exact absurd rfl (hno _)
  · split at hm
    · subst hm; exact absurd rfl (hno _)
    · obtain ⟨_, h⟩ := hm; rw [h.result]; rfl

theorem finished_events {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished X M L lf fo s0 a r) (hno : ∀ f, r.outcome ≠ .halted (.fault f)) :
    ∃ evs, r.events = a.events ++ evs ∧ EventsRel X M L fo.events evs := by
  obtain ⟨-, hm⟩ := hf
  split at hm
  · subst hm; exact absurd rfl (hno _)
  · split at hm
    · subst hm; exact absurd rfl (hno _)
    · obtain ⟨e, h⟩ := hm
      exact ⟨e.events, by rw [h.result]; rfl, h.events⟩

theorem finished_out {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished X M L lf fo s0 a r) (hno : ∀ f, r.outcome ≠ .halted (.fault f)) :
    ∃ ps reqs, r.out = a.out ++ ps.map Step.Pending.line ∧ NewsRel X M L lf v.declared fo.news reqs a.state.nextId ∧
      Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) ps := by
  obtain ⟨-, hm⟩ := hf
  split at hm
  · subst hm; exact absurd rfl (hno _)
  · split at hm
    · subst hm; exact absurd rfl (hno _)
    · obtain ⟨e, h⟩ := hm
      obtain ⟨reqs, hN, hW⟩ := h.news
      exact ⟨e.written, reqs, by rw [h.result]; rfl, hN, hW⟩

theorem rel_finished {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {s : State v} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    {fo : FinishOut L v lf} (hfo : out.finish? = some fo) (hre : out.Reached X M) : ∃ s0 a, a.events = [] ∧ a.out = [] ∧
      Finished X M L lf fo s0 a (step v s x) := by
  generalize step v s x = r at hrel
  cases inp with
  | command i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      simp only [StepOut.finish?, Option.some.injEq] at hfo
      subst hfo
      obtain ⟨hcall, hr, hok, he⟩ := hre
      simp only [StepOut.Rel, CommandOut.Rel, show (X.den M o.callerOk.id).toBool = true from hcall, ite_true,
        (brokenIn_nil X M _).2 hr, show (X.den M o.decided.ok.id).toBool = true from hok,
        (brokenIn_nil X M _).2 he] at hrel
      exact ⟨_, _, rfl, rfl, hrel⟩
  | query i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_query hx
    cases out
    simp only [StepOut.finish?] at hfo
    cases hfo
  | response k j to w =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
    cases out with
    | response o =>
      simp only [StepOut.finish?, Option.some.injEq] at hfo
      subst hfo
      have hre' : (X.den M o.holds.id).toBool = true := hre
      simp only [StepOut.Rel, ResponseOut.Rel, hre', ite_true] at hrel
      exact ⟨_, _, rfl, rfl, hrel⟩
  | event i w =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    cases out with
    | event o =>
      simp only [StepOut.finish?, Option.some.injEq] at hfo
      subst hfo
      exact ⟨_, _, rfl, rfl, hrel.2⟩
  | clock w =>
    obtain ⟨_, rfl, -⟩ := decode_clock hx
    cases out with
    | clock o =>
      simp only [StepOut.finish?, Option.some.injEq] at hfo
      subst hfo
      obtain ⟨hti, hfd⟩ := hre
      simp only [StepOut.Rel, ClockOut.Rel, show (X.den M o.timely.id).toBool = true from hti,
        show (X.den M o.found.id).toBool = true from hfd, ite_true] at hrel
      exact ⟨_, _, rfl, rfl, hrel⟩
  | timer j k =>
    obtain ⟨_, rfl, -⟩ := decode_timer hx
    cases out with
    | clock o =>
      simp only [StepOut.finish?, Option.some.injEq] at hfo
      subst hfo
      obtain ⟨hti, hfd⟩ := hre
      simp only [StepOut.Rel, ClockOut.Rel, show (X.den M o.timely.id).toBool = true from hti,
        show (X.den M o.found.id).toBool = true from hfd, ite_true] at hrel
      exact ⟨_, _, rfl, rfl, hrel⟩

theorem rel_end {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {s : State v} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) :
    (∀ fo, out.finish? = some fo → out.Reached X M → ∃ s0 a, a.events = [] ∧ a.out = [] ∧
      Finished X M L lf fo s0 a (step v s x)) ∧
    ((step v s x).events ≠ [] ∨ (step v s x).out ≠ [] → ∃ fo, out.finish? = some fo ∧ out.Reached X M) := by
  refine ⟨fun fo hfo hre => rel_finished hx hrel hfo hre, fun hne => ?_⟩
  have hacc : (step v s x).outcome = .accepted := by
    apply Classical.byContradiction; intro hna
    have := Step.step_quiet hna
    rcases hne with h | h
    · exact h this.1
    · exact h this.2
  generalize step v s x = r at hrel hno hacc
  cases inp with
  | command i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      simp only [StepOut.Rel, CommandOut.Rel] at hrel
      split at hrel
      · rename_i hcall
        split at hrel
        · subst hrel; cases hacc
        · rename_i hr
          split at hrel
          · rename_i hok
            split at hrel
            · subst hrel; cases hacc
            · rename_i he
              exact ⟨_, rfl, hcall, (brokenIn_nil X M _).1 hr, hok, (brokenIn_nil X M _).1 he⟩
          · obtain ⟨-, j, hj, -⟩ := hrel; rw [hj] at hacc; cases hacc
      · subst hrel; cases hacc
  | query i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_query hx
    cases out with
    | query o => obtain ⟨-, hq⟩ := hrel; rw [hacc] at hq; exact hq.elim
  | response k j to w =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
    cases out with
    | response o =>
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      split at hrel
      · rename_i hr; exact ⟨_, rfl, hr⟩
      · subst hrel; cases hacc
  | event i w =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    cases out with
    | event o => exact ⟨_, rfl, trivial⟩
  | clock w =>
    obtain ⟨_, rfl, -⟩ := decode_clock hx
    cases out with
    | clock o =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd; exact ⟨_, rfl, hti, hfd⟩
        · subst hrel; cases hacc
      · subst hrel; cases hacc
  | timer j k =>
    obtain ⟨_, rfl, -⟩ := decode_timer hx
    cases out with
    | clock o =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd; exact ⟨_, rfl, hti, hfd⟩
        · subst hrel; cases hacc
      · subst hrel; cases hacc

theorem eventsRel_tail {S : List (Slot [L.sort v.event])} {f : Tm .bool} {y : Tm (L.sort v.event)}
    {evs : List (v.event.den0 T)} (hf : X.den M f.id = .bool true)
    (h : EventsRel X M L ((f, y, ()) :: S) evs) : EventsRel X M L S (evs.drop 1) := by
  obtain ⟨sv, hS, h2⟩ := h
  cases sv with
  | nil => exact hS.elim
  | cons p sv =>
    obtain ⟨b, vs⟩ := p
    obtain ⟨hb, -, hS'⟩ := hS
    obtain rfl : b = true := by rw [hf] at hb; cases hb; rfl
    cases evs with
    | nil => simp [Holds2, occupied, Forall2] at h2
    | cons e evs =>
      simp only [Holds2, occupied, List.filterMap_cons, ite_true, List.map_cons, Forall2] at h2
      exact ⟨sv, hS', h2.2⟩

/-- The slots `StepOut.shown` reads hold the events `Input.shownEvents` keeps. -/
theorem shown_rel {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {s : State v} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x)) {fo : FinishOut L v lf}
    (hfo : out.finish? = some fo) {evs : List (v.event.den0 T)} (hE : EventsRel X M L fo.events evs) :
    EventsRel X M L (out.shown fo) (x.shownEvents evs) := by
  cases inp with
  | event i w =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    cases out with
    | event o =>
      simp only [StepOut.finish?, Option.some.injEq] at hfo
      subst hfo
      obtain ⟨⟨f, y, rest, he, hf⟩, -⟩ := hrel
      rw [he] at hE
      simpa [StepOut.shown, Input.shownEvents, Input.wraps, he] using eventsRel_tail hf hE
  | command => obtain ⟨_, _, rfl, -, -⟩ := decode_command hx; cases out; exact hE
  | query => obtain ⟨_, _, rfl, -, -⟩ := decode_query hx; cases out; exact hE
  | response => obtain ⟨-, _, _, rfl, -, -⟩ := decode_response hx; cases out; exact hE
  | clock => obtain ⟨_, rfl, -⟩ := decode_clock hx; cases out; exact hE
  | timer => obtain ⟨_, rfl, -⟩ := decode_timer hx; cases out; exact hE

/-- A slot list's values hold every item of the list it holds: each sits in an occupied slot. -/
theorem slots_some {ss : List SmtSort} {α : Type} {E : α → List Val → Prop} :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → SlotsDen X M S sv → Holds2 E ys sv →
    ∀ y ∈ ys, ∃ sl ∈ S, X.Holds M sl.1 ∧ E y (sl.2.dens X M)
  | [], [], ys, _, he, y, hy => by
    simp only [Holds2, occupied, List.filterMap_nil] at he
    cases ys with
    | nil => cases hy
    | cons _ _ => exact he.elim
  | (f, xs) :: S, (b, vs) :: sv, ys, ⟨hf, hx, hS⟩, he, y, hy => by
    cases b
    · obtain ⟨sl, hsl, h⟩ := slots_some hS (by simpa [Holds2, occupied] using he) y hy
      exact ⟨sl, List.mem_cons_of_mem _ hsl, h⟩
    · simp only [Holds2, occupied, ite_true, List.filterMap_cons] at he
      match ys, he, hy with
      | y' :: ys', ⟨hy', he'⟩, hy =>
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨_, List.mem_cons_self, by simp [TermTable.Holds, hf, Val.toBool], by rw [hx]; exact hy'⟩
        · obtain ⟨sl, hsl, h⟩ := slots_some hS he' y hy
          exact ⟨sl, List.mem_cons_of_mem _ hsl, h⟩

/-- The event test holds where the slots hold events and one of them is of the variant. -/
theorem eventsHitT_hits {S : List (Slot [L.sort v.event])} {t : TermTable} (hS : SlotsValid t S) (V : Option String) :
    (eventsHitT L v S hS V).Keeps fun X c => ∀ M (evs : List (v.event.den0 T)), EventsRel X M L S evs →
      ∀ ev ∈ evs, variantOf v.event ev = V → X.Holds M c.tm := by
  refine (G.anyMap_holds (Q := fun X M (sl : Slot [L.sort v.event]) => X.Holds M sl.1 ∧ ∃ h y,
      RelV (T := T) L v.event (Ty.up _ h y) (X.den M sl.2.1.id) ∧ variantOf v.event y = V) S _
    fun sl hsl u hle => ?_).mono fun X _ hc M evs hE ev hev hV => ?_
  · let C := variantT L T v.event V ⟨sl.2.1.id, (hS sl hsl).2.1.le hle⟩
    let F := G.andT (t := C.tab) ⟨sl.1.id, (hS sl hsl).1.le (hle.trans C.le)⟩ C.val
    refine Grown.keeps_bind ?_
    show F.Keeps _
    intro X hX M ⟨hf, h, y, hr, hV⟩
    exact ((G.andT_holds _ _) X hX M).2 ⟨hf, variantT_hits v.event V _ X (F.le.trans hX) M h y hr hV⟩
  · obtain ⟨sv, hsv, h2⟩ := hE
    obtain ⟨sl, hsl, hf, z, hz, hr⟩ := slots_some hsv h2 _ (List.mem_map_of_mem hev)
    obtain ⟨f, a, ⟨⟩⟩ := sl
    simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
    exact hc M ⟨_, hsl, hf, v.event_isStructureFree, ev, hz ▸ hr, hV⟩

/-- The shape test holds of an entry made by a shape of the external and name. -/
theorem shapeIsT_hits {lf : LayoutFacts v} (e n : String) {t : TermTable} (x : TmIn t (L.sort (pendingEntry T))) :
    (shapeIsT L lf e n x).Keeps fun X c => ∀ M j sh dP nP vals, lf.shapes[j]? = some sh →
      sh.external = e → sh.name = n → L.find? (pendingEntry T) = some (dP, nP) → X.den M x.id = .ctor dP j vals →
      X.Holds M c.tm := by
  unfold shapeIsT
  rcases hf : L.find? (pendingEntry T) with _ | ⟨d0, n0⟩
  · exact fun X _ M _ _ _ _ _ _ _ _ hf' => by cases hf'
  · simp only
    refine (G.anyMap_holds (Q := fun X M k => (X.den M x.id).is (L.dtOf (pendingEntry T)) k = true) _ _
      fun k _ u hle X hX M hq => ?_).mono fun X _ hc M j sh dP nP vals hj he hn hf' hv => ?_
    · have e := G.is_den (d := L.dtOf (pendingEntry T)) (k := k) (x.lift hle) M
      have hux : u.Le X := (Grown.le _).trans hX
      rw [TmIn.holds_at _ hX, Grown.val_den, e]
      simp only [TmIn.den, TmIn.lift, toBool_bool]
      rw [TermTable.den_le hle M x.id_lt]
      rw [TermTable.den_le (hle.trans hux) M x.id_lt] at hq
      exact hq
    · cases hf'
      have hlt := (List.getElem?_eq_some_iff.1 hj).1
      refine hc M ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hlt, by simp [hj, he, hn]⟩, ?_⟩
      simp [hv, Val.is, Layout.dtOf_eq hf]

/-- The request test holds where the slots hold requests written and one of them goes to the external and name. -/
theorem requestHitT_hits {lf : LayoutFacts v} {news : List (PendingSlot L T)} {t : TermTable}
    (hN : SlotsValid t (news.map PendingSlot.slot)) (e n : String) :
    (requestHitT L lf news hN e n).Keeps fun X c => ∀ M reqs n0 (ps : List (Step.Pending T v.event)),
      NewsRel X M L lf v.declared news reqs n0 → Forall2 (Step.Writes v.declared) (reqs.zipIdx n0) ps →
      ∀ p ∈ ps, p.external = e → p.request.name = n → X.Holds M c.tm := by
  refine (G.anyMap_holds (Q := fun X M (sl : Slot [L.sort (.dsl .fresh []), L.sort (pendingEntry T)]) =>
      X.Holds M sl.1 ∧ ∃ j sh dP nP vals, lf.shapes[j]? = some sh ∧ sh.external = e ∧ sh.name = n ∧
        L.find? (pendingEntry T) = some (dP, nP) ∧ X.den M sl.2.2.1.id = .ctor dP j vals) _ _
    fun sl hsl u hle => ?_).mono fun X _ hc M reqs n0 ps hNr hW p hpm he hn => ?_
  · let C := shapeIsT L lf e n ⟨sl.2.2.1.id, (hN sl hsl).2.2.1.le hle⟩
    let F := G.andT (t := C.tab) ⟨sl.1.id, (hN sl hsl).1.le (hle.trans C.le)⟩ C.val
    refine Grown.keeps_bind ?_
    show F.Keeps _
    intro X hX M ⟨hf, j, sh, dP, nP, vals, hj, he, hn, hfP, hv⟩
    exact ((G.andT_holds _ _) X hX M).2 ⟨hf, shapeIsT_hits e n _ X (F.le.trans hX) M j sh dP nP vals hj he hn hfP hv⟩
  obtain ⟨sv, zs, hS, -, h2, xs, hp, hq⟩ := hNr
  obtain ⟨x, hx, hwx⟩ := forall2_mem_right hW p hpm
  obtain ⟨z, hz, hxz⟩ := forall2_mem_left hq x (hp.mem_iff.2 hx)
  have hpz := writes_det hwx hxz.2
  obtain ⟨sl, hsl, hf, zk, zv, hvs, -, hzv⟩ := slots_some hS h2 z hz
  obtain ⟨f, a, b, ⟨⟩⟩ := sl
  simp only [SlotItems.dens, List.cons.injEq, and_true] at hvs
  obtain ⟨-, rfl⟩ := hvs
  obtain ⟨dP, nP, j, sh, fx, vals, hfP, hj, hzv', hpo⟩ := entry_shape (lf := lf) hzv
  rw [hpo] at hpz
  subst hpz
  simp only [PendingShape.pending] at he hn
  exact hc M ⟨_, hsl, hf, j, sh, dP, nP, vals, hj, he, hn, hfP, hzv'⟩

/-- What makes the response test `responseHitT` builds hold: the step's request was admitted and its response is of
the target's class. -/
def ResponseHit (X : TermTable) (M : SolverModel) (L : Layout) (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat} :
    (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind → Prop
  | .command i _ _, .command o =>
    let x := v.commands.get i
    match g with
    | .accepted c => c = x.name ∧ X.Holds M o.callerOk ∧ (∀ p ∈ o.rules, X.Holds M p.2) ∧ X.Holds M o.decided.ok ∧
        ∀ p ∈ o.decided.ensures, X.Holds M p.2
    | .rejected c V => c = x.name ∧ X.Holds M o.callerOk ∧ (∀ p ∈ o.rules, X.Holds M p.2) ∧
        ¬ X.Holds M o.decided.ok ∧ ∃ h y, RelV (T := T) L x.rejection (Ty.up _ h y) (X.den M o.decided.rejection.id) ∧
          variantOf x.rejection y = V
    | .invalidCallers .command c => c = x.name ∧ ¬ X.Holds M o.callerOk
    | .invalidRules .command c r => c = x.name ∧ X.Holds M o.callerOk ∧ ∃ p ∈ o.rules, p.1 = r ∧ ¬ X.Holds M p.2
    | _ => False
  | .query i _ _, .query o =>
    let q := v.queries.get i
    match g with
    | .resolved c => c = q.name ∧ X.Holds M o.callerOk ∧ ∀ p ∈ o.rules, X.Holds M p.2
    | .invalidCallers .query c => c = q.name ∧ ¬ X.Holds M o.callerOk
    | .invalidRules .query c r => c = q.name ∧ X.Holds M o.callerOk ∧ ∃ p ∈ o.rules, p.1 = r ∧ ¬ X.Holds M p.2
    | _ => False
  | _, _ => False

theorem responseHitT_hits (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat} {inp : SymInput L v lf n}
    {t : TermTable} (out : StepOutIn L v lf inp.stepKind t) :
    (responseHitT L g inp out).Keeps fun X c => ∀ M, ResponseHit X M L g inp out.val → X.Holds M c.tm := by
  have hff : ∀ {Q : TermTable → SolverModel → Prop}, (∀ X M, ¬ Q X M) →
      (G.lit (t := t) false).Keeps fun X c => ∀ M, Q X M → X.Holds M c.tm := fun hQ X _ M hq => (hQ X M hq).elim
  cases inp with
  | command i sc si =>
    obtain ⟨out, ho⟩ := out
    cases out with
    | command o =>
      cases g with
      | accepted c =>
        show Grown.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
        by_cases hne : (c == (v.commands.get i).name) = true
        · rw [ite_eq_left hne]
          let E := B.grown o.admitted (AdmitOut.admitted_made (a := o.toAdmitOut) ho.1 ho.2.1)
          let A := G.allT (t := E.tab) (o.decided.ensures.map (·.2)) fun _ hq => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
            exact (ho.2.2.2.2.1 p hp).le E.le
          let K := G.andT (t := A.tab) ⟨o.decided.ok.id, ho.2.2.1.le (E.le.trans A.le)⟩ A.val
          let F := G.andT (t := K.tab) ⟨E.val.val.id, (E.val.holds _ (A.le.trans K.le)).1⟩ K.val
          refine Grown.keeps_bind (Grown.keeps_bind (Grown.keeps_bind ?_))
          show F.Keeps _
          intro X hX M ⟨_, h1, h2, h3, h4⟩
          have lK := F.le.trans hX
          have lA := K.le.trans lK
          refine ((G.andT_holds _ _) X hX M).2 ⟨((E.val.holds X (A.le.trans lA)).2 M).2 ⟨h1, h2⟩,
            ((G.andT_holds _ _) X lK M).2 ⟨h3, ((G.allT_holds _ _) X lA M).2 fun a ha => ?_⟩⟩
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
          exact h4 p hp
        · rw [ite_eq_right hne]
          refine hff ?_; intro X M h; exact hne (by simp [h.1])
      | rejected c V =>
        show Grown.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
        by_cases hne : (c == (v.commands.get i).name) = true
        · rw [ite_eq_left hne]
          let E := B.grown o.admitted (AdmitOut.admitted_made (a := o.toAdmitOut) ho.1 ho.2.1)
          let N := G.not (t := E.tab) ⟨o.decided.ok.id, ho.2.2.1.le E.le⟩
          let C := variantT L T (v.commands.get i).rejection V (t := N.tab)
            ⟨o.decided.rejection.id, ho.2.2.2.1.le (E.le.trans N.le)⟩
          let K := G.andT (t := C.tab) (N.val.lift C.le) C.val
          let F := G.andT (t := K.tab) ⟨E.val.val.id, (E.val.holds _ (N.le.trans (C.le.trans K.le))).1⟩ K.val
          refine Grown.keeps_bind (Grown.keeps_bind (Grown.keeps_bind (Grown.keeps_bind ?_)))
          show F.Keeps _
          intro X hX M ⟨_, h1, h2, h3, h, y, hy, hV⟩
          have lK := F.le.trans hX
          have lC := K.le.trans lK
          have lN := C.le.trans lC
          exact ((G.andT_holds _ _) X hX M).2 ⟨((E.val.holds X (N.le.trans lN)).2 M).2 ⟨h1, h2⟩,
            ((G.andT_holds _ _) X lK M).2 ⟨((G.not_holds _) X lN M).2 h3, variantT_hits _ V _ X lC M h y hy hV⟩⟩
        · rw [ite_eq_right hne]
          refine hff ?_; intro X M h; exact hne (by simp [h.1])
      | invalidCallers k c =>
        cases k with
        | command =>
          show Grown.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
          by_cases hne : (c == (v.commands.get i).name) = true
          · rw [ite_eq_left hne]
            exact (G.not_holds _).mono fun X _ hc M h => (hc M).2 h.2
          · rw [ite_eq_right hne]
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | query => refine hff ?_; intro X M h; exact h
      | invalidRules k c r =>
        cases k with
        | command =>
          show Grown.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
          by_cases hne : (c == (v.commands.get i).name) = true
          · rw [ite_eq_left hne]
            exact (invalidT_holds _ _ r).mono fun X _ hc M h => (hc M).2 h.2
          · rw [ite_eq_right hne]
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | query => refine hff ?_; intro X M h; exact h
      | resolved _ | event _ | request _ _ => refine hff ?_; intro X M h; exact h
  | query i sc si =>
    obtain ⟨out, ho⟩ := out
    cases out with
    | query o =>
      cases g with
      | resolved c =>
        show Grown.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
        by_cases hne : (c == (v.queries.get i).name) = true
        · rw [ite_eq_left hne]
          let E := B.grown o.admitted (AdmitOut.admitted_made (a := o.toAdmitOut) ho.1 ho.2.1)
          refine Grown.keeps_bind ?_
          show (Grown.pure (F := (TmIn · .bool)) (t := E.tab) ⟨E.val.val.id, (E.val.holds _ (.refl _)).1⟩).Keeps _
          exact fun X hX M h => ((E.val.holds X hX).2 M).2 h.2
        · rw [ite_eq_right hne]
          refine hff ?_; intro X M h; exact hne (by simp [h.1])
      | invalidCallers k c =>
        cases k with
        | query =>
          show Grown.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
          by_cases hne : (c == (v.queries.get i).name) = true
          · rw [ite_eq_left hne]
            exact (G.not_holds _).mono fun X _ hc M h => (hc M).2 h.2
          · rw [ite_eq_right hne]
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | command => refine hff ?_; intro X M h; exact h
      | invalidRules k c r =>
        cases k with
        | query =>
          show Grown.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
          by_cases hne : (c == (v.queries.get i).name) = true
          · rw [ite_eq_left hne]
            exact (invalidT_holds _ _ r).mono fun X _ hc M h => (hc M).2 h.2
          · rw [ite_eq_right hne]
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | command => refine hff ?_; intro X M h; exact h
      | accepted _ | rejected _ _ | event _ | request _ _ => refine hff ?_; intro X M h; exact h
  | response => obtain ⟨out, -⟩ := out; cases out; refine hff ?_; intro X M h; exact h
  | event => obtain ⟨out, -⟩ := out; cases out; refine hff ?_; intro X M h; exact h
  | clock => obtain ⟨out, -⟩ := out; cases out; refine hff ?_; intro X M h; exact h
  | timer => obtain ⟨out, -⟩ := out; cases out; refine hff ?_; intro X M h; exact h

/-- A step that hits a response target makes the response test's condition hold. -/
theorem responseHit_of {lf : LayoutFacts v} [Runnable v] {g : BehaviorTarget} {n : Nat}
    {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) (hhit : ResponseHits v g x (step v s x)) :
    ResponseHit X M L g inp out := by
  obtain ⟨c, hcm, hcov⟩ := hhit
  generalize step v s x = r at hrel hno hcm
  cases inp with
  | command i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      simp only [StepOut.Rel, CommandOut.Rel] at hrel
      split at hrel
      · rename_i hcall
        have hcall' : X.Holds M o.callerOk := hcall
        split at hrel
        · rename_i m ms hr
          subst hrel
          simp only [responseClasses, List.mem_map] at hcm
          obtain ⟨r', hr', rfl⟩ := hcm
          rw [hcov]
          obtain ⟨p, hp, hnp, rfl⟩ := mem_brokenIn (X := X) (M := M) (by rw [hr]; exact hr')
          exact ⟨rfl, hcall', p, hp, rfl, hnp⟩
        · rename_i hr
          have hrules := (brokenIn_nil X M _).1 hr
          split at hrel
          · rename_i hok
            split at hrel
            · subst hrel; exact absurd rfl (hno _)
            · rename_i he
              rw [finished_outcome hrel hno] at hcm
              simp only [responseClasses, List.mem_singleton] at hcm
              subst hcm
              cases hcov
              exact ⟨rfl, hcall', hrules, hok, (brokenIn_nil X M _).1 he⟩
          · rename_i hok
            obtain ⟨-, j, hj, hjr⟩ := hrel
            rw [hj] at hcm
            simp only [responseClasses, List.mem_singleton] at hcm
            subst hcm
            cases hcov
            exact ⟨rfl, hcall', hrules, hok, _, j, hjr, rfl⟩
      · rename_i hcall
        subst hrel
        simp only [responseClasses, List.mem_singleton] at hcm
        subst hcm
        rw [hcov]
        exact ⟨rfl, hcall⟩
  | query i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_query hx
    cases out with
    | query o =>
      obtain ⟨-, hq⟩ := hrel
      cases hro : r.outcome with
      | accepted => rw [hro] at hq; exact hq.elim
      | halted o' =>
        cases o' with
        | invalid w =>
          rw [hro] at hq hcm
          simp only [QueryOut.Rel, AdmitOut.invalid] at hq
          split at hq
          · rename_i hcall
            split at hq
            · cases hq
            · rename_i m ms hb
              cases hq
              simp only [responseClasses, List.mem_map] at hcm
              obtain ⟨r', hr', rfl⟩ := hcm
              rw [hcov]
              obtain ⟨p, hp, hnp, rfl⟩ := mem_brokenIn (X := X) (M := M) (by rw [hb]; exact hr')
              exact ⟨rfl, hcall, p, hp, rfl, hnp⟩
          · rename_i hcall
            cases hq
            simp only [responseClasses, List.mem_singleton] at hcm
            subst hcm
            rw [hcov]
            exact ⟨rfl, hcall⟩
        | resolved w =>
          rw [hro] at hq hcm
          obtain ⟨t, y⟩ := w
          obtain ⟨hnone, -⟩ := hq
          simp only [responseClasses, List.mem_singleton] at hcm
          subst hcm
          cases hcov
          simp only [AdmitOut.invalid] at hnone
          split at hnone
          · rename_i hcall
            split at hnone
            · rename_i hb; exact ⟨rfl, hcall, (brokenIn_nil X M _).1 hb⟩
            · cases hnone
          · cases hnone
        | _ => rw [hro] at hq; exact hq.elim
  | response k j to w =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
    simp [responseClasses] at hcm
  | event i w =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    simp [responseClasses] at hcm
  | clock w =>
    obtain ⟨_, rfl, -⟩ := decode_clock hx
    simp [responseClasses] at hcm
  | timer j k =>
    obtain ⟨_, rfl, -⟩ := decode_timer hx
    simp [responseClasses] at hcm

/-- The kind test holds where the step it tests, from a state whose terms are its own, hits the target. -/
theorem kindHitT_hits [Runnable v] (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat}
    {inp : SymInput L v lf n} {t : TermTable} (out : StepOutIn L v lf inp.stepKind t) :
    (kindHitT L g inp out).Keeps fun X c => ∀ hc M s x, inp.decode M L hc = some x →
      out.val.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
      Hits v g x (step v s x) → X.Holds M c.tm := by
  have hnone : out.val.finish? = none → (G.lit (t := t) false).Keeps fun X c => ∀ hc M s x,
      inp.decode M L hc = some x → out.val.Rel X M L lf s x (step v s x) →
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) → ((step v s x).events ≠ [] ∨ (step v s x).out ≠ []) →
      X.Holds M c.tm := fun hfo X _ _ M s x hx hrel hno hne => by
    obtain ⟨fo, hfo', -⟩ := (rel_end hx hrel hno).2 hne
    rw [hfo] at hfo'; cases hfo'
  cases g with
  | event V =>
    simp only [kindHitT, endHitT]
    split
    next fo hfo =>
      let E := B.grown out.val.reached (StepOut.reached_made out.valid)
      let H := eventsHitT L v (out.val.shown fo) (out.val.shown_valid ((StepOut.finish?_valid out.valid hfo).le E.le)) V
      let F := G.andT (t := H.tab) ⟨E.val.val.id, (E.val.holds _ H.le).1⟩ H.val
      refine Grown.keeps_bind (Grown.keeps_bind ?_)
      show F.Keeps _
      intro X hX _ M s x hx hrel hno hhit
      have lH := F.le.trans hX
      obtain ⟨ev, hev, rfl⟩ := hits_event.1 hhit
      obtain ⟨fo', hfo', hre'⟩ := (rel_end hx hrel hno).2 (.inl (List.ne_nil_of_mem (x.shownEvents_sub hev)))
      rw [hfo] at hfo'; cases hfo'
      obtain ⟨s0, a, hae, -, hf⟩ := (rel_end hx hrel hno).1 fo hfo hre'
      obtain ⟨evs, hevs, hE⟩ := finished_events hf hno
      rw [hevs, hae, List.nil_append] at hev
      exact ((G.andT_holds _ _) X hX M).2 ⟨((E.val.holds X (H.le.trans lH)).2 M).2 hre',
        eventsHitT_hits _ _ X lH M _ (shown_rel hx hrel hfo hE) ev hev rfl⟩
    next hfo =>
      refine (hnone hfo).mono fun X _ hc _ M s x hx hrel hno hhit => ?_
      obtain ⟨ev, hev, rfl⟩ := hits_event.1 hhit
      exact hc _ M s x hx hrel hno (.inl (List.ne_nil_of_mem (x.shownEvents_sub hev)))
  | request e n =>
    simp only [kindHitT, endHitT]
    split
    next fo hfo =>
      let E := B.grown out.val.reached (StepOut.reached_made out.valid)
      let H := requestHitT L lf fo.news ((StepOut.finish?_valid out.valid hfo).le E.le).2.2.2.1 e n
      let F := G.andT (t := H.tab) ⟨E.val.val.id, (E.val.holds _ H.le).1⟩ H.val
      refine Grown.keeps_bind (Grown.keeps_bind ?_)
      show F.Keeps _
      intro X hX _ M s x hx hrel hno hhit
      have lH := F.le.trans hX
      obtain ⟨o, ho', he, hn⟩ := hits_request.1 hhit
      obtain ⟨fo', hfo', hre'⟩ := (rel_end hx hrel hno).2 (.inr (List.ne_nil_of_mem ho'))
      rw [hfo] at hfo'; cases hfo'
      obtain ⟨s0, a, -, hao, hf⟩ := (rel_end hx hrel hno).1 fo hfo hre'
      obtain ⟨ps, reqs, hout, hN, hW⟩ := finished_out hf hno
      rw [hout, hao, List.nil_append] at ho'
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 ho'
      exact ((G.andT_holds _ _) X hX M).2 ⟨((E.val.holds X (H.le.trans lH)).2 M).2 hre',
        requestHitT_hits _ e n X lH M reqs _ ps hN hW p hpm he hn⟩
    next hfo =>
      refine (hnone hfo).mono fun X _ hc _ M s x hx hrel hno hhit => ?_
      obtain ⟨o, ho', -, -⟩ := hits_request.1 hhit
      exact hc _ M s x hx hrel hno (.inr (List.ne_nil_of_mem ho'))
  | accepted _ | rejected _ _ | invalidCallers _ _ | invalidRules _ _ _ | resolved _ =>
    simp only [kindHitT]
    exact (responseHitT_hits _ out).mono fun X _ hc _ M s x hx hrel hno hhit =>
      hc M (responseHit_of hx hrel hno ((hits_response (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hhit))

variable (X) in
/-- The goal term `q` holds wherever the last of the steps `sts` takes a kind whose step, from a state whose terms are
its own, hits the target `g`. -/
def HitsGoal [Runnable v] {lf : LayoutFacts v} {n : Nat} (hc : v.caller.isStructureFree T = true) (g : BehaviorTarget)
    (sts : List (UnrollStep L v lf n)) (q : Tm .bool) : Prop :=
  ∀ M stp, sts.getLast? = some stp → ∀ k, stp.taken X M = some k → ∀ s x, k.inp.decode M L hc = some x →
    k.step.out.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
    Hits v g x (step v s x) → X.Holds M q

theorem searchGoal_keeps [Runnable v] (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat}
    (hc : v.caller.isStructureFree T = true) {sts : List (UnrollStep L v lf n)} {t : TermTable}
    (hv : ∀ stp ∈ sts, stp.Valid t) : (searchGoal L g sts hv).Keeps fun X q => HitsGoal X hc g sts q.tm := by
  unfold searchGoal
  split
  next stp hl =>
    refine (stp.takenT_keeps _ (R := fun k X c => ∀ hc M s x, k.inp.decode M L hc = some x →
        k.step.out.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
        Hits v g x (step v s x) → X.Holds M c) fun k hk u hle => kindHitT_hits g ⟨k.step.out, _⟩).mono
      fun X _ hc' M stp' hl' k hk => ?_
    rw [hl] at hl'; cases hl'
    obtain ⟨c', hc'', hiff⟩ := (hc' M).2 k hk
    exact fun s x hx hrel hno hhit => hiff.2 (hc'' hc M s x hx hrel hno hhit)
  next hl => exact fun X _ M stp hl' => by rw [hl] at hl'; cases hl'

theorem unrollRun_last [Runnable v] {lf : LayoutFacts v} {hc : v.caller.isStructureFree T = true} {n : Nat}
    (x : Input v) : (ys : List (Input v)) → (s : State v) → (sts : List (UnrollStep L v lf n)) →
    UnrollRun L X M hc s sts (ys ++ [x]) → ∃ st, sts.getLast? = some st ∧ StepAt L X M hc st (run v s ys).1 x
  | [], _, [st], ⟨_, hat, _⟩ => ⟨st, rfl, hat⟩
  | [], _, _ :: _ :: _, ⟨_, _, h⟩ => h.elim
  | [], _, [], h => h.elim
  | _ :: _, _, [], h => h.elim
  | y :: ys, s, st :: sts, ⟨_, _, h⟩ => by
    obtain ⟨st', hl, hat⟩ := unrollRun_last x ys _ sts h
    refine ⟨st', ?_, by simpa [run] using hat⟩
    cases sts with
    | nil => cases ys <;> exact h.elim
    | cons a l => simpa [List.getLast?_cons_cons] using hl

/-- No run from the initial state whose steps take the picks hits the target with its last step, where every model
of a chain of those steps sorted for its constants breaks one of its assertions or the goal. -/
theorem searchGoal_unreached [Runnable v] {P : List (AnySite T)} {lf : LayoutFacts v} (chk : Checked P v)
    (senv : ServiceEnv L P v lf) (hX : senv.tab.Le X) {g : BehaviorTarget} {fs : List (Option (PickKind v))}
    {r : UnrollPart L v lf senv.nT} (h : OneChain (P := P) X chk.callerStructureFree senv senv.init [] 0 0 fs r)
    {q : Tm .bool} (hq : HitsGoal X chk.callerStructureFree g r.steps q)
    (hun : ∀ M : SolverModel, (∀ n (h : n < r.tys.length), VarSorted L lf.table r.tys[n] (M.vars n)) →
      LayoutSorted L lf.table r.tys M → ∃ a ∈ r.asserts ++ [q], ¬ X.Holds M a)
    {ys : List (Input v)} {x : Input v} (hpk : PicksFit fs (ys ++ [x]))
    (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) (ys ++ [x])) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
  intro hhit
  obtain ⟨M, hM, hsel, hrun, hA⟩ := runs_covered chk senv hX h hpk (runFits_of _ _ _ _ _ _ hin has)
  obtain ⟨a, ha, hna⟩ := hun M hM hsel
  rcases List.mem_append.1 ha with ha | ha
  · exact hna (hA a ha)
  · rw [List.mem_singleton] at ha
    subst ha
    obtain ⟨st, hlast, ⟨k, hk, hdec, hrel⟩, hno, -⟩ := unrollRun_last x ys _ _ hrun
    exact hna (hq M st hlast k hk _ x hdec hrel (Outcome.taken_fault hno) hhit)

end

end Tazuna.Smt