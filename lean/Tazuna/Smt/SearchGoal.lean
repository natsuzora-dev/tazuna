import Tazuna.Smt.UnrollCover
import Tazuna.Semantics.BehaviorTarget

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def invalidT (callerOk : Tm .bool) (rules : List (String × Tm .bool)) (r : String) : B (Tm .bool) := do
  B.andT callerOk (← brokenT r rules)

def variantT (L : Layout) (T : TypeTable) : (t : Ty) → (V : Option String) → Tm (L.sort t) → B (Tm .bool)
  | .bool, V, x => do B.anyT (← ((List.range 2).filter fun k => variantName Ty.boolAlts k == V).mapM fun k => do
      B.eq x (← B.lit (k == 0)))
  | .adt i a, V, x => match L.find? (.adt i a) with
    | some (_, _) => do B.anyT (← ((List.range (TypeDecl.altsAt T i a).length).filter fun k =>
        variantName (TypeDecl.altsAt T i a) k == V).mapM fun k => B.testK (L.dtOf (.adt i a)) k x)
    | none => ff
  | _, V, _ => B.lit (V == none)

section
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

def UnrollStep.pickedT {L : Layout} (dflt : Tm .bool) : List ((KindStep L v lf n) × Tm .bool) → B (Tm .bool)
  | [] => pure dflt
  | (k, t) :: ts => do B.ite k.picks t (← UnrollStep.pickedT dflt ts)

def UnrollStep.takenT {L : Layout} (st : UnrollStep L v lf n) (h : KindStep L v lf n → B (Tm .bool)) : B (Tm .bool) := do
  UnrollStep.pickedT (← ff) (← st.kinds.mapM fun k => do pure (k, ← h k))

end

section
variable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}
open TermTable

theorem UnrollStep.pickedT_made {dflt : Tm .bool} {st : Interning} (hd : dflt.Valid st.tab) :
    (ts : List (KindStep L v lf n × Tm .bool)) → (∀ p ∈ ts, p.1.picks.Valid st.tab ∧ p.2.Valid st.tab) →
    Made st (UnrollStep.pickedT dflt ts st) fun X c => c.Valid X ∧ ∀ M,
      X.den M c.id = match ts.find? fun p => (X.den M p.1.picks.id).toBool with
        | some p => X.den M p.2.id
        | none => X.den M dflt.id
  | [], _ => Made.pure' fun X hX => ⟨hd.le hX, fun _ => rfl⟩
  | (k, t) :: ts, hv => by
    simp only [UnrollStep.pickedT]
    have hk := hv (k, t) List.mem_cons_self
    refine Made.bind' (UnrollStep.pickedT_made hd ts fun p hp => hv p (List.mem_cons_of_mem _ hp)) fun r st1 h1 hr => ?_
    have hm := B.ite_made (hk.1.le h1) (hk.2.le h1) (hr _ (Le.refl _)).1
    refine hm.mono fun X c hX hc => ⟨hc.1, fun M => ?_⟩
    rw [hc.2 M, List.find?_cons]
    cases (X.den M k.picks.id).toBool with
    | true => rfl
    | false => exact (hr X (hm.le.trans hX)).2 M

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

/-- The goal of the step's taken kind: false where the step takes no kind. -/
theorem UnrollStep.takenT_made (stp : UnrollStep L v lf n) {h : KindStep L v lf n → B (Tm .bool)}
    {R : KindStep L v lf n → TermTable → Tm .bool → Prop} {st : Interning}
    (hk : ∀ k ∈ stp.kinds, k.picks.Valid st.tab)
    (hh : ∀ k ∈ stp.kinds, ∀ st' : Interning, st.tab.Le st'.tab → Made st' (h k st') fun X c => c.Valid X ∧ R k X c) :
    Made st (stp.takenT h st) fun X c => c.Valid X ∧ ∀ M, (stp.taken X M = none → ¬ X.Holds M c) ∧
      ∀ k, stp.taken X M = some k → ∃ c', R k X c' ∧ (X.Holds M c ↔ X.Holds M c') := by
  unfold UnrollStep.takenT ff
  refine Made.bind' (B.lit_made false) fun d st1 h1 hd => ?_
  refine Made.bind' (Made.mapM (R := fun k X p => p.1 = k ∧ p.2.Valid X ∧ R k X p.2) stp.kinds
    fun k hk' st' h' => Made.bind' (hh k hk' st' (h1.trans h')) fun c st2 h2 hc =>
      Made.pure' fun X hX => ⟨rfl, hc X hX⟩) fun ps st2 h2 hps => ?_
  have hps2 := hps _ (Le.refl _)
  have hm := UnrollStep.pickedT_made ((hd _ (Le.refl _)).1.le h2) ps fun p hp => by
    obtain ⟨k, hkm, rfl, hv, -⟩ := forall2_mem_right hps2 p hp
    exact ⟨(hk p.1 hkm).le (h1.trans h2), hv⟩
  refine hm.mono fun X c hX hc => ⟨hc.1, fun M => ?_⟩
  have hf := find?_forall2 (R := fun k c => c.Valid X ∧ R k X c) (f := fun k => (X.den M k.picks.id).toBool)
    (hps X (hm.le.trans hX))
  have hd' := (hd X (h2.trans (hm.le.trans hX))).2 M
  refine ⟨fun hn => ?_, fun k hk' => ?_⟩
  · have e : ps.find? (fun p => (X.den M p.1.picks.id).toBool) = none := by
      have := hf.1; simp only [UnrollStep.taken, TermTable.denOf_eq] at hn; rw [hn] at this
      exact Option.map_eq_none_iff.1 this
    rw [TermTable.Holds, hc.2 M, e]
    simp [hd', Val.toBool]
  · have e := hf.1; simp only [UnrollStep.taken, TermTable.denOf_eq] at hk'; rw [hk'] at e
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨p.2, (hf.2 p hp).2, by simp [TermTable.Holds, hc.2 M, hp]⟩

end

def eventsHitT (L : Layout) (v : ServiceV T) (S : List (Slot [L.sort v.event])) (V : Option String) : B (Tm .bool) := do
  B.anyT (← S.mapM fun sl => do B.andT sl.1 (← variantT L T v.event V sl.2.1))

def shapeIsT (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) (e n : String) (x : Tm (L.sort (pendingEntry T))) :
    B (Tm .bool) :=
  match L.find? (pendingEntry T) with
  | some (_, _) => do B.anyT (← ((List.range lf.shapes.length).filter fun k => match lf.shapes[k]? with
    | some sh => sh.external == e && sh.name == n
    | none => false).mapM fun k => B.is (L.dtOf (pendingEntry T)) k x)
  | none => ff

def requestHitT (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) (news : List (PendingSlot L T)) (e n : String) :
    B (Tm .bool) := do
  B.anyT (← (news.map PendingSlot.slot).mapM fun sl => do B.andT sl.1 (← shapeIsT L lf e n sl.2.2.1))

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T} (g : BehaviorTarget)

def responseHitT {lf : LayoutFacts v} {n : Nat} : (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind → B (Tm .bool)
  | .command i _ _, .command o =>
    let x := v.commands.get i
    match g with
    | .accepted c => if c == x.name then do
        B.andT (← o.admitted) (← B.andT o.decided.ok (← B.allT (o.decided.ensures.map (·.2)))) else ff
    | .rejected c V =>
      if c == x.name then do
        B.andT (← o.admitted) (← B.andT (← B.not o.decided.ok) (← variantT L T x.rejection V o.decided.rejection))
      else ff
    | .invalidCallers .command c => if c == x.name then B.not o.callerOk else ff
    | .invalidRules .command c r => if c == x.name then invalidT o.callerOk o.rules r else ff
    | _ => ff
  | .query i _ _, .query o =>
    let q := v.queries.get i
    match g with
    | .resolved c => if c == q.name then o.admitted else ff
    | .invalidCallers .query c => if c == q.name then B.not o.callerOk else ff
    | .invalidRules .query c r => if c == q.name then invalidT o.callerOk o.rules r else ff
    | _ => ff
  | _, _ => ff

variable {L} in
/-- The event slots of a step's end whose events are out lines: all but the first of an event line's step, which holds
the event its `wrap` makes, as `Input.shownEvents` drops it. -/
def StepOut.shown {lf : LayoutFacts v} {k : StepKind} (out : StepOut L v lf k) (fo : FinishOut L v lf) :
    List (Slot [L.sort v.event]) :=
  match out with
  | .event _ => fo.events.drop 1
  | _ => fo.events

variable {L} in
def endHitT {lf : LayoutFacts v} {k : StepKind} (out : StepOut L v lf k) (hit : FinishOut L v lf → B (Tm .bool)) :
    B (Tm .bool) :=
  match out.finish? with
  | some fo => do B.andT (← out.reached) (← hit fo)
  | none => ff

def kindHitT {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) (out : StepOut L v lf inp.stepKind) : B (Tm .bool) :=
  match g with
  | .event V => endHitT out fun fo => eventsHitT L v (out.shown fo) V
  | .request e n => endHitT out fun fo => requestHitT L lf fo.news e n
  | _ => responseHitT L g inp out

def searchGoal {lf : LayoutFacts v} {n : Nat} (sts : List (UnrollStep L v lf n)) : B (Tm .bool) :=
  match sts.getLast? with
  | some st => st.takenT fun k => kindHitT L g k.inp k.step.out
  | none => ff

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
/-- The disjunction of terms made from a list holds where one of the list's elements' does. -/
theorem B.anyMap_made {α : Type} {f : α → B (Tm .bool)} {Q : TermTable → SolverModel → α → Prop} {st : Interning}
    (ks : List α) (hf : ∀ k ∈ ks, ∀ st' : Interning, st.tab.Le st'.tab →
      Made st' (f k st') fun X c => c.Valid X ∧ ∀ M, (X.Holds M c ↔ Q X M k)) :
    Made st ((do B.anyT (← ks.mapM f)) st) fun X c => c.Valid X ∧ ∀ M, (X.Holds M c ↔ ∃ k ∈ ks, Q X M k) := by
  refine Made.bind' (Made.mapM ks hf) fun cs st1 h1 hcs => ?_
  have hc1 := hcs _ (Le.refl _)
  have vo := B.anyT_made (st := st1) (as := cs) fun c hc => by obtain ⟨_, _, h⟩ := forall2_mem_right hc1 c hc; exact h.1
  refine vo.mono fun X c hX hc => ⟨hc.1, fun M => ?_⟩
  rw [holds_anyT_iff (hc.2 M)]
  exact forall2_exists_iff (fun k c h => h.2 M) (hcs X (vo.le.trans hX))

open TermTable in
/-- The variant test holds of a value of the variant. -/
theorem variantT_made (t : Ty) (V : Option String) {x : Tm (L.sort t)} {st : Interning} (hx : x.Valid st.tab) :
    Made st (variantT L T t V x st) fun X c => c.Valid X ∧ ∀ M (h : t.isStructureFree T = true) (y : t.den0 T),
      RelV (T := T) L t (Ty.up _ h y) (X.den M x.id) → variantOf t y = V → X.Holds M c := by
  match t, x, hx with
  | .adt i a, x, hx =>
    simp only [variantT]
    rcases hf : L.find? (.adt i a) with _ | ⟨d0, n0⟩
    · simp only
      exact (B.lit_made false).mono fun X c _ hc => ⟨hc.1, fun M h y hr _ => by
        obtain ⟨d, n, hf', -⟩ := (RelWith_adt L).1 hr
        rw [hf] at hf'; cases hf'⟩
    · simp only
      refine (B.anyMap_made (Q := fun X M k => (X.den M x.id).is (L.dtOf (.adt i a)) k = true) _
        fun k _ st' h' => (B.testK_made (k := k) x (hx.le h')).mono fun X c _ hc =>
          ⟨hc.1, fun M => by simp [TermTable.Holds, hc.2 M, Val.toBool]⟩).mono fun X c _ hc => ⟨hc.1, fun M h y hr hV => ?_⟩
      obtain ⟨d, n, hf', hra⟩ := (RelWith_adt L).1 hr
      rw [Ty.up_adt i a h y, Adt.toAlts_ofAlts] at hra
      obtain ⟨vals, hv⟩ := altIndex_rel 0 _ _ (Adt.toAlts y) hra
      refine (hc.2 M).2 ⟨altIndex _ (Adt.toAlts y), List.mem_filter.2 ⟨List.mem_range.2 (altIndex_lt _ _), ?_⟩, ?_⟩
      · rw [← hV]; simp [variantOf]
      · simp [hv, Val.is, Layout.dtOf_eq hf']
  | .bool, x, hx =>
    simp only [variantT]
    refine (B.anyMap_made (Q := fun X M k => (X.den M x.id == .bool (k == 0)) = true) _
      fun k _ st' h' => ?_).mono fun X c _ hc => ⟨hc.1, fun M h y hr hV => ?_⟩
    · refine Made.bind' (B.lit_made (k == 0)) fun l st1 h1 hl => ?_
      refine (B.eq_made (hx.le (h'.trans h1)) (hl _ (Le.refl _)).1).mono fun X c hX hc => ⟨hc.1, fun M => ?_⟩
      rw [TermTable.Holds, hc.2 M, (hl X (Le.trans (B.eq_made (hx.le (h'.trans h1)) (hl _ (Le.refl _)).1).le hX)).2 M]
      simp [Val.toBool]
    · have hr' : X.den M x.id = .bool y := (RelWith_bool (D := Dsl.val T) (dsl := RelDsl.val L) L).1 hr
      refine (hc.2 M).2 ⟨cond y 0 1, List.mem_filter.2 ⟨List.mem_range.2 (by cases y <;> decide), ?_⟩, ?_⟩
      · rw [← hV]; simp [variantOf]
      · cases y <;> simp [hr', BEq.beq, Val.beq]
  | .int, x, hx | .str, x, hx | .point _, x, hx | .id, x, hx | .list _, x, hx | .tuple _, x, hx | .fn _ _, x, hx
  | .param _, x, hx | .bag _, x, hx | .table _ _, x, hx | .dsl _ _, x, hx | .span, x, hx =>
    exact (B.lit_made _).mono fun X c _ hc => ⟨hc.1, fun M _ y _ hV => by
      simp only [variantOf] at hV; subst hV; simp [TermTable.Holds, hc.2 M, Val.toBool]⟩

open TermTable in
theorem invalidT_made {callerOk : Tm .bool} {rules : List (String × Tm .bool)} {st : Interning}
    (hc : callerOk.Valid st.tab) (hr : ∀ p ∈ rules, p.2.Valid st.tab) (r : String) :
    Made st (invalidT callerOk rules r st) fun X c => c.Valid X ∧
      ∀ M, (X.Holds M c ↔ X.Holds M callerOk ∧ ∃ p ∈ rules, p.1 = r ∧ ¬ X.Holds M p.2) := by
  unfold invalidT
  refine Made.bind' (brokenT_made hr) fun b st1 h1 hb => ?_
  refine (B.andT_holds (hc.le h1) (hb _ (Le.refl _)).1).mono fun X c hX hc' => ⟨hc'.1, fun M => ?_⟩
  rw [hc'.2 M, (hb X ((B.andT_holds (hc.le h1) (hb _ (Le.refl _)).1).le.trans hX)).2 M]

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

/-- The disjunction over slots of each flag and a test of its items holds where some slot's flag holds and its items
meet what the test claims. -/
theorem anySlots_made {ss : List SmtSort} {Q : SlotItems ss → B (Tm .bool)}
    {R : TermTable → SolverModel → SlotItems ss → Prop} {st : Interning} (S : List (Slot ss)) (hS : SlotsValid st.tab S)
    (hq : ∀ sl ∈ S, ∀ st' : Interning, st.tab.Le st'.tab →
      Made st' (Q sl.2 st') fun X c => c.Valid X ∧ ∀ M, R X M sl.2 → X.Holds M c) :
    Made st ((do B.anyT (← S.mapM fun (sl : Slot ss) => do B.andT sl.1 (← Q sl.2))) st) fun X c => c.Valid X ∧
      ∀ M, (∃ sl ∈ S, X.Holds M sl.1 ∧ R X M sl.2) → X.Holds M c := by
  refine Made.bind' (Made.mapM (R := fun sl X c => c.Valid X ∧ ∀ M, X.Holds M sl.1 → R X M sl.2 → X.Holds M c) S
    fun sl hsl st' h' => Made.bind' (hq sl hsl st' h') fun q st2 h2 hq' => by
      have m := B.andT_holds ((hS sl hsl).1.le (h'.trans h2)) (hq' _ (Le.refl _)).1
      exact m.mono fun X c hX hc => ⟨hc.1, fun M h1 h2' => (hc.2 M).2 ⟨h1, (hq' X (m.le.trans hX)).2 M h2'⟩⟩)
    fun cs st1 h1 hcs => ?_
  have hc1 := hcs _ (Le.refl _)
  have vo := B.anyT_made (st := st1) (as := cs) fun c hc => by obtain ⟨_, _, h⟩ := forall2_mem_right hc1 c hc; exact h.1
  refine vo.mono fun X c hX hc => ⟨hc.1, fun M ⟨sl, hsl, hf, hr⟩ => ?_⟩
  obtain ⟨c', hc', h⟩ := forall2_mem_left (hcs X (vo.le.trans hX)) sl hsl
  exact (holds_anyT_iff (hc.2 M)).2 ⟨c', hc', h.2 M hf hr⟩

/-- The event test holds where the slots hold events and one of them is of the variant. -/
theorem eventsHitT_made {S : List (Slot [L.sort v.event])} {st : Interning} (hS : SlotsValid st.tab S)
    (V : Option String) :
    Made st (eventsHitT L v S V st) fun X c => c.Valid X ∧ ∀ M (evs : List (v.event.den0 T)), EventsRel X M L S evs →
      ∀ ev ∈ evs, variantOf v.event ev = V → X.Holds M c := by
  have m := anySlots_made (Q := fun (items : SlotItems [L.sort v.event]) => variantT L T v.event V items.1)
    (R := fun X M (items : SlotItems [L.sort v.event]) => ∃ h y, RelV (T := T) L v.event (Ty.up _ h y)
      (X.den M items.1.id) ∧ variantOf v.event y = V) S hS fun sl hsl st' h' =>
    (variantT_made v.event V ((hS sl hsl).2.1.le h')).mono fun X c _ hc => ⟨hc.1, fun M ⟨h, y, hr, hV⟩ => hc.2 M h y hr hV⟩
  refine m.mono fun X c _ hc => ⟨hc.1, fun M evs hE ev hev hV => ?_⟩
  obtain ⟨sv, hsv, h2⟩ := hE
  obtain ⟨sl, hsl, hf, z, hz, hr⟩ := slots_some hsv h2 _ (List.mem_map_of_mem hev)
  obtain ⟨f, a, ⟨⟩⟩ := sl
  simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
  exact hc.2 M ⟨_, hsl, hf, v.event_isStructureFree, ev, hz ▸ hr, hV⟩

/-- The shape test holds of an entry made by a shape of the external and name. -/
theorem shapeIsT_made {lf : LayoutFacts v} (e n : String) {x : Tm (L.sort (pendingEntry T))} {st : Interning}
    (hx : x.Valid st.tab) :
    Made st (shapeIsT L lf e n x st) fun X c => c.Valid X ∧ ∀ M j sh dP nP vals, lf.shapes[j]? = some sh →
      sh.external = e → sh.name = n → L.find? (pendingEntry T) = some (dP, nP) → X.den M x.id = .ctor dP j vals →
      X.Holds M c := by
  unfold shapeIsT
  rcases hf : L.find? (pendingEntry T) with _ | ⟨d0, n0⟩
  · exact (B.lit_made false).mono fun X c _ hc => ⟨hc.1, fun M _ _ _ _ _ _ _ _ hf' => by cases hf'⟩
  · simp only
    refine (B.anyMap_made (Q := fun X M k => (X.den M x.id).is (L.dtOf (pendingEntry T)) k = true) _
      fun k _ st' h' => (B.is_made (k := k) (hx.le h')).mono fun X c _ hc =>
        ⟨hc.1, fun M => by simp [TermTable.Holds, hc.2 M, Val.toBool]⟩).mono
      fun X c _ hc => ⟨hc.1, fun M j sh dP nP vals hj he hn hf' hv => ?_⟩
    cases hf'
    have hlt := (List.getElem?_eq_some_iff.1 hj).1
    refine (hc.2 M).2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hlt, by simp [hj, he, hn]⟩, ?_⟩
    simp [hv, Val.is, Layout.dtOf_eq hf]

/-- The request test holds where the slots hold requests written and one of them goes to the external and name. -/
theorem requestHitT_made {lf : LayoutFacts v} {news : List (PendingSlot L T)} {st : Interning}
    (hN : SlotsValid st.tab (news.map PendingSlot.slot)) (e n : String) :
    Made st (requestHitT L lf news e n st) fun X c => c.Valid X ∧ ∀ M reqs n0 (ps : List (Step.Pending T v.event)),
      NewsRel X M L lf v.declared news reqs n0 → Forall2 (Step.Writes v.declared) (reqs.zipIdx n0) ps →
      ∀ p ∈ ps, p.external = e → p.request.name = n → X.Holds M c := by
  unfold requestHitT
  have m := anySlots_made
    (Q := fun (items : SlotItems [L.sort (.dsl .fresh []), L.sort (pendingEntry T)]) => shapeIsT L lf e n items.2.1)
    (R := fun X M (items : SlotItems [L.sort (.dsl .fresh []), L.sort (pendingEntry T)]) => ∃ j sh dP nP vals,
      lf.shapes[j]? = some sh ∧ sh.external = e ∧ sh.name = n ∧ L.find? (pendingEntry T) = some (dP, nP) ∧
      X.den M items.2.1.id = .ctor dP j vals) _ hN fun sl hsl st' h' =>
    (shapeIsT_made e n ((hN sl hsl).2.2.1.le h')).mono fun X c _ hc =>
      ⟨hc.1, fun M ⟨j, sh, dP, nP, vals, hj, he, hn, hf, hv⟩ => hc.2 M j sh dP nP vals hj he hn hf hv⟩
  refine m.mono fun X c _ hc => ⟨hc.1, fun M reqs n0 ps hNr hW p hpm he hn => ?_⟩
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
  exact hc.2 M ⟨_, hsl, hf, j, sh, dP, nP, vals, hj, he, hn, hfP, hzv'⟩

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

theorem responseHitT_made (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat} {inp : SymInput L v lf n}
    {out : StepOut L v lf inp.stepKind} {st : Interning} (ho : out.Valid st.tab) :
    Made st (responseHitT L g inp out st) fun X c => c.Valid X ∧ ∀ M, ResponseHit X M L g inp out → X.Holds M c := by
  have hff : ∀ {Q : TermTable → SolverModel → Prop}, (∀ X M, ¬ Q X M) →
      Made st (ff st) fun X c => c.Valid X ∧ ∀ M, Q X M → X.Holds M c :=
    fun hQ => (B.lit_made false).mono fun X c _ h => ⟨h.1, fun M hq => (hQ X M hq).elim⟩
  have inv : ∀ {a : AdmitOut} (r : String), a.callerOk.Valid st.tab → (∀ p ∈ a.rules, p.2.Valid st.tab) →
      Made st (invalidT a.callerOk a.rules r st) fun X c => c.Valid X ∧
        ∀ M, X.Holds M a.callerOk ∧ (∃ p ∈ a.rules, p.1 = r ∧ ¬ X.Holds M p.2) → X.Holds M c :=
    fun r h1 h2 => (invalidT_made h1 h2 r).mono fun X c _ hc => ⟨hc.1, fun M h => (hc.2 M).2 h⟩
  have notc : ∀ {a : AdmitOut}, a.callerOk.Valid st.tab →
      Made st (B.not a.callerOk st) fun X c => c.Valid X ∧ ∀ M, ¬ X.Holds M a.callerOk → X.Holds M c :=
    fun h1 => (B.not_holds h1).mono fun X c _ hc => ⟨hc.1, fun M h => (hc.2 M).2 h⟩
  cases inp with
  | command i sc si =>
    cases out with
    | command o =>
      have hv : o.Valid st.tab := ho
      cases g with
      | accepted c =>
        simp only [responseHitT]
        split
        · refine Made.bind' (AdmitOut.admitted_made hv.1 hv.2.1) fun ad st1 h1 had => ?_
          refine Made.bind' (allT_rules_made fun p hp => (hv.2.2.2.2.1 p hp).le h1) fun al st2 h2 hal => ?_
          refine Made.bind' (B.andT_holds (hv.2.2.1.le (h1.trans h2)) (hal _ (Le.refl _)).1) fun b st3 h3 hb => ?_
          have m := B.andT_holds ((had _ (h2.trans h3)).1) (hb _ (Le.refl _)).1
          refine m.mono fun X r hX hr => ⟨hr.1, fun M ⟨_, h1', h2', h3', h4'⟩ => ?_⟩
          have lX := m.le.trans hX
          exact (hr.2 M).2 ⟨(had X (h2.trans (h3.trans lX))).2 M |>.2 ⟨h1', h2'⟩,
            (hb X lX).2 M |>.2 ⟨h3', (hal X (h3.trans lX)).2 M |>.2 h4'⟩⟩
        · rename_i hne
          refine hff ?_; intro X M h; exact hne (by simp [h.1])
      | rejected c V =>
        simp only [responseHitT]
        split
        · refine Made.bind' (AdmitOut.admitted_made hv.1 hv.2.1) fun ad st1 h1 had => ?_
          refine Made.bind' (B.not_holds (hv.2.2.1.le h1)) fun nk st2 h2 hnk => ?_
          refine Made.bind' (variantT_made _ V (hv.2.2.2.1.le (h1.trans h2))) fun va st3 h3 hva => ?_
          refine Made.bind' (B.andT_holds ((hnk _ h3).1) (hva _ (Le.refl _)).1) fun b st4 h4 hb => ?_
          have m := B.andT_holds ((had _ (h2.trans (h3.trans h4))).1) (hb _ (Le.refl _)).1
          refine m.mono fun X r hX hr => ⟨hr.1, fun M ⟨_, h1', h2', h3', h, y, hy, hV⟩ => ?_⟩
          have lX := m.le.trans hX
          exact (hr.2 M).2 ⟨(had X (h2.trans (h3.trans (h4.trans lX)))).2 M |>.2 ⟨h1', h2'⟩,
            (hb X lX).2 M |>.2 ⟨(hnk X (h3.trans (h4.trans lX))).2 M |>.2 h3', (hva X (h4.trans lX)).2 M h y hy hV⟩⟩
        · rename_i hne
          refine hff ?_; intro X M h; exact hne (by simp [h.1])
      | invalidCallers k c =>
        cases k with
        | command =>
          simp only [responseHitT]
          split
          · exact (notc hv.1).mono fun X r _ hr => ⟨hr.1, fun M h => hr.2 M h.2⟩
          · rename_i hne
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | query => refine hff ?_; intro X M h; exact h
      | invalidRules k c r =>
        cases k with
        | command =>
          simp only [responseHitT]
          split
          · exact (inv r hv.1 hv.2.1).mono fun X r _ hr => ⟨hr.1, fun M h => hr.2 M h.2⟩
          · rename_i hne
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | query => refine hff ?_; intro X M h; exact h
      | resolved _ | event _ | request _ _ => refine hff ?_; intro X M h; exact h
  | query i sc si =>
    cases out with
    | query o =>
      have hv : o.callerOk.Valid st.tab ∧ (∀ p ∈ o.rules, p.2.Valid st.tab) ∧ o.result.Valid st.tab := ho
      cases g with
      | resolved c =>
        simp only [responseHitT]
        split
        · exact (AdmitOut.admitted_made hv.1 hv.2.1).mono fun X r _ hr => ⟨hr.1, fun M h => (hr.2 M).2 h.2⟩
        · rename_i hne
          refine hff ?_; intro X M h; exact hne (by simp [h.1])
      | invalidCallers k c =>
        cases k with
        | query =>
          simp only [responseHitT]
          split
          · exact (notc hv.1).mono fun X r _ hr => ⟨hr.1, fun M h => hr.2 M h.2⟩
          · rename_i hne
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | command => refine hff ?_; intro X M h; exact h
      | invalidRules k c r =>
        cases k with
        | query =>
          simp only [responseHitT]
          split
          · exact (inv r hv.1 hv.2.1).mono fun X r _ hr => ⟨hr.1, fun M h => hr.2 M h.2⟩
          · rename_i hne
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | command => refine hff ?_; intro X M h; exact h
      | accepted _ | rejected _ _ | event _ | request _ _ => refine hff ?_; intro X M h; exact h
  | response => cases out; refine hff ?_; intro X M h; exact h
  | event => cases out; refine hff ?_; intro X M h; exact h
  | clock => cases out; refine hff ?_; intro X M h; exact h
  | timer => cases out; refine hff ?_; intro X M h; exact h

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

theorem StepOut.shown_valid {lf : LayoutFacts v} {k : StepKind} (out : StepOut L v lf k) {fo : FinishOut L v lf}
    (hf : fo.Valid X) : SlotsValid X (out.shown fo) := by
  cases out with
  | event => exact fun sl h => hf.2.2.1 sl (List.mem_of_mem_drop h)
  | _ => exact hf.2.2.1

/-- The kind test holds where the step it tests, from a state whose terms are its own, hits the target. -/
theorem kindHitT_made [Runnable v] (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat}
    {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {st : Interning} (ho : out.Valid st.tab) :
    Made st (kindHitT L g inp out st) fun X c => c.Valid X ∧ ∀ hc M s x, inp.decode M L hc = some x →
      out.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
      Hits v g x (step v s x) → X.Holds M c := by
  have hnone : out.finish? = none → Made st (ff st) fun X c => c.Valid X ∧ ∀ hc M s x, inp.decode M L hc = some x →
      out.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
      ((step v s x).events ≠ [] ∨ (step v s x).out ≠ []) → X.Holds M c := fun hfo =>
    (B.lit_made false).mono fun X c _ h => ⟨h.1, fun _ M s x hx hrel hno hne => by
      obtain ⟨fo, hfo', -⟩ := (rel_end hx hrel hno).2 hne
      rw [hfo] at hfo'; cases hfo'⟩
  cases g with
  | event V =>
    simp only [kindHitT, endHitT]
    rcases hfo : out.finish? with _ | fo
    · refine (hnone hfo).mono fun X c _ hc => ⟨hc.1, fun _ M s x hx hrel hno hhit => ?_⟩
      obtain ⟨ev, hev, rfl⟩ := hits_event.1 hhit
      exact hc.2 _ M s x hx hrel hno (.inl (List.ne_nil_of_mem (x.shownEvents_sub hev)))
    · have hfv := StepOut.finish?_valid ho hfo
      refine Made.bind' (StepOut.reached_made ho) fun re st1 h1 hre => ?_
      refine Made.bind' (eventsHitT_made ((out.shown_valid hfv).le h1) V) fun eh st2 h2 heh => ?_
      have m := B.andT_holds ((hre _ h2).1) (heh _ (Le.refl _)).1
      refine m.mono fun X c hX hc => ⟨hc.1, fun _ M s x hx hrel hno hhit => ?_⟩
      have lX := m.le.trans hX
      obtain ⟨ev, hev, rfl⟩ := hits_event.1 hhit
      obtain ⟨fo', hfo', hre'⟩ := (rel_end hx hrel hno).2 (.inl (List.ne_nil_of_mem (x.shownEvents_sub hev)))
      rw [hfo] at hfo'; cases hfo'
      obtain ⟨s0, a, hae, -, hf⟩ := (rel_end hx hrel hno).1 fo hfo hre'
      obtain ⟨evs, hevs, hE⟩ := finished_events hf hno
      rw [hevs, hae, List.nil_append] at hev
      exact (hc.2 M).2 ⟨(hre X (h2.trans lX)).2 M |>.2 hre', (heh X lX).2 M _ (shown_rel hx hrel hfo hE) ev hev rfl⟩
  | request e n =>
    simp only [kindHitT, endHitT]
    rcases hfo : out.finish? with _ | fo
    · refine (hnone hfo).mono fun X c _ hc => ⟨hc.1, fun _ M s x hx hrel hno hhit => ?_⟩
      obtain ⟨o, ho', -, -⟩ := hits_request.1 hhit
      exact hc.2 _ M s x hx hrel hno (.inr (List.ne_nil_of_mem ho'))
    · have hfv := StepOut.finish?_valid ho hfo
      refine Made.bind' (StepOut.reached_made ho) fun re st1 h1 hre => ?_
      refine Made.bind' (requestHitT_made (hfv.2.2.2.1.le h1) e n) fun rh st2 h2 hrh => ?_
      have m := B.andT_holds ((hre _ h2).1) (hrh _ (Le.refl _)).1
      refine m.mono fun X c hX hc => ⟨hc.1, fun _ M s x hx hrel hno hhit => ?_⟩
      have lX := m.le.trans hX
      obtain ⟨o, ho', he, hn⟩ := hits_request.1 hhit
      obtain ⟨fo', hfo', hre'⟩ := (rel_end hx hrel hno).2 (.inr (List.ne_nil_of_mem ho'))
      rw [hfo] at hfo'; cases hfo'
      obtain ⟨s0, a, -, hao, hf⟩ := (rel_end hx hrel hno).1 fo hfo hre'
      obtain ⟨ps, reqs, hout, hN, hW⟩ := finished_out hf hno
      rw [hout, hao, List.nil_append] at ho'
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 ho'
      exact (hc.2 M).2 ⟨(hre X (h2.trans lX)).2 M |>.2 hre', (hrh X lX).2 M reqs _ ps hN hW p hpm he hn⟩
  | accepted _ | rejected _ _ | invalidCallers _ _ | invalidRules _ _ _ | resolved _ =>
    simp only [kindHitT]
    exact (responseHitT_made _ ho).mono fun X c _ hc => ⟨hc.1, fun _ M s x hx hrel hno hhit =>
      hc.2 M (responseHit_of hx hrel hno ((hits_response (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hhit))⟩

variable (X) in
/-- The goal term `q` holds wherever the last of the steps `sts` takes a kind whose step, from a state whose terms are
its own, hits the target `g`. -/
def HitsGoal [Runnable v] {lf : LayoutFacts v} {n : Nat} (hc : v.caller.isStructureFree T = true) (g : BehaviorTarget)
    (sts : List (UnrollStep L v lf n)) (q : Tm .bool) : Prop :=
  ∀ M stp, sts.getLast? = some stp → ∀ k, stp.taken X M = some k → ∀ s x, k.inp.decode M L hc = some x →
    k.step.out.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
    Hits v g x (step v s x) → X.Holds M q

theorem searchGoal_made [Runnable v] (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat}
    (hc : v.caller.isStructureFree T = true) {sts : List (UnrollStep L v lf n)} {st : Interning}
    (hv : ∀ stp ∈ sts, stp.Valid st.tab) :
    Made st (searchGoal L g sts st) fun X q => q.Valid X ∧ HitsGoal X hc g sts q := by
  unfold searchGoal
  rcases hl : sts.getLast? with _ | stp
  · exact (B.lit_made false).mono fun X c _ h => ⟨h.1, fun M stp hl' => by rw [hl] at hl'; cases hl'⟩
  · simp only
    have hs := hv stp (List.mem_of_getLast? hl)
    refine (stp.takenT_made (R := fun k X c => ∀ hc M s x, k.inp.decode M L hc = some x →
        k.step.out.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
        Hits v g x (step v s x) → X.Holds M c) (fun k hk => (hs.2 k hk).1)
      fun k hk st' h' => kindHitT_made g ((hs.2 k hk).2.le h')).mono fun X c _ hc' => ⟨hc'.1, fun M stp' hl' k hk => ?_⟩
    rw [hl] at hl'; cases hl'
    obtain ⟨c', hc'', hiff⟩ := (hc'.2 M).2 k hk
    exact fun s x hx hrel hno hhit => hiff.2 (hc'' hc M s x hx hrel hno hhit)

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