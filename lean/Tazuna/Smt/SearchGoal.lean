import Tazuna.Smt.UnrollCover
import Tazuna.Semantics.BehaviorTarget

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def invalidT (callerOk : Term .bool) (rules : List (String × Term .bool)) (r : String) : Term .bool := andT callerOk (brokenT r rules)

def variantT (L : Layout) (T : TypeTable) : (t : Ty) → (V : Option String) → Term (L.sort t) → Term .bool
  | .bool, V, x => anyT ((List.range 2).filterMap fun k =>
      if variantName Ty.boolAlts k == V then some (.eq x (.bool (k == 0))) else none)
  | .adt i a, V, x => match L.find? (.adt i a) with
    | some (_, _) => anyT ((List.range (TypeDecl.altsAt T i a).length).filterMap fun k =>
        if variantName (TypeDecl.altsAt T i a) k == V then some (.is (L.dtOf (.adt i a)) k x) else none)
    | none => ff
  | _, V, _ => .bool (V == none)

section
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

def UnrollStep.pickedT {L : Layout} (st : UnrollStep L v lf n) (dflt : Term .bool) :
    List ((KindStep L v lf n) × Term .bool) → Term .bool
  | [] => dflt
  | (k, t) :: ts => .ite (st.picks k) t (st.pickedT dflt ts)

def UnrollStep.takenT {L : Layout} (st : UnrollStep L v lf n) (h : KindStep L v lf n → Term .bool) : Term .bool :=
  st.pickedT ff (st.kinds.map fun k => (k, h k))

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} (st : UnrollStep L v lf n)

theorem holds_takenT (h : KindStep L v lf n → Term .bool) :
    Holds M (st.takenT h) ↔ ∃ k, st.taken M = some k ∧ Holds M (h k) := by
  simp only [UnrollStep.takenT, UnrollStep.taken]
  induction st.kinds with
  | nil => simp [UnrollStep.pickedT, ff, Holds, Term.denote, Val.toBool]
  | cons k ks ih =>
    simp only [List.map_cons, UnrollStep.pickedT, List.find?_cons, holds_ite]
    cases (st.picks k).denote M |>.toBool <;> simp [ih]

end

end

def eventsHitT (L : Layout) (v : ServiceV T) (S : List (Slot [L.sort v.event])) (V : Option String) :
    Term .bool :=
  anyT (S.map fun sl => andT sl.1 (variantT L T v.event V sl.2.1))

def shapeIsT (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) (e n : String) (x : Term (L.sort (pendingEntry T))) : Term .bool :=
  match L.find? (pendingEntry T) with
  | some (_, _) => anyT ((List.range lf.shapes.length).filterMap fun k => match lf.shapes[k]? with
    | some sh => if sh.external == e && sh.name == n then some (.is (L.dtOf (pendingEntry T)) k x) else none
    | none => none)
  | none => ff

def requestHitT (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) (news : List (PendingSlot L T)) (e n : String) : Term .bool :=
  anyT ((news.map PendingSlot.slot).map fun sl => andT sl.1 (shapeIsT L lf e n sl.2.2.1))

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T} (g : BehaviorTarget)

def responseHitT {lf : LayoutFacts v} {n : Nat} : (inp : SymInput L v lf n) → StepOut L v lf inp.stepKind → Term .bool
  | .command i _ _, .command o =>
    let x := v.commands.get i
    let admitted := o.admitted
    match g with
    | .accepted c => if c == x.name then andT admitted (andT o.decided.ok (allT (o.decided.ensures.map (·.2)))) else ff
    | .rejected c V =>
      if c == x.name then andT admitted (andT (.not o.decided.ok) (variantT L T x.rejection V o.decided.rejection))
      else ff
    | .invalidCallers .command c => if c == x.name then .not o.callerOk else ff
    | .invalidRules .command c r => if c == x.name then invalidT o.callerOk o.rules r else ff
    | _ => ff
  | .query i _ _, .query o =>
    let q := v.queries.get i
    match g with
    | .resolved c => if c == q.name then o.admitted else ff
    | .invalidCallers .query c => if c == q.name then .not o.callerOk else ff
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
def endHitT {lf : LayoutFacts v} {k : StepKind} (out : StepOut L v lf k) (hit : FinishOut L v lf → Term .bool) : Term .bool :=
  match out.finish? with
  | some fo => andT out.reached (hit fo)
  | none => ff

def kindHitT {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) (out : StepOut L v lf inp.stepKind) : Term .bool :=
  match g with
  | .event V => endHitT out fun fo => eventsHitT L v (out.shown fo) V
  | .request e n => endHitT out fun fo => requestHitT L lf fo.news e n
  | _ => responseHitT L g inp out

def searchGoal {lf : LayoutFacts v} {n : Nat} (sts : List (UnrollStep L v lf n)) : Term .bool :=
  match sts.getLast? with
  | some st => st.takenT fun k => kindHitT L g k.1 k.2.out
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
      rw [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact Ty.isStructureFree_tuple ▸ h.1
    rw [Ty.upAlts_inl a vs h ha x] at hr
    obtain ⟨vals, rfl, -⟩ := hr
    exact ⟨vals, by simp [altIndex]⟩
  | k0, a :: vs, h, .inr y, w, hr => by
    have hvs : Ty.isStructureFreess T vs = true := by
      rw [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact h.2
    rw [Ty.upAlts_inr a vs h hvs y] at hr
    obtain ⟨vals, hv⟩ := altIndex_rel (k0 + 1) vs hvs y hr
    exact ⟨vals, by rw [hv]; simp [altIndex]; omega⟩

theorem variantT_holds (t : Ty) (h : t.isStructureFree T = true) (y : t.den0 T) {x : Term (L.sort t)} (hr : RelV (T := T) L t (Ty.up _ h y) (x.denote M)) :
    Holds M (variantT L T t (variantOf t y) x) := by
  match t, h, y, x, hr with
  | .adt i a, h, y, x, hr =>
    obtain ⟨d, n, hf, hra⟩ := (RelWith_adt L).1 hr
    rw [Ty.up_adt i a h y, Adt.toAlts_ofAlts] at hra
    obtain ⟨vals, hv⟩ := altIndex_rel 0 _ _ (Adt.toAlts y) hra
    simp only [variantT, variantOf, hf]
    refine (holds_anyT _).2 ⟨.is (L.dtOf (.adt i a)) (altIndex _ (Adt.toAlts y)) x,
      List.mem_filterMap.2 ⟨altIndex _ (Adt.toAlts y), List.mem_range.2 (altIndex_lt _ _), by simp⟩, ?_⟩
    simp [Holds, Term.denote, hv, Val.toBool, Layout.dtOf_eq hf]
  | .bool, _, y, x, hr =>
    have hr : x.denote M = .bool y := (RelWith_bool (D := Dsl.val T) (dsl := RelDsl.val L) L).1 hr
    simp only [variantT, variantOf]
    refine (holds_anyT _).2 ⟨.eq x (.bool (cond y 0 1 == 0)),
      List.mem_filterMap.2 ⟨cond y 0 1, List.mem_range.2 (by cases y <;> decide), by simp⟩, ?_⟩
    cases y <;> simp [Holds, Term.denote, hr, Val.toBool, BEq.beq, Val.beq]
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .id, _, _, _, _ | .list _, _, _, _, _ | .tuple _, _, _, _, _
  | .fn _ _, _, _, _, _ | .param _, _, _, _, _ | .bag _, _, _, _, _ | .table _ _, _, _, _, _ | .dsl _ _, _, _, _, _ | .span, _, _, _, _ =>
    simp [variantT, variantOf, Holds, Term.denote, Val.toBool]

theorem invalidT_holds {callerOk : Term .bool} {rules : List (String × Term .bool)} (hc : Holds M callerOk) {r : String}
    (hr : r ∈ brokenIn M rules) : Holds M (invalidT callerOk rules r) :=
  (holds_andT _ _).2 ⟨hc, (brokenT_of_mem hr).2⟩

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

theorem finished_outcome {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished M L lf fo s0 a r) (hno : ∀ f, r.outcome ≠ .halted (.fault f)) :
    r.outcome = .accepted := by
  obtain ⟨-, hm⟩ := hf
  split at hm
  · subst hm; exact absurd rfl (hno _)
  · split at hm
    · subst hm; exact absurd rfl (hno _)
    · obtain ⟨_, h⟩ := hm; rw [h.result]; rfl

theorem responseHitT_holds {lf : LayoutFacts v} [Runnable v] {g : BehaviorTarget} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {s : State v} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel M L lf s x (step v s x))
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) (hhit : ResponseHits v g x (step v s x)) :
    Holds M (responseHitT L g inp out) := by
  obtain ⟨c, hcm, hcov⟩ := hhit
  generalize step v s x = r at hrel hno hcm
  cases inp with
  | command i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      simp only [StepOut.Rel, CommandOut.Rel] at hrel
      simp only [responseHitT]
      split at hrel
      · rename_i hcall
        have hcall' : Holds M o.callerOk := hcall
        split at hrel
        · rename_i m ms hr
          subst hrel
          simp only [responseClasses, List.mem_map] at hcm
          obtain ⟨r', hr', rfl⟩ := hcm
          rw [hcov]
          simp only [beq_self_eq_true, ite_true]
          exact invalidT_holds hcall' (by rw [hr]; exact hr')
        · rename_i hr
          have hrules : Holds M (allT (o.rules.map (·.2))) := (holds_allT_rules _).2 hr
          split at hrel
          · rename_i hok
            split at hrel
            · subst hrel; exact absurd rfl (hno _)
            · rename_i he
              rw [finished_outcome hrel hno] at hcm
              simp only [responseClasses, List.mem_singleton] at hcm
              subst hcm
              cases hcov
              simp only [beq_self_eq_true, ite_true, holds_andT]
              exact ⟨⟨hcall', hrules⟩, hok, (holds_allT_rules _).2 he⟩
          · rename_i hok
            obtain ⟨-, j, hj, hjr⟩ := hrel
            rw [hj] at hcm
            simp only [responseClasses, List.mem_singleton] at hcm
            subst hcm
            cases hcov
            simp only [beq_self_eq_true, ite_true, holds_andT, holds_not]
            exact ⟨⟨hcall', hrules⟩, hok, variantT_holds _ _ j hjr⟩
      · rename_i hcall
        have hcall' : ¬ Holds M o.callerOk := hcall
        subst hrel
        simp only [responseClasses, List.mem_singleton] at hcm
        subst hcm
        rw [hcov]
        simp only [beq_self_eq_true, ite_true]
        exact (holds_not _).2 hcall'
  | query i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_query hx
    cases out with
    | query o =>
      obtain ⟨-, hq⟩ := hrel
      simp only [responseHitT]
      cases hro : r.outcome with
      | accepted => rw [hro] at hq; exact hq.elim
      | halted o =>
        cases o with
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
              simp only [beq_self_eq_true, ite_true]
              exact invalidT_holds hcall (by rw [hb]; exact hr')
          · rename_i hcall
            cases hq
            simp only [responseClasses, List.mem_singleton] at hcm
            subst hcm
            rw [hcov]
            simp only [beq_self_eq_true, ite_true]
            exact (holds_not _).2 hcall
        | resolved w =>
          rw [hro] at hq hcm
          obtain ⟨t, y⟩ := w
          obtain ⟨hnone, -⟩ := hq
          simp only [responseClasses, List.mem_singleton] at hcm
          subst hcm
          cases hcov
          simp only [beq_self_eq_true, ite_true, holds_andT]
          simp only [AdmitOut.invalid] at hnone
          split at hnone
          · rename_i hcall
            split at hnone
            · rename_i hb; exact ⟨hcall, (holds_allT_rules _).2 hb⟩
            · cases hnone
          · cases hnone
        | _ => rw [hro] at hq; exact hq.elim
  | response k j to w =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
    simp [responseClasses] at hcm
  | unmatched t to w =>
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

theorem anySlots_holds {ss : List SmtSort} {α : Type} {E : α → List Val → Prop} (Q : SlotItems ss → Term .bool) {y : α}
    (hq : ∀ xs : SlotItems ss, E y (SlotItems.denotes M xs) → Holds M (Q xs)) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → SlotsDen M S sv → Holds2 E ys sv →
    y ∈ ys → Holds M (anyT (S.map fun sl => andT sl.1 (Q sl.2)))
  | [], [], ys, _, he, hy => by
    simp only [Holds2, occupied, List.filterMap_nil] at he
    cases ys with
    | nil => cases hy
    | cons _ _ => exact he.elim
  | (f, xs) :: S, (b, vs) :: sv, ys, ⟨hf, hx, hS⟩, he, hy => by
    simp only [List.map_cons, holds_anyT, List.mem_cons]
    cases b
    · obtain ⟨t, ht, hh⟩ := (holds_anyT _).1 (anySlots_holds Q hq hS (by simpa [Holds2, occupied] using he) hy)
      exact ⟨t, .inr ht, hh⟩
    · simp only [Holds2, occupied, ite_true, List.filterMap_cons] at he
      match ys, he, hy with
      | y' :: ys', ⟨hy', he'⟩, hy =>
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨_, .inl rfl, (holds_andT _ _).2 ⟨by simp [Holds, hf, Val.toBool], hq xs (by rw [hx]; exact hy')⟩⟩
        · obtain ⟨t, ht, hh⟩ := (holds_anyT _).1 (anySlots_holds Q hq hS he' hy)
          exact ⟨t, .inr ht, hh⟩

theorem eventsHitT_holds {S : List (Slot [L.sort v.event])} {evs : List (v.event.den0 T)} (h : EventsRel M L S evs) {ev : v.event.den0 T}
    (hev : ev ∈ evs) : Holds M (eventsHitT L v S (variantOf v.event ev)) := by
  obtain ⟨sv, hS, h2⟩ := h
  unfold eventsHitT
  refine anySlots_holds (fun xs : SlotItems [L.sort v.event] => variantT L T v.event (variantOf v.event ev) xs.1)
    (fun xs ⟨z, hz, hr⟩ => ?_) hS h2 (List.mem_map_of_mem hev)
  obtain ⟨a, ⟨⟩⟩ := xs
  simp only [SlotItems.denotes, List.cons.injEq, and_true] at hz
  subst hz
  exact variantT_holds _ _ ev hr

theorem rel_finished {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel M L lf s x (step v s x))
    {fo : FinishOut L v lf} (hfo : out.finish? = some fo) (hre : Holds M out.reached) : ∃ s0 a, a.events = [] ∧ a.out = [] ∧
      Finished M L lf fo s0 a (step v s x) := by
  generalize step v s x = r at hrel
  cases inp with
  | command i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      simp only [StepOut.finish?, Option.some.injEq] at hfo
      subst hfo
      simp only [StepOut.reached, holds_andT] at hre
      obtain ⟨hcall, hr, hok, he⟩ := hre
      simp only [StepOut.Rel, CommandOut.Rel, show (o.callerOk.denote M).toBool = true from hcall, ite_true,
        (holds_allT_rules _).1 hr, show (o.decided.ok.denote M).toBool = true from hok,
        (holds_allT_rules _).1 he] at hrel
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
      simp only [StepOut.reached] at hre
      have hre' : (o.holds.denote M).toBool = true := hre
      simp only [StepOut.Rel, ResponseOut.Rel, hre', ite_true] at hrel
      exact ⟨_, _, rfl, rfl, hrel⟩
  | unmatched t to w =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
    cases out with
    | unmatched _ => simp only [StepOut.finish?] at hfo; cases hfo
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
      simp only [StepOut.reached, ClockOut.taken, holds_andT] at hre
      obtain ⟨hti, hfd⟩ := hre
      simp only [StepOut.Rel, ClockOut.Rel, show (o.timely.denote M).toBool = true from hti,
        show (o.found.denote M).toBool = true from hfd, ite_true] at hrel
      exact ⟨_, _, rfl, rfl, hrel⟩
  | timer j k =>
    obtain ⟨_, rfl, -⟩ := decode_timer hx
    cases out with
    | clock o =>
      simp only [StepOut.finish?, Option.some.injEq] at hfo
      subst hfo
      simp only [StepOut.reached, ClockOut.taken, holds_andT] at hre
      obtain ⟨hti, hfd⟩ := hre
      simp only [StepOut.Rel, ClockOut.Rel, show (o.timely.denote M).toBool = true from hti,
        show (o.found.denote M).toBool = true from hfd, ite_true] at hrel
      exact ⟨_, _, rfl, rfl, hrel⟩

theorem rel_end {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel M L lf s x (step v s x))
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) :
    (∀ fo, out.finish? = some fo → Holds M out.reached → ∃ s0 a, a.events = [] ∧ a.out = [] ∧
      Finished M L lf fo s0 a (step v s x)) ∧
    ((step v s x).events ≠ [] ∨ (step v s x).out ≠ [] →
      ∃ fo, out.finish? = some fo ∧ Holds M out.reached) := by
  refine ⟨fun fo hfo hre => rel_finished hx hrel hfo hre, fun hne => ?_⟩
  · have hacc : (step v s x).outcome = .accepted := by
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
                refine ⟨_, rfl, ?_⟩
                simp only [StepOut.reached, holds_andT]
                exact ⟨hcall, (holds_allT_rules _).2 hr, hok, (holds_allT_rules _).2 he⟩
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
    | unmatched t to w =>
      obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
      cases out with
      | unmatched _ => simp only [StepOut.Rel] at hrel; subst hrel; cases hacc
    | event i w =>
      obtain ⟨value, rfl, -⟩ := decode_event hx
      cases out with
      | event o => exact ⟨_, rfl, holds_tt⟩
    | clock w =>
      obtain ⟨_, rfl, -⟩ := decode_clock hx
      cases out with
      | clock o =>
        simp only [StepOut.Rel, ClockOut.Rel] at hrel
        split at hrel
        · rename_i hti
          split at hrel
          · rename_i hfd
            refine ⟨_, rfl, ?_⟩
            simp only [StepOut.reached, ClockOut.taken, holds_andT]
            exact ⟨hti, hfd⟩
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
          · rename_i hfd
            refine ⟨_, rfl, ?_⟩
            simp only [StepOut.reached, ClockOut.taken, holds_andT]
            exact ⟨hti, hfd⟩
          · subst hrel; cases hacc
        · subst hrel; cases hacc

theorem finished_events {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished M L lf fo s0 a r) (hno : ∀ f, r.outcome ≠ .halted (.fault f)) :
    ∃ evs, r.events = a.events ++ evs ∧ EventsRel M L fo.events evs := by
  obtain ⟨-, hm⟩ := hf
  split at hm
  · subst hm; exact absurd rfl (hno _)
  · split at hm
    · subst hm; exact absurd rfl (hno _)
    · obtain ⟨e, h⟩ := hm
      exact ⟨e.events, by rw [h.result]; rfl, h.events⟩

theorem finished_out {v : ServiceV T} {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished M L lf fo s0 a r) (hno : ∀ f, r.outcome ≠ .halted (.fault f)) :
    ∃ ps reqs, r.out = a.out ++ ps.map Step.Pending.line ∧ NewsRel M L lf v.declared fo.news reqs a.state.nextId ∧
      Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) ps := by
  obtain ⟨-, hm⟩ := hf
  split at hm
  · subst hm; exact absurd rfl (hno _)
  · split at hm
    · subst hm; exact absurd rfl (hno _)
    · obtain ⟨e, h⟩ := hm
      obtain ⟨reqs, hN, hW⟩ := h.news
      exact ⟨e.written, reqs, by rw [h.result]; rfl, hN, hW⟩

theorem writes_det {ds : List (String × (ExternalDeclaredV T))} {e : Ty} {x : (Requester T × RequestV T e) × Nat} {p q : Step.Pending T e}
    (hp : Step.Writes ds x p) (hq : Step.Writes ds x q) : p = q := by
  have := writes_unique (xs := [x]) (ps := [p]) (qs := [q]) ⟨hp, trivial⟩ ⟨hq, trivial⟩
  simpa using this

theorem entry_shape {lf : LayoutFacts v} {z : (Ty.dsl .fresh []).den (layoutTable v) × (pendingEntry T).den (layoutTable v)} {zv : Val}
    (hz : RelV (T := layoutTable v) L (pendingEntry T) z.2 zv) :
    ∃ dP nP j sh fx vals, L.find? (pendingEntry T) = some (dP, nP) ∧ lf.shapes[j]? = some sh ∧
      zv = .ctor dP j vals ∧ pendingOf lf.shapes z.1 (lf.entry z.2) = sh.pending z.1 fx := by
  obtain ⟨d, n, hf, hra⟩ := (lf.relV_entry _ _).1 hz
  obtain ⟨j, sh, fx, vals, hj, hzv, -, hpo⟩ := relAlts_pending (L := L) z.1 lf.shapes 0 (lf.entry z.2) zv hra
  exact ⟨d, n, j, sh, fx, vals, hf, hj, by simpa using hzv, hpo⟩

theorem requestHitT_holds {lf : LayoutFacts v} {news : List (PendingSlot L T)} {reqs : List (Requester T × RequestV T v.event)} {n0 : Nat}
    {ps : List (Step.Pending T v.event)} (hN : NewsRel M L lf v.declared news reqs n0)
    (hW : Forall2 (Step.Writes v.declared) (reqs.zipIdx n0) ps) {p : Step.Pending T v.event} (hpm : p ∈ ps) :
    Holds M (requestHitT L lf news p.external p.request.name) := by
  obtain ⟨sv, zs, hS, -, h2, xs, hp, hq⟩ := hN
  obtain ⟨x, hx, hwx⟩ := forall2_mem_right hW p hpm
  obtain ⟨z, hz, hxz⟩ := forall2_mem_left hq x (hp.mem_iff.2 hx)
  have hpz := writes_det hwx hxz.2
  unfold requestHitT
  refine anySlots_holds (fun xs : SlotItems [L.sort (.dsl .fresh []), L.sort (pendingEntry T)] =>
    shapeIsT L lf p.external p.request.name xs.2.1) (y := z) (fun items hE => ?_) hS h2 hz
  obtain ⟨zk, zv, hvs, -, hzv⟩ := hE
  obtain ⟨a, b, ⟨⟩⟩ := items
  simp only [SlotItems.denotes, List.cons.injEq, and_true] at hvs
  obtain ⟨-, rfl⟩ := hvs
  obtain ⟨dP, nP, j, sh, fx, vals, hf, hj, hzv', hpo⟩ := entry_shape (lf := lf) hzv
  rw [hpo] at hpz
  subst hpz
  simp only [shapeIsT, hf]
  refine (holds_anyT _).2 ⟨.is (L.dtOf (pendingEntry T)) j b, List.mem_filterMap.2 ⟨j, List.mem_range.2 (List.getElem?_eq_some_iff.1 hj).1,
    by simp [hj, PendingShape.pending]⟩, ?_⟩
  simp only [Holds, Term.denote]; erw [hzv']; simp [Val.toBool, Layout.dtOf_eq hf]

theorem eventsRel_tail {S : List (Slot [L.sort v.event])} {y : Term (L.sort v.event)} {evs : List (v.event.den0 T)}
    (h : EventsRel M L ((.bool true, y, ()) :: S) evs) : EventsRel M L S (evs.drop 1) := by
  obtain ⟨sv, hS, h2⟩ := h
  cases sv with
  | nil => exact hS.elim
  | cons p sv =>
    obtain ⟨b, vs⟩ := p
    obtain ⟨hb, -, hS'⟩ := hS
    obtain rfl : b = true := by simpa [Term.denote] using hb.symm
    cases evs with
    | nil => simp [Holds2, occupied, Forall2] at h2
    | cons e evs =>
      simp only [Holds2, occupied, List.filterMap_cons, ite_true, List.map_cons, Forall2] at h2
      exact ⟨sv, hS', h2.2⟩

/-- The slots `StepOut.shown` reads hold the events `Input.shownEvents` keeps. -/
theorem shown_rel {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n}
    {out : StepOut L v lf inp.stepKind} {s : State v} {x : Input v} (hx : inp.decode M L hc = some x)
    (hrel : out.Rel M L lf s x (step v s x)) {fo : FinishOut L v lf} (hfo : out.finish? = some fo)
    {evs : List (v.event.den0 T)} (hE : EventsRel M L fo.events evs) : EventsRel M L (out.shown fo) (x.shownEvents evs) := by
  cases inp with
  | event i w =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    cases out with
    | event o =>
      simp only [StepOut.finish?, Option.some.injEq] at hfo
      subst hfo
      obtain ⟨⟨y, rest, he⟩, -⟩ := hrel
      rw [he] at hE
      simpa [StepOut.shown, Input.shownEvents, Input.wraps, he] using eventsRel_tail hE
  | command => obtain ⟨_, _, rfl, -, -⟩ := decode_command hx; cases out; exact hE
  | query => obtain ⟨_, _, rfl, -, -⟩ := decode_query hx; cases out; exact hE
  | response => obtain ⟨-, _, _, rfl, -, -⟩ := decode_response hx; cases out; exact hE
  | unmatched => obtain ⟨-, _, _, rfl, -, -⟩ := decode_response hx; cases out; exact hE
  | clock => obtain ⟨_, rfl, -⟩ := decode_clock hx; cases out; exact hE
  | timer => obtain ⟨_, rfl, -⟩ := decode_timer hx; cases out; exact hE

theorem kindHitT_holds {lf : LayoutFacts v} [Runnable v] {g : BehaviorTarget} {n : Nat}
    {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {s : State v} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel M L lf s x (step v s x))
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) (hhit : Hits v g x (step v s x)) :
    Holds M (kindHitT L g inp out) := by
  cases g with
  | event V =>
    obtain ⟨ev, hev, rfl⟩ := hits_event.1 hhit
    obtain ⟨fo, hfo, hre⟩ := (rel_end hx hrel hno).2 (.inl (List.ne_nil_of_mem (x.shownEvents_sub hev)))
    obtain ⟨s0, a, hae, -, hf⟩ := (rel_end hx hrel hno).1 fo hfo hre
    obtain ⟨evs, hevs, hE⟩ := finished_events hf hno
    rw [hevs, hae, List.nil_append] at hev
    simp only [kindHitT, endHitT, hfo]
    exact (holds_andT _ _).2 ⟨hre, eventsHitT_holds (shown_rel hx hrel hfo hE) hev⟩
  | request e n =>
    obtain ⟨o, ho, rfl, rfl⟩ := hits_request.1 hhit
    obtain ⟨fo, hfo, hre⟩ := (rel_end hx hrel hno).2 (.inr (List.ne_nil_of_mem ho))
    obtain ⟨s0, a, -, hao, hf⟩ := (rel_end hx hrel hno).1 fo hfo hre
    obtain ⟨ps, reqs, hout, hN, hW⟩ := finished_out hf hno
    rw [hout, hao, List.nil_append] at ho
    obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 ho
    simp only [kindHitT, endHitT, hfo]
    exact (holds_andT _ _).2 ⟨hre, requestHitT_holds hN hW hpm⟩
  | accepted _ | rejected _ _ | invalidCallers _ _ | invalidRules _ _ _ | resolved _ =>
    exact responseHitT_holds hx hrel hno ((hits_response (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hhit)

end

section
variable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {P : List (AnySite T)}

theorem unrollRun_last [Runnable v] {M : SolverModel} {hc : v.caller.isStructureFree T = true} {n : Nat} (x : Input v) :
    (ys : List (Input v)) → (s : State v) → (sts : List (UnrollStep L v lf n)) →
    UnrollRun L M hc s sts (ys ++ [x]) → ∃ st, sts.getLast? = some st ∧ StepAt L M hc st (run v s ys).1 x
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

theorem searchGoal_unreached [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (hL : SortedLayout L (layoutTable v))
    {g : BehaviorTarget} {fs : List (Option (PickKind v))} {B : UnrollBase L v lf senv.nT}
    (hB : unrollBase L P v senv fs = .ok B) (hnr : B.gaps = [])
    (hun : ∀ M : SolverModel, (∀ n (h : n < B.tys.length), VarSorted L (layoutTable v) B.tys[n] (M.vars n)) → LayoutSorted L (layoutTable v) B.tys M →
      ∃ a ∈ (B.withGoal (searchGoal L g B.steps)).script.asserts, ¬ Holds M a)
    {ys : List (Input v)} {x : Input v} (hpk : PicksFit fs (ys ++ [x]))
    (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) (ys ++ [x])) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
  intro hhit
  obtain ⟨M, hM, hsel, hrun, hA⟩ := runs_covered chk senv hL hB hnr hpk (runFits_of _ _ _ _ _ _ hin has)
  obtain ⟨a, ha, hna⟩ := hun M hM hsel
  refine hna (((B.holds_withGoal _).2 ⟨hA, ?_⟩) a ha)
  obtain ⟨st, hlast, ⟨k, hk, hdec, hrel⟩, hno, -⟩ := unrollRun_last x ys _ _ hrun
  simp only [searchGoal, hlast]
  exact (holds_takenT _ _).2 ⟨k, hk, kindHitT_holds hdec hrel (Outcome.taken_fault hno) hhit⟩

end

end Tazuna.Smt
