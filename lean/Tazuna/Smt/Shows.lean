import Tazuna.Smt.Unsat
import Tazuna.Semantics.BehaviorTarget

/-! What a step shows: the test of a behavior target at one step, and that a step that hits the target passes it. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

def AdmitIn.invalidT {t : TermTable} (a : AdmitIn t) (r : String) : Build t (TmIn · .bool) :=
  (brokenT r a.val.rules a.valid.rules).bind fun hl b => G.and ⟨a.val.callerOk.id, a.valid.callerOk.le hl⟩ b

def variantT (L : LayoutTypes) (T : TypeTable) {t : TermTable} :
    (ty : Ty) → Option String → TmIn t (L.sort ty) → Build t (TmIn · .bool)
  | .bool, V, x => G.anyMap ((List.range 2).filter fun k => variantName Ty.boolAlts k == V) fun hle k _ =>
    (G.lit (k == 0)).bind fun hl l => G.eq ((x.lift hle).lift hl) l
  | .adt i a, V, x => match L.find? (.adt i a) with
    | some (_, _) => G.anyMap ((List.range (TypeDecl.altsAt T i a).length).filter fun k =>
        variantName (TypeDecl.altsAt T i a) k == V) fun hle k _ => G.is (L.dtOf (.adt i a)) k (x.lift hle)
    | none => G.lit false
  | _, V, _ => G.lit (V == none)

def eventsHitT (L : Layout T) (v : ServiceV T) {t : TermTable} (S : List (Slot [L.sort v.event])) (hS : SlotsValid t S)
    (V : Option String) : Build t (TmIn · .bool) :=
  G.anyMap S fun hle sl hsl => (variantT L T v.event V ⟨sl.2.1.id, (hS sl hsl).2.1.le hle⟩).bind fun hl c =>
    G.and ⟨sl.1.id, (hS sl hsl).1.le (by le_chain)⟩ c

def shapeIsT (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) (e n : String) {t : TermTable}
    (x : TmIn t (L.sort pendingEntry)) : Build t (TmIn · .bool) :=
  match L.find? pendingEntry with
  | some (_, _) => G.anyMap ((List.range lf.shapes.length).filter fun k => match lf.shapes[k]? with
    | some sh => sh.external == e && sh.name == n
    | none => false) fun hle k _ => G.is (L.dtOf pendingEntry) k (x.lift hle)
  | none => G.lit false

def requestHitT (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) {t : TermTable} (news : List (PendingSlot L T))
    (hN : AllIn (SlotOf PendingSlot.slot) t news) (e n : String) : Build t (TmIn · .bool) :=
  G.anyMap news fun hle p hp =>
    (shapeIsT L lf e n ⟨p.entry.id, (hN p hp).2.2.1.le hle⟩).bind fun hl c =>
    G.and ⟨p.flag.id, (hN p hp).1.le (by le_chain)⟩ c

section
variable (L : Layout T) {v : ServiceV T} (g : BehaviorTarget)

def responseHitT {lf : LayoutFacts v} {k : StepKind v} {t : TermTable} (o : ProgressIn L v lf k t) :
    Build t (TmIn · .bool) :=
  match o.val, o.valid with
  | .command (i := i) c, h =>
    let x := v.commands.get i
    match g with
    | .accepted n => if n == x.name then .pure o.progress.reached else G.lit false
    | .rejected n V =>
      if n == x.name then
        o.answers.bind fun h1 an =>
        (variantT L T x.rejection V ⟨c.decided.rejection.id, h.decided.rejection.le h1⟩).bind fun h2 va =>
        G.and (an.lift h2) va
      else G.lit false
    | .invalidCallers .command n => if n == x.name then G.not ⟨c.callerOk.id, h.admit.callerOk⟩ else G.lit false
    | .invalidRules .command n r => if n == x.name then AdmitIn.invalidT ⟨c.toAdmitOut, h.admit⟩ r else G.lit false
    | _ => G.lit false
  | .query (i := i) q, h =>
    let x := v.queries.get i
    match g with
    | .resolved n => if n == x.name then .pure o.progress.admitted else G.lit false
    | .invalidCallers .query n => if n == x.name then G.not ⟨q.callerOk.id, h.admit.callerOk⟩ else G.lit false
    | .invalidRules .query n r => if n == x.name then AdmitIn.invalidT ⟨q.toAdmitOut, h.admit⟩ r else G.lit false
    | _ => G.lit false
  | .response _, _ | .event _, _ | .clock _, _ | .timer _, _ => G.lit false

variable {L} in
/-- The event slots of a step's end whose events are out lines: all but the first of an event line's step, which holds
the event its `wrap` makes, as `Input.shownEvents` drops it. -/
def StepOut.shown {lf : LayoutFacts v} {k : StepKind v} (out : StepOut L v lf k) (fo : FinishOut L v lf) :
    List (Slot [L.sort v.event]) :=
  match out with
  | .event _ => fo.events.drop 1
  | _ => fo.events

variable {L} in
theorem StepOut.shown_valid {lf : LayoutFacts v} {k : StepKind v} (out : StepOut L v lf k) {fo : FinishOut L v lf}
    {X : TermTable} (hf : fo.Valid X) : SlotsValid X (out.shown fo) := by
  cases out with
  | event => exact fun sl h => hf.events sl (List.mem_of_mem_drop h)
  | _ => exact hf.events

variable {L} in
def endHitT {lf : LayoutFacts v} {k : StepKind v} {t : TermTable} (o : ProgressIn L v lf k t)
    (hit : (fo : FinishOut L v lf) → fo.Valid t → Build t (TmIn · .bool)) : Build t (TmIn · .bool) :=
  match h : o.val.finish? with
  | some fo => (hit fo (StepOut.finish?_valid o.valid h)).bind fun h1 c => G.and (o.progress.reached.lift h1) c
  | none => G.lit false

def kindHitT {lf : LayoutFacts v} {k : StepKind v} {t : TermTable} (o : ProgressIn L v lf k t) :
    Build t (TmIn · .bool) :=
  match g with
  | .event V => endHitT o fun fo hf => eventsHitT L v (o.val.shown fo) (o.val.shown_valid hf) V
  | .request e n => endHitT o fun fo hf => requestHitT L lf fo.news hf.news e n
  | _ => responseHitT L g o

end

section
variable {M : SolverModel} {L : Layout T} {v : ServiceV T}
open TermTable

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
    (f : {u : TermTable} → t.Le u → (k : α) → k ∈ ks → Build u (TmIn · .bool))
    (hf : ∀ k (hk : k ∈ ks) {u : TermTable} (hle : t.Le u),
      (f hle k hk).Keeps fun X c => ∀ M, Q X M k → X.Holds M c.tm) :
    (G.anyMap ks f).Keeps fun X c => ∀ M, (∃ k ∈ ks, Q X M k) → X.Holds M c.tm := by
  intro X hX M ⟨k, hk, hq⟩
  have hle := (G.anyT (G.mapT TmIn.plain ks f).val.val (G.mapT TmIn.plain ks f).val.valid).le
  obtain ⟨x, hx, h⟩ := forall2_mem_left (G.mapT_keeps (R := fun k X c => ∀ M, Q X M k → X.Holds M c) ks f hf X
    (by le_chain)) k hk
  let r := (G.mapT TmIn.plain ks f).val
  exact (G.anyT_holds r.val r.valid X hX M).2 ⟨x, hx, h M hq⟩

open TermTable in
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
      · rw [TmIn.holds_at _ hX, Build.val_den, G.is_den, TmIn.den_lift,
          ← TmIn.den_at x (hle.trans ((G.is _ k (x.lift hle)).le.trans hX))]
        simpa [Val.toBool] using hq
      obtain ⟨d, n, hf', hra⟩ := (RelWith_adt L).1 hr
      rw [Ty.up_adt i a h y, Adt.toAlts_ofAlts] at hra
      obtain ⟨vals, hv⟩ := altIndex_rel 0 _ _ (Adt.toAlts y) hra
      refine hc M ⟨altIndex _ (Adt.toAlts y), List.mem_filter.2 ⟨List.mem_range.2 (altIndex_lt _ _), ?_⟩, ?_⟩
      · rw [← hV]; simp [variantOf]
      · simp [hv, Val.is, LayoutTypes.dtOf_eq hf']
  | .bool, x =>
    simp only [variantT]
    refine (G.anyMap_holds (Q := fun X M k => (X.den M x.id == .bool (k == 0)) = true) _ _
      fun k _ u hle X hX M hq => ?_).mono fun X _ hc M h y hr hV => ?_
    · rw [TmIn.holds_at _ hX, Build.val_den, Build.bind_den, G.eq_den, TmIn.den_lift, TmIn.den_lift, Build.val_den,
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
theorem AdmitIn.invalidT_holds {t : TermTable} (a : AdmitIn t) (r : String) :
    (a.invalidT r).Keeps fun X c =>
      ∀ M, (X.Holds M c.tm ↔ X.Holds M a.val.callerOk ∧ ∃ p ∈ a.val.rules, p.1 = r ∧ ¬ X.Holds M p.2) := by
  unfold AdmitIn.invalidT
  refine Build.Keeps.bind (brokenT_keeps _ _ _) fun _ b hb => ?_
  refine (G.and_holds _ _).mono fun X hX hc M => ?_
  rw [hc M, TmIn.tm_mk, hb X ((G.and _ _).le.trans hX) M]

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

theorem writes_det {ds : List (String × ExternalHandle)} {e : Ty} {x : (Requester T × RequestV T e) × Nat} {p q : Step.Pending T e}
    (hp : Step.Writes ds x p) (hq : Step.Writes ds x q) : p = q := by
  have := writes_unique (xs := [x]) (ps := [p]) (qs := [q]) ⟨hp, trivial⟩ ⟨hq, trivial⟩
  simpa using this

theorem entry_shape {lf : LayoutFacts v} {z : (Ty.dsl .fresh []).den lf.table × pendingEntry.den lf.table} {zv : Val}
    (hz : RelV (L.toLayoutTypes.bare (T := lf.table)) pendingEntry z.2 zv) :
    ∃ dP nP j sh fx vals, L.find? pendingEntry = some (dP, nP) ∧ lf.shapes[j]? = some sh ∧
      zv = .ctor dP j vals ∧ pendingOf lf.shapes z.1 (lf.entry z.2) = sh.pending z.1 fx := by
  obtain ⟨d, n, hf, hra⟩ := (lf.relV_entry _ _).1 hz
  obtain ⟨j, sh, fx, vals, hj, hzv, -, hpo⟩ := relAlts_pending (L := L) z.1 lf.shapes 0 (lf.entry z.2) zv hra
  exact ⟨d, n, j, sh, fx, vals, hf, hj, by simpa using hzv, hpo⟩

end

section
variable {L : Layout T} {v : ServiceV T} {X : TermTable} {M : SolverModel}
open TermTable

theorem finished_outcome {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished X M L lf fo s0 a r) (hno : ∀ f, r.outcome ≠ .halted (.fault f)) :
    r.outcome = .accepted := by
  rcases hf.ends with ⟨-, e, h⟩ | ⟨-, f, rfl⟩
  · rw [h.result]; rfl
  · exact absurd rfl (hno f)

theorem finished_events {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished X M L lf fo s0 a r) (hno : ∀ f, r.outcome ≠ .halted (.fault f)) :
    ∃ evs, r.events = a.events ++ evs ∧ EventsRel X M L fo.events evs := by
  rcases hf.ends with ⟨-, e, h⟩ | ⟨-, f, rfl⟩
  · exact ⟨e.events, by rw [h.result]; rfl, h.events⟩
  · exact absurd rfl (hno f)

theorem finished_out {lf : LayoutFacts v} {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v}
    {r : Stepped v} (hf : Finished X M L lf fo s0 a r) (hno : ∀ f, r.outcome ≠ .halted (.fault f)) :
    ∃ ps reqs, r.out = a.out ++ ps.map Step.Pending.line ∧ NewsRel X M L lf fo.news reqs a.state.nextId ∧
      Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) ps := by
  rcases hf.ends with ⟨-, e, h⟩ | ⟨-, f, rfl⟩
  · obtain ⟨reqs, hN, hW⟩ := h.news
    exact ⟨e.written, reqs, by rw [h.result]; rfl, hN, hW⟩
  · exact absurd rfl (hno f)

theorem rel_finished {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput lf n} {out : StepOut L v lf inp.kind} {s : State v} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    {fo : FinishOut L v lf} (hfo : out.finish? = some fo) (hre : out.Reached X M) : ∃ s0 a, a.events = [] ∧ a.out = [] ∧
      Finished X M L lf fo s0 a (step v s x) := by
  cases StepOut.ends hx hrel with
  | refused hn => exact absurd hre.1.1 hn
  | answered _ hn => exact absurd hre.1 hn
  | stopped _ hn => exact absurd hre hn
  | finished _ hfo' _ _ _ he ho hf => cases hfo.symm.trans hfo'; exact ⟨_, _, he, ho, hf⟩

/-- Only a step that reaches its finish writes events or sends requests. -/
theorem reached_of_output {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput lf n} {out : StepOut L v lf inp.kind} {s : State v} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    (hne : (step v s x).events ≠ [] ∨ (step v s x).out ≠ []) : ∃ fo, out.finish? = some fo ∧ out.Reached X M := by
  have hacc : (step v s x).outcome = .accepted := Classical.byContradiction fun hna =>
    have := Step.step_quiet hna
    hne.elim (absurd this.1) (absurd this.2)
  cases StepOut.ends hx hrel with
  | refused _ _ ho | answered _ _ _ ho => rw [hacc] at ho; cases ho
  | stopped _ _ _ ht => rw [hacc] at ht; cases ht
  | finished h hfo => exact ⟨_, hfo, h⟩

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
    {inp : SymInput lf n} {out : StepOut L v lf inp.kind} {s : State v} {x : Input v}
    (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x)) {fo : FinishOut L v lf}
    (hfo : out.finish? = some fo) {evs : List (v.event.den0 T)} (hE : EventsRel X M L fo.events evs) :
    EventsRel X M L (out.shown fo) (x.shownEvents evs) := by
  obtain ⟨⟨kd, slot⟩, b⟩ := inp
  cases kd with
  | event i =>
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

theorem eventsHitT_hits {S : List (Slot [L.sort v.event])} {t : TermTable} (hS : SlotsValid t S) (V : Option String) :
    (eventsHitT L v S hS V).Keeps fun X c => ∀ M (evs : List (v.event.den0 T)), EventsRel X M L S evs →
      ∀ ev ∈ evs, variantOf v.event ev = V → X.Holds M c.tm := by
  refine (G.anyMap_holds (Q := fun X M (sl : Slot [L.sort v.event]) => X.Holds M sl.1 ∧ ∃ h y,
      RelV (T := T) L v.event (Ty.up _ h y) (X.den M sl.2.1.id) ∧ variantOf v.event y = V) S _
    fun sl hsl u hle => ?_).mono fun X _ hc M evs hE ev hev hV => ?_
  · let C := variantT L T v.event V ⟨sl.2.1.id, (hS sl hsl).2.1.le hle⟩
    let F := G.and (t := C.tab) ⟨sl.1.id, (hS sl hsl).1.le (hle.trans C.le)⟩ C.val
    refine Build.keeps_bind ?_
    show F.Keeps _
    intro X hX M ⟨hf, h, y, hr, hV⟩
    exact ((G.and_holds _ _) X hX M).2 ⟨hf, variantT_hits v.event V _ X (F.le.trans hX) M h y hr hV⟩
  · obtain ⟨sv, hsv, h2⟩ := hE
    obtain ⟨sl, hsl, hf, z, hz, hr⟩ := slots_some hsv h2 _ (List.mem_map_of_mem hev)
    obtain ⟨f, a, ⟨⟩⟩ := sl
    simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
    exact hc M ⟨_, hsl, hf, v.event_isStructureFree, ev, hz ▸ hr, hV⟩

/-- The shape test holds of an entry made by a shape of the external and name. -/
theorem shapeIsT_hits {lf : LayoutFacts v} (e n : String) {t : TermTable} (x : TmIn t (L.sort pendingEntry)) :
    (shapeIsT L lf e n x).Keeps fun X c => ∀ M j sh dP nP vals, lf.shapes[j]? = some sh →
      sh.external = e → sh.name = n → L.find? pendingEntry = some (dP, nP) → X.den M x.id = .ctor dP j vals →
      X.Holds M c.tm := by
  unfold shapeIsT
  rcases hf : L.find? pendingEntry with _ | ⟨d0, n0⟩
  · exact fun X _ M _ _ _ _ _ _ _ _ hf' => by cases hf'
  · simp only
    refine (G.anyMap_holds (Q := fun X M k => (X.den M x.id).is (L.dtOf pendingEntry) k = true) _ _
      fun k _ u hle X hX M hq => ?_).mono fun X _ hc M j sh dP nP vals hj he hn hf' hv => ?_
    · have e := G.is_den (d := L.dtOf pendingEntry) (k := k) (x.lift hle) M
      have hux : u.Le X := (Build.le _).trans hX
      rw [TmIn.holds_at _ hX, Build.val_den, e]
      simp only [TmIn.den, TmIn.lift, toBool_bool]
      rw [TermTable.den_le hle M x.id_lt]
      rw [TermTable.den_le (by le_chain) M x.id_lt] at hq
      exact hq
    · cases hf'
      have hlt := (List.getElem?_eq_some_iff.1 hj).1
      refine hc M ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hlt, by simp [hj, he, hn]⟩, ?_⟩
      simp [hv, Val.is, LayoutTypes.dtOf_eq hf]

theorem requestHitT_hits {lf : LayoutFacts v} {news : List (PendingSlot L T)} {t : TermTable}
    (hN : AllIn (SlotOf PendingSlot.slot) t news) (e n : String) :
    (requestHitT L lf news hN e n).Keeps fun X c => ∀ M reqs n0 (ps : List (Step.Pending T v.event)),
      NewsRel X M L lf news reqs n0 → Forall2 (Step.Writes v.declared) (reqs.zipIdx n0) ps →
      ∀ p ∈ ps, p.external = e → p.request.name = n → X.Holds M c.tm := by
  refine (G.anyMap_holds (Q := fun X M (s : PendingSlot L T) =>
      X.Holds M s.flag ∧ ∃ j sh dP nP vals, lf.shapes[j]? = some sh ∧ sh.external = e ∧ sh.name = n ∧
        L.find? pendingEntry = some (dP, nP) ∧ X.den M s.entry.id = .ctor dP j vals) _ _
    fun s hs u hle => ?_).mono fun X _ hc M reqs n0 ps hNr hW p hpm he hn => ?_
  · let C := shapeIsT L lf e n ⟨s.entry.id, (hN s hs).2.2.1.le hle⟩
    let F := G.and (t := C.tab) ⟨s.flag.id, (hN s hs).1.le (hle.trans C.le)⟩ C.val
    refine Build.keeps_bind ?_
    show F.Keeps _
    intro X hX M ⟨hf, j, sh, dP, nP, vals, hj, he, hn, hfP, hv⟩
    exact ((G.and_holds _ _) X hX M).2 ⟨hf, shapeIsT_hits e n _ X (F.le.trans hX) M j sh dP nP vals hj he hn hfP hv⟩
  obtain ⟨sv, zs, hS, -, h2, xs, hp, hq⟩ := hNr
  obtain ⟨x, hx, hwx⟩ := forall2_mem_right hW p hpm
  obtain ⟨z, hz, hxz⟩ := forall2_mem_left hq x (hp.mem_iff.2 hx)
  have hpz := writes_det hwx hxz.2
  obtain ⟨_, hsl, hf, zk, zv, hvs, -, hzv⟩ := slots_some hS h2 z hz
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hsl
  simp only [PendingSlot.slot, SlotItems.dens, List.cons.injEq, and_true] at hvs
  obtain ⟨-, rfl⟩ := hvs
  obtain ⟨dP, nP, j, sh, fx, vals, hfP, hj, hzv', hpo⟩ := entry_shape (lf := lf) hzv
  rw [hpo] at hpz
  subst hpz
  simp only [PendingShape.pending] at he hn
  exact hc M ⟨s, hs, hf, j, sh, dP, nP, vals, hj, he, hn, hfP, hzv'⟩

/-- What makes the response test `responseHitT` builds hold: the step's request was admitted and its response is of
the target's class. -/
def ResponseHit (X : TermTable) (M : SolverModel) (L : Layout T) (g : BehaviorTarget) {lf : LayoutFacts v} :
    {k : StepKind v} → StepOut L v lf k → Prop
  | .command i, out@(.command o) =>
    let x := v.commands.get i
    match g with
    | .accepted c => c = x.name ∧ out.Reached X M
    | .rejected c V => c = x.name ∧ (out.Admitted X M ∧ ¬ out.Decided X M) ∧
        ∃ h y, RelV (T := T) L x.rejection (Ty.up _ h y) (X.den M o.decided.rejection.id) ∧ variantOf x.rejection y = V
    | .invalidCallers .command c => c = x.name ∧ ¬ X.Holds M o.callerOk
    | .invalidRules .command c r => c = x.name ∧ X.Holds M o.callerOk ∧ ∃ p ∈ o.rules, p.1 = r ∧ ¬ X.Holds M p.2
    | _ => False
  | .query i, out@(.query o) =>
    let q := v.queries.get i
    match g with
    | .resolved c => c = q.name ∧ out.Admitted X M
    | .invalidCallers .query c => c = q.name ∧ ¬ X.Holds M o.callerOk
    | .invalidRules .query c r => c = q.name ∧ X.Holds M o.callerOk ∧ ∃ p ∈ o.rules, p.1 = r ∧ ¬ X.Holds M p.2
    | _ => False
  | _, _ => False

theorem responseHitT_hits (g : BehaviorTarget) {lf : LayoutFacts v} {k : StepKind v}
    {t : TermTable} (out : ProgressIn L v lf k t) :
    (responseHitT L g out).Keeps fun X c => ∀ M, ResponseHit X M L g out.val → X.Holds M c.tm := by
  have hff : ∀ {Q : TermTable → SolverModel → Prop}, (∀ X M, ¬ Q X M) →
      (G.lit (t := t) false).Keeps fun X c => ∀ M, Q X M → X.Holds M c.tm := fun hQ X _ M hq => (hQ X M hq).elim
  cases k with
  | command i =>
    obtain ⟨⟨out, ho⟩, r⟩ := out
    cases out with
    | command o =>
      cases g with
      | accepted c =>
        show Build.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
        by_cases hne : (c == (v.commands.get i).name) = true
        · rw [ite_eq_left hne]
          exact fun X hX M h => (r.reached_iff X hX M).2 h.2
        · rw [ite_eq_right hne]
          refine hff ?_; intro X M h; exact hne (by simp [h.1])
      | rejected c V =>
        show Build.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
        by_cases hne : (c == (v.commands.get i).name) = true
        · rw [ite_eq_left hne]
          refine Build.Keeps.bind (ProgressIn.answers_keeps _) fun h1 an han => ?_
          refine Build.Keeps.bind (variantT_hits _ V _) fun h2 va hva => ?_
          refine (G.and_holds _ _).mono fun X hX hc M ⟨_, hans, h, y, hy, hV⟩ => ?_
          have x2 := (G.and _ _).le.trans hX
          exact (hc M).2 ⟨(han X (h2.trans x2) M).2 hans, hva X x2 M h y hy hV⟩
        · rw [ite_eq_right hne]
          refine hff ?_; intro X M h; exact hne (by simp [h.1])
      | invalidCallers k c =>
        cases k with
        | command =>
          show Build.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
          by_cases hne : (c == (v.commands.get i).name) = true
          · rw [ite_eq_left hne]
            exact (G.not_holds _).mono fun X _ hc M h => (hc M).2 h.2
          · rw [ite_eq_right hne]
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | query => refine hff ?_; intro X M h; exact h
      | invalidRules k c r =>
        cases k with
        | command =>
          show Build.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
          by_cases hne : (c == (v.commands.get i).name) = true
          · rw [ite_eq_left hne]
            exact (AdmitIn.invalidT_holds _ r).mono fun X _ hc M h => (hc M).2 h.2
          · rw [ite_eq_right hne]
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | query => refine hff ?_; intro X M h; exact h
      | resolved _ | event _ | request _ _ => refine hff ?_; intro X M h; exact h
  | query i =>
    obtain ⟨⟨out, ho⟩, r⟩ := out
    cases out with
    | query o =>
      cases g with
      | resolved c =>
        show Build.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
        by_cases hne : (c == (v.queries.get i).name) = true
        · rw [ite_eq_left hne]
          exact fun X hX M h => (r.admitted_iff X hX M).2 h.2
        · rw [ite_eq_right hne]
          refine hff ?_; intro X M h; exact hne (by simp [h.1])
      | invalidCallers k c =>
        cases k with
        | query =>
          show Build.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
          by_cases hne : (c == (v.queries.get i).name) = true
          · rw [ite_eq_left hne]
            exact (G.not_holds _).mono fun X _ hc M h => (hc M).2 h.2
          · rw [ite_eq_right hne]
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | command => refine hff ?_; intro X M h; exact h
      | invalidRules k c r =>
        cases k with
        | query =>
          show Build.Keeps (t := t) (F := (TmIn · .bool)) (ite _ _ _) _
          by_cases hne : (c == (v.queries.get i).name) = true
          · rw [ite_eq_left hne]
            exact (AdmitIn.invalidT_holds _ r).mono fun X _ hc M h => (hc M).2 h.2
          · rw [ite_eq_right hne]
            refine hff ?_; intro X M h; exact hne (by simp [h.1])
        | command => refine hff ?_; intro X M h; exact h
      | accepted _ | rejected _ _ | event _ | request _ _ => refine hff ?_; intro X M h; exact h
  | response => obtain ⟨⟨out, -⟩, -⟩ := out; cases out; refine hff ?_; intro X M h; exact h
  | event => obtain ⟨⟨out, -⟩, -⟩ := out; cases out; refine hff ?_; intro X M h; exact h
  | clock => obtain ⟨⟨out, -⟩, -⟩ := out; cases out; refine hff ?_; intro X M h; exact h
  | timer => obtain ⟨⟨out, -⟩, -⟩ := out; cases out; refine hff ?_; intro X M h; exact h

/-- The class of a refusal names the check that failed. -/
theorem AdmitOut.invalid_hits {o : AdmitOut} {w : Inadmissible} (h : o.invalid X M = some w) :
    match w with
    | .callers => ¬ X.Holds M o.callerOk
    | .rules ns => X.Holds M o.callerOk ∧ ∀ r ∈ ns, ∃ p ∈ o.rules, p.1 = r ∧ ¬ X.Holds M p.2 := by
  unfold AdmitOut.invalid at h
  split at h
  · rename_i hcall
    split at h
    · cases h
    · rename_i hb
      cases h
      refine ⟨hcall, fun r hr => ?_⟩
      obtain ⟨p, hp, hn, hpr⟩ := mem_brokenIn (X := X) (M := M) (by rw [hb]; exact hr)
      exact ⟨p, hp, hpr, hn⟩
  · rename_i hcall; cases h; exact hcall

/-- A step that hits a response target makes the response test's condition hold. -/
theorem responseHit_of {lf : LayoutFacts v} [Runnable v] {g : BehaviorTarget} {n : Nat}
    {hc : v.caller.isStructureFree T = true} {inp : SymInput lf n} {out : StepOut L v lf inp.kind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel X M L lf s x (step v s x))
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) (hhit : ResponseHits v g x (step v s x)) :
    ResponseHit X M L g out := by
  obtain ⟨g, hg, rfl⟩ := hhit
  have hends := StepOut.ends hx hrel
  obtain ⟨⟨kd, slot⟩, b⟩ := inp
  cases kd with
  | command i =>
    obtain ⟨_, _, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      cases hends with
      | refused _ _ ho hw =>
        rw [ho] at hg
        have := AdmitOut.invalid_hits hw
        cases ‹Inadmissible› with
        | callers => obtain rfl := List.mem_singleton.1 hg; exact ⟨rfl, this⟩
        | rules => obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg; exact ⟨rfl, this.1, this.2 r hr⟩
      | answered ha hn _ ho hans _ hr =>
        cases hans
        rw [ho] at hg
        obtain rfl := List.mem_singleton.1 hg
        exact ⟨rfl, ⟨ha, hn⟩, _, _, hr, rfl⟩
      | stopped _ _ _ ht =>
        generalize (step v s _).outcome = oc at hg ht
        rcases oc with _ | _ | _ | _ | _ <;> first | (cases ht; done) | cases hg
      | finished hre _ _ _ _ _ _ hf =>
        rw [finished_outcome hf hno] at hg
        obtain rfl := List.mem_singleton.1 hg
        exact ⟨rfl, hre⟩
  | query i =>
    obtain ⟨_, _, rfl, -, -⟩ := decode_query hx
    cases out with
    | query o =>
      cases hends with
      | refused _ _ ho hw =>
        rw [ho] at hg
        have := AdmitOut.invalid_hits hw
        cases ‹Inadmissible› with
        | callers => obtain rfl := List.mem_singleton.1 hg; exact ⟨rfl, this⟩
        | rules => obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg; exact ⟨rfl, this.1, this.2 r hr⟩
      | answered ha _ _ ho hans =>
        cases hans
        rw [ho] at hg
        obtain rfl := List.mem_singleton.1 hg
        exact ⟨rfl, ha⟩
      | stopped hd => exact hd.2.elim
      | finished hre => exact hre.1.2.elim
  | response => obtain ⟨-, _, _, rfl, -, -⟩ := decode_response hx; cases hg
  | event => obtain ⟨_, rfl, -⟩ := decode_event hx; cases hg
  | clock => obtain ⟨_, rfl, -⟩ := decode_clock hx; cases hg
  | timer => obtain ⟨_, rfl, -⟩ := decode_timer hx; cases hg

theorem kindHitT_hits [Runnable v] (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat}
    {inp : SymInput lf n} {t : TermTable} (out : ProgressIn L v lf inp.kind t) :
    (kindHitT L g out).Keeps fun X c => ∀ hc M s x, inp.decode M L hc = some x →
      out.val.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
      Hits v g x (step v s x) → X.Holds M c.tm := by
  have hnone : out.val.finish? = none → (G.lit (t := t) false).Keeps fun X c => ∀ hc M s x,
      inp.decode M L hc = some x → out.val.Rel X M L lf s x (step v s x) →
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) → ((step v s x).events ≠ [] ∨ (step v s x).out ≠ []) →
      X.Holds M c.tm := fun hfo X _ _ M s x hx hrel hno hne => by
    obtain ⟨fo, hfo', -⟩ := reached_of_output hx hrel hne
    rw [hfo] at hfo'; cases hfo'
  cases g with
  | event V =>
    simp only [kindHitT, endHitT]
    split
    next fo hfo =>
      refine Build.Keeps.bind (eventsHitT_hits _ _) fun h2 c hch => ?_
      intro X hX _ M s x hx hrel hno hhit
      have lH := (G.and _ _).le.trans hX
      obtain ⟨ev, hev, rfl⟩ := hits_event.1 hhit
      obtain ⟨fo', hfo', hre'⟩ := reached_of_output hx hrel (.inl (List.ne_nil_of_mem (x.shownEvents_sub hev)))
      rw [hfo] at hfo'; cases hfo'
      obtain ⟨s0, a, hae, -, hf⟩ := rel_finished hx hrel hfo hre'
      obtain ⟨evs, hevs, hE⟩ := finished_events hf hno
      rw [hevs, hae, List.nil_append] at hev
      exact ((G.and_holds _ _) X hX M).2 ⟨(out.progress.reached_iff X (by le_chain) M).2 hre',
        hch X lH M _ (shown_rel hx hrel hfo hE) ev hev rfl⟩
    next hfo =>
      refine (hnone hfo).mono fun X _ hc _ M s x hx hrel hno hhit => ?_
      obtain ⟨ev, hev, rfl⟩ := hits_event.1 hhit
      exact hc _ M s x hx hrel hno (.inl (List.ne_nil_of_mem (x.shownEvents_sub hev)))
  | request e n =>
    simp only [kindHitT, endHitT]
    split
    next fo hfo =>
      refine Build.Keeps.bind (requestHitT_hits _ e n) fun h2 c hch => ?_
      intro X hX _ M s x hx hrel hno hhit
      have lH := (G.and _ _).le.trans hX
      obtain ⟨o, ho', he, hn⟩ := hits_request.1 hhit
      obtain ⟨fo', hfo', hre'⟩ := reached_of_output hx hrel (.inr (List.ne_nil_of_mem ho'))
      rw [hfo] at hfo'; cases hfo'
      obtain ⟨s0, a, -, hao, hf⟩ := rel_finished hx hrel hfo hre'
      obtain ⟨ps, reqs, hout, hN, hW⟩ := finished_out hf hno
      rw [hout, hao, List.nil_append] at ho'
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 ho'
      exact ((G.and_holds _ _) X hX M).2 ⟨(out.progress.reached_iff X (by le_chain) M).2 hre',
        hch X lH M reqs _ ps hN hW p hpm he hn⟩
    next hfo =>
      refine (hnone hfo).mono fun X _ hc _ M s x hx hrel hno hhit => ?_
      obtain ⟨o, ho', -, -⟩ := hits_request.1 hhit
      exact hc _ M s x hx hrel hno (.inr (List.ne_nil_of_mem ho'))
  | accepted _ | rejected _ _ | invalidCallers _ _ | invalidRules _ _ _ | resolved _ =>
    simp only [kindHitT]
    exact (responseHitT_hits _ out).mono fun X _ hc _ M s x hx hrel hno hhit =>
      hc M (responseHit_of hx hrel hno ((hits_response (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hhit))

end

end Tazuna.Smt
