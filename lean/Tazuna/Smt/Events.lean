import Tazuna.Semantics.ReactAll
import Tazuna.Semantics.Checked
import Tazuna.Smt.Reactions
import Tazuna.Smt.EventMachines
import Tazuna.Smt.Admit

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure EventsOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  data : Tm (L.sort v.data)
  tables : PerMachine (fun m => Tm (L.sort m.table)) v.machines
  nextId : Tm .int
  news : List (PendingSlot L T)
  owns : List (OwnSlot L v.event)
  queued : Tm .int
  events : List (Slot [L.sort v.event])

/-- Every term of the events' output is in `X`. -/
def EventsOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : EventsOut L v lf) : Prop :=
  o.data.Valid X ∧ (∀ p ∈ o.tables.toSigma, p.2.Valid X) ∧ o.nextId.Valid X ∧
    SlotsValid X (o.news.map PendingSlot.slot) ∧ SlotsValid X (o.owns.map OwnSlot.slot) ∧ o.queued.Valid X ∧
    SlotsValid X o.events

theorem EventsOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {X X' : TermTable}
    {o : EventsOut L v lf} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨h.1.le hle, fun p hp => (h.2.1 p hp).le hle, h.2.2.1.le hle, h.2.2.2.1.le hle, h.2.2.2.2.1.le hle,
    h.2.2.2.2.2.1.le hle, h.2.2.2.2.2.2.le hle⟩

/-- The events' output whose terms are in `u`: the plain record with one proof. -/
structure EventsIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (u : TermTable) where
  val : EventsOut L v lf
  valid : val.Valid u

section
variable (L : Layout) {P : List (AnySite T)}

def encodeEvents (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data) (now : Tm .int) :
    List (Slot [L.sort v.event]) → (data : Tm (L.sort v.data)) → (xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines) → (n q : Tm .int) →
    B (EventsOut L v lf × Tm .bool)
  | [], data, xs, n, q => do pure (⟨data, xs, n, [], [], q, []⟩, ← tt)
  | (f, ev, ()) :: S, data, xs, n, q => do
    let rc := Code.ofSorted (Ty.applyContext v.data) (← applyContextT L senv.applyContext data now)
    let (r', ca) ← apply.call (rc, Code.ofSorted v.event ev senv.tys.event, ())
    let rt := Code.sorted v.data r' senv.tys.data
    let (outs, cm) ← encodeMachines L senv.tys.data senv.tys.event v.machines senv.machines xs rt now ev
    let (news, nT, oS, qT) ← encodeStarts L lf senv.owners senv.toStepEnv v.machines senv.machines (outs.map (·.starts)) n q
    let (rnews, nR, rown, qR, cr) ← encodeReactions L lf senv.owners senv.toStepEnv senv.tys.event v.reactions senv.code.reactions
      senv.reactions rt now ev nT qT
    let (o, c) ← encodeEvents v lf senv apply now S (← B.ite f rt data)
      (← PerMachine.zipWithM (fun a x => B.ite f a x) (outs.map (·.table)) xs) (← B.ite f nR n) (← B.ite f qR q)
    pure (⟨o.data, o.tables, o.nextId, (← gatePending f (news ++ rnews)) ++ o.news, (← gateOwns f (oS ++ rown)) ++ o.owns,
      o.queued, (f, ev, ()) :: o.events⟩, ← B.andT (← B.ite f (← B.andT ca (← B.andT cm cr)) (← tt)) c)

/-- What a step makes of its events, slot by slot from the data, tables, next id and queue before them
(`encodeEvents`). -/
abbrev EventsFn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) : Type :=
  Tm .int → List (Slot [L.sort v.event]) → Tm (L.sort v.data) → PerMachine (fun m => Tm (L.sort m.table)) v.machines →
    Tm .int → Tm .int → B (EventsOut L v lf × Tm .bool)

/-- A request's `on_response` at the captured environment `σ` and the answer `ans`: the events it returns as slots,
its environment's fitting condition, and its application's. -/
def encodeOnResponse {e t : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e]) (d : SiteDef T L Γ [t] (.list e))
    (σ : Codes L Γ) (ans : Code L t) : B (List (Slot [L.sort e]) × Tm .bool × Tm .bool) := do
  let o ← d.callOpen σ (ans, ())
  pure (← knownSlots (L.dtOf (.list e)) EL.dt EL.n [L.sort e] o.1, o.2.1, o.2.2)

end

section
variable {L : Layout} {M : SolverModel} {e : Ty} {X : TermTable} {ss : List SmtSort} {st : TermTable}
open TermTable

/-- A request's `on_response` call: its environment condition is exact for the closure's fitting at the environment;
where that holds, its application condition for the closure's at the answer; where both hold, the slots hold the
events the closure returns. -/
theorem encodeOnResponse_made {t : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e])
    (site : StructureFreeSite T Γ (Ty.fn [t] (.list e))) {d : SiteDef T L Γ [t] (.list e)} {X0 : TermTable}
    (hd : d.Ok X0 site) (he : e.isStructureFree T = true) (ht : t.isStructureFree T = true) {σ : Codes L Γ}
    {ac : Code L t} (hX : X0.Le st) (hσ : Codes.Valid st Γ σ) (hac : Code.Valid st t ac) :
    Made st (encodeOnResponse L EL d σ ac st) fun X r => SlotsValid X r.1 ∧ r.2.1.Valid X ∧ r.2.2.Valid X ∧
      ∀ M env (a : t.den0 T), Rels (T := T) M L st Γ (Ty.up _ site.hΓ env) σ →
        Smt.Rel (T := T) M L st t (Ty.up _ ht a) ac →
        (X.Holds M r.2.1 ↔ ((site.fn env).fits L.count).1) ∧
        (X.Holds M r.2.1 → (X.Holds M r.2.2 ↔ (site.fn env).appFits L.count ⟨a, ()⟩)) ∧
        (X.Holds M r.2.1 → X.Holds M r.2.2 →
          ∃ sv, SlotsDen X M r.1 sv ∧ Holds2 (EBag (T := T) L e) (((site.fn env).fn ⟨a, ()⟩).map (Ty.up _ he)) sv) := by
  simp only [encodeOnResponse]
  refine Made.bind' (SiteDef.callOpen_exact hd hX hσ (cs := (ac, ())) ⟨hac, trivial⟩) fun o st1 h1 ho => ?_
  have hlv : Tm.Valid st1 (s := L.sort (.list e)) o.1 := (ho _ (Le.refl _)).1.sorted (Code.sorted?_eq (h := rfl))
  refine Made.bind' (knownSlots_made hlv) fun LS st2 h2 hLS => Made.pure' fun X hX => ?_
  have hoX := ho X (h2.trans hX)
  refine ⟨(hLS X hX).1, hoX.2.1, hoX.2.2.1, fun M env a hσr hacr => ?_⟩
  have hta : (Ty.tuple [t]).isStructureFree T = true := by simp [ht]
  have hle : (Ty.list e).isStructureFree T = true := by simp [he]
  obtain ⟨c1, c2, c3⟩ := hoX.2.2.2 M env hσr _ (rels1 ht hta hacr)
  refine ⟨c1, c2, fun h1 h2 => ?_⟩
  have hevs := c3 h1 h2
  have e0 : (site.fn env).eval = Ty.up _ (site.fn env).ht (site.fn env).fn := by unfold Fun.fn; rw [Ty.up_down]
  erw [e0, Ty.up_fn _ _ _ hta hle] at hevs
  obtain ⟨sv, hv, hn, hw, hh⟩ := list_view hevs EL.h
  erw [Ty.up_list _ _ he] at hh
  obtain ⟨sv', hS, hocc⟩ := (hLS X hX).2 M sv hv hn hw
  exact ⟨sv', hS, by unfold Holds2; rw [hocc]; exact hh⟩

/-- `S'` is `S` with each flag also requiring `f`. -/
abbrev Gated (X : TermTable) (f : Tm .bool) (S S' : List (Slot ss)) : Prop :=
  Forall2 (fun sl sl' => sl'.2 = sl.2 ∧ ∀ M, X.den M sl'.1.id = .bool ((X.den M f.id).toBool && (X.den M sl.1.id).toBool))
    S S'

theorem gate_true {f : Tm .bool} (hf : X.den M f.id = .bool true) : {S S' : List (Slot ss)} → Gated X f S S' →
    {sv : List (Bool × List Val)} → SlotsDen X M S sv → SlotsDen X M S' sv
  | [], [], _, [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨hx, hg⟩, hS⟩, (_, _) :: _, ⟨hgb, hxs, hS'⟩ =>
    ⟨by rw [hg M, hf, hgb]; rfl, by rw [hx]; exact hxs, gate_true hf hS hS'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem gate_false {f : Tm .bool} (hf : X.den M f.id = .bool false) : {S S' : List (Slot ss)} → Gated X f S S' →
    SlotsDen X M S' (S.map fun sl => (false, sl.2.dens X M))
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨hx, hg⟩, hS⟩ => ⟨by rw [hg M, hf]; rfl, by rw [hx], gate_false hf hS⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem occupied_false {α : Type} (g : α → List Val) (S : List α) : occupied (S.map fun a => (false, g a)) = [] := by
  induction S <;> simp [occupied]

theorem gatePending_made {f : Tm .bool} (hf : f.Valid st) {S : List (PendingSlot L T)}
    (hS : SlotsValid st (S.map PendingSlot.slot)) :
    Made st (gatePending f S st) fun X S' => SlotsValid X (S'.map PendingSlot.slot) ∧
      Gated X f (S.map PendingSlot.slot) (S'.map PendingSlot.slot) := by
  unfold gatePending
  refine (Made.mapM (R := fun s X s' => (s'.slot.1.Valid X ∧ s'.slot.2.Valid X) ∧ s'.slot.2 = s.slot.2 ∧ ∀ M,
      X.den M s'.slot.1.id = .bool ((X.den M f.id).toBool && (X.den M s.slot.1.id).toBool)) S
    fun s hs st' h' => ?_).mono fun X S' _ h => by
      have h2 := forall2_map2 (r' := fun sl sl' : Slot _ => (sl'.1.Valid X ∧ sl'.2.Valid X) ∧ sl'.2 = sl.2 ∧ ∀ M,
        X.den M sl'.1.id = .bool ((X.den M f.id).toBool && (X.den M sl.1.id).toBool))
        (f := PendingSlot.slot) (g := PendingSlot.slot) (fun _ _ h => h) h
      exact ⟨slotsValid_of_forall2 (fun _ _ h => h.1) h2, forall2_imp (fun _ _ h => h.2) h2⟩
  have hv := hS _ (List.mem_map_of_mem hs)
  exact Made.bind' (B.and_made (hf.le h') (hv.1.le h')) fun g st1 h1 hg => Made.pure' fun X hX =>
    ⟨⟨(hg X hX).1, hv.2.le (h'.trans (h1.trans hX))⟩, rfl, (hg X hX).2⟩

theorem gateOwns_made {f : Tm .bool} (hf : f.Valid st) {S : List (OwnSlot L e)}
    (hS : SlotsValid st (S.map OwnSlot.slot)) :
    Made st (gateOwns f S st) fun X S' => SlotsValid X (S'.map OwnSlot.slot) ∧
      Gated X f (S.map OwnSlot.slot) (S'.map OwnSlot.slot) := by
  unfold gateOwns
  refine (Made.mapM (R := fun s X s' => (s'.slot.1.Valid X ∧ s'.slot.2.Valid X) ∧ s'.slot.2 = s.slot.2 ∧ ∀ M,
      X.den M s'.slot.1.id = .bool ((X.den M f.id).toBool && (X.den M s.slot.1.id).toBool)) S
    fun s hs st' h' => ?_).mono fun X S' _ h => by
      have h2 := forall2_map2 (r' := fun sl sl' : Slot _ => (sl'.1.Valid X ∧ sl'.2.Valid X) ∧ sl'.2 = sl.2 ∧ ∀ M,
        X.den M sl'.1.id = .bool ((X.den M f.id).toBool && (X.den M sl.1.id).toBool))
        (f := OwnSlot.slot) (g := OwnSlot.slot) (fun _ _ h => h) h
      exact ⟨slotsValid_of_forall2 (fun _ _ h => h.1) h2, forall2_imp (fun _ _ h => h.2) h2⟩
  have hv := hS _ (List.mem_map_of_mem hs)
  exact Made.bind' (B.and_made (hf.le h') (hv.1.le h')) fun g st1 h1 hg => Made.pure' fun X hX =>
    ⟨⟨(hg X hX).1, hv.2.le (h'.trans (h1.trans hX))⟩, rfl, (hg X hX).2⟩

theorem newsRel_gate {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} {f : Tm .bool}
    (hf : X.den M f.id = .bool true) {S S' : List (PendingSlot L T)}
    (hg : Gated X f (S.map PendingSlot.slot) (S'.map PendingSlot.slot))
    {reqs : List (Requester T × RequestV T v.event)} {n0 : Nat}
    (h : NewsRel X M L lf ds S reqs n0) : NewsRel X M L lf ds S' reqs n0 := by
  obtain ⟨sv, zs, hS, hw, hh, xs, hp, hq⟩ := h
  exact ⟨sv, zs, gate_true hf hg hS, hw, hh, xs, hp, hq⟩

theorem newsRel_gate_false {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))}
    {f : Tm .bool} (hf : X.den M f.id = .bool false) {S S' : List (PendingSlot L T)}
    (hg : Gated X f (S.map PendingSlot.slot) (S'.map PendingSlot.slot)) (n0 : Nat) :
    NewsRel X M L lf ds S' [] n0 := by
  refine ⟨_, [], gate_false hf hg, ?_, by rw [Holds2, occupied_false]; trivial, [], by simp, trivial⟩
  intro p hp
  obtain ⟨sl, -, rfl⟩ := List.mem_map.1 hp
  exact SlotItems.length_dens X M _

theorem ownRel_gate {f : Tm .bool} (hf : X.den M f.id = .bool true) {S S' : List (OwnSlot L e)}
    (hg : Gated X f (S.map OwnSlot.slot) (S'.map OwnSlot.slot)) {os : List (OwnRequestV T e)}
    {q0 : Nat} (h : OwnRel X M L S os q0) : OwnRel X M L S' os q0 := by
  obtain ⟨sv, zs, hS, hw, hh, hp⟩ := h
  exact ⟨sv, zs, gate_true hf hg hS, hw, hh, hp⟩

theorem ownRel_gate_false {f : Tm .bool} (hf : X.den M f.id = .bool false) {S S' : List (OwnSlot L e)}
    (hg : Gated X f (S.map OwnSlot.slot) (S'.map OwnSlot.slot)) (q0 : Nat) :
    OwnRel X M L S' ([] : List (OwnRequestV T e)) q0 := by
  refine ⟨_, [], gate_false hf hg, ?_, by rw [Holds2, occupied_false]; trivial, by simp⟩
  intro p hp
  obtain ⟨sl, -, rfl⟩ := List.mem_map.1 hp
  exact SlotItems.length_dens X M _

/-- Each table the one of `as` where `f` holds and of `xs` where not. -/
theorem pickTables_made {v : ServiceV T} {f : Tm .bool} :
    (ms : List (MachineV T v.data v.event)) → (as xs : PerMachine (fun m => Tm (L.sort m.table)) ms) →
    {st : TermTable} → f.Valid st → (∀ p ∈ as.toSigma, p.2.Valid st) → (∀ p ∈ xs.toSigma, p.2.Valid st) →
    Made st (PerMachine.zipWithM (fun a x => B.ite f a x) as xs st) fun X ys => (∀ p ∈ ys.toSigma, p.2.Valid X) ∧
      ∀ M b, X.den M f.id = .bool b → ∀ sms, MachinesRel X M L ms (if b then as else xs) sms →
        MachinesRel X M L ms ys sms
  | [], .nil, .nil, _, _, _, _ => by
    simp only [PerMachine.zipWithM]
    exact Made.pure' fun X hX => ⟨by simp, fun M b _ sms _ => by cases sms; trivial⟩
  | m :: ms, .cons a as, .cons x xs, st, hf, ha, hx => by
    simp only [PerMachine.zipWithM]
    have ha0 := ha ⟨m, a⟩ (by simp)
    have hx0 := hx ⟨m, x⟩ (by simp)
    refine Made.bind' (B.ite_made hf ha0 hx0) fun y st1 h1 hy => ?_
    refine Made.bind' (pickTables_made ms as xs (hf.le h1) (fun p hp => (ha p (by simp [hp])).le h1)
      (fun p hp => (hx p (by simp [hp])).le h1)) fun ys st2 h2 hys => Made.pure' fun X hX => ?_
    refine ⟨by simpa using ⟨(hy X (h2.trans hX)).1, (hys X hX).1⟩, fun M b hb sms h => ?_⟩
    cases sms with
    | cons insts sms =>
    have h' : (∃ tbl, RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl)
        (X.den M (if b then a else x).id) ∧ insts = instancesIn m tbl) ∧
        MachinesRel X M L ms (if b then as else xs) sms := by
      cases b <;> exact h
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := h'
    have hd : X.den M y.id = X.den M (if b then a else x).id := by
      rw [(hy X (h2.trans hX)).2 M, hb]; cases b <;> rfl
    exact ⟨⟨tbl, hd ▸ htbl, hsm⟩, (hys X hX).2 M b hb sms hrest⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

def eventsFit (S : Ty → Nat) : State v → List (v.event.den0 T) → Prop
  | _, [] => True
  | s, ev :: evs =>
    (v.apply.appFits S (.inl (s.data, s.now, ()), ev, ()) ∧
      (∀ sm ∈ s.machines.toSigma, machineFits S sm (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) s.now ev) ∧
      ∀ x ∈ v.reactions, (x.react.fits S).1 ∧
        x.react.appFits S (.inl (v.apply.fn (.inl (s.data, s.now, ()), ev, ()), s.now, ()), ev, ())) ∧
    eventsFit S (Step.react s ev).1 evs

open TermTable in
/-- The events' slots in order: the condition is exact for each occupied slot's event fitting at the state its
predecessors reached; where it holds, the data, tables, next id, new pending entries, queue and own requests are those
of reacting to the events in turn. -/
theorem encodeEvents_made {P : List (AnySite T)} (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} {X0 : TermTable}
    (hap : apply.Ok X0 v.apply.toClosure) {now : Tm .int} :
    (S : List (Slot [L.sort v.event])) → {st : TermTable} → X0.Le st → senv.tab.Le st → SlotsValid st S →
    now.Valid st → {data : Tm (L.sort v.data)} → data.Valid st →
    {xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines} → (∀ p ∈ xs.toSigma, p.2.Valid st) →
    {n q : Tm .int} → n.Valid st → q.Valid st →
    Made st (encodeEvents L v lf senv apply now S data xs n q st) fun X r =>
      r.1.events = S ∧ r.1.Valid X ∧ r.2.Valid X ∧
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ sv, SlotsDen X M S sv → ∀ evs : List (v.event.den0 T),
        Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv → ∀ s : State v,
        X.den M now.id = .int s.now →
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (X.den M data.id) →
        MachinesRel X M L v.machines xs s.machines →
        (X.Holds M r.2 ↔ eventsFit L.count s evs) ∧
        (∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 → X.Holds M r.2 →
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll s evs).1.data) (X.den M r.1.data.id) ∧
          MachinesRel X M L v.machines r.1.tables (Step.reactAll s evs).1.machines ∧
          X.den M r.1.nextId.id = .int ((n0 + (Step.externalRequests (Step.reactAll s evs).2).length : Nat) : Int) ∧
          NewsRel X M L lf v.declared r.1.news (Step.externalRequests (Step.reactAll s evs).2) n0 ∧
          X.den M r.1.queued.id = .int ((q0 + (Step.queuedOf (Step.reactAll s evs).2).length : Nat) : Int) ∧
          OwnRel X M L r.1.owns (Step.queuedOf (Step.reactAll s evs).2) q0)
  | [], st, _, _, _, _, data, hdv, xs, hxs, n, q, hn, hq => by
    simp only [encodeEvents]
    refine Made.bind' tt_made fun t st1 h1 ht => Made.pure' fun X hX => ⟨rfl, ⟨hdv.le (h1.trans hX),
      fun p hp => (hxs p hp).le (h1.trans hX), hn.le (h1.trans hX), fun _ h => (nomatch h), fun _ h => (nomatch h),
      hq.le (h1.trans hX), fun _ h => (nomatch h)⟩, (ht X hX).1, fun M _ sv hS evs hev s _ hdata hms => ?_⟩
    cases sv with
    | cons _ _ => exact hS.elim
    | nil =>
    cases evs with
    | cons _ _ => exact hev.elim
    | nil =>
    refine ⟨by simp [Holds, (ht X hX).2 M, eventsFit], fun n0 q0 hn0 hq0 _ => ?_⟩
    exact ⟨hdata, hms, by simpa [Step.reactAll] using hn0, ⟨[], [], trivial, by simp,
      by simp [Holds2, occupied, Forall2], [], by simp [Step.reactAll], trivial⟩, by simpa [Step.reactAll] using hq0,
      ownRel_nil _⟩
  | (f, y, ()) :: S, st, h0, hs0, hSv, hnv, data, hdv, xs, hxs, n, q, hn, hq => by
    have hcd : (Ty.applyContext v.data).isStructureFree T = true := by
      have h := v.apply.ht
      simp only [Ty.isStructureFree_fn, Ty.isStructureFrees_cons, Bool.and_eq_true] at h
      exact h.1.1
    obtain ⟨⟨hfv, hyv, -⟩, hSv'⟩ := slotsValid_cons.1 hSv
    have hok := senv.ok
    simp only [encodeEvents]
    refine Made.bind' (applyContextT_made v.data_isStructureFree hcd senv.applyContext
      (by simp [AllValid, hdv, hnv])) fun cT st1 h1 hcT => ?_
    have hc1 := hcT _ (Le.refl _)
    refine Made.bind' (HandlerDef.call_exact hap (h0.trans h1)
      (cs := (Code.ofSorted (Ty.applyContext v.data) cT rfl, Code.ofSorted v.event y senv.tys.event, ()))
      ⟨Code.Valid.ofSorted rfl hc1.1, Code.Valid.ofSorted senv.tys.event (hyv.le h1), trivial⟩) fun rca st2 h2 hrca => ?_
    obtain ⟨r', ca⟩ := rca
    have hr2 := hrca _ (Le.refl _)
    have hrtv : (Code.sorted v.data r' senv.tys.data).Valid st2 := hr2.1.sorted Code.sorted?_eq
    have l02 := h1.trans h2
    have hm := Made.and (encodeMachines_made (hd := senv.tys.data) (he := senv.tys.event) (X0 := senv.tab) v.machines
      senv.machines xs chk.keys hok.machines (hs0.trans l02) (fun p hp => (hxs p hp).le l02) hrtv (hnv.le l02)
      (hyv.le l02)) (machines_starts (hd := senv.tys.data) (he := senv.tys.event) (X0 := senv.tab) v.machines
      senv.machines xs chk.keys hok.machines (hs0.trans l02) (fun p hp => (hxs p hp).le l02) hrtv (hnv.le l02)
      (hyv.le l02))
    refine Made.bind' hm fun oc st3 h3 hoc => ?_
    obtain ⟨outs, cm⟩ := oc
    have ho3 := (hoc _ (Le.refl _)).1
    have l03 := l02.trans h3
    refine Made.bind' (encodeStarts_made chk.sites hshs senv.owners senv.toStepEnv v.machines senv.machines
      (outs.map (·.starts)) (hok.pdflt.le (hs0.trans l03)) ho3.2.1 (hn.le l03) (hq.le l03)) fun sr st4 h4 hsr => ?_
    obtain ⟨news, nT, oS, qT⟩ := sr
    have hs4 := hsr _ (Le.refl _)
    have l04 := l03.trans h4
    refine Made.bind' (encodeReactions_made chk.sites hshs senv.owners senv.toStepEnv (X0 := senv.tab)
      v.data_isStructureFree v.event_isStructureFree v.reactions senv.code.reactions senv.reactions
      hok.code.2.2.2.2.2.2.1 (hs0.trans l04) (hrtv.le (h3.trans h4)) (hnv.le l04) (hyv.le l04)
      (hok.pdflt.le (hs0.trans l04)) hs4.2.1 hs4.2.2.2.1) fun rr st5 h5 hrr => ?_
    obtain ⟨rnews, nR, rown, qR, cr⟩ := rr
    have hr5 := hrr _ (Le.refl _)
    have l05 := l04.trans h5
    refine Made.bind' (B.ite_made (hfv.le l05) (hrtv.le (h3.trans (h4.trans h5))) (hdv.le l05))
      fun dI st6 h6 hdI => ?_
    have l06 := l05.trans h6
    refine Made.bind' (pickTables_made v.machines (outs.map (·.table)) xs (hfv.le l06)
      (fun p hp => (ho3.1 p hp).le (h4.trans (h5.trans h6))) (fun p hp => (hxs p hp).le l06)) fun xI st7 h7 hxI => ?_
    have l07 := l06.trans h7
    refine Made.bind' (B.ite_made (hfv.le l07) (hr5.2.1.le (h6.trans h7)) (hn.le l07)) fun nI st8 h8 hnI => ?_
    have l08 := l07.trans h8
    refine Made.bind' (B.ite_made (hfv.le l08) (hr5.2.2.2.1.le (h6.trans (h7.trans h8))) (hq.le l08))
      fun qI st9 h9 hqI => ?_
    have l09 := l08.trans h9
    refine Made.bind' (encodeEvents_made chk hshs hshp senv hap S (h0.trans l09) (hs0.trans l09) (hSv'.le l09)
      (hnv.le l09) ((hdI _ (h7.trans (h8.trans h9))).1) ((hxI _ (h8.trans h9)).1) ((hnI _ h9).1)
      ((hqI _ (Le.refl _)).1)) fun oc st10 h10 hoc' => ?_
    obtain ⟨o, c⟩ := oc
    have l010 := l09.trans h10
    refine Made.bind' (gatePending_made (hfv.le l010)
      (slotsValid_append_map (hs4.1.le (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans h10)))))) (hr5.1.le
        (h6.trans (h7.trans (h8.trans (h9.trans h10))))))) fun gN st11 h11 hgN => ?_
    have l011 := l010.trans h11
    refine Made.bind' (gateOwns_made (hfv.le l011)
      (slotsValid_append_map (hs4.2.2.1.le (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans h11)))))))
        (hr5.2.2.1.le (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans h11)))))))) fun gO st12 h12 hgO => ?_
    have l512 := h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans h12)))))
    refine Made.bind' (B.andT_holds (ho3.2.2.1.le (h4.trans (h5.trans l512))) (hr5.2.2.2.2.1.le l512))
      fun c1 st13 h13 hc1' => ?_
    refine Made.bind' (B.andT_holds (hr2.2.1.le (h3.trans (h4.trans (h5.trans (l512.trans h13)))))
      (hc1' _ (Le.refl _)).1) fun c2 st14 h14 hc2 => ?_
    refine Made.bind' tt_made fun t st15 h15 ht => ?_
    have l015 := l011.trans (h12.trans (h13.trans (h14.trans h15)))
    refine Made.bind' (B.ite_made (hfv.le l015) ((hc2 _ (Le.refl _)).1.le h15) (ht _ (Le.refl _)).1)
      fun c3 st16 h16 hc3 => ?_
    refine Made.bind' (B.andT_holds (hc3 _ (Le.refl _)).1
      (((hoc' _ (Le.refl _)).2.2.1).le (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans h16)))))))
      fun c4 st17 h17 hc4 => Made.pure' fun X hX => ?_
    have x16 := h17.trans hX
    have x15 := h16.trans x16
    have x14 := h15.trans x15
    have x13 := h14.trans x14
    have x12 := h13.trans x13
    have x11 := h12.trans x12
    have x10 := h11.trans x11
    have x9 := h10.trans x10
    have x8 := h9.trans x9
    have x7 := h8.trans x8
    have x6 := h7.trans x7
    have x5 := h6.trans x6
    have x4 := h5.trans x5
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    have x1 := h2.trans x2
    have IH := hoc' X x10
    have GN := hgN X x11
    have GO := hgO X x12
    obtain ⟨o1, o2, o3, o4, o5, o6, -⟩ := IH.2.1
    refine ⟨by rw [IH.1], ⟨o1, o2, o3, slotsValid_append_map GN.1 o4, slotsValid_append_map GO.1 o5, o6, ?_⟩,
      (hc4 X hX).1, fun M hfits sv hS evs hev s hnow hdata hms => ?_⟩
    · show SlotsValid X ((f, y, ()) :: o.events)
      rw [IH.1]
      exact (slotsValid_cons.2 ⟨⟨hfv, hyv, trivial⟩, hSv'⟩).le (h1.trans x1)
    cases sv with
    | nil => exact hS.elim
    | cons p sv =>
    obtain ⟨b, vs⟩ := p
    obtain ⟨hfb, hys, hS'⟩ := hS
    have hc3H : X.Holds M c3 ↔ (b = true → X.Holds M c2) := by
      unfold Holds; rw [(hc3 X x16).2 M, hfb, toBool_bool]; cases b <;> simp [(ht X x15).2 M]
    have hc4H : X.Holds M c4 ↔ (b = true → X.Holds M ca ∧ X.Holds M cm ∧ X.Holds M cr) ∧ X.Holds M c := by
      rw [(hc4 X hX).2 M, hc3H, (hc2 X x14).2 M, (hc1' X x13).2 M]
    have hdI' : X.den M dI.id = if b then X.den M (Code.sorted v.data r' senv.tys.data).id else X.den M data.id := by
      rw [(hdI X x6).2 M, hfb, toBool_bool]
    have hnI' : X.den M nI.id = if b then X.den M nR.id else X.den M n.id := by
      rw [(hnI X x8).2 M, hfb, toBool_bool]
    have hqI' : X.den M qI.id = if b then X.den M qR.id else X.den M q.id := by
      rw [(hqI X x9).2 M, hfb, toBool_bool]
    have hxI := (hxI X x7).2 M b hfb
    have hfl : ∀ a b : List (Requester T × RequestV T v.event),
        Step.externalRequests (a ++ b) = Step.externalRequests a ++ Step.externalRequests b ∧
        Step.queuedOf (a ++ b) = Step.queuedOf a ++ Step.queuedOf b := fun _ _ => by
      simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
    cases b with
    | false =>
      have hev' : Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv := by
        simpa [Holds2, occupied] using hev
      have E := IH.2.2.2 M hfits sv hS' evs hev' s hnow (by rw [hdI']; exact hdata) (hxI _ hms)
      refine ⟨by rw [hc4H]; simp [E.1], fun n0 q0 hn0 hq0 hc => ?_⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := E.2 n0 q0 (by rw [hnI']; exact hn0) (by rw [hqI']; exact hq0) (hc4H.1 hc).2
      refine ⟨r1, r2, r3, ?_, r5, ?_⟩
      · simpa using newsRel_append (newsRel_gate_false hfb GN.2 n0) (by simpa using r4)
      · simpa using ownRel_append (ownRel_gate_false hfb GO.2 q0) (by simpa using r6)
    | true =>
    match evs, hev with
    | ev :: evs, ⟨⟨z, hz, hez⟩, hrest⟩ =>
    have hevX : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (X.den M y.id) := by
      have h := hys.trans hz
      simp only [SlotItems.dens, List.cons.injEq, and_true] at h
      exact h ▸ hez
    let dat' := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
    have hdata1 : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (st1.den M data.id) := by
      rw [← den_le x1 M (hdv.le h1).1]; exact hdata
    have hnow1 : st1.den M now.id = .int s.now := by rw [← den_le x1 M (hnv.le h1).1]; exact hnow
    have hrc : Smt.Rel M L st1 (Ty.applyContext v.data) (Ty.up _ hcd (.inl (s.data, s.now, ())))
        (Code.ofSorted (Ty.applyContext v.data) cT rfl) :=
      (rel_ofSorted? Code.ofSorted?_some _).2 ⟨hc1.1, hc1.2 M s.data s.now hdata1 hnow1⟩
    have hec : Smt.Rel M L st1 v.event (Ty.up _ v.event_isStructureFree ev)
        (Code.ofSorted v.event y senv.tys.event) :=
      (rel_ofSorted? Code.ofSorted?_some _).2 ⟨hyv.le h1, by rw [← den_le x1 M (hyv.le h1).1]; exact hevX⟩
    have hargs : (Ty.tuple [Ty.applyContext v.data, v.event]).isStructureFree T = true := v.apply.args_isStructureFree
    obtain ⟨e1, e2⟩ := (hrca X x2).2.2 M (((hap.2 M).1).2 hfits) _
      (rels2 hcd v.event_isStructureFree hargs hrc hec)
    have hrt : X.Holds M ca → RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat')
        (X.den M (Code.sorted v.data r' senv.tys.data).id) := fun hca => by
      have hr := e2 hca
      have e0 : v.apply.eval = Ty.up _ v.apply.ht v.apply.fn := by unfold Fun.fn; rw [Ty.up_down]
      erw [e0, Ty.up_fn _ _ _ hargs v.data_isStructureFree] at hr
      exact ((rel_sorted _).1 hr).2
    have EM := fun hca : X.Holds M ca => ((hoc X x3).1.2.2.2 M dat' s.now ev s.machines (hrt hca) hnow hevX hms)
    have ER := fun hca : X.Holds M ca => (hrr X x5).2.2.2.2.2 M dat' s.now ev (hrt hca) hnow hevX
    have hre := react_eq s ev
    have IHs := fun (hca : X.Holds M ca) (hcm : X.Holds M cm) =>
      IH.2.2.2 M hfits sv hS' evs hrest (Step.react s ev).1 hnow
        (by rw [hre, hdI']; exact hrt hca) (hxI _ (by rw [hre]; simpa using (EM hca).2 hcm))
    refine ⟨?_, fun n0 q0 hn0 hq0 hc => ?_⟩
    · rw [hc4H]
      simp only [true_implies, eventsFit]
      constructor
      · rintro ⟨⟨p0, p1, p2⟩, p3⟩
        exact ⟨⟨e1.1 p0, ((EM p0).1).1 p1, ((ER p0).1).1 p2⟩, (IHs p0 p1).1.1 p3⟩
      · rintro ⟨⟨p0, p1, p2⟩, p3⟩
        have hca := e1.2 p0
        have hcm := ((EM hca).1).2 p1
        exact ⟨⟨hca, hcm, ((ER hca).1).2 p2⟩, (IHs hca hcm).1.2 p3⟩
    obtain ⟨hc0, hc'⟩ := hc4H.1 hc
    obtain ⟨hca, hcm, hcr⟩ := hc0 rfl
    have hrtX := hrt hca
    obtain ⟨reqss, hstarts, hfls⟩ := (hoc X x3).2 M dat' s.now ev s.machines hrtX hnow hevX hms hcm
    have hreach : ∀ x ∈ reqss.toList.flatten, x.2.Reach P := by
      intro x hx
      rw [hfls] at hx
      obtain ⟨reqs, he, hx⟩ := List.mem_flatten.1 hx
      obtain ⟨sm, hsm, rfl⟩ := List.mem_map.1 he
      exact Step.machineStep_reach dat' s.now ev sm.1 sm.2 (chk.machines _ (PerMachine.fst_mem hsm)) x hx
    have hshaped : ∀ x ∈ reqss.toList.flatten, ShapedFrom lf.shapes v.declared x.1 x.2 := by
      intro x hx
      rw [hfls] at hx
      obtain ⟨reqs, he, hx⟩ := List.mem_flatten.1 hx
      obtain ⟨sm, hsm, rfl⟩ := List.mem_map.1 he
      exact hshp x (Step.machineStep_from dat' s.now ev sm.1 sm.2 (PerMachine.fst_mem hsm) x hx)
    obtain ⟨hnT, hnews1, hqT, hown1⟩ := (hsr X x4).2.2.2.2 M reqss hstarts hreach hshaped n0 q0 hn0 hq0
    rw [hfls] at hnT hnews1 hqT hown1
    have hnews1' : NewsRel X M L lf v.declared news (Step.externalRequests (startedBy s dat' ev)) n0 := hnews1
    have hown1' : OwnRel X M L oS (Step.queuedOf (startedBy s dat' ev)) q0 := hown1
    obtain ⟨hnR, hnews2, hqR, hown2⟩ := (ER hca).2 chk.reactions
      (fun x hx req he => hshp _ (Step.reaction_from hx he)) _ _ hnT hqT hcr
    have e1' : (Step.externalRequests (startedBy s dat' ev)).length =
        (Step.externalRequests (s.machines.toSigma.map fun sm => (Step.machineStep dat' s.now ev sm.1 sm.2).2).flatten).length := rfl
    have e2' : (Step.queuedOf (startedBy s dat' ev)).length =
        (Step.queuedOf (s.machines.toSigma.map fun sm => (Step.machineStep dat' s.now ev sm.1 sm.2).2).flatten).length := rfl
    have e3 : reactedBy s dat' ev = reactionRequests v.reactions ev dat' s.now := rfl
    have hn' : X.den M nI.id =
        .int ((n0 + (Step.externalRequests (startedBy s dat' ev ++ reactedBy s dat' ev)).length : Nat) : Int) := by
      simp only [hnI', ↓reduceIte]
      rw [hnR, (hfl _ _).1, List.length_append, e3]
      congr 2
      omega
    have hq' : X.den M qI.id =
        .int ((q0 + (Step.queuedOf (startedBy s dat' ev ++ reactedBy s dat' ev)).length : Nat) : Int) := by
      simp only [hqI', ↓reduceIte]
      rw [hqR, (hfl _ _).2, List.length_append, e3]
      congr 2
      omega
    have hlen : (Step.react s ev).2 = startedBy s dat' ev ++ reactedBy s dat' ev := by rw [hre]
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (IHs hca hcm).2 _ _ (by rw [← hlen] at hn'; exact hn')
      (by rw [← hlen] at hq'; exact hq') hc'
    simp only [Step.reactAll]
    rw [(hfl _ _).1, (hfl _ _).2]
    refine ⟨r1, r2, ?_, ?_, ?_, ?_⟩
    · rw [r3, hlen]
      simp only [List.length_append]
      congr 2
      omega
    · rw [hlen]
      have hA := newsRel_append hnews1' (e3 ▸ hnews2)
      rw [← (hfl _ _).1] at hA
      exact newsRel_append (newsRel_gate hfb GN.2 hA) (by rw [← hlen]; exact r4)
    · rw [r5, hlen]
      simp only [List.length_append]
      congr 2
      omega
    · rw [hlen]
      have hA := ownRel_append hown1' (e3 ▸ hown2)
      rw [← (hfl _ _).2] at hA
      exact ownRel_append (ownRel_gate hfb GO.2 hA) (by rw [← hlen]; exact r6)

end

end Tazuna.Smt
