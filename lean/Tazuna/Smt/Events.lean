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

/-- A request's `on_response` at the captured environment `σ` and the answer `ans`: the events it returns as slots,
its environment's fitting condition, and its application's. -/
def encodeOnResponse {e r : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e]) {X0 : TermTable}
    {site : StructureFreeSite T Γ (Ty.fn [r] (.list e))} {d : SiteDef T L Γ [r] (.list e)} (hd : d.Ok X0 site)
    {t : TermTable} (h0 : X0.Le t) {σ : Codes L Γ} (hσ : Codes.Valid t Γ σ) (ans : CodeIn L r t) :
    Grown t (fun u => SlotsIn u [L.sort e] × TmIn u .bool × TmIn u .bool) :=
  (B.grown (P := fun X o => Code.Valid X (.list e) o.1 ∧ o.2.1.Valid X ∧ o.2.2.Valid X) (d.callOpen σ (ans.val, ()))
    ((SiteDef.callOpen_exact hd h0 hσ (cs := (ans.val, ())) ⟨ans.valid, trivial⟩).mono
      fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)).bind fun _ o =>
  have ho := o.holds _ (.refl _)
  have hl : Tm.Valid _ (s := L.sort (.list e)) o.val.1 := ho.1.sorted (Code.sorted?_eq (h := rfl))
  (B.grown (P := fun X S => SlotsValid X S) (knownSlots (L.dtOf (.list e)) EL.dt EL.n [L.sort e] o.val.1)
    ((knownSlots_made hl).mono fun _ _ _ h => h.1)).bind fun h2 S =>
  .pure (⟨S.val, S.holds _ (.refl _)⟩, ⟨o.val.2.1.id, ho.2.1.le h2⟩, ⟨o.val.2.2.id, ho.2.2.le h2⟩)

end

section
variable {L : Layout} {M : SolverModel} {e : Ty} {X : TermTable} {ss : List SmtSort} {st : TermTable}
open TermTable

/-- A request's `on_response` call: its environment condition is exact for the closure's fitting at the environment;
where that holds, its application condition for the closure's at the answer; where both hold, the slots hold the
events the closure returns. -/
theorem encodeOnResponse_keeps {r : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e]) {X0 : TermTable}
    {site : StructureFreeSite T Γ (Ty.fn [r] (.list e))} {d : SiteDef T L Γ [r] (.list e)} (hd : d.Ok X0 site)
    (he : e.isStructureFree T = true) (hr : r.isStructureFree T = true) {t : TermTable} (h0 : X0.Le t) {σ : Codes L Γ}
    (hσ : Codes.Valid t Γ σ) (ans : CodeIn L r t) :
    (encodeOnResponse L EL hd h0 hσ ans).Keeps fun X o =>
      ∀ M env (a : r.den0 T), Rels (T := T) M L t Γ (Ty.up _ site.hΓ env) σ →
        Smt.Rel (T := T) M L t r (Ty.up _ hr a) ans.val →
        (X.Holds M o.2.1.tm ↔ ((site.fn env).fits L.count).1) ∧
        (X.Holds M o.2.1.tm → (X.Holds M o.2.2.tm ↔ (site.fn env).appFits L.count ⟨a, ()⟩)) ∧
        (X.Holds M o.2.1.tm → X.Holds M o.2.2.tm →
          ∃ sv, SlotsDen X M o.1.val sv ∧ Holds2 (EBag (T := T) L e) (((site.fn env).fn ⟨a, ()⟩).map (Ty.up _ he)) sv) := by
  unfold encodeOnResponse
  refine Grown.Keeps.bind (B.grown_holds _ _ (SiteDef.callOpen_exact hd h0 hσ (cs := (ans.val, ()))
    ⟨ans.valid, trivial⟩)) fun h1 o ho => ?_
  have hl : Tm.Valid _ (s := L.sort (.list e)) o.val.1 :=
    (o.holds _ (.refl _)).1.sorted (Code.sorted?_eq (h := rfl))
  refine Grown.Keeps.bind (B.grown_holds _ _ (knownSlots_made hl)) fun h2 LS hLS => fun X hX M env a hσr hacr => ?_
  dsimp only [Grown.pure]
  have hta : (Ty.tuple [r]).isStructureFree T = true := by simp [hr]
  have hle : (Ty.list e).isStructureFree T = true := by simp [he]
  obtain ⟨c1, c2, c3⟩ := (ho X (h2.trans hX)).2.2.2 M env hσr _ (rels1 hr hta hacr)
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

def eventFits (S : Ty → Nat) (s : State v) (ev : v.event.den0 T) : Prop :=
  v.apply.appFits S (.inl (s.data, s.now, ()), ev, ()) ∧
    (∀ sm ∈ s.machines.toSigma, machineFits S sm (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) s.now ev) ∧
    ∀ x ∈ v.reactions, (x.react.fits S).1 ∧
      x.react.appFits S (.inl (v.apply.fn (.inl (s.data, s.now, ()), ev, ()), s.now, ()), ev, ())

def eventsFit (S : Ty → Nat) : State v → List (v.event.den0 T) → Prop
  | _, [] => True
  | s, ev :: evs => eventFits S s ev ∧ eventsFit S (Step.react s ev).1 evs

end

/-- One event's step: the data, tables, next id and queue after it, the pending entries and own requests it adds, and
the conditions that the service's `apply`, its machines and its reactions fit. -/
structure EventStep (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  data : Tm (L.sort v.data)
  tables : PerMachine (fun m => Tm (L.sort m.table)) v.machines
  news : List (PendingSlot L T)
  nextId : Tm .int
  owns : List (OwnSlot L v.event)
  queued : Tm .int
  applied : Tm .bool
  moved : Tm .bool
  reacted : Tm .bool

def EventStep.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : EventStep L v lf) : Prop :=
  o.data.Valid X ∧ (∀ p ∈ o.tables.toSigma, p.2.Valid X) ∧ SlotsValid X (o.news.map PendingSlot.slot) ∧
    o.nextId.Valid X ∧ SlotsValid X (o.owns.map OwnSlot.slot) ∧ o.queued.Valid X ∧ o.applied.Valid X ∧
    o.moved.Valid X ∧ o.reacted.Valid X

/-- One event's step whose terms are in `u`: the plain record with one proof. -/
structure EventStepIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (u : TermTable) where
  val : EventStep L v lf
  valid : val.Valid u

section
variable (L : Layout) {P : List (AnySite T)}

/-- The event `ev` from the state's terms: `apply` at the data, each machine's step, the requests they start and the
reactions'. -/
def encodeEventStep {v : ServiceV T} (chk : Checked P v) {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P)
    (senv : ServiceEnv L P v lf) {t : TermTable} (h0 : senv.tab.Le t) (now : TmIn t .int)
    (ev : TmIn t (L.sort v.event)) (data : TmIn t (L.sort v.data)) (xs : TablesIn L v.machines t) (n q : TmIn t .int) :
    Grown t (EventStepIn L v lf) :=
  have hok := senv.ok
  have hcd : (Ty.applyContext v.data).isStructureFree T = true := by
    have h := v.apply.ht
    simp only [Ty.isStructureFree_fn, Ty.isStructureFrees_cons, Bool.and_eq_true] at h
    exact h.1.1
  (B.grown (P := fun X c => c.Valid X) (applyContextT L senv.applyContext data.tm now.tm)
    ((applyContextT_made v.data_isStructureFree hcd senv.applyContext
      (by simpa [TermTable.AllValid] using ⟨data.valid, now.valid⟩)).mono fun _ _ _ h => h.1)).bind fun h1 cT =>
  (B.grown (P := fun X o => Code.Valid X v.data o.1 ∧ o.2.Valid X)
    (senv.code.service.apply.call (Code.ofSorted (Ty.applyContext v.data) cT.val,
      Code.ofSorted v.event ev.tm senv.tys.event, ()))
    ((HandlerDef.call_exact hok.code.1.1 (h0.trans h1)
      (cs := (Code.ofSorted (Ty.applyContext v.data) cT.val rfl, Code.ofSorted v.event ev.tm senv.tys.event, ()))
      ⟨Code.Valid.ofSorted rfl (cT.holds _ (.refl _)), Code.Valid.ofSorted senv.tys.event (ev.valid.le h1), trivial⟩).mono
      fun _ _ _ h => ⟨h.1, h.2.1⟩)).bind fun h2 rca =>
  have hrc := rca.holds _ (.refl _)
  have rt : TmIn _ (L.sort v.data) := ⟨(Code.sorted v.data rca.val.1 senv.tys.data).id,
    hrc.1.sorted (Code.sorted?_eq (h := senv.tys.data))⟩
  have l2 := h1.trans h2
  (B.grown (P := fun X (o : PerMachine (ReactOut L) v.machines × Tm .bool) =>
      (∀ p ∈ (o.1.map (·.table)).toSigma, p.2.Valid X) ∧
      (∀ p ∈ (o.1.map (·.starts)).toSigma, SlotsValid X (p.2.map StartSlot.slot)) ∧ o.2.Valid X)
    (encodeMachines L senv.tys.data senv.tys.event v.machines senv.machines xs.val rt.tm now.tm ev.tm)
    ((encodeMachines_made (hd := senv.tys.data) (he := senv.tys.event) v.machines senv.machines xs.val chk.keys
      hok.machines (h0.trans l2) (fun p hp => (xs.valid p hp).le l2) rt.valid (now.valid.le l2)
      (ev.valid.le l2)).mono fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)).bind fun h3 oc =>
  have hoc := oc.holds _ (.refl _)
  have l3 := l2.trans h3
  (B.grown (P := fun X o => SlotsValid X (o.1.map PendingSlot.slot) ∧ o.2.1.Valid X ∧
      SlotsValid X (o.2.2.1.map OwnSlot.slot) ∧ o.2.2.2.Valid X)
    (encodeStarts L lf senv.owners senv.toStepEnv v.machines senv.machines (oc.val.1.map (·.starts)) n.tm q.tm)
    ((encodeStarts_made chk.sites hshs senv.owners senv.toStepEnv v.machines senv.machines (oc.val.1.map (·.starts))
      (hok.pdflt.le (h0.trans l3)) hoc.2.1 (n.valid.le l3) (q.valid.le l3)).mono
      fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)).bind fun h4 sr =>
  have hsr := sr.holds _ (.refl _)
  have l4 := l3.trans h4
  (B.grown (P := fun X o => SlotsValid X (o.1.map PendingSlot.slot) ∧ o.2.1.Valid X ∧
      SlotsValid X (o.2.2.1.map OwnSlot.slot) ∧ o.2.2.2.1.Valid X ∧ o.2.2.2.2.Valid X)
    (encodeReactions L lf senv.owners senv.toStepEnv senv.tys.event v.reactions senv.code.reactions senv.reactions rt.tm
      now.tm ev.tm sr.val.2.1 sr.val.2.2.2)
    ((encodeReactions_made chk.sites hshs senv.owners senv.toStepEnv v.data_isStructureFree v.event_isStructureFree
      v.reactions senv.code.reactions senv.reactions hok.code.2.2.2.2.2.2.1 (h0.trans l4) (rt.valid.le (h3.trans h4))
      (now.valid.le l4) (ev.valid.le l4) (hok.pdflt.le (h0.trans l4)) hsr.2.1 hsr.2.2.2).mono
      fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)).bind fun h5 rr =>
  have hrr := rr.holds _ (.refl _)
  .pure ⟨⟨rt.tm, oc.val.1.map (·.table), sr.val.1 ++ rr.val.1, rr.val.2.1, sr.val.2.2.1 ++ rr.val.2.2.1, rr.val.2.2.2.1,
    rca.val.2, oc.val.2, rr.val.2.2.2.2⟩, rt.valid.le (h3.trans (h4.trans h5)),
    fun p hp => (hoc.1 p hp).le (h4.trans h5), slotsValid_append_map (hsr.1.le h5) hrr.1, hrr.2.1,
    slotsValid_append_map (hsr.2.2.1.le h5) hrr.2.2.1, hrr.2.2.2.1, hrc.2.le (h3.trans (h4.trans h5)),
    hoc.2.2.le (h4.trans h5), hrr.2.2.2.2⟩

/-- The events' slots in order: each slot's event steps the state, and where the slot is not occupied its step is
passed over. -/
def encodeEvents {v : ServiceV T} (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) :
    (S : List (Slot [L.sort v.event])) → {t : TermTable} → senv.tab.Le t → SlotsValid t S → (now : TmIn t .int) →
    (data : TmIn t (L.sort v.data)) → (xs : TablesIn L v.machines t) → (n q : TmIn t .int) →
    Grown t (fun u => EventsIn L v lf u × TmIn u .bool)
  | [], _, _, _, _, data, xs, n, q =>
    (G.lit true).bind fun h1 c => .pure (⟨⟨data.tm, xs.val, n.tm, [], [], q.tm, []⟩, data.valid.le h1,
      fun p hp => (xs.valid p hp).le h1, n.valid.le h1, slotsValid_nil, slotsValid_nil, q.valid.le h1,
      slotsValid_nil⟩, c)
  | (f, ev, ()) :: S, _, h0, hS, now, data, xs, n, q =>
    have hv := slotsValid_cons.1 hS
    (encodeEventStep L chk (lf.inSites chk.reach) senv h0 now ⟨ev.id, hv.1.2.1⟩ data xs n q).bind fun h1 e =>
    have he := e.valid
    (G.ite ⟨f.id, hv.1.1.le h1⟩ ⟨e.val.data.id, he.1⟩ (data.lift h1)).bind fun h2 dI =>
    have l2 := h1.trans h2
    (B.grown (P := fun X (ys : PerMachine (fun m => Tm (L.sort m.table)) v.machines) => ∀ p ∈ ys.toSigma, p.2.Valid X)
      (PerMachine.zipWithM (fun a x => B.ite f a x) e.val.tables xs.val)
      ((pickTables_made v.machines e.val.tables xs.val (hv.1.1.le l2) (fun p hp => (he.2.1 p hp).le h2)
        (fun p hp => (xs.valid p hp).le l2)).mono fun _ _ _ h => h.1)).bind fun h3 xI =>
    have l3 := l2.trans h3
    (G.ite ⟨f.id, hv.1.1.le l3⟩ ⟨e.val.nextId.id, he.2.2.2.1.le (h2.trans h3)⟩ (n.lift l3)).bind fun h4 nI =>
    have l4 := l3.trans h4
    (G.ite ⟨f.id, hv.1.1.le l4⟩ ⟨e.val.queued.id, he.2.2.2.2.2.1.le (h2.trans (h3.trans h4))⟩ (q.lift l4)).bind
      fun h5 qI =>
    have l5 := l4.trans h5
    (encodeEvents chk senv S (h0.trans l5) (hv.2.le l5) (now.lift l5) (dI.lift (h3.trans (h4.trans h5)))
      ⟨xI.val, fun p hp => (xI.holds _ (.refl _) p hp).le (h4.trans h5)⟩ (nI.lift h5) qI).bind fun h6 o =>
    have l6 := l5.trans h6
    have e6 := h2.trans (h3.trans (h4.trans (h5.trans h6)))
    (B.grown (P := fun X (N : List (PendingSlot L T)) => SlotsValid X (N.map PendingSlot.slot))
      (gatePending f e.val.news)
      ((gatePending_made (hv.1.1.le l6) (he.2.2.1.le e6)).mono fun _ _ _ h => h.1)).bind fun h7 gN =>
    have l7 := l6.trans h7
    (B.grown (P := fun X (O : List (OwnSlot L v.event)) => SlotsValid X (O.map OwnSlot.slot)) (gateOwns f e.val.owns)
      ((gateOwns_made (hv.1.1.le l7) (he.2.2.2.2.1.le (e6.trans h7))).mono fun _ _ _ h => h.1)).bind fun h8 gO =>
    have e8 := e6.trans (h7.trans h8)
    (G.andT ⟨e.val.moved.id, he.2.2.2.2.2.2.2.1.le e8⟩ ⟨e.val.reacted.id, he.2.2.2.2.2.2.2.2.le e8⟩).bind fun h9 c1 =>
    (G.andT ⟨e.val.applied.id, he.2.2.2.2.2.2.1.le (e8.trans h9)⟩ c1).bind fun h10 c2 =>
    (G.lit true).bind fun h11 tu =>
    have l6_11 := h7.trans (h8.trans (h9.trans (h10.trans h11)))
    (G.ite ⟨f.id, hv.1.1.le (l6.trans l6_11)⟩ (c2.lift h11) tu).bind fun h12 c3 =>
    (G.andT c3 (o.2.lift (l6_11.trans h12))).bind fun h13 c4 =>
    have l6_13 := l6_11.trans (h12.trans h13)
    have ho := o.1.valid.le l6_13
    have l8_13 := h9.trans (h10.trans (h11.trans (h12.trans h13)))
    .pure (⟨⟨o.1.val.data, o.1.val.tables, o.1.val.nextId, gN.val ++ o.1.val.news, gO.val ++ o.1.val.owns,
      o.1.val.queued, (f, ev, ()) :: S⟩, ho.1, ho.2.1, ho.2.2.1,
      slotsValid_append_map ((gN.holds _ (.refl _)).le (h8.trans l8_13)) ho.2.2.2.1,
      slotsValid_append_map ((gO.holds _ (.refl _)).le l8_13) ho.2.2.2.2.1, ho.2.2.2.2.2.1,
      hS.le (l6.trans l6_13)⟩, c4)

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}
open TermTable

/-- One event at the state `s`: the conditions are exact for the event fitting there; where they hold, the terms are
those of reacting to it. -/
theorem encodeEventStep_keeps (chk : Checked P v) {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P)
    (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf) {t : TermTable} (h0 : senv.tab.Le t)
    (now : TmIn t .int) (y : TmIn t (L.sort v.event)) (data : TmIn t (L.sort v.data)) (xs : TablesIn L v.machines t)
    (n q : TmIn t .int) :
    (encodeEventStep L chk hshs senv h0 now y data xs n q).Keeps fun X o =>
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ (s : State v) (ev : v.event.den0 T),
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (X.den M y.id) → X.den M now.id = .int s.now →
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (X.den M data.id) →
        MachinesRel X M L v.machines xs.val s.machines →
        (X.Holds M o.val.applied ∧ X.Holds M o.val.moved ∧ X.Holds M o.val.reacted ↔ eventFits L.count s ev) ∧
        (X.Holds M o.val.applied ∧ X.Holds M o.val.moved ∧ X.Holds M o.val.reacted →
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.react s ev).1.data) (X.den M o.val.data.id) ∧
          MachinesRel X M L v.machines o.val.tables (Step.react s ev).1.machines ∧
          ∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 →
            X.den M o.val.nextId.id = .int ((n0 + (Step.externalRequests (Step.react s ev).2).length : Nat) : Int) ∧
            NewsRel X M L lf v.declared o.val.news (Step.externalRequests (Step.react s ev).2) n0 ∧
            X.den M o.val.queued.id = .int ((q0 + (Step.queuedOf (Step.react s ev).2).length : Nat) : Int) ∧
            OwnRel X M L o.val.owns (Step.queuedOf (Step.react s ev).2) q0) := by
  have hok := senv.ok
  have hcd : (Ty.applyContext v.data).isStructureFree T = true := by
    have h := v.apply.ht
    simp only [Ty.isStructureFree_fn, Ty.isStructureFrees_cons, Bool.and_eq_true] at h
    exact h.1.1
  unfold encodeEventStep
  refine Grown.Keeps.bind (B.grown_holds _ _ (applyContextT_made v.data_isStructureFree hcd senv.applyContext
    (by simpa [AllValid] using ⟨data.valid, now.valid⟩))) fun {t1} h1 cT hcT => ?_
  refine Grown.Keeps.bind (B.grown_holds _ _ (HandlerDef.call_exact hok.code.1.1 (h0.trans h1)
    (cs := (Code.ofSorted (Ty.applyContext v.data) cT.val rfl, Code.ofSorted v.event y.tm senv.tys.event, ()))
    ⟨Code.Valid.ofSorted rfl (cT.holds _ (.refl _)), Code.Valid.ofSorted senv.tys.event (y.valid.le h1), trivial⟩))
    fun {t2} h2 rca hrca => ?_
  have l2 := h1.trans h2
  have hrtv := (rca.holds _ (.refl _)).1.sorted (Code.sorted?_eq (h := senv.tys.data))
  refine Grown.Keeps.bind (B.grown_holds _ _ (Made.and (encodeMachines_made (hd := senv.tys.data) (he := senv.tys.event)
      v.machines senv.machines xs.val chk.keys hok.machines (h0.trans l2) (fun p hp => (xs.valid p hp).le l2) hrtv
      (now.valid.le l2) (y.valid.le l2))
    (machines_starts (hd := senv.tys.data) (he := senv.tys.event) v.machines senv.machines xs.val chk.keys hok.machines
      (h0.trans l2) (fun p hp => (xs.valid p hp).le l2) hrtv (now.valid.le l2) (y.valid.le l2))))
    fun {t3} h3 oc hoc => ?_
  have ho3 := oc.holds _ (.refl _)
  have l3 := l2.trans h3
  refine Grown.Keeps.bind (B.grown_holds _ _ (encodeStarts_made chk.sites hshs senv.owners senv.toStepEnv v.machines
    senv.machines (oc.val.1.map (·.starts)) (hok.pdflt.le (h0.trans l3)) ho3.2.1 (n.valid.le l3) (q.valid.le l3)))
    fun {t4} h4 sr hsr => ?_
  have hs4 := sr.holds _ (.refl _)
  have l4 := l3.trans h4
  refine Grown.Keeps.bind (B.grown_holds _ _ (encodeReactions_made chk.sites hshs senv.owners senv.toStepEnv
    v.data_isStructureFree v.event_isStructureFree v.reactions senv.code.reactions senv.reactions
    hok.code.2.2.2.2.2.2.1 (h0.trans l4) (hrtv.le (h3.trans h4)) (now.valid.le l4) (y.valid.le l4)
    (hok.pdflt.le (h0.trans l4)) hs4.2.1 hs4.2.2.2)) fun {t5} h5 rr hrr => fun X x5 => ?_
  dsimp only [Grown.pure, TmIn.tm_mk]
  intro M hfits s ev hevX hnow hdata hms
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  have x1 := h2.trans x2
  let dat' := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
  have hdata1 : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (t1.den M data.id) := by
    rw [← den_le x1 M (data.valid.le h1).1]; exact hdata
  have hnow1 : t1.den M now.id = .int s.now := by rw [← den_le x1 M (now.valid.le h1).1]; exact hnow
  have hrc : Smt.Rel M L t1 (Ty.applyContext v.data) (Ty.up _ hcd (.inl (s.data, s.now, ())))
      (Code.ofSorted (Ty.applyContext v.data) cT.val rfl) :=
    (rel_ofSorted? Code.ofSorted?_some _).2 ⟨(hcT _ (.refl _)).1, (hcT _ (.refl _)).2 M s.data s.now hdata1 hnow1⟩
  have hec : Smt.Rel M L t1 v.event (Ty.up _ v.event_isStructureFree ev)
      (Code.ofSorted v.event y.tm senv.tys.event) :=
    (rel_ofSorted? Code.ofSorted?_some _).2 ⟨y.valid.le h1, by
      show RelV L v.event _ (t1.den M y.id); rw [← den_le x1 M (y.valid.le h1).1]; exact hevX⟩
  have hargs : (Ty.tuple [Ty.applyContext v.data, v.event]).isStructureFree T = true := v.apply.args_isStructureFree
  obtain ⟨e1, e2⟩ := (hrca X x2).2.2 M (((hok.code.1.1.2 M).1).2 hfits) _
    (rels2 hcd v.event_isStructureFree hargs hrc hec)
  have hrt : X.Holds M rca.val.2 → RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat')
      (X.den M (Code.sorted v.data rca.val.1 senv.tys.data).id) := fun hca => by
    have hr := e2 hca
    have e0 : v.apply.eval = Ty.up _ v.apply.ht v.apply.fn := by unfold Fun.fn; rw [Ty.up_down]
    erw [e0, Ty.up_fn _ _ _ hargs v.data_isStructureFree] at hr
    exact ((rel_sorted _).1 hr).2
  have EM := fun hca => (hoc X x3).1.2.2.2 M dat' s.now ev s.machines (hrt hca) hnow hevX hms
  have ER := fun hca => (hrr X x5).2.2.2.2.2 M dat' s.now ev (hrt hca) hnow hevX
  have hre := react_eq s ev
  refine ⟨⟨fun ⟨p0, p1, p2⟩ => ⟨e1.1 p0, (EM p0).1.1 p1, (ER p0).1.1 p2⟩, fun ⟨p0, p1, p2⟩ =>
    have hca := e1.2 p0
    ⟨hca, (EM hca).1.2 p1, (ER hca).1.2 p2⟩⟩, fun ⟨hca, hcm, hcr⟩ => ⟨by rw [hre]; exact hrt hca, by
      rw [hre]; exact (EM hca).2 hcm, fun n0 q0 hn0 hq0 => ?_⟩⟩
  have hfl : ∀ a b : List (Requester T × RequestV T v.event),
      Step.externalRequests (a ++ b) = Step.externalRequests a ++ Step.externalRequests b ∧
      Step.queuedOf (a ++ b) = Step.queuedOf a ++ Step.queuedOf b := fun _ _ => by
    simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
  obtain ⟨reqss, hstarts, hfls⟩ := (hoc X x3).2 M dat' s.now ev s.machines (hrt hca) hnow hevX hms hcm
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
  have hnews1' : NewsRel X M L lf v.declared sr.val.1 (Step.externalRequests (startedBy s dat' ev)) n0 := hnews1
  have hown1' : OwnRel X M L sr.val.2.2.1 (Step.queuedOf (startedBy s dat' ev)) q0 := hown1
  obtain ⟨hnR, hnews2, hqR, hown2⟩ := (ER hca).2 chk.reactions
    (fun x hx req he => hshp _ (Step.reaction_from hx he)) _ _ hnT hqT hcr
  have e1' : (Step.externalRequests (startedBy s dat' ev)).length =
      (Step.externalRequests (s.machines.toSigma.map fun sm => (Step.machineStep dat' s.now ev sm.1 sm.2).2).flatten).length := rfl
  have e2' : (Step.queuedOf (startedBy s dat' ev)).length =
      (Step.queuedOf (s.machines.toSigma.map fun sm => (Step.machineStep dat' s.now ev sm.1 sm.2).2).flatten).length := rfl
  have e3 : reactedBy s dat' ev = reactionRequests v.reactions ev dat' s.now := rfl
  have hlen : (Step.react s ev).2 = startedBy s dat' ev ++ reactedBy s dat' ev := by rw [hre]
  rw [hlen, (hfl _ _).1, (hfl _ _).2]
  refine ⟨?_, newsRel_append hnews1' (e3 ▸ hnews2), ?_, ownRel_append hown1' (e3 ▸ hown2)⟩
  · rw [hnR, List.length_append, e3]
    congr 2
    omega
  · rw [hqR, List.length_append, e3]
    congr 2
    omega

/-- The events' slots in order: the condition is exact for each occupied slot's event fitting at the state its
predecessors reached; where it holds, the data, tables, next id, new pending entries, queue and own requests are those
of reacting to the events in turn. -/
theorem encodeEvents_keeps (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) :
    (S : List (Slot [L.sort v.event])) → {t : TermTable} → (h0 : senv.tab.Le t) → (hS : SlotsValid t S) →
    (now : TmIn t .int) → (data : TmIn t (L.sort v.data)) → (xs : TablesIn L v.machines t) → (n q : TmIn t .int) →
    (encodeEvents L chk senv S h0 hS now data xs n q).Keeps fun X r =>
      r.1.val.events = S ∧
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ sv, SlotsDen X M S sv → ∀ evs : List (v.event.den0 T),
        Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv → ∀ s : State v,
        X.den M now.id = .int s.now →
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (X.den M data.id) →
        MachinesRel X M L v.machines xs.val s.machines →
        (X.Holds M r.2.tm ↔ eventsFit L.count s evs) ∧
        (∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 → X.Holds M r.2.tm →
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll s evs).1.data)
            (X.den M r.1.val.data.id) ∧
          MachinesRel X M L v.machines r.1.val.tables (Step.reactAll s evs).1.machines ∧
          X.den M r.1.val.nextId.id = .int ((n0 + (Step.externalRequests (Step.reactAll s evs).2).length : Nat) : Int) ∧
          NewsRel X M L lf v.declared r.1.val.news (Step.externalRequests (Step.reactAll s evs).2) n0 ∧
          X.den M r.1.val.queued.id = .int ((q0 + (Step.queuedOf (Step.reactAll s evs).2).length : Nat) : Int) ∧
          OwnRel X M L r.1.val.owns (Step.queuedOf (Step.reactAll s evs).2) q0)
  | [], t, _, _, _, data, xs, n, q => by
    simp only [encodeEvents]
    refine Grown.Keeps.bind (G.lit_holds _) fun {t1} h1 c hc => fun X hX =>
      ⟨rfl, fun M _ sv hS evs hev s _ hdata hms => ?_⟩
    cases sv with
    | cons _ _ => exact hS.elim
    | nil =>
    cases evs with
    | cons _ _ => exact hev.elim
    | nil =>
    dsimp only [Grown.pure]
    refine ⟨by simp [hc X hX M, eventsFit], fun n0 q0 hn0 hq0 _ => ?_⟩
    exact ⟨hdata, hms, by show X.den M n.id = _; simpa [Step.reactAll] using hn0, ⟨[], [], trivial, by simp,
      by simp [Holds2, occupied, Forall2], [], by simp [Step.reactAll], trivial⟩,
      by show X.den M q.id = _; simpa [Step.reactAll] using hq0, ownRel_nil _⟩
  | (f, ev, ()) :: S, t, h0, hS, now, data, xs, n, q => by
    have hv := slotsValid_cons.1 hS
    simp only [encodeEvents]
    refine Grown.Keeps.bind (encodeEventStep_keeps chk _ (lf.shapesHold chk.sites chk.reach) senv h0 now
      ⟨ev.id, hv.1.2.1⟩ data xs n q) fun {t1} h1 e hE => ?_
    have he := e.valid
    refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id = if (X.den M f.id).toBool then X.den M e.val.data.id
      else X.den M data.id) (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t2} h2 dI hdI => ?_
    have l2 := h1.trans h2
    refine Grown.Keeps.bind (B.grown_holds _ _ (pickTables_made v.machines e.val.tables xs.val (hv.1.1.le l2)
      (fun p hp => (he.2.1 p hp).le h2) (fun p hp => (xs.valid p hp).le l2))) fun {t3} h3 xI hxI => ?_
    have l3 := l2.trans h3
    refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id = if (X.den M f.id).toBool then X.den M e.val.nextId.id
      else X.den M n.id) (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t4} h4 nI hnI => ?_
    have l4 := l3.trans h4
    refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id = if (X.den M f.id).toBool then X.den M e.val.queued.id
      else X.den M q.id) (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t5} h5 qI hqI => ?_
    refine Grown.Keeps.bind (encodeEvents_keeps chk senv S _ _ _ _ _ _ _) fun {t6} h6 o hO => ?_
    have l6 := l4.trans (h5.trans h6)
    have e6 := h2.trans (h3.trans (h4.trans (h5.trans h6)))
    refine Grown.Keeps.bind (B.grown_holds _ _ (gatePending_made (hv.1.1.le l6) (he.2.2.1.le e6)))
      fun {t7} h7 gN hgN => ?_
    refine Grown.Keeps.bind (B.grown_holds _ _ (gateOwns_made (hv.1.1.le (l6.trans h7))
      (he.2.2.2.2.1.le (e6.trans h7)))) fun {t8} h8 gO hgO => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun {t9} h9 c1 hc1 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun {t10} h10 c2 hc2 => ?_
    refine Grown.Keeps.bind (G.lit_holds _) fun {t11} h11 tu htu => ?_
    refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id = if (X.den M f.id).toBool then X.den M c2.id
      else X.den M tu.id) (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t12} h12 c3 hc3 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun {t13} h13 c4 hc4 => fun X hX => ?_
    dsimp only [Grown.pure]
    have x12 := h13.trans hX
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
    refine ⟨rfl, fun M hfits sv hSD evs hev s hnow hdata hms => ?_⟩
    cases sv with
    | nil => exact hSD.elim
    | cons p sv =>
    obtain ⟨b, vs⟩ := p
    obtain ⟨hfb, hys, hS'⟩ := hSD
    have GN := (hgN X x7).2
    have GO := (hgO X x8).2
    have hdI' := hdI X x2 M
    have hnI' := hnI X x4 M
    have hqI' := hqI X x5 M
    have hc3' := hc3 X x12 M
    have hxI' := (hxI X x3).2 M b hfb
    rw [hfb, toBool_bool] at hdI' hnI' hqI' hc3'
    have IH := (hO X x6).2 M hfits sv hS'
    have hc4H := hc4 X hX M
    simp only [TmIn.lift_tm] at hc4H
    cases b with
    | false =>
      have hev' : Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv := hev
      have H := IH evs hev' s hnow (by show RelV L v.data _ (X.den M dI.id); rw [hdI']; exact hdata) (hxI' _ hms)
      have h3 : X.Holds M c3.tm := by
        have := htu X x11 M
        unfold Holds at this ⊢; rw [show c3.tm.id = c3.id from rfl, hc3']; exact this.2 rfl
      rw [hc4H]
      refine ⟨⟨fun h => H.1.1 h.2, fun h => ⟨h3, H.1.2 h⟩⟩, fun n0 q0 hn0 hq0 hc => ?_⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := H.2 n0 q0 (hnI'.trans hn0) (hqI'.trans hq0) hc.2
      refine ⟨r1, r2, r3, ?_, r5, ?_⟩
      · simpa using newsRel_append (newsRel_gate_false hfb GN n0) (by simpa using r4)
      · simpa using ownRel_append (ownRel_gate_false hfb GO q0) (by simpa using r6)
    | true =>
    match evs, hev with
    | e0 :: evs, ⟨⟨z, hz, hez⟩, hrest⟩ =>
    have hevX : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree e0) (X.den M ev.id) := by
      have h := hys.trans hz
      simp only [SlotItems.dens, List.cons.injEq, and_true] at h
      exact h ▸ hez
    have EV := hE X x1 M hfits s e0 hevX hnow hdata hms
    have h3 : X.Holds M c3.tm ↔ X.Holds M e.val.applied ∧ X.Holds M e.val.moved ∧ X.Holds M e.val.reacted := by
      have h2' := hc2 X x10 M
      have h1' := hc1 X x9 M
      have h3' : X.Holds M c3.tm ↔ X.Holds M c2.tm := by
        unfold Holds; rw [show c3.tm.id = c3.id from rfl, hc3']; exact Iff.rfl
      rw [h3', h2', h1']; exact Iff.rfl
    have H := fun hA => IH evs hrest (Step.react s e0).1 hnow
      (by show RelV L v.data _ (X.den M dI.id); rw [hdI']; exact (EV.2 hA).1) (hxI' _ (EV.2 hA).2.1)
    rw [hc4H, h3]
    refine ⟨⟨fun ⟨hA, hc⟩ => ⟨EV.1.1 hA, (H hA).1.1 hc⟩, fun ⟨hA, hc⟩ => ⟨EV.1.2 hA, (H (EV.1.2 hA)).1.2 hc⟩⟩,
      fun n0 q0 hn0 hq0 ⟨hA, hc⟩ => ?_⟩
    obtain ⟨k1, k2, k3, k4⟩ := (EV.2 hA).2.2 n0 q0 hn0 hq0
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (H hA).2 _ _ (hnI'.trans k1) (hqI'.trans k3) hc
    have hfl : ∀ a b : List (Requester T × RequestV T v.event),
        Step.externalRequests (a ++ b) = Step.externalRequests a ++ Step.externalRequests b ∧
        Step.queuedOf (a ++ b) = Step.queuedOf a ++ Step.queuedOf b := fun _ _ => by
      simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
    simp only [Step.reactAll]
    rw [(hfl _ _).1, (hfl _ _).2, List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨r1, r2, r3, newsRel_append (newsRel_gate hfb GN k2) r4, r5, ownRel_append (ownRel_gate hfb GO k4) r6⟩

end

end Tazuna.Smt
