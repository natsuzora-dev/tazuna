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

instance {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} : Stays (α := EventsOut L v lf) EventsOut.Valid :=
  ⟨fun h hle => h.le hle⟩

/-- The events' output whose terms are in `u`: the plain record with one proof. -/
abbrev EventsIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) := In (α := EventsOut L v lf) EventsOut.Valid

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
  (G.knownSlots (L.dtOf (.list e)) EL.dt EL.n [L.sort e] ⟨o.val.1.id, hl⟩).bind fun h2 S =>
  .pure (S, ⟨o.val.2.1.id, ho.2.1.le h2⟩, ⟨o.val.2.2.id, ho.2.2.le h2⟩)

end

section
variable {L : Layout} {M : SolverModel} {e : Ty} {X : TermTable} {ss : List SmtSort} {st : TermTable}
open TermTable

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
  refine Grown.Keeps.bind (G.knownList_keeps EL.h _) fun h2 LS hLS => fun X hX M env a hσr hacr => ?_
  dsimp only [Grown.pure]
  have hta : (Ty.tuple [r]).isStructureFree T = true := by simp [hr]
  have hle : (Ty.list e).isStructureFree T = true := by simp [he]
  obtain ⟨c1, c2, c3⟩ := (ho X (h2.trans hX)).2.2.2 M env hσr _ (rels1 hr hta hacr)
  refine ⟨c1, c2, fun h1 h2 => ?_⟩
  have hevs := c3 h1 h2
  have e0 : (site.fn env).eval = Ty.up _ (site.fn env).ht (site.fn env).fn := by unfold Fun.fn; rw [Ty.up_down]
  erw [e0, Ty.up_fn _ _ _ hta hle] at hevs
  obtain ⟨sv, hS, hh⟩ := hLS X ((Grown.le _).trans hX) M _ ((rel_sorted (h := rfl) _).1 hevs).2
  erw [Ty.up_list _ _ he] at hh
  exact ⟨sv, hS, hh⟩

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

structure EventStepIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (u : TermTable) where
  data : TmIn u (L.sort v.data)
  tables : TablesIn L v.machines u
  sends : SendsIn L T v.event u
  applied : TmIn u .bool
  moved : TmIn u .bool
  reacted : TmIn u .bool

section
variable (L : Layout) {P : List (AnySite T)}

def encodeEventStep {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {t : TermTable} (h0 : senv.tab.Le t) (now : TmIn t .int) (ev : TmIn t (L.sort v.event))
    (data : TmIn t (L.sort v.data)) (xs : TablesIn L v.machines t) (n q : TmIn t .int) :
    Grown t (EventStepIn L v lf) :=
  have hok := senv.ok
  (applyContextT L senv.applyContext data now).bind fun h1 cT =>
  (HandlerDef.callIn hok.code.1.1 (h0.trans h1) ⟨(cT.tm, ev.tm, ()), cT.valid, ev.valid.le h1, trivial⟩).bind fun h2 rca =>
  have l2 := h1.trans h2
  (encodeMachines v.machines senv.machines hok.machines (h0.trans l2) (xs.lift l2) rca.1 (now.lift l2) (ev.lift l2)).bind
    fun h3 oc =>
  have l3 := l2.trans h3
  let dflt : TmIn _ (L.sort (pendingEntry T)) := ⟨senv.pdflt.id, hok.pdflt.le (h0.trans l3)⟩
  (encodeStarts L lf senv.owners senv.toStepEnv v.machines senv.machines (oc.1.val.map (·.starts)) oc.1.valid.starts dflt
    (n.lift l3) (q.lift l3)).bind fun h4 sr =>
  have l4 := l3.trans h4
  (encodeReactions L lf senv.owners senv.toStepEnv v.reactions senv.code.reactions hok.code.2.2.2.2.2.2.1 senv.reactions
    (h0.trans l4) (rca.1.lift (h3.trans h4)) (now.lift l4) (ev.lift l4) (dflt.lift h4) sr.nextId sr.queued).bind fun h5 rr =>
  have l35 := h3.trans (h4.trans h5)
  .pure ⟨rca.1.lift l35, ⟨oc.1.val.map (·.table), fun p hp => (oc.1.valid.tables p hp).le (h4.trans h5)⟩,
    sr.append h5 rr.1, rca.2.lift l35, oc.2.lift (h4.trans h5), rr.2⟩

def encodeEvents {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) :
    (S : List (Slot [L.sort v.event])) → {t : TermTable} → senv.tab.Le t → SlotsValid t S → (now : TmIn t .int) →
    (data : TmIn t (L.sort v.data)) → (xs : TablesIn L v.machines t) → (n q : TmIn t .int) →
    Grown t (fun u => EventsIn L v lf u × TmIn u .bool)
  | [], _, _, _, _, data, xs, n, q =>
    (G.lit true).bind fun h1 c => .pure (⟨⟨data.tm, xs.val, n.tm, [], [], q.tm, []⟩, data.valid.le h1,
      fun p hp => (xs.valid p hp).le h1, n.valid.le h1, slotsValid_nil, slotsValid_nil, q.valid.le h1,
      slotsValid_nil⟩, c)
  | (f, ev, ()) :: S, _, h0, hS, now, data, xs, n, q =>
    have hv := slotsValid_cons.1 hS
    (encodeEventStep L senv h0 now ⟨ev.id, hv.1.2.1⟩ data xs n q).bind fun h1 e =>
    (G.ite ⟨f.id, hv.1.1.le h1⟩ e.data (data.lift h1)).bind fun h2 dI =>
    have l2 := h1.trans h2
    (TablesIn.ite ⟨f.id, hv.1.1.le l2⟩ (e.tables.lift h2) (xs.lift l2)).bind fun h3 xI =>
    have l3 := l2.trans h3
    (G.ite ⟨f.id, hv.1.1.le l3⟩ (e.sends.nextId.lift (h2.trans h3)) (n.lift l3)).bind fun h4 nI =>
    have l4 := l3.trans h4
    (G.ite ⟨f.id, hv.1.1.le l4⟩ (e.sends.queued.lift (h2.trans (h3.trans h4))) (q.lift l4)).bind fun h5 qI =>
    have l5 := l4.trans h5
    (encodeEvents senv S (h0.trans l5) (hv.2.le l5) (now.lift l5) (dI.lift (h3.trans (h4.trans h5)))
      (xI.lift (h4.trans h5)) (nI.lift h5) qI).bind fun h6 o =>
    have l6 := l5.trans h6
    have e6 := h2.trans (h3.trans (h4.trans (h5.trans h6)))
    (gatePending ⟨f.id, hv.1.1.le l6⟩ (e.sends.news.lift e6)).bind fun h7 gN =>
    have l7 := l6.trans h7
    (gateOwns ⟨f.id, hv.1.1.le l7⟩ (e.sends.owns.lift (e6.trans h7))).bind fun h8 gO =>
    have e8 := e6.trans (h7.trans h8)
    (G.andT (e.moved.lift e8) (e.reacted.lift e8)).bind fun h9 c1 =>
    (G.andT (e.applied.lift (e8.trans h9)) c1).bind fun h10 c2 =>
    (G.lit true).bind fun h11 tu =>
    have l6_11 := h7.trans (h8.trans (h9.trans (h10.trans h11)))
    (G.ite ⟨f.id, hv.1.1.le (l6.trans l6_11)⟩ (c2.lift h11) tu).bind fun h12 c3 =>
    (G.andT c3 (o.2.lift (l6_11.trans h12))).bind fun h13 c4 =>
    have l6_13 := l6_11.trans (h12.trans h13)
    have ho := o.1.valid.le l6_13
    have l8_13 := h9.trans (h10.trans (h11.trans (h12.trans h13)))
    .pure (⟨⟨o.1.val.data, o.1.val.tables, o.1.val.nextId, gN.1 ++ o.1.val.news, gO.val ++ o.1.val.owns,
      o.1.val.queued, (f, ev, ()) :: S⟩, ho.1, ho.2.1, ho.2.2.1,
      slotsValid_append_map (gN.2.le (h8.trans l8_13)) ho.2.2.2.1,
      slotsValid_append_map (gO.valid.le l8_13) ho.2.2.2.2.1, ho.2.2.2.2.2.1,
      hS.le (l6.trans l6_13)⟩, c4)

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}
open TermTable

theorem encodeEventStep_keeps (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {t : TermTable} (h0 : senv.tab.Le t) (now : TmIn t .int) (y : TmIn t (L.sort v.event))
    (data : TmIn t (L.sort v.data)) (xs : TablesIn L v.machines t) (n q : TmIn t .int) :
    (encodeEventStep L senv h0 now y data xs n q).Keeps fun X o =>
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ (s : State v) (ev : v.event.den0 T),
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (X.den M y.id) → X.den M now.id = .int s.now →
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (X.den M data.id) →
        MachinesRel X M L v.machines xs.val s.machines →
        (X.Holds M o.applied.tm ∧ X.Holds M o.moved.tm ∧ X.Holds M o.reacted.tm ↔ eventFits L.count s ev) ∧
        (X.Holds M o.applied.tm ∧ X.Holds M o.moved.tm ∧ X.Holds M o.reacted.tm →
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.react s ev).1.data) (X.den M o.data.id) ∧
          MachinesRel X M L v.machines o.tables.val (Step.react s ev).1.machines ∧
          ∀ n0 q0 : Nat, X.den M n.id = .int n0 → X.den M q.id = .int q0 →
            SentAt X M lf v.declared o.sends (Step.react s ev).2 n0 q0) := by
  have hok := senv.ok
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hcd := v.applyContext_isStructureFree
  unfold encodeEventStep
  refine .bind (applyContextT_keeps v.data_isStructureFree hcd _ _ _) fun h1 cT hcT => ?_
  refine .bind (HandlerDef.callIn_keeps hok.code.1.1 v.data_isStructureFree _ _) fun h2 rca hrca => ?_
  refine .bind (.and (encodeMachines_keeps v.machines senv.machines hok.machines _ _ _ _ _ chk.keys)
    (machines_starts v.machines senv.machines hok.machines _ _ _ _ _ chk.keys)) fun h3 oc hoc => ?_
  refine .bind (encodeStarts_keeps chk.sites hshs senv.owners senv.toStepEnv v.machines senv.machines _ _ _ _ _)
    fun h4 sr hsr => ?_
  refine .bind (encodeReactions_keeps chk.sites hshs senv.owners senv.toStepEnv v.data_isStructureFree
    v.event_isStructureFree v.reactions senv.code.reactions _ _ _ _ _ _ _ _ _) fun h5 rr hrr X hX => ?_
  intro M hfits s ev hevX hnow hdata hms
  have x5 := (Grown.le _).trans hX
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  let dat' := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
  obtain ⟨e1, hrt⟩ := hrca X x2 M (((hok.code.1.1.2 M).1).2 hfits) (.inl (s.data, s.now, ()), ev, ())
    ⟨_, _, rfl, relV_up _ _ _ _ (hcT X (h2.trans x2) M s.data s.now hdata hnow), _, _, rfl, relV_up _ _ _ _ hevX, rfl⟩
  have EM := fun hca => (hoc X x3).1 M dat' s.now ev s.machines (hrt hca) hnow hevX hms
  have ER := fun hca => hrr X x5 M dat' s.now ev (hrt hca) hnow hevX
  have hre := react_eq s ev
  refine ⟨⟨fun ⟨p0, p1, p2⟩ => ⟨e1.1 p0, (EM p0).1.1 p1, (ER p0).1.1 p2⟩, fun ⟨p0, p1, p2⟩ =>
    have hca := e1.2 p0
    ⟨hca, (EM hca).1.2 p1, (ER hca).1.2 p2⟩⟩, fun ⟨hca, hcm, hcr⟩ => ⟨by rw [hre]; exact hrt hca, by
      rw [hre]; exact (EM hca).2 hcm, fun n0 q0 hn0 hq0 => ?_⟩⟩
  obtain ⟨reqss, hstarts, hfls⟩ := (hoc X x3).2 M dat' s.now ev s.machines (hrt hca) hnow hevX hms hcm
  have hsent : ∀ x ∈ reqss.toList.flatten, x.2.Reach P ∧ ShapedFrom lf.shapes v.declared x.1 x.2 := by
    intro x hx
    rw [hfls] at hx
    obtain ⟨reqs, he, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨sm, hsm, rfl⟩ := List.mem_map.1 he
    exact ⟨Step.machineStep_reach dat' s.now ev sm.1 sm.2 (chk.machines _ (PerMachine.fst_mem hsm)) x hx,
      hshp x (Step.machineStep_from dat' s.now ev sm.1 sm.2 (PerMachine.fst_mem hsm) x hx)⟩
  have h1 := hsr X x4 M reqss hstarts (fun x hx => (hsent x hx).1) (fun x hx => (hsent x hx).2) n0 q0 hn0 hq0
  rw [show (Step.react s ev).2 = reqss.toList.flatten ++ reactionRequests v.reactions ev dat' s.now by rw [hfls, hre]; rfl]
  exact .append h1 fun n1 q1 hn1 hq1 => (ER hca).2 chk.reactions
    (fun x hx req he => hshp _ (Step.reaction_from hx he)) n1 q1 hn1 hq1 hcr

theorem encodeEvents_keeps (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) :
    (S : List (Slot [L.sort v.event])) → {t : TermTable} → (h0 : senv.tab.Le t) → (hS : SlotsValid t S) →
    (now : TmIn t .int) → (data : TmIn t (L.sort v.data)) → (xs : TablesIn L v.machines t) → (n q : TmIn t .int) →
    (encodeEvents L senv S h0 hS now data xs n q).Keeps fun X r =>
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
    refine Grown.Keeps.bind (encodeEventStep_keeps chk senv h0 now
      ⟨ev.id, hv.1.2.1⟩ data xs n q) fun {t1} h1 e hE => ?_
    refine Grown.Keeps.bind (G.ite_keeps _ _ _) fun {t2} h2 dI hdI => ?_
    have l2 := h1.trans h2
    refine Grown.Keeps.bind (TablesIn.ite_keeps _ _ _) fun {t3} h3 xI hxI => ?_
    have l3 := l2.trans h3
    refine Grown.Keeps.bind (G.ite_keeps _ _ _) fun {t4} h4 nI hnI => ?_
    have l4 := l3.trans h4
    refine Grown.Keeps.bind (G.ite_keeps _ _ _) fun {t5} h5 qI hqI => ?_
    refine Grown.Keeps.bind (encodeEvents_keeps chk senv S _ _ _ _ _ _ _) fun {t6} h6 o hO => ?_
    have l6 := l4.trans (h5.trans h6)
    have e6 := h2.trans (h3.trans (h4.trans (h5.trans h6)))
    refine Grown.Keeps.bind (gatePending_keeps _ _) fun {t7} h7 gN hgN => ?_
    refine Grown.Keeps.bind (gateOwns_keeps _ _) fun {t8} h8 gO hgO => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun {t9} h9 c1 hc1 => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun {t10} h10 c2 hc2 => ?_
    refine Grown.Keeps.bind (G.lit_holds _) fun {t11} h11 tu htu => ?_
    refine Grown.Keeps.bind (G.ite_keeps _ _ _) fun {t12} h12 c3 hc3 => ?_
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
    have GN := hgN X x7
    have GO := hgO X x8
    have hdI' := hdI X x2 M
    have hnI' := hnI X x4 M
    have hqI' := hqI X x5 M
    have hc3' := hc3 X x12 M
    have hxI' := hxI X x3 M
    dsimp only at hxI'
    rw [hfb, toBool_bool] at hdI' hnI' hqI' hc3' hxI'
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
    have h3 : X.Holds M c3.tm ↔ X.Holds M e.applied.tm ∧ X.Holds M e.moved.tm ∧ X.Holds M e.reacted.tm := by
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
    simp only [Step.reactAll]
    rw [externalRequests_append, queuedOf_append, List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨r1, r2, r3, newsRel_append (newsRel_gate hfb GN k2) r4, r5, ownRel_append (ownRel_gate hfb GO k4) r6⟩

end

end Tazuna.Smt
