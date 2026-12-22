import Tazuna.Semantics.ReactAll
import Tazuna.Semantics.Checked
import Tazuna.Smt.Reactions
import Tazuna.Smt.EventMachines
import Tazuna.Smt.Admit

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- The part of a state that events change: its data, its machines' tables, and how many requests are sent and queued. -/
structure Running (L : Layout) (v : ServiceV T) where
  data : Tm (L.sort v.data)
  tables : PerMachine (fun m => Tm (L.sort m.table)) v.machines
  nextId : Tm .int
  queued : Tm .int

structure EventsOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) extends Running L v where
  news : List (PendingSlot L T)
  owns : List (OwnSlot L v.event)
  events : List (Slot [L.sort v.event])

section
variable {L : Layout} {v : ServiceV T}

structure Running.Valid (X : TermTable) (R : Running L v) : Prop where
  data : R.data.Valid X
  tables : ∀ p ∈ R.tables.toSigma, p.2.Valid X
  nextId : R.nextId.Valid X
  queued : R.queued.Valid X

theorem Running.Valid.le {X X' : TermTable} {R : Running L v} (h : R.Valid X) (hle : X.Le X') : R.Valid X' :=
  ⟨h.data.le hle, fun p hp => (h.tables p hp).le hle, h.nextId.le hle, h.queued.le hle⟩

instance : Stays (α := Running L v) Running.Valid := ⟨fun h hle => h.le hle⟩

variable (L v) in
abbrev RunningIn := In (α := Running L v) Running.Valid

@[inline] def RunningIn.of {t : TermTable} (data : TmIn t (L.sort v.data)) (tables : TablesIn L v.machines t)
    (nextId queued : TmIn t .int) : RunningIn L v t :=
  ⟨⟨data.tm, tables.val, nextId.tm, queued.tm⟩, data.valid, tables.valid, nextId.valid, queued.valid⟩

namespace RunningIn
variable {t : TermTable} (R : RunningIn L v t)

@[inline] def data : TmIn t (L.sort v.data) := ⟨R.val.data.id, R.valid.data⟩
@[inline] def tables : TablesIn L v.machines t := ⟨R.val.tables, R.valid.tables⟩
@[inline] def nextId : TmIn t .int := ⟨R.val.nextId.id, R.valid.nextId⟩
@[inline] def queued : TmIn t .int := ⟨R.val.queued.id, R.valid.queued⟩

/-- `R` where the condition holds, `R'` elsewhere. -/
def ite (c : TmIn t .bool) (R R' : RunningIn L v t) : Build t (RunningIn L v) :=
  (G.ite c R.data R'.data).bind fun h1 d =>
  (TablesIn.ite (c.lift h1) (R.tables.lift h1) (R'.tables.lift h1)).bind fun h2 x =>
  (G.ite (c.lift (by le_chain)) (R.nextId.lift (by le_chain)) (R'.nextId.lift (by le_chain))).bind fun h3 n =>
  (G.ite (c.lift (by le_chain)) (R.queued.lift (by le_chain)) (R'.queued.lift (by le_chain))).bind fun h4 q =>
  .pure (.of (d.lift (by le_chain)) (x.lift (by le_chain)) (n.lift h4) q)

end RunningIn

/-- The state's part that events change, with `q` own requests queued. -/
@[inline] def StateIn.running {t : TermTable} (S : StateIn L v t) (q : TmIn t .int) : RunningIn L v t :=
  .of S.data S.tables S.nextId q

/-- The data and the machines of `s`, as `R`'s terms mean them in `M`. -/
structure Running.Reads (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} (R : Running L v) (s : State v) : Prop where
  data : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (X.den M R.data.id)
  machines : MachinesRel X M L v.machines R.tables s.machines

/-- `R`'s counters are `n` and `q` in `M`. -/
structure Running.Counts (X : TermTable) (M : SolverModel) (R : Running L v) (n q : Nat) : Prop where
  nextId : X.den M R.nextId.id = .int (n : Int)
  queued : X.den M R.queued.id = .int (q : Int)

/-- `s` as the terms mean it in `M`: the time, the next fresh name, and what `R` says, with `q` own requests queued. -/
structure Running.At (X : TermTable) (M : SolverModel) (L : Layout) (now fresh : Tm .int) (R : Running L v) (s : State v)
    (q : Nat) : Prop where
  now : X.den M now.id = .int s.now
  fresh : X.den M fresh.id = .int (Int.ofNat s.fresh)
  reads : R.Reads X M L s
  counts : R.Counts X M s.nextId q

theorem RunningIn.ite_keeps {t : TermTable} (c : TmIn t .bool) (R R' : RunningIn L v t) :
    (ite c R R').Keeps fun X r => ∀ M, let R := if (X.den M c.id).toBool then R.val else R'.val
      (∀ s, R.Reads X M L s → r.val.Reads X M L s) ∧ ∀ n q, R.Counts X M n q → r.val.Counts X M n q := by
  unfold ite
  refine Build.Keeps.bind (G.ite_keeps _ _ _) fun h1 d hd => ?_
  refine Build.Keeps.bind (TablesIn.ite_keeps _ _ _) fun h2 x hx => ?_
  refine Build.Keeps.bind (G.ite_keeps _ _ _) fun h3 n hn => ?_
  refine Build.Keeps.bind (G.ite_keeps _ _ _) fun h4 q hq => fun X hX M => ?_
  have hd := hd X (by le_chain) M
  have hx := hx X (by le_chain) M
  have hn := hn X (by le_chain) M
  have hq := hq X (by le_chain) M
  dsimp only [Build.pure]
  simp only [TmIn.lift_id] at hn hq hx
  cases hb : (X.den M c.id).toBool <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hd hx hn hq ⊢ <;> exact
    ⟨fun s hs => ⟨hd.symm ▸ hs.data, hx _ hs.machines⟩, fun a b hs => ⟨hn.trans hs.nextId, hq.trans hs.queued⟩⟩

end

/-- Every term of the events' output is in `X`. -/
structure EventsOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : EventsOut L v lf) : Prop
    extends o.toRunning.Valid X where
  news : AllIn (SlotOf PendingSlot.slot) X o.news
  owns : AllIn (SlotOf OwnSlot.slot) X o.owns
  events : SlotsValid X o.events

theorem EventsOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {X X' : TermTable}
    {o : EventsOut L v lf} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨h.toValid.le hle, h.news.le hle, h.owns.le hle, h.events.le hle⟩

instance {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} : Stays (α := EventsOut L v lf) EventsOut.Valid :=
  ⟨fun h hle => h.le hle⟩

/-- The events' output whose terms are in `u`: the plain record with one proof. -/
abbrev EventsIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) := In (α := EventsOut L v lf) EventsOut.Valid

@[inline] def EventsIn.news {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (o : EventsIn L v lf t) :
    SlotsBy (PendingSlot.slot (L := L) (T := T)) t := ⟨o.val.news, o.valid.news⟩

@[inline] def EventsIn.owns {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (o : EventsIn L v lf t) :
    OwnsIn L v.event t := ⟨o.val.owns, o.valid.owns⟩

@[inline] def EventsIn.running {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (o : EventsIn L v lf t) :
    RunningIn L v t := ⟨o.val.toRunning, o.valid.toValid⟩

/-- The output of no events: `R` as it is. -/
@[inline]
def RunningIn.quiet {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (R : RunningIn L v t) : EventsIn L v lf t :=
  ⟨⟨R.val, [], [], []⟩, R.valid, AllIn.nil, AllIn.nil, AllIn.nil⟩

section
variable (L : Layout) {P : List (AnySite T)}

/-- A request's `on_response` at the captured environment `σ` and the answer `ans`: the events it returns as slots,
its environment's fitting condition, and its application's. -/
def encodeOnResponse {e r : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e]) {X0 : TermTable}
    {site : StructureFreeSite T Γ (Ty.fn [r] (.list e))} {d : SiteDef T L Γ [r] (.list e)} (hd : d.Ok X0 site)
    {t : TermTable} (h0 : X0.Le t) (σ : CodesIn L Γ t) (ans : CodeIn L r t) :
    Build t (fun u => SlotsIn u [L.sort e] × TmIn u .bool × TmIn u .bool) :=
  (SiteDef.callOpen hd.built h0 σ ans.single).bind fun _ o =>
  (G.knownSlots (L.dtOf (.list e)) EL.dt EL.n [L.sort e] (CodeIn.term rfl o.1)).bind fun h2 S =>
  .pure (S, o.2.1.lift h2, o.2.2.lift h2)

end

section
variable {L : Layout} {M : SolverModel} {e : Ty} {X : TermTable} {ss : List SmtSort} {st : TermTable}
open TermTable

theorem encodeOnResponse_keeps {r : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e]) {X0 : TermTable}
    {site : StructureFreeSite T Γ (Ty.fn [r] (.list e))} {d : SiteDef T L Γ [r] (.list e)} (hd : d.Ok X0 site)
    (he : e.isStructureFree T = true) (hr : r.isStructureFree T = true) {t : TermTable} (h0 : X0.Le t) (σ : CodesIn L Γ t)
    (ans : CodeIn L r t) :
    (encodeOnResponse L EL hd h0 σ ans).Keeps fun X o =>
      ∀ M env (a : r.den0 T), Rels (T := T) M L t Γ (Ty.up _ site.hΓ env) σ.val →
        Smt.Rel (T := T) M L t r (Ty.up _ hr a) ans.val →
        (X.Holds M o.2.1.tm ↔ ((site.fn env).fits L.count).1) ∧
        (X.Holds M o.2.1.tm → (X.Holds M o.2.2.tm ↔ (site.fn env).appFits L.count ⟨a, ()⟩)) ∧
        (X.Holds M o.2.1.tm → X.Holds M o.2.2.tm →
          ∃ sv, SlotsDen X M o.1.val sv ∧ Holds2 (EBag (T := T) L e) (((site.fn env).fn ⟨a, ()⟩).map (Ty.up _ he)) sv) := by
  unfold encodeOnResponse
  refine Build.Keeps.bind (SiteDef.callOpen_exact hd h0 σ ans.single) fun h1 o ho => ?_
  refine Build.Keeps.bind (G.knownList_keeps EL.h _) fun h2 LS hLS => fun X hX M env a hσr hacr => ?_
  dsimp only [Build.pure]
  have hX1 := h2.trans hX
  have hta : (Ty.tuple [r]).isStructureFree T = true := by simp [hr]
  have hle : (Ty.list e).isStructureFree T = true := by simp [he]
  obtain ⟨c1, c2, c3⟩ := ho X (by le_chain) M env hσr _ (rels1 hr hta hacr)
  refine ⟨c1, c2, fun h1 h2 => ?_⟩
  have hevs := c3 h1 h2
  erw [(site.fn env).eval_up hta hle] at hevs
  obtain ⟨sv, hS, hh⟩ := hLS X ((Build.le _).trans hX) M _ ((rel_term rfl _ hX1).1 hevs)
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

@[inline] def EventStepIn.running {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {t : TermTable} (e : EventStepIn L v lf t) :
    RunningIn L v t := .of e.data e.tables e.sends.nextId e.sends.queued

section
variable (L : Layout) {P : List (AnySite T)}

/-- One event applied: the data `apply` gives, the machines' tables after they react, and what the reactions send. -/
def encodeEventStep {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {t : TermTable} (h0 : senv.tab.Le t) (now : TmIn t .int) (ev : TmIn t (L.sort v.event)) (R : RunningIn L v t) :
    Build t (EventStepIn L v lf) :=
  have hok := senv.ok
  (applyContextT L senv.applyContext R.data now).bind fun h1 cT =>
  (HandlerDef.callIn hok.code.service.apply (by le_chain) ⟨(cT.tm, ev.tm, ()), cT.valid, ev.valid.le h1, trivial⟩).bind fun h2 rca =>
  (encodeMachines v.machines senv.machines hok.machines (by le_chain) (R.tables.lift (by le_chain)) rca.1 (now.lift (by le_chain)) (ev.lift (by le_chain))).bind
    fun h3 oc =>
  let dflt : TmIn _ (L.sort (pendingEntry T)) := ⟨senv.pdflt.id, hok.pdflt.le (by le_chain)⟩
  (encodeStarts L lf senv.owners senv.toStepEnv v.machines senv.machines (oc.1.val.map (·.starts)) oc.1.valid.starts dflt
    (R.nextId.lift (by le_chain)) (R.queued.lift (by le_chain))).bind fun h4 sr =>
  (encodeReactions L lf senv.owners senv.toStepEnv v.reactions senv.code.reactions hok.code.reactions senv.reactions
    (by le_chain) (rca.1.lift (by le_chain)) (now.lift (by le_chain)) (ev.lift (by le_chain)) (dflt.lift h4) sr.nextId sr.queued).bind fun h5 rr =>
  .pure ⟨rca.1.lift (by le_chain), ⟨oc.1.val.map (·.table), fun p hp => (oc.1.valid.tables p hp).le (by le_chain)⟩,
    sr.append h5 rr.1, rca.2.lift (by le_chain), oc.2.lift (by le_chain), rr.2⟩

/-- The events the slots hold applied in order, and their condition. -/
def encodeEvents {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) :
    (S : List (Slot [L.sort v.event])) → {t : TermTable} → senv.tab.Le t → SlotsValid t S → (now : TmIn t .int) →
    RunningIn L v t → Build t (fun u => EventsIn L v lf u × TmIn u .bool)
  | [], _, _, _, _, R => (G.lit true).bind fun h1 c => .pure (RunningIn.quiet (R.lift h1), c)
  | (f, ev, ()) :: S, _, h0, hS, now, R =>
    have hv := AllIn.cons_iff.1 hS
    (encodeEventStep L senv h0 now ⟨ev.id, hv.1.2.1⟩ R).bind fun h1 e =>
    (RunningIn.ite ⟨f.id, hv.1.1.le h1⟩ e.running (R.lift h1)).bind fun h2 R' =>
    (encodeEvents senv S (by le_chain) (hv.2.le (by le_chain)) (now.lift (by le_chain)) R').bind fun h6 o =>
    (gatePending ⟨f.id, hv.1.1.le (by le_chain)⟩ (e.sends.news.lift (by le_chain))).bind fun h7 gN =>
    (gateOwns ⟨f.id, hv.1.1.le (by le_chain)⟩ (e.sends.owns.lift (by le_chain))).bind fun h8 gO =>
    (G.andT (e.moved.lift (by le_chain)) (e.reacted.lift (by le_chain))).bind fun h9 c1 =>
    (G.andT (e.applied.lift (by le_chain)) c1).bind fun h10 c2 =>
    (G.lit true).bind fun h11 tu =>
    (G.ite ⟨f.id, hv.1.1.le (by le_chain)⟩ (c2.lift h11) tu).bind fun h12 c3 =>
    (G.andT c3 (o.2.lift (by le_chain))).bind fun h13 c4 =>
    have ho := o.1.valid.le (by le_chain)
    .pure (⟨⟨o.1.val.toRunning, gN.1 ++ o.1.val.news, gO.val ++ o.1.val.owns, (f, ev, ()) :: S⟩, ho.toValid,
      AllIn.append_iff.2 ⟨gN.2.le (by le_chain), ho.news⟩,
      AllIn.append_iff.2 ⟨gO.valid.le (by le_chain), ho.owns⟩,
      hS.le (by le_chain)⟩, c4)

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}
open TermTable

theorem encodeEventStep_keeps (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {t : TermTable} (h0 : senv.tab.Le t) (now : TmIn t .int) (y : TmIn t (L.sort v.event)) (R : RunningIn L v t) :
    (encodeEventStep L senv h0 now y R).Keeps fun X o =>
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ (s : State v) (ev : v.event.den0 T),
        RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (X.den M y.id) → X.den M now.id = .int s.now → R.val.Reads X M L s →
        (X.Holds M o.applied.tm ∧ X.Holds M o.moved.tm ∧ X.Holds M o.reacted.tm ↔ eventFits L.count s ev) ∧
        (X.Holds M o.applied.tm ∧ X.Holds M o.moved.tm ∧ X.Holds M o.reacted.tm →
          o.running.val.Reads X M L (Step.react s ev).1 ∧
          ∀ n0 q0 : Nat, R.val.Counts X M n0 q0 →
            SentAt X M lf v.declared o.sends (Step.react s ev).2 n0 q0) := by
  have hok := senv.ok
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hcd := v.applyContext_isStructureFree
  unfold encodeEventStep
  refine .bind (applyContextT_keeps v.data_isStructureFree hcd _ _ _) fun h1 cT hcT => ?_
  refine .bind (HandlerDef.callIn_exact hok.code.service.apply v.data_isStructureFree _ _) fun h2 rca hrca => ?_
  refine .bind (.and (encodeMachines_keeps v.machines senv.machines hok.machines _ _ _ _ _ chk.keys)
    (machines_starts v.machines senv.machines hok.machines _ _ _ _ _ chk.keys)) fun h3 oc hoc => ?_
  refine .bind (encodeStarts_keeps chk.sites hshs senv.owners senv.toStepEnv v.machines senv.machines _ _ _ _ _)
    fun h4 sr hsr => ?_
  refine .bind (encodeReactions_keeps chk.sites hshs senv.owners senv.toStepEnv v.data_isStructureFree
    v.event_isStructureFree v.reactions senv.code.reactions _ _ _ _ _ _ _ _ _) fun h5 rr hrr X hX => ?_
  intro M hfits s ev hevX hnow ⟨hdata, hms⟩
  have x5 := (Build.le _).trans hX
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  let dat' := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
  obtain ⟨e1, hrt⟩ := hrca X x2 M (((hok.code.service.apply.means M).1).2 hfits) (.inl (s.data, s.now, ()), ev, ())
    ⟨_, _, rfl, relV_up _ _ _ _ (hcT X (by le_chain) M s.data s.now hdata hnow), _, _, rfl, relV_up _ _ _ _ hevX, rfl⟩
  have EM := fun hca => (hoc X x3).1 M dat' s.now ev s.machines (hrt hca) hnow hevX hms
  have ER := fun hca => hrr X x5 M dat' s.now ev (hrt hca) hnow hevX
  have hre := react_eq s ev
  refine ⟨⟨fun ⟨p0, p1, p2⟩ => ⟨e1.1 p0, (EM p0).1.1 p1, (ER p0).1.1 p2⟩, fun ⟨p0, p1, p2⟩ =>
    have hca := e1.2 p0
    ⟨hca, (EM hca).1.2 p1, (ER hca).1.2 p2⟩⟩, fun ⟨hca, hcm, hcr⟩ => ⟨⟨by rw [hre]; exact hrt hca, by
      rw [hre]; exact (EM hca).2 hcm⟩, fun n0 q0 ⟨hn0, hq0⟩ => ?_⟩⟩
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
    (now : TmIn t .int) → (R : RunningIn L v t) →
    (encodeEvents L senv S h0 hS now R).Keeps fun X r =>
      r.1.val.events = S ∧
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ sv, SlotsDen X M S sv → ∀ evs : List (v.event.den0 T),
        Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv → ∀ s : State v,
        X.den M now.id = .int s.now → R.val.Reads X M L s →
        (X.Holds M r.2.tm ↔ eventsFit L.count s evs) ∧
        (∀ n0 q0 : Nat, R.val.Counts X M n0 q0 → X.Holds M r.2.tm →
          r.1.val.Reads X M L (Step.reactAll s evs).1 ∧
          r.1.val.Counts X M (n0 + (Step.externalRequests (Step.reactAll s evs).2).length)
            (q0 + (Step.queuedOf (Step.reactAll s evs).2).length) ∧
          NewsRel X M L lf v.declared r.1.val.news (Step.externalRequests (Step.reactAll s evs).2) n0 ∧
          OwnRel X M L r.1.val.owns (Step.queuedOf (Step.reactAll s evs).2) q0)
  | [], t, _, _, _, R => by
    simp only [encodeEvents]
    refine Build.Keeps.bind (G.lit_holds _) fun {t1} h1 c hc => fun X hX =>
      ⟨rfl, fun M _ sv hS evs hev s _ hR => ?_⟩
    cases sv with
    | cons _ _ => exact hS.elim
    | nil =>
    cases evs with
    | cons _ _ => exact hev.elim
    | nil =>
    dsimp only [Build.pure]
    refine ⟨by simp [hc X hX M, eventsFit], fun n0 q0 hn _ => ?_⟩
    exact ⟨hR, hn, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp [Step.reactAll], trivial⟩,
      ownRel_nil _⟩
  | (f, ev, ()) :: S, t, h0, hS, now, R => by
    have hv := AllIn.cons_iff.1 hS
    simp only [encodeEvents]
    refine Build.Keeps.bind (encodeEventStep_keeps chk senv h0 now ⟨ev.id, hv.1.2.1⟩ R) fun {t1} h1 e hE => ?_
    refine Build.Keeps.bind (RunningIn.ite_keeps _ _ _) fun {t5} h5 R' hR' => ?_
    refine Build.Keeps.bind (encodeEvents_keeps chk senv S _ _ _ _) fun {t6} h6 o hO => ?_
    refine Build.Keeps.bind (gatePending_keeps _ _) fun {t7} h7 gN hgN => ?_
    refine Build.Keeps.bind (gateOwns_keeps _ _) fun {t8} h8 gO hgO => ?_
    refine Build.Keeps.bind (G.andT_holds _ _) fun {t9} h9 c1 hc1 => ?_
    refine Build.Keeps.bind (G.andT_holds _ _) fun {t10} h10 c2 hc2 => ?_
    refine Build.Keeps.bind (G.lit_holds _) fun {t11} h11 tu htu => ?_
    refine Build.Keeps.bind (G.ite_keeps _ _ _) fun {t12} h12 c3 hc3 => ?_
    refine Build.Keeps.bind (G.andT_holds _ _) fun {t13} h13 c4 hc4 => fun X hX => ?_
    dsimp only [Build.pure]
    refine ⟨rfl, fun M hfits sv hSD evs hev s hnow hR => ?_⟩
    cases sv with
    | nil => exact hSD.elim
    | cons p sv =>
    obtain ⟨b, vs⟩ := p
    obtain ⟨hfb, hys, hS'⟩ := hSD
    have GN := hgN X (by le_chain)
    have GO := hgO X (by le_chain)
    have hR'' := hR' X (by le_chain) M
    have hc3' := hc3 X (by le_chain) M
    dsimp only at hR''
    rw [hfb, toBool_bool] at hc3' hR''
    have IH := (hO X (by le_chain)).2 M hfits sv hS'
    have hc4H := hc4 X hX M
    simp only [TmIn.lift_tm] at hc4H
    cases b with
    | false =>
      have hev' : Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv := hev
      have H := IH evs hev' s hnow (hR''.1 _ hR)
      have h3 : X.Holds M c3.tm := by
        have := htu X (by le_chain) M
        unfold Holds at this ⊢; rw [show c3.tm.id = c3.id from rfl, hc3']; exact this.2 rfl
      rw [hc4H]
      refine ⟨⟨fun h => H.1.1 h.2, fun h => ⟨h3, H.1.2 h⟩⟩, fun n0 q0 hn hc => ?_⟩
      obtain ⟨r1, r2, r3, r4⟩ := H.2 n0 q0 (hR''.2 _ _ hn) hc.2
      refine ⟨r1, r2, ?_, ?_⟩
      · simpa using newsRel_append (newsRel_gate_false hfb GN n0) (by simpa using r3)
      · simpa using ownRel_append (ownRel_gate_false hfb GO q0) (by simpa using r4)
    | true =>
    match evs, hev with
    | e0 :: evs, ⟨⟨z, hz, hez⟩, hrest⟩ =>
    have hevX : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree e0) (X.den M ev.id) := by
      have h := hys.trans hz
      simp only [SlotItems.dens, List.cons.injEq, and_true] at h
      exact h ▸ hez
    have EV := hE X (by le_chain) M hfits s e0 hevX hnow hR
    have h3 : X.Holds M c3.tm ↔ X.Holds M e.applied.tm ∧ X.Holds M e.moved.tm ∧ X.Holds M e.reacted.tm := by
      have h2' := hc2 X (by le_chain) M
      have h1' := hc1 X (by le_chain) M
      have h3' : X.Holds M c3.tm ↔ X.Holds M c2.tm := by
        unfold Holds; rw [show c3.tm.id = c3.id from rfl, hc3']; exact Iff.rfl
      rw [h3', h2', h1']; exact Iff.rfl
    have H := fun hA => IH evs hrest (Step.react s e0).1 hnow (hR''.1 _ (EV.2 hA).1)
    rw [hc4H, h3]
    refine ⟨⟨fun ⟨hA, hc⟩ => ⟨EV.1.1 hA, (H hA).1.1 hc⟩, fun ⟨hA, hc⟩ => ⟨EV.1.2 hA, (H (EV.1.2 hA)).1.2 hc⟩⟩,
      fun n0 q0 hn ⟨hA, hc⟩ => ?_⟩
    obtain ⟨k1, k2, k3, k4⟩ := (EV.2 hA).2 n0 q0 hn
    obtain ⟨r1, r2, r3, r4⟩ := (H hA).2 _ _ (hR''.2 _ _ ⟨k1, k3⟩) hc
    simp only [Step.reactAll]
    rw [externalRequests_append, queuedOf_append, List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨r1, r2, newsRel_append (newsRel_gate hfb GN k2) r3, ownRel_append (ownRel_gate hfb GO k4) r4⟩

end

end Tazuna.Smt
