import Tazuna.Smt.Events
import Tazuna.Smt.Command

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure DecideOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (rej : Ty) where
  ok : Term .bool
  rejection : Term (L.sort rej)
  after : EventsOut L v lf
  ensures : List (String × Term .bool)

section
variable (L : Layout) {P : List (AnySite T)}

theorem _root_.Tazuna.Ir.Side.commandContext_termCoded {d i : Ty} (s : Side) :
    (s.commandContext d i).termCoded = true := by
  cases s <;> rfl

def encodeDecideWith (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (events : EventsFn L v lf) {side : Side}
    (x : CommandEntry T v.data v.event side) (cc : CommandCode L x) (D : Found L (Ty.result (.list v.event) x.rejection))
    (A : Found L (side.after v.data x.payload)) (ctx : Code L (side.commandContext v.data x.payload))
    (now : Term .int) (data : Term (L.sort v.data)) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (n q : Term .int) : DecideOut L v lf x.rejection × Term .bool :=
  let (o, c2) := cc.decide.callOpen (ctx, ())
  let r := Term.share (D.view o)
  let ok := Term.testK D.d 0 r
  let (o, c3) := events now
    (knownOkSlots D.d (L.dtOf (.list v.event)) senv.events.dt senv.events.n [L.sort v.event] r) data xs n q
  let (ensures, c4) := cc.ensures.apply
    (encodeAfter L A (Code.sorted (side.commandContext v.data x.payload) ctx (Side.commandContext_termCoded side)) o.data)
  (⟨ok, (Term.caseK D.d 1 0 r).2, o, ensures⟩, andT c2 (andT c3 (.ite ok c4 tt)))

def encodeDecide (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf) {side : Side}
    (x : CommandEntry T v.data v.event side) (cc : CommandCode L x) (D : Found L (Ty.result (.list v.event) x.rejection))
    (A : Found L (side.after v.data x.payload))
    (apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data) (ctx : Code L (side.commandContext v.data x.payload))
    (now : Term .int) (data : Term (L.sort v.data)) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (n q : Term .int) : DecideOut L v lf x.rejection × Term .bool :=
  encodeDecideWith L v lf senv (encodeEvents L v lf senv apply) x cc D A ctx now data xs n q

end

theorem toBool_bool (b : Bool) : (Val.bool b).toBool = b := rfl

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem gate_false_events {f : Term .bool} (hf : f.denote M = .bool false) :
    (S : List (Slot [L.sort v.event])) → ∃ sv, SlotsDen M (gateSlots f S) sv ∧ Holds2 (EBag (T := T) L v.event) [] sv
  | [] => ⟨[], trivial, by simp [Holds2, occupied, Forall2]⟩
  | (_, xs) :: S => by
    obtain ⟨sv, hS, hh⟩ := gate_false_events hf S
    exact ⟨(false, SlotItems.denotes M xs) :: sv, ⟨by simp [Term.denote, hf, Val.toBool], rfl, hS⟩,
      by simpa [Holds2, occupied] using hh⟩

def EventsRel (M : SolverModel) (L : Layout) (S : List (Slot [L.sort v.event])) (evs : List (v.event.den0 T)) : Prop :=
  ∃ sv, SlotsDen M S sv ∧ Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv

theorem eventsRel_nil : EventsRel M L ([] : List (Slot [L.sort v.event])) ([] : List (v.event.den0 T)) :=
  ⟨[], trivial, by simp [Holds2, occupied, Forall2]⟩

theorem eventsRel_append {S S' : List (Slot [L.sort v.event])} {evs evs' : List (v.event.den0 T)} (h : EventsRel M L S evs)
    (h' : EventsRel M L S' evs') : EventsRel M L (S ++ S') (evs ++ evs') := by
  obtain ⟨sv, hS, hh⟩ := h
  obtain ⟨sv', hS', hh'⟩ := h'
  exact ⟨sv ++ sv', slotsDen_append hS hS', by simpa using holds2_append hh hh'⟩

theorem eventsRel_gate {f : Term .bool} (hf : f.denote M = .bool true) {S : List (Slot [L.sort v.event])} {evs : List (v.event.den0 T)}
    (h : EventsRel M L S evs) : EventsRel M L (gateSlots f S) evs := by
  obtain ⟨sv, hS, hh⟩ := h
  exact ⟨sv, gate_true hf hS, hh⟩

theorem eventsRel_gate_false {f : Term .bool} (hf : f.denote M = .bool false) (S : List (Slot [L.sort v.event])) :
    EventsRel M L (gateSlots f S) ([] : List (v.event.den0 T)) :=
  gate_false_events hf S

theorem newsRel_writes {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} {news : List (PendingSlot L T)}
    {reqs : List (Requester T × RequestV T v.event)} {n0 : Nat} (h : NewsRel M L lf ds news reqs n0) :
    ∃ ps, Forall2 (Step.Writes ds) (reqs.zipIdx n0) ps := by
  obtain ⟨sv, zs, -, -, -, xs, hp, hq⟩ := h
  have h1 : Forall2 (Step.Writes ds) xs (zs.map fun z => pendingOf lf.shapes z.1 (lf.entry z.2)) :=
    forall2_map_right _ (fun _ _ hw => hw.2) hq
  obtain ⟨ps, -, h2⟩ := forall2_perm hp (forall2_flip h1)
  exact ⟨ps, forall2_flip h2⟩

theorem loop_apply {v : ServiceV T} [Runnable v] {P : List (AnySite T)} (chk : Checked P v)
    {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} (happ : v.apply.define L apply.hps apply.hr = .ok apply)
    (hca : Holds M apply.fits) (senv : ServiceEnv L P v lf) (a : Step.Acc v) {now : Term .int} (hnow : now.denote M = .int a.state.now)
    {S : List (Slot [L.sort v.event])} {sv : List (Bool × List Val)} (hS : SlotsDen M S sv)
    {evs : List (v.event.den0 T)} (hev : Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv)
    {data : Term (L.sort v.data)} (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (data.denote M))
    {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines} (hms : MachinesRel M L v.machines xs a.state.machines)
    {n q : Term .int} {q0 : Nat} (hn : n.denote M = .int (Int.ofNat a.state.nextId)) (hq : q.denote M = .int q0)
    {o : EventsOut L v lf} {c : Term .bool} (henc : encodeEvents L v lf senv apply now S data xs n q = (o, c))
    (hc : Holds M c) :
    let reqs := (Step.reactAll a.state evs).2
    RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll a.state evs).1.data) (o.data.denote M) ∧
      MachinesRel M L v.machines o.tables (Step.reactAll a.state evs).1.machines ∧
      o.nextId.denote M = .int ((a.state.nextId + (Step.externalRequests reqs).length : Nat) : Int) ∧
      NewsRel M L lf v.declared o.news (Step.externalRequests reqs) a.state.nextId ∧
      o.queued.denote M = .int ((q0 + (Step.queuedOf reqs).length : Nat) : Int) ∧
      OwnRel M L o.owns (Step.queuedOf reqs) q0 ∧
      ∀ ps, (hps : Forall2 (Step.Writes v.declared) ((Step.externalRequests reqs).zipIdx a.state.nextId) ps) →
        Step.applyEvents a evs = (((a.reacted evs).wrote ps (a.state.nextId + (Step.externalRequests reqs).length)
          (Nat.le_trans (Nat.le_of_eq (Step.reactAll_nextId a.state evs)) (Nat.le_add_right _ _))
          (Step.writes_lt hps) (fun p hp => (Step.reactAll_nextId a.state evs).symm ▸ Step.writes_ge hps p hp)
          (Step.writes_nodup hps)).queued (Step.queuedOk reqs (Step.reactAll_ok _ _))) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (events_encode chk hshs hshp happ hca senv S sv hS evs hev
    a.state hnow hdata hms henc).2 hn hq hc
  exact ⟨r1, r2, r3, r4, r5, r6, fun ps hps => Step.applyEvents_requests evs a ps hps⟩


def AccRel {v : ServiceV T} (M : SolverModel) (L : Layout) (lf : LayoutFacts v) (a : Step.Acc v)
    (o : EventsOut L v lf) (fresh : Term .int) (q0 : Nat) (r : Except Fault (Step.Acc v)) : Prop :=
  ∃ (dat : v.data.den0 T) (ms : Step.Machines v.machines) (fr : Nat) (evs : List (v.event.den0 T))
    (reqs : List (Requester T × RequestV T v.event)) (os : List (OwnSend v)),
    (∀ ps, (hps : Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) ps) →
      r = .ok { state := { a.state with data := dat, machines := ms, fresh := fr,
                                         pending := a.state.pending ++ ps, nextId := a.state.nextId + ps.length,
                                         pending_lt := Step.lt_of_append a.state.pending_lt (Nat.le_add_right _ _)
                                           (Step.writes_lt_length hps),
                                         pending_nodup := Step.nodup_of_append a.state.pending_nodup a.state.pending_lt
                                           (Step.writes_nodup hps) (Step.writes_ge hps) },
                events := a.events ++ evs, out := a.out ++ ps.map Step.Pending.line,
                out_lt := Step.lt_of_append a.out_lt (Nat.le_add_right _ _) (Step.lines_lt (Step.writes_lt_length hps)),
                own := a.own ++ os }) ∧
    RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (o.data.denote M) ∧ MachinesRel M L v.machines o.tables ms ∧
    fresh.denote M = .int (fr : Int) ∧
    o.nextId.denote M = .int ((a.state.nextId + reqs.length : Nat) : Int) ∧
    NewsRel M L lf v.declared o.news reqs a.state.nextId ∧
    o.queued.denote M = .int ((q0 + os.length : Nat) : Int) ∧ OwnRel M L o.owns (os.map (·.1)) q0 ∧
    EventsRel M L o.events evs

def QueueCoded (L : Layout) (a : Step.Acc v) : Prop :=
  ∀ y ∈ a.own, ∃ z, RelV L (.dsl .request [v.event]) (RequestV.own y.1) z

theorem AccRel.queueCoded {v : ServiceV T} {lf : LayoutFacts v} {a : Step.Acc v} {o : EventsOut L v lf} {fresh : Term .int}
    {q0 : Nat} {r : Except Fault (Step.Acc v)} (h : AccRel M L lf a o fresh q0 r) (hown : a.own = []) :
    ∀ a1, r = .ok a1 → QueueCoded L a1 := by
  intro a1 hr
  obtain ⟨_, _, _, _, _, os, hr1, -, -, -, -, e5, -, e7, -⟩ := h
  obtain ⟨ps, hps⟩ := newsRel_writes e5
  rw [hr1 ps hps] at hr
  cases hr
  simpa [QueueCoded, hown] using ownRel_coded e7

theorem loop_acc {v : ServiceV T} [Runnable v] {P : List (AnySite T)} (chk : Checked P v)
    {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} (happ : v.apply.define L apply.hps apply.hr = .ok apply)
    (hca : Holds M apply.fits) (senv : ServiceEnv L P v lf) (a : Step.Acc v) {now : Term .int} (hnow : now.denote M = .int a.state.now)
    {S : List (Slot [L.sort v.event])} {sv : List (Bool × List Val)} (hS : SlotsDen M S sv)
    {evs : List (v.event.den0 T)} (hev : Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv)
    {data : Term (L.sort v.data)} (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (data.denote M))
    {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines} (hms : MachinesRel M L v.machines xs a.state.machines)
    {n q fresh : Term .int} {q0 : Nat} (hn : n.denote M = .int (Int.ofNat a.state.nextId)) (hq : q.denote M = .int q0)
    (hfresh : fresh.denote M = .int (Int.ofNat a.state.fresh))
    {o : EventsOut L v lf} {c : Term .bool} (henc : encodeEvents L v lf senv apply now S data xs n q = (o, c))
    (hc : Holds M c) :
    AccRel M L lf a o fresh q0 (.ok (Step.applyEvents a evs)) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, hr⟩ := loop_apply chk hshs hshp happ hca senv a hnow hS hev hdata hms hn hq henc hc
  refine ⟨_, _, a.state.fresh, evs, Step.externalRequests (Step.reactAll a.state evs).2,
    Step.queuedOk (Step.reactAll a.state evs).2 (Step.reactAll_ok _ _), fun ps hps => ?_, r1, r2, hfresh, r3, r4,
    by rw [← Step.queuedOk_val _ (Step.reactAll_ok _ _), List.length_map] at r5; exact r5,
    by rw [Step.queuedOk_val]; exact r6, ⟨sv, by rw [encodeEvents_events S henc]; exact hS, hev⟩⟩
  rw [hr ps hps]
  have hl := forall2_zipIdx_length _ _ hps
  simp only [Step.Acc.wrote, Step.Acc.queued, Step.Acc.reacted, hl, Step.reactAll_pending, Step.reactAll_now, Step.reactAll_fresh]

theorem writes_unique {ds : List (String × (ExternalDeclaredV T))} {e : Ty} :
    {xs : List ((Requester T × RequestV T e) × Nat)} → {ps qs : List (Step.Pending T e)} →
    Forall2 (Step.Writes ds) xs ps → Forall2 (Step.Writes ds) xs qs → ps = qs
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨⟨r, o, hr, ho, rfl⟩, h⟩, ⟨⟨r', o', hr', ho', rfl⟩, h'⟩ => by
    rw [hr] at hr'
    cases hr'
    rw [ho] at ho'
    cases ho'
    rw [writes_unique h h']
  | [], [], _ :: _, _, h | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], _, h => h.elim

theorem AccRel.of_fresh {v : ServiceV T} {lf : LayoutFacts v} {a : Step.Acc v} {k : Nat} {o : EventsOut L v lf} {f : Term .int}
    {q0 : Nat} {r : Except Fault (Step.Acc v)}
    (h : AccRel M L lf { a with state := { a.state with fresh := k } } o f q0 r) : AccRel M L lf a o f q0 r := h

theorem AccRel.ends {v : ServiceV T} {lf : LayoutFacts v} {a a' : Step.Acc v} {o : EventsOut L v lf} {f : Term .int} {q0 : Nat}
    (h : AccRel M L lf a o f q0 (.ok a')) :
    RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a'.state.data) (o.data.denote M) ∧
      MachinesRel M L v.machines o.tables a'.state.machines ∧ f.denote M = .int (Int.ofNat a'.state.fresh) ∧
      o.nextId.denote M = .int (Int.ofNat a'.state.nextId) ∧ a'.state.now = a.state.now ∧
      ∃ os : List (OwnSend v), a'.own = a.own ++ os ∧ o.queued.denote M = .int ((q0 + os.length : Nat) : Int) ∧
        OwnRel M L o.owns (os.map (·.1)) q0 := by
  obtain ⟨dat, ms, fr, evs, reqs, os, hr, r1, r2, r3, r4, r5, r6, r7, -⟩ := h
  obtain ⟨ps, hps⟩ := newsRel_writes r5
  obtain rfl := Except.ok.inj (hr ps hps)
  exact ⟨r1, r2, r3, by rw [r4]; simp only [forall2_zipIdx_length _ _ hps]; rfl, rfl, os, rfl, r6, r7⟩

theorem AccRel.ok {v : ServiceV T} {lf : LayoutFacts v} {a : Step.Acc v} {o : EventsOut L v lf} {f : Term .int} {q0 : Nat}
    {r : Except Fault (Step.Acc v)} (h : AccRel M L lf a o f q0 r) : ∃ a', r = .ok a' := by
  obtain ⟨_, _, _, _, _, _, hr, -, -, -, -, r5, -, -, -⟩ := h
  obtain ⟨ps, hps⟩ := newsRel_writes r5
  exact ⟨_, hr ps hps⟩

theorem AccRel.bind {v : ServiceV T} {lf : LayoutFacts v} {a : Step.Acc v} {o1 o2 : EventsOut L v lf} {f1 f2 : Term .int}
    {q0 : Nat} {r : Except Fault (Step.Acc v)} {g : Step.Acc v → Except Fault (Step.Acc v)}
    (h1 : AccRel M L lf a o1 f1 q0 r)
    (h2 : ∀ a1 (os : List (OwnSend v)), r = .ok a1 → a1.own = a.own ++ os →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a1.state.data) (o1.data.denote M) →
      MachinesRel M L v.machines o1.tables a1.state.machines → f1.denote M = .int (Int.ofNat a1.state.fresh) →
      o1.nextId.denote M = .int (Int.ofNat a1.state.nextId) → o1.queued.denote M = .int ((q0 + os.length : Nat) : Int) →
      OwnRel M L o1.owns (os.map (·.1)) q0 → AccRel M L lf a1 o2 f2 (q0 + os.length) (g a1)) :
    AccRel M L lf a
      { o2 with news := o1.news ++ o2.news, owns := o1.owns ++ o2.owns, events := o1.events ++ o2.events } f2 q0
      (r >>= g) := by
  obtain ⟨dat0, ms0, fr0, evs0, reqs0, os0, hr0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := h1
  obtain ⟨ps0, hps0⟩ := newsRel_writes r5
  have hl0 := forall2_zipIdx_length _ _ hps0
  have hrun0 := hr0 ps0 hps0
  obtain ⟨dat1, ms1, fr1, evs1, reqs1, os1, hr1, s1, s2, s3, s4, s5, s6, s7, s8⟩ :=
    h2 _ os0 hrun0 rfl r1 r2 r3 (by rw [r4]; simp only [hl0]; rfl) r6 r7
  refine ⟨dat1, ms1, fr1, evs0 ++ evs1, reqs0 ++ reqs1, os0 ++ os1, fun ps hps => ?_, s1, s2, s3, ?_,
    newsRel_append r5 (by simpa [hl0] using s5), ?_, by simpa using ownRel_append r7 (by simpa using s7),
    eventsRel_append r8 s8⟩
  · rw [List.zipIdx_append] at hps
    obtain ⟨ps0', ps1, rfl, hps0', hps1⟩ := forall2_split _ _ hps
    obtain rfl := writes_unique hps0' hps0
    rw [hrun0]
    show g _ = _
    rw [hr1 ps1 (by simpa [hl0] using hps1)]
    simp [List.append_assoc, Nat.add_assoc]
  · rw [s4]; simp [hl0, Nat.add_assoc]
  · rw [s6]; simp [Nat.add_assoc]

def decideFits (S : Ty → Nat) (s : State v) {side : Side} (x : CommandEntry T v.data v.event side)
    (ctx : (side.commandContext v.data x.payload).den0 T) : (Ty.result (.list v.event) x.rejection).den0 T → Prop
  | .inl (events, ()) => eventsFit S s events ∧ RuleV.appFits S x.ensures (Step.afterCtx ctx (Step.reactAll s events).1.data)
  | .inr _ => True

theorem decide_encode {v : ServiceV T} [Runnable v] {P : List (AnySite T)} (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) {side : Side} (x : CommandEntry T v.data v.event side) {hp} {cc : CommandCode L x} {cx : Term .bool}
    (hcc : CommandCode.of L x hp = .ok (cc, cx)) (hccx : Holds M cx)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} (happ : v.apply.define L apply.hps apply.hr = .ok apply)
    (hca : Holds M apply.fits) (senv : ServiceEnv L P v lf) (a : Step.Acc v) (cv : (side.commandContext v.data x.payload).den0 T)
    {ctx : Code L (side.commandContext v.data x.payload)} (hctx : Smt.Rel (T := T) M L _ (Ty.up _ x.structureFree.context cv) ctx)
    {now : Term .int} {n q fresh : Term .int} {data : Term (L.sort v.data)} {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines} {q0 : Nat}
    (hnow : now.denote M = .int a.state.now) (hdata : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (data.denote M))
    (hms : MachinesRel M L v.machines xs a.state.machines) (hn : n.denote M = .int (Int.ofNat a.state.nextId))
    (hq : q.denote M = .int q0) (hfresh : fresh.denote M = .int (Int.ofNat a.state.fresh))
    {D : Found L (Ty.result (.list v.event) x.rejection)} {A : Found L (side.after v.data x.payload)}
    {o : DecideOut L v lf x.rejection} {c : Term .bool}
    (henc : encodeDecide L v lf senv x cc D A apply ctx now data xs n q = (o, c)) :
    (Holds M c ↔ x.decide.appFits L.count (cv, ()) ∧ decideFits L.count a.state x cv (x.decide.fn (cv, ()))) ∧
    (Holds M c → match x.decide.fn (cv, ()) with
      | .inl (events, ()) => o.ok.denote M = .bool true ∧
        brokenIn M o.ensures = Step.broken (rulesAt x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data)) ∧
        AccRel M L lf a o.after fresh q0 (.ok (Step.applyEvents a events)) ∧
        (Step.applyEvents a events).state.data = (Step.reactAll a.state events).1.data ∧
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll a.state events).1.data) (o.after.data.denote M) ∧
        MachinesRel M L v.machines o.after.tables (Step.reactAll a.state events).1.machines
      | .inr (.inl (j, ())) => o.ok.denote M = .bool false ∧
        RelV (T := T) L x.rejection (Ty.up _ x.structureFree.rejection j) (o.rejection.denote M) ∧ AccRel M L lf a o.after fresh q0 (.ok a)
      | .inr (.inr e) => e.elim) := by
  have hcR := CommandCode.rel_of hcc hccx
  obtain ⟨⟨_, c1'⟩, g1, hcc0⟩ := bind_ok.1 hcc
  obtain ⟨dx, g2, hcc0⟩ := bind_ok.1 hcc0
  obtain ⟨⟨_, c3'⟩, g3, hcc0⟩ := bind_ok.1 hcc0
  cases pure_ok.1 hcc0
  obtain ⟨-, hca23⟩ := (holds_andT _ _).1 hccx
  obtain ⟨hca2, hca3⟩ := (holds_andT _ _).1 hca23
  unfold encodeDecide encodeDecideWith at henc
  have hO := HandlerDef.callOpen_denote (M := M) dx (ctx, ())
  have hF := HandlerDef.callOpen_fits dx (ctx, ())
  generalize hb : dx.call (ctx, ()) = bc at hO hF
  obtain ⟨res, c2⟩ := bc
  have h8 := congrArg (Except.ok (ε := EncodeGaps)) hb
  generalize dx.callOpen (ctx, ()) = bo at henc hO hF
  obtain ⟨ro, c2'⟩ := bo
  obtain rfl : c2 = c2' := hF.symm
  dsimp only at henc
  generalize h12 : encodeEvents L v lf senv apply now _ data xs n q = oc at henc
  obtain ⟨o1, c3⟩ := oc
  dsimp only at henc
  generalize h14 : RulesCode.apply _ _ = rc at henc
  obtain ⟨ensures, c4⟩ := rc
  cases henc
  obtain ⟨d, dn, hfd⟩ := D
  generalize hrE : Term.share (Found.view ⟨d, dn, hfd⟩ ro) = r at *
  generalize hrestE : Code.sorted (Ty.result (.list v.event) x.rejection) res rfl = rest
  have h9 : Code.sorted? _ res = some rest := hrestE ▸ Code.sorted?_eq
  have hargs := rels1 x.structureFree.context x.structureFree.contextArgs hctx
  have e2 : Holds M c2 ↔ x.decide.appFits L.count (cv, ()) :=
    x.decide.app_exact g2 hca2 (by cases side <;> simp [Side.commandContext, Ty.commandContext, Ty.ownCommandContext, Ty.isFn]) _ _ hargs h8
  have key : Holds M c2 →
      (Holds M (andT c3 (.ite (Term.testK d 0 r) c4 tt)) ↔
        decideFits L.count a.state x cv (x.decide.fn (cv, ()))) ∧
      (Holds M (andT c3 (.ite (Term.testK d 0 r) c4 tt)) → match x.decide.fn (cv, ()) with
        | .inl (events, ()) => (Term.testK d 0 r).denote M = .bool true ∧
          brokenIn M ensures = Step.broken (rulesAt x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data)) ∧
          AccRel M L lf a o1 fresh q0 (.ok (Step.applyEvents a events)) ∧
          (Step.applyEvents a events).state.data = (Step.reactAll a.state events).1.data ∧
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll a.state events).1.data) (o1.data.denote M) ∧
          MachinesRel M L v.machines o1.tables (Step.reactAll a.state events).1.machines
        | .inr (.inl (j, ())) => (Term.testK d 0 r).denote M = .bool false ∧
          RelV (T := T) L x.rejection (Ty.up _ x.structureFree.rejection j) ((Term.caseK (s := L.sort x.rejection) d 1 0 r).2.denote M) ∧
          AccRel M L lf a o1 fresh q0 (.ok a)
        | .inr (.inr e) => e.elim) := by
    intro hc2
    have hres := hcR.decide _ (ctx, ()) hargs res c2 h8 hc2
    erw [Ty.up_fn _ _ _ x.structureFree.contextArgs x.structureFree.result] at hres
    have hres' := (rel_sorted? h9 _).1 hres
    have hsh : r.denote M = rest.denote M := by
      rw [← hrE, ← hrestE]; erw [Term.denote_share, Found.denote_view]; exact hO
    cases hdv : x.decide.fn (cv, ()) with
    | inr q' =>
      match q', hdv with
      | .inl (j, ()), hdv =>
        rw [hdv] at hres'
        obtain ⟨d', n', hf', hres'⟩ := (RelWith_adt L).1 hres'
        erw [Ty.up_adt, Adt.toAlts_ofAlts, Ty.upAlts_inr ⟨"Ok", [⟨none, .list v.event⟩]⟩ [⟨"Error", [⟨none, x.rejection⟩]⟩] _
          (by simp [x.structureFree.rejection]), Ty.upAlts_inl ⟨"Error", [⟨none, x.rejection⟩]⟩ [] _
          (by simp [x.structureFree.rejection])] at hres'
        obtain ⟨vals, hw, hres'⟩ := hres'
        erw [Ty.up_tuple _ _ _ x.structureFree.rejection rfl] at hres'
        obtain ⟨rv, rest', rfl, hrv, rfl⟩ := hres'
        obtain rfl := find_det hfd hf'
        have hok' : (Term.is d 0 r).denote M = .bool false := by simp [Term.denote, hsh, hw]
        obtain ⟨sv1, hS1, hh1⟩ := (knownOkSlots_agree d _ _ _ _ r).holds2
          (gate_false_events (L := L) (v := v) hok' (slotsOf _ senv.events.dt senv.events.n _ (Term.sel d 0 0 r)))
        have e3 := (events_encode chk hshs hshp happ hca senv _ sv1 hS1 []
          (by simpa using hh1) a.state hnow hdata hms h12).1
        have hokK : (Term.testK d 0 r).denote M = .bool false := by rw [Term.denote_testK]; exact hok'
        have hite : Holds M (.ite (Term.testK d 0 r) c4 tt) := by
          rw [holds_ite, hokK]; exact holds_tt
        refine ⟨by rw [holds_andT, e3]; exact iff_of_true ⟨trivial, hite⟩ trivial, fun hc => ?_⟩
        obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := loop_apply chk hshs hshp happ hca senv a hnow hS1 (evs := [])
          (by simpa using hh1) hdata hms hn hq h12 ((holds_andT _ _).1 hc).1
        simp only [Step.reactAll, Step.externalRequests, Step.queuedOf, List.filter_nil, List.filterMap_nil, List.length_nil, Nat.add_zero] at p1 p2 p3 p4 p5 p6
        have h1 : (Term.is d 1 r).denote M = .bool true := by simp [Term.denote, hsh, hw]
        refine ⟨hokK, by rw [Term.caseK_snd h1]; simp [Term.denote, hsh, hw]; exact hrv,
          a.state.data, a.state.machines, a.state.fresh, [], [], [], fun ps hps => ?_, p1, p2, hfresh, p3, p4,
          by simpa using p5, p6, ⟨sv1, by rw [encodeEvents_events _ h12]; exact hS1, by simpa using hh1⟩⟩
        cases ps with
        | nil => simp
        | cons => exact hps.elim
      | .inr e, _ => exact e.elim
    | inl p =>
      obtain ⟨events, ⟨⟩⟩ := p
      rw [hdv] at hres'
      obtain ⟨d', n', hf', hres'⟩ := (RelWith_adt L).1 hres'
      erw [Ty.up_adt, Adt.toAlts_ofAlts, Ty.upAlts_inl ⟨"Ok", [⟨none, .list v.event⟩]⟩ [⟨"Error", [⟨none, x.rejection⟩]⟩] _
        (by simp [v.event_isStructureFree])] at hres'
      obtain ⟨vals, hw, hres'⟩ := hres'
      erw [Ty.up_tuple _ _ _ x.structureFree.events rfl] at hres'
      obtain ⟨ev, rest', rfl, hev, rfl⟩ := hres'
      obtain rfl := find_det hfd hf'
      have hok' : (Term.is d 0 r).denote M = .bool true := by simp [Term.denote, hsh, hw]
      have hevs : Smt.Rel (T := T) M L (.list v.event) (Ty.up _ x.structureFree.events events) (Term.sel d 0 0 r) := by
        show RelV _ _ _ ((Term.sel d 0 0 r).denote M)
        rw [sel_ctorT 0 (hsh.trans hw) rfl]; exact hev
      obtain ⟨sv, hS, -, -, hh⟩ := list_view hevs senv.events.h
      erw [Ty.up_list _ _ v.event_isStructureFree] at hh
      obtain ⟨sv, hS', hh⟩ := (knownOkSlots_agree d _ _ _ _ r).holds2 ⟨sv, gate_true hok' hS, hh⟩
      have e3 := (events_encode chk hshs hshp happ hca senv _ sv hS' events hh a.state hnow hdata hms h12).1
      have hokK : (Term.testK d 0 r).denote M = .bool true := by rw [Term.denote_testK]; exact hok'
      have hite : Holds M (.ite (Term.testK d 0 r) c4 tt) ↔ Holds M c4 := by
        rw [holds_ite, hokK]; rfl
      have hloop := fun hc3 : Holds M c3 =>
        loop_apply chk hshs hshp happ hca senv a hnow hS' hh hdata hms hn hq h12 hc3
      have hens : Holds M c3 → (Holds M c4 ↔
            RuleV.appFits L.count x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data)) ∧
          (Holds M c4 → brokenIn M ensures =
            Step.broken (rulesAt x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data))) := by
        intro hc3
        have haf := encodeAfter_rel x.structureFree.context v.data_isStructureFree x.structureFree.after A ((rel_sorted (h := Side.commandContext_termCoded side) _).1 hctx) (hloop hc3).1
        exact ⟨RulesCode.apply_exact x.structureFree.after (by cases side <;> simp [Side.after, Ty.after, Ty.ownAfter, Ty.isFn]) _ haf g3 hca3 h14,
          fun hc4 => RulesCode.apply_broken x.structureFree.after _ haf hcR.ensures h14 hc4⟩
      rw [holds_andT, hite, e3]
      refine ⟨⟨fun ⟨p3, hc4⟩ => ⟨p3, ((hens (e3.2 p3)).1).1 hc4⟩, fun ⟨p3, p4⟩ => ⟨p3, ((hens (e3.2 p3)).1).2 p4⟩⟩,
        fun ⟨p3, hc4⟩ => ?_⟩
      have hc3 := e3.2 p3
      refine ⟨hokK, (hens hc3).2 hc4,
        loop_acc chk hshs hshp happ hca senv a hnow hS' hh hdata hms hn hq hfresh h12 hc3, ?_,
        (hloop hc3).1, (hloop hc3).2.1⟩
      obtain ⟨-, -, -, p4, -, -, p7⟩ := hloop hc3
      obtain ⟨ps, hps⟩ := newsRel_writes p4
      rw [p7 ps hps]
      rfl
  refine ⟨?_, fun hc => ?_⟩
  · rw [holds_andT]
    exact ⟨fun ⟨hc2, hx⟩ => ⟨e2.1 hc2, ((key hc2).1).1 hx⟩, fun ⟨p2, px⟩ => ⟨e2.2 p2, ((key (e2.2 p2)).1).2 px⟩⟩
  · obtain ⟨hc2, hx⟩ := (holds_andT _ _).1 hc
    exact (key hc2).2 hx

end

end Tazuna.Smt
