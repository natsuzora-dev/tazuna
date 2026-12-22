import Tazuna.Smt.Events
import Tazuna.Smt.Command

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure DecideOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (rej : Ty) where
  ok : Tm .bool
  rejection : Tm (L.sort rej)
  after : EventsOut L v lf
  ensures : List (String × Tm .bool)

section
variable (L : Layout) {P : List (AnySite T)}

theorem _root_.Tazuna.Ir.Side.commandContext_termCoded {d i : Ty} (s : Side) :
    (s.commandContext d i).termCoded = true := by
  cases s <;> rfl

end


section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {X : TermTable}
open TermTable

def EventsRel (X : TermTable) (M : SolverModel) (L : Layout) (S : List (Slot [L.sort v.event]))
    (evs : List (v.event.den0 T)) : Prop :=
  ∃ sv, SlotsDen X M S sv ∧ Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv

theorem eventsRel_nil : EventsRel X M L ([] : List (Slot [L.sort v.event])) ([] : List (v.event.den0 T)) :=
  ⟨[], trivial, by simp [Holds2, occupied, Forall2]⟩

theorem eventsRel_append {S S' : List (Slot [L.sort v.event])} {evs evs' : List (v.event.den0 T)}
    (h : EventsRel X M L S evs) (h' : EventsRel X M L S' evs') : EventsRel X M L (S ++ S') (evs ++ evs') := by
  obtain ⟨sv, hS, hh⟩ := h
  obtain ⟨sv', hS', hh'⟩ := h'
  exact ⟨sv ++ sv', slotsDen_append hS hS', by simpa using holds2_append hh hh'⟩

theorem eventsRel_gate {f : Tm .bool} (hf : X.den M f.id = .bool true) {S S' : List (Slot [L.sort v.event])}
    (hg : Gated X f S S') {evs : List (v.event.den0 T)} (h : EventsRel X M L S evs) : EventsRel X M L S' evs := by
  obtain ⟨sv, hS, hh⟩ := h
  exact ⟨sv, gate_true hf hg hS, hh⟩

theorem eventsRel_gate_false {f : Tm .bool} (hf : X.den M f.id = .bool false) {S S' : List (Slot [L.sort v.event])}
    (hg : Gated X f S S') : EventsRel X M L S' ([] : List (v.event.den0 T)) :=
  ⟨_, gate_false hf hg, by rw [Holds2, occupied_false]; trivial⟩

theorem newsRel_writes {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} {news : List (PendingSlot L T)}
    {reqs : List (Requester T × RequestV T v.event)} {n0 : Nat} (h : NewsRel X M L lf ds news reqs n0) :
    ∃ ps, Forall2 (Step.Writes ds) (reqs.zipIdx n0) ps := by
  obtain ⟨sv, zs, -, -, -, xs, hp, hq⟩ := h
  have h1 : Forall2 (Step.Writes ds) xs (zs.map fun z => pendingOf lf.shapes z.1 (lf.entry z.2)) :=
    forall2_map_right _ (fun _ _ hw => hw.2) hq
  obtain ⟨ps, -, h2⟩ := forall2_perm hp (forall2_flip h1)
  exact ⟨ps, forall2_flip h2⟩

/-- What running from an account adds to it: the data, machines and fresh name it ends with, the events it takes, and the
requests it sends out and queues. -/
structure Added (v : ServiceV T) where
  data : v.data.den0 T
  machines : Step.Machines v.machines
  fresh : Nat
  events : List (v.event.den0 T)
  requests : List (Requester T × RequestV T v.event)
  own : List (OwnSend v)

/-- `r` is `a` with `w` added, and the output `o` with the fresh name `fresh` says `w` in `M`. -/
structure AccMeans (X : TermTable) (M : SolverModel) (L : Layout) (lf : LayoutFacts v) (a : Step.Acc v)
    (o : EventsOut L v lf) (fresh : Tm .int) (q0 : Nat) (r : Except Fault (Step.Acc v)) (w : Added v) : Prop where
  run : ∀ ps, (hps : Forall2 (Step.Writes v.declared) (w.requests.zipIdx a.state.nextId) ps) →
    r = .ok { state := { a.state with data := w.data, machines := w.machines, fresh := w.fresh,
                                       pending := a.state.pending ++ ps, nextId := a.state.nextId + ps.length,
                                       pending_lt := Step.lt_of_append a.state.pending_lt (Nat.le_add_right _ _)
                                         (Step.writes_lt_length hps),
                                       pending_nodup := Step.nodup_of_append a.state.pending_nodup a.state.pending_lt
                                         (Step.writes_nodup hps) (Step.writes_ge hps) },
              events := a.events ++ w.events, out := a.out ++ ps.map Step.Pending.line,
              out_lt := Step.lt_of_append a.out_lt (Nat.le_add_right _ _) (Step.lines_lt (Step.writes_lt_length hps)),
              own := a.own ++ w.own }
  data : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree w.data) (X.den M o.data.id)
  machines : MachinesRel X M L v.machines o.tables w.machines
  fresh : X.den M fresh.id = .int (w.fresh : Int)
  counts : o.Counts X M (a.state.nextId + w.requests.length) (q0 + w.own.length)
  news : NewsRel X M L lf v.declared o.news w.requests a.state.nextId
  owns : OwnRel X M L o.owns (w.own.map (·.1)) q0
  events : EventsRel X M L o.events w.events

/-- The output `o` with the fresh name `fresh` says what `r` adds to `a`, `q0` own requests being queued before. -/
def AccRel (X : TermTable) (M : SolverModel) (L : Layout) (lf : LayoutFacts v) (a : Step.Acc v)
    (o : EventsOut L v lf) (fresh : Tm .int) (q0 : Nat) (r : Except Fault (Step.Acc v)) : Prop :=
  ∃ w, AccMeans X M L lf a o fresh q0 r w

/-- What `AccRel` says of the account it ends in: `a'` queues `os` over `a`, and the output says its state. -/
structure AccEnds (X : TermTable) (M : SolverModel) (L : Layout) {lf : LayoutFacts v} (a a' : Step.Acc v) (o : EventsOut L v lf)
    (fresh : Tm .int) (q0 : Nat) (os : List (OwnSend v)) : Prop where
  own : a'.own = a.own ++ os
  now : a'.state.now = a.state.now
  reads : o.Reads X M L a'.state
  counts : o.Counts X M a'.state.nextId (q0 + os.length)
  fresh : X.den M fresh.id = .int (Int.ofNat a'.state.fresh)
  owns : OwnRel X M L o.owns (os.map (·.1)) q0

def QueueCoded (L : Layout) (a : Step.Acc v) : Prop :=
  ∀ y ∈ a.own, ∃ z, RelV L (.dsl .request [v.event]) (RequestV.own y.1) z

theorem AccRel.queueCoded {lf : LayoutFacts v} {a : Step.Acc v} {o : EventsOut L v lf} {fresh : Tm .int}
    {q0 : Nat} {r : Except Fault (Step.Acc v)} (h : AccRel X M L lf a o fresh q0 r) (hown : a.own = []) :
    ∀ a1, r = .ok a1 → QueueCoded L a1 := by
  intro a1 hr
  obtain ⟨w, h⟩ := h
  obtain ⟨ps, hps⟩ := newsRel_writes h.news
  rw [h.run ps hps] at hr
  cases hr
  simpa [QueueCoded, hown] using ownRel_coded h.owns

theorem encodeEvents_acc [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (S : List (Slot [L.sort v.event])) {t : TermTable} (h0 : senv.tab.Le t) (hSv : SlotsValid t S) (now : TmIn t .int)
    (R : RunningIn L v t) :
    (encodeEvents L senv S h0 hSv now R).Keeps fun X r => r.1.val.events = S ∧
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ (a : Step.Acc v) sv, SlotsDen X M S sv →
        ∀ evs : List (v.event.den0 T),
        Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv →
        X.den M now.id = .int a.state.now → R.val.Reads X M L a.state →
        (X.Holds M r.2.tm ↔ eventsFit L.count a.state evs) ∧
        ∀ (fresh : Tm .int) (q0 : Nat), R.val.Counts X M a.state.nextId q0 →
          X.den M fresh.id = .int (Int.ofNat a.state.fresh) → X.Holds M r.2.tm →
          AccRel X M L lf a r.1.val fresh q0 (.ok (Step.applyEvents a evs)) ∧
          (Step.applyEvents a evs).state.data = (Step.reactAll a.state evs).1.data ∧
          r.1.val.Reads X M L (Step.reactAll a.state evs).1 :=
  (encodeEvents_keeps chk senv S h0 hSv now R).mono fun X _ h => ⟨h.1, fun M hf a sv hS evs hev hnow hR => by
    have E := h.2 M hf sv hS evs hev a.state hnow hR
    refine ⟨E.1, fun fresh q0 hn hfresh hc => ?_⟩
    obtain ⟨r1, r2, r3, r4⟩ := E.2 _ _ hn hc
    refine ⟨⟨⟨_, _, a.state.fresh, evs, Step.externalRequests (Step.reactAll a.state evs).2,
        Step.queuedOk (Step.reactAll a.state evs).2 (Step.reactAll_ok _ _)⟩, ?_, r1.data, r1.machines, hfresh, ?_, r3,
      by rw [Step.queuedOk_val]; exact r4, ⟨sv, by rw [h.1]; exact hS, hev⟩⟩, ?_, r1⟩
    · intro ps hps
      rw [Step.applyEvents_requests evs a ps hps]
      have hl := forall2_zipIdx_length _ _ hps
      simp only [Step.Acc.wrote, Step.Acc.queued, Step.Acc.reacted, hl, Step.reactAll_pending, Step.reactAll_now,
        Step.reactAll_fresh]
    · rw [← Step.queuedOk_val _ (Step.reactAll_ok _ _), List.length_map] at r2; exact r2
    · obtain ⟨ps, hps⟩ := newsRel_writes r3
      rw [Step.applyEvents_requests evs a ps hps]
      rfl⟩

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

theorem AccRel.of_fresh {lf : LayoutFacts v} {a : Step.Acc v} {k : Nat} {o : EventsOut L v lf} {f : Tm .int}
    {q0 : Nat} {r : Except Fault (Step.Acc v)}
    (h : AccRel X M L lf { a with state := { a.state with fresh := k } } o f q0 r) : AccRel X M L lf a o f q0 r :=
  let ⟨w, h⟩ := h
  ⟨w, h.run, h.data, h.machines, h.fresh, h.counts, h.news, h.owns, h.events⟩

theorem AccEnds.at {lf : LayoutFacts v} {a a' : Step.Acc v} {o : EventsOut L v lf} {now fresh : Tm .int} {q0 : Nat}
    {os : List (OwnSend v)} (h : AccEnds X M L a a' o fresh q0 os) (hnow : X.den M now.id = .int a.state.now) :
    o.At X M L now fresh a'.state (q0 + os.length) :=
  ⟨by rw [h.now]; exact hnow, h.fresh, h.reads, h.counts⟩

theorem AccRel.ends {lf : LayoutFacts v} {a a' : Step.Acc v} {o : EventsOut L v lf} {f : Tm .int} {q0 : Nat}
    (h : AccRel X M L lf a o f q0 (.ok a')) : ∃ os, AccEnds X M L a a' o f q0 os := by
  obtain ⟨w, h⟩ := h
  obtain ⟨ps, hps⟩ := newsRel_writes h.news
  obtain rfl := Except.ok.inj (h.run ps hps)
  exact ⟨w.own, rfl, rfl, ⟨h.data, h.machines⟩, by simpa only [forall2_zipIdx_length _ _ hps] using h.counts, h.fresh, h.owns⟩

theorem AccRel.ok {lf : LayoutFacts v} {a : Step.Acc v} {o : EventsOut L v lf} {f : Tm .int} {q0 : Nat}
    {r : Except Fault (Step.Acc v)} (h : AccRel X M L lf a o f q0 r) : ∃ a', r = .ok a' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨ps, hps⟩ := newsRel_writes h.news
  exact ⟨_, h.run ps hps⟩

/-- `o` with what `o'` sent, queued and took put before it. -/
def EventsOut.after {lf : LayoutFacts v} (o o' : EventsOut L v lf) : EventsOut L v lf :=
  { o with news := o'.news ++ o.news, owns := o'.owns ++ o.owns, events := o'.events ++ o.events }

theorem EventsOut.Valid.after {lf : LayoutFacts v} {o o' : EventsOut L v lf} (h : o.Valid X) (h' : o'.Valid X) :
    (o.after o').Valid X :=
  ⟨h.toValid, AllIn.append_iff.2 ⟨h'.news, h.news⟩, AllIn.append_iff.2 ⟨h'.owns, h.owns⟩, AllIn.append_iff.2 ⟨h'.events, h.events⟩⟩

theorem AccRel.bind {lf : LayoutFacts v} {a : Step.Acc v} {o1 o2 : EventsOut L v lf} {f1 f2 : Tm .int}
    {q0 : Nat} {r : Except Fault (Step.Acc v)} {g : Step.Acc v → Except Fault (Step.Acc v)}
    (h1 : AccRel X M L lf a o1 f1 q0 r)
    (h2 : ∀ a1 os, r = .ok a1 → AccEnds X M L a a1 o1 f1 q0 os → AccRel X M L lf a1 o2 f2 (q0 + os.length) (g a1)) :
    AccRel X M L lf a (o2.after o1) f2 q0 (r >>= g) := by
  obtain ⟨a1, hr⟩ := h1.ok
  obtain ⟨w0, h1⟩ := h1
  obtain ⟨ps0, hps0⟩ := newsRel_writes h1.news
  have hl0 := forall2_zipIdx_length _ _ hps0
  have hrun0 := h1.run ps0 hps0
  obtain ⟨w1, h2⟩ := h2 _ w0.own hrun0
    ⟨rfl, rfl, ⟨h1.data, h1.machines⟩, by simpa only [hl0] using h1.counts, h1.fresh, h1.owns⟩
  refine ⟨⟨w1.data, w1.machines, w1.fresh, w0.events ++ w1.events, w0.requests ++ w1.requests, w0.own ++ w1.own⟩,
    fun ps hps => ?_, h2.data, h2.machines, h2.fresh, ⟨?_, ?_⟩,
    newsRel_append h1.news (by simpa [hl0] using h2.news), ?_,
    eventsRel_append h1.events h2.events⟩
  · rw [List.zipIdx_append] at hps
    obtain ⟨ps0', ps1, rfl, hps0', hps1⟩ := forall2_split _ _ hps
    obtain rfl := writes_unique hps0' hps0
    rw [hrun0]
    show g _ = _
    rw [h2.run ps1 (by simpa [hl0] using hps1)]
    simp [List.append_assoc, Nat.add_assoc]
  · exact h2.counts.nextId.trans (by simp [hl0, Nat.add_assoc])
  · exact h2.counts.queued.trans (by simp [Nat.add_assoc])
  · rw [List.map_append]
    exact ownRel_append h1.owns (by simpa using h2.owns)

def decideFits (S : Ty → Nat) (s : State v) {side : Side} (x : CommandEntry T v.data v.event side)
    (ctx : (side.commandContext v.data x.payload).den0 T) : (Ty.result (.list v.event) x.rejection).den0 T → Prop
  | .inl (events, ()) => eventsFit S s events ∧ RuleV.appFits S x.ensures (Step.afterCtx ctx (Step.reactAll s events).1.data)
  | .inr _ => True

/-- A value of a result type `Ok(list e) | Error(rej)`: its constructor and its field. -/
theorem result_view {e rej : Ty} (hle : (Ty.list e).isStructureFree T = true) (hrj : rej.isStructureFree T = true)
    (h : (Ty.result (.list e) rej).isStructureFree T = true) {dn nn : Nat}
    (hdn : L.find? (Ty.result (.list e) rej) = some (dn, nn)) (x : (Ty.result (.list e) rej).den0 T) (w : Val)
    (hr : RelV (T := T) L _ (Ty.up _ h x) w) :
    match x with
    | .inl (evs, ()) => ∃ u, w = .ctor dn 0 [u] ∧ RelV (T := T) L (.list e) (Ty.up _ hle evs) u
    | .inr (.inl (j, ())) => ∃ u, w = .ctor dn 1 [u] ∧ RelV (T := T) L rej (Ty.up _ hrj j) u
    | .inr (.inr _) => False := by
  obtain ⟨d', n', hf, hr⟩ := (RelWith_adt L).1 hr
  obtain rfl := find_det hf hdn
  erw [Ty.up_adt, Adt.toAlts_ofAlts] at hr
  match x with
  | .inl (evs, ()) =>
    erw [Ty.upAlts_inl ⟨"Ok", [⟨none, .list e⟩]⟩ [⟨"Error", [⟨none, rej⟩]⟩] _ (by simpa using hle)] at hr
    obtain ⟨vals, hv, hvals⟩ := hr
    erw [Ty.up_tuple _ _ _ hle rfl] at hvals
    obtain ⟨u, _, rfl, hu, rfl⟩ := hvals
    exact ⟨u, hv, hu⟩
  | .inr (.inl (j, ())) =>
    erw [Ty.upAlts_inr ⟨"Ok", [⟨none, .list e⟩]⟩ [⟨"Error", [⟨none, rej⟩]⟩] _ (by simp [hrj]),
      Ty.upAlts_inl ⟨"Error", [⟨none, rej⟩]⟩ [] _ (by simp [hrj])] at hr
    obtain ⟨vals, hv, hvals⟩ := hr
    erw [Ty.up_tuple _ _ _ hrj rfl] at hvals
    obtain ⟨u, _, rfl, hu, rfl⟩ := hvals
    exact ⟨u, hv, hu⟩
  | .inr (.inr y) => nomatch y

end

structure DecideOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} (X : TermTable)
    (o : DecideOut L v lf rej) : Prop where
  ok : o.ok.Valid X
  rejection : o.rejection.Valid X
  after : o.after.Valid X
  ensures : ∀ p ∈ o.ensures, p.2.Valid X

abbrev DecideIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (rej : Ty) :=
  In (α := DecideOut L v lf rej) DecideOut.Valid

theorem DecideOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} {o : DecideOut L v lf rej}
    {X X' : TermTable} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨h.ok.le hle, h.rejection.le hle, h.after.le hle, fun p hp => (h.ensures p hp).le hle⟩

@[inline] def DecideIn.after {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} {t : TermTable} (d : DecideIn L v lf rej t) :
    EventsIn L v lf t := ⟨d.val.after, d.valid.after⟩

section
variable (L : Layout) {P : List (AnySite T)}

/-- A command's decision at the context `ctx`: whether it accepts, its rejection, its events applied and its ensures at the
state after them, and its condition. -/
def encodeDecide {v : ServiceV T} [Runnable v] {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {side : Side} (x : CommandEntry T v.data v.event side) {cc : CommandCode L x} (hcc : cc.Ok senv.tab)
    (D : Found L (Ty.result (.list v.event) x.rejection)) (A : Found L (side.after v.data x.payload)) {t : TermTable}
    (h0 : senv.tab.Le t) (ctx : CodeIn L (side.commandContext v.data x.payload) t) (now : TmIn t .int)
    (R : RunningIn L v t) : Build t (fun u => DecideIn L v lf x.rejection u × TmIn u .bool) :=
  (HandlerDef.callOpen hcc.decide.built h0 ctx.single).bind fun h1 oc =>
  have r : TmIn _ (.dt D.d) := D.viewT (oc.1.term rfl)
  (G.testK D.d 0 r).bind fun h2 ok =>
  (G.knownOkSlots D.d (L.dtOf (.list v.event)) senv.events.dt senv.events.n [L.sort v.event] (r.lift h2)).bind fun h3 S =>
  (encodeEvents L senv S.val (by le_chain) S.valid (now.lift (by le_chain)) (R.lift (by le_chain))).bind fun h4 eo =>
  (encodeAfter L A ((ctx.term (Side.commandContext_termCoded side)).lift (by le_chain))
    ⟨eo.1.val.data.id, eo.1.valid.data⟩).bind fun h5 af =>
  (RulesCode.apply cc.ensures hcc.ensures.built (by le_chain) af).bind fun h6 ec =>
  (G.caseK (s := L.sort x.rejection) D.d 1 0 (r.lift (by le_chain))).bind fun h7 gj =>
  (G.lit true).bind fun h8 tt =>
  (G.ite (ok.lift (by le_chain)) (ec.2.lift (by le_chain)) tt).bind fun h9 i =>
  have l49 := h5.trans (h6.trans (h7.trans (h8.trans h9)))
  (G.andT (eo.2.lift l49) i).bind fun h10 a3 =>
  (G.andT (oc.2.lift (by le_chain)) a3).bind fun h11 a2 =>
  .pure (⟨⟨ok.tm, gj.2.tm, eo.1.val, ec.1.val⟩, ok.valid.le (by le_chain),
    gj.2.valid.le (h8.trans (by le_chain)), eo.1.valid.le (l49.trans (h10.trans h11)), fun p hp =>
      (ec.1.valid p hp).le (h7.trans (h8.trans (by le_chain)))⟩, a2)

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

open TermTable in
theorem encodeDecide_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {side : Side} (x : CommandEntry T v.data v.event side) {cc : CommandCode L x} (hcc : cc.Ok senv.tab)
    (D : Found L (Ty.result (.list v.event) x.rejection)) (A : Found L (side.after v.data x.payload)) {t : TermTable}
    (h0 : senv.tab.Le t) (ctx : CodeIn L (side.commandContext v.data x.payload) t) (now : TmIn t .int) (R : RunningIn L v t) :
    (encodeDecide L senv x hcc D A h0 ctx now R).Keeps fun X r =>
      ∀ M, (x.decide.toClosure.fits L.count).1 → RuleV.fits L.count x.ensures → (v.apply.toClosure.fits L.count).1 →
        ∀ (a : Step.Acc v) cv, Smt.Rel (T := T) M L t _ (Ty.up _ x.structureFree.context cv) ctx.val →
        ∀ (fresh : Tm .int) (q0 : Nat), R.val.At X M L now.tm fresh a.state q0 →
        (X.Holds M r.2.tm ↔ x.decide.appFits L.count (cv, ()) ∧ decideFits L.count a.state x cv (x.decide.fn (cv, ()))) ∧
        (X.Holds M r.2.tm → match x.decide.fn (cv, ()) with
          | .inl (events, ()) => X.den M r.1.val.ok.id = .bool true ∧
            brokenIn X M r.1.val.ensures =
              Step.broken (rulesAt x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data)) ∧
            AccRel X M L lf a r.1.val.after fresh q0 (.ok (Step.applyEvents a events)) ∧
            (Step.applyEvents a events).state.data = (Step.reactAll a.state events).1.data ∧
            r.1.val.after.Reads X M L (Step.reactAll a.state events).1
          | .inr (.inl (j, ())) => X.den M r.1.val.ok.id = .bool false ∧
            RelV (T := T) L x.rejection (Ty.up _ x.structureFree.rejection j) (X.den M r.1.val.rejection.id) ∧
            AccRel X M L lf a r.1.val.after fresh q0 (.ok a)
          | .inr (.inr e) => e.elim) := by
  unfold encodeDecide
  refine Build.Keeps.bind (HandlerDef.callOpen_exact hcc.decide h0 ctx.single) fun {t1} h1 oc hoc => ?_
  refine Build.Keeps.bind (G.testK_keeps _) fun {t2} h2 ok hok => ?_
  refine Build.Keeps.bind (G.knownOkSlots_keeps _) fun {t3} h3 S hS => ?_
  have l03 := h1.trans (h2.trans h3)
  refine Build.Keeps.bind (encodeEvents_acc chk senv _ _ _ _ _) fun {t4} h4 eo hoc4 => ?_
  have l04 := l03.trans h4
  have ho4 := eo.1.valid
  refine Build.Keeps.bind (encodeAfter_keeps x.structureFree.context v.data_isStructureFree x.structureFree.after A _ _)
    fun {t5} h5 af haf => ?_
  refine Build.Keeps.bind (RulesCode.apply_keeps x.structureFree.after hcc.ensures (by le_chain) af) fun {t6} h6 ec hec => ?_
  refine Build.Keeps.bind (G.caseK_keeps _) fun {t7} h7 gj hgj => ?_
  refine Build.Keeps.bind (G.lit_holds _) fun {t8} h8 tt ht => ?_
  refine Build.Keeps.bind (G.ite_holds _ _ _) fun {t9} h9 i hi => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun {t10} h10 a3 ha3 => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun {t11} h11 a2 ha2 => fun X hX => ?_
  dsimp only [Build.pure]
  obtain ⟨⟨o, ov⟩, c2⟩ := oc
  obtain ⟨⟨o1, eov⟩, c3⟩ := eo
  obtain ⟨⟨ensures, ecv⟩, c4⟩ := ec
  have x6 : t6.Le X := by le_chain
  have x5 : t5.Le X := by le_chain
  have x4 : t4.Le X := by le_chain
  have x3 : t3.Le X := by le_chain
  have x2 : t2.Le X := by le_chain
  have x1 : t1.Le X := by le_chain
  have x7 : t7.Le X := by le_chain
  have x8 : t8.Le X := by le_chain
  have x9 : t9.Le X := by le_chain
  have x10 : t10.Le X := by le_chain
  intro M hfD hfE hfA a cv hctxR fresh q0 ⟨hnow, hfresh, hR, hn⟩
  have hargs := rels1 x.structureFree.context x.structureFree.contextArgs hctxR
  obtain ⟨e2, e2r⟩ := hoc X x1 M (((hcc.decide.means M).1).2 hfD) _ hargs
  have hres : X.Holds M c2.tm → RelV (T := T) L _ (Ty.up _ x.structureFree.result (x.decide.fn (cv, ())))
      (X.den M (D.viewT (CodeIn.term rfl ⟨o, ov⟩)).id) := fun hc2 => by
    have hr := e2r hc2
    erw [x.decide.eval_up x.structureFree.contextArgs x.structureFree.result] at hr
    exact (rel_term rfl _ x1).1 hr
  have hA2 : X.Holds M a2.tm ↔ X.Holds M c2.tm ∧ X.Holds M c3.tm ∧ (X.den M ok.id = .bool true → X.Holds M c4.tm) := by
    rw [ha2 X hX M, ha3 X x10 M]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [hi X x9 M, TmIn.lift_tm]
    have htt : X.Holds M tt.tm := (ht X x8 M).2 rfl
    rw [Holds, show X.den M ok.tm.id = _ from hok X x2 M, hok X x2 M]
    simp [htt]
  have EV := fun sv hS' evs hev => (hoc4 X x4).2 M hfA a sv hS' evs hev hnow hR
  have hctx5 : RelV (T := T) L _ (Ty.up _ x.structureFree.context cv)
      (t5.den M (ctx.term (Side.commandContext_termCoded side)).id) := by
    rw [den_le (l04.trans h5) M (ctx.term (Side.commandContext_termCoded side)).valid.1]
    exact (rel_term (Side.commandContext_termCoded side) _ (.refl _)).1 hctxR
  have key : X.Holds M c2.tm →
      ((X.Holds M c3.tm ∧ (X.den M ok.id = .bool true → X.Holds M c4.tm)) ↔
        decideFits L.count a.state x cv (x.decide.fn (cv, ()))) ∧
      ((X.Holds M c3.tm ∧ (X.den M ok.id = .bool true → X.Holds M c4.tm)) → match x.decide.fn (cv, ()) with
        | .inl (events, ()) => X.den M ok.id = .bool true ∧
          brokenIn X M ensures =
            Step.broken (rulesAt x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data)) ∧
          AccRel X M L lf a o1 fresh q0 (.ok (Step.applyEvents a events)) ∧
          (Step.applyEvents a events).state.data = (Step.reactAll a.state events).1.data ∧
          o1.Reads X M L (Step.reactAll a.state events).1
        | .inr (.inl (j, ())) => X.den M ok.id = .bool false ∧
          RelV (T := T) L x.rejection (Ty.up _ x.structureFree.rejection j) (X.den M gj.2.id) ∧
          AccRel X M L lf a o1 fresh q0 (.ok a)
        | .inr (.inr e) => e.elim) := by
    intro hc2
    have hres' := hres hc2
    have hrd : X.den M (D.viewT (CodeIn.term rfl ⟨o, ov⟩)).id = X.den M o.id := rfl
    have hle : (Ty.list v.event).isStructureFree T = true := by
      rw [Ty.isStructureFree_list]; exact v.event_isStructureFree
    rcases hdv : x.decide.fn (cv, ()) with ⟨events, ⟨⟩⟩ | ⟨j, ⟨⟩⟩ | y
    · rw [hdv] at hres'
      obtain ⟨u, hu, hur⟩ := result_view hle x.structureFree.rejection x.structureFree.result D.h _ _ hres'
      replace hu : X.den M o.id = _ := hu
      have hokT : X.den M ok.id = .bool true := by rw [hok X x2 M, hrd, hu]; simp [Val.is]
      obtain ⟨sv, hsv, hl, hw, hh⟩ := list_val hur senv.events.h
      erw [Ty.up_list _ _ v.event_isStructureFree] at hh
      have hsel : M.sel D.d 0 0 (X.den M (D.viewT (CodeIn.term rfl ⟨o, ov⟩)).id) = slotsVal (L.dtOf (.list v.event)) senv.events.dt sv := by
        erw [hu, SolverModel.sel_self M (by simp)]; exact hsv
      obtain ⟨sv', hS', hocc⟩ := (hS X x3 M).2 sv hsel hl hw (by erw [hu]; simp [Val.is])
      have hev : Holds2 (EBag (T := T) L v.event) (events.map (Ty.up _ v.event_isStructureFree)) sv' := by
        unfold Holds2; rw [hocc]; exact hh
      have E3 := EV sv' hS' events hev
      have LA := E3.2 fresh q0 hn hfresh
      have hens : X.Holds M c3.tm → (X.Holds M c4.tm ↔
            RuleV.appFits L.count x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data)) ∧
          (X.Holds M c4.tm → brokenIn X M ensures =
            Step.broken (rulesAt x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data))) := by
        intro hc3
        have r1' : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll a.state events).1.data)
            (t5.den M o1.data.id) := by
          rw [← den_le x5 M (ho4.data.le h5).1]; exact (LA hc3).2.2.data
        exact hec X x6 M hfE _ (haf t5 (.refl _) M cv _ hctx5 r1')
      refine ⟨?_, fun ⟨hc3, hc4⟩ => ?_⟩
      · simp only [decideFits, hokT, true_implies]
        exact ⟨fun ⟨p3, p4⟩ => ⟨E3.1.1 p3, ((hens p3).1).1 p4⟩,
          fun ⟨p3, p4⟩ => ⟨E3.1.2 p3, ((hens (E3.1.2 p3)).1).2 p4⟩⟩
      have hc4' := hc4 hokT
      exact ⟨hokT, (hens hc3).2 hc4', LA hc3⟩
    · rw [hdv] at hres'
      obtain ⟨u, hu, hur⟩ := result_view hle x.structureFree.rejection x.structureFree.result D.h _ _ hres'
      replace hu : X.den M o.id = _ := hu
      have hokF : X.den M ok.id = .bool false := by rw [hok X x2 M, hrd, hu]; simp [Val.is]
      obtain ⟨sv', hS', hocc⟩ := (hS X x3 M).1 (by erw [hu]; simp [Val.is])
      have hev : Holds2 (EBag (T := T) L v.event) (([] : List (v.event.den0 T)).map (Ty.up _ v.event_isStructureFree))
          sv' := by unfold Holds2; rw [hocc]; trivial
      have E3 := EV sv' hS' [] hev
      refine ⟨iff_of_true ⟨E3.1.2 trivial, fun h => absurd (hokF.symm.trans h) (by simp)⟩ trivial,
        fun ⟨hc3, _⟩ => ⟨hokF, ?_, (E3.2 fresh q0 hn hfresh hc3).1⟩⟩
      · have hg := hgj X x7 M
        unfold G.CaseOk at hg
        dsimp only [TmIn.tm] at hg
        erw [hu] at hg
        rw [hg.2 (by rw [hg.1]; simp [Val.is]), SolverModel.sel_self M (by simp)]
        simpa using hur
    · exact y.elim
  refine ⟨?_, fun hc => ?_⟩
  · rw [hA2]
    exact ⟨fun ⟨hc2, hx⟩ => ⟨e2.1 hc2, ((key hc2).1).1 hx⟩, fun ⟨p2, px⟩ => ⟨e2.2 p2, ((key (e2.2 p2)).1).2 px⟩⟩
  · obtain ⟨hc2, hx⟩ := hA2.1 hc
    exact (key hc2).2 hx

end

end Tazuna.Smt
