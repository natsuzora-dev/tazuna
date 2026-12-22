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

/-- `encodeEvents_made` at an accumulator: where the condition holds, the outputs are those of applying the events,
and writing the external requests' entries gives `applyEvents`'. -/
theorem loop_apply [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P)
    (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} {X0 : TermTable}
    (hap : apply.Ok X0 v.apply.toClosure) {now : Tm .int} (S : List (Slot [L.sort v.event])) {st : TermTable}
    (h0 : X0.Le st) (hs0 : senv.tab.Le st) (hSv : SlotsValid st S) (hnv : now.Valid st)
    {data : Tm (L.sort v.data)} (hdv : data.Valid st) {xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines}
    (hxs : ∀ p ∈ xs.toSigma, p.2.Valid st) {n q : Tm .int} (hn : n.Valid st) (hq : q.Valid st) :
    Made st (encodeEvents L v lf senv apply now S data xs n q st) fun X r =>
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ (a : Step.Acc v) sv, SlotsDen X M S sv →
        ∀ evs : List (v.event.den0 T),
        Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv →
        X.den M now.id = .int a.state.now →
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M data.id) →
        MachinesRel X M L v.machines xs a.state.machines → ∀ q0 : Nat,
        X.den M n.id = .int (Int.ofNat a.state.nextId) → X.den M q.id = .int q0 → X.Holds M r.2 →
        let reqs := (Step.reactAll a.state evs).2
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll a.state evs).1.data) (X.den M r.1.data.id) ∧
          MachinesRel X M L v.machines r.1.tables (Step.reactAll a.state evs).1.machines ∧
          X.den M r.1.nextId.id = .int ((a.state.nextId + (Step.externalRequests reqs).length : Nat) : Int) ∧
          NewsRel X M L lf v.declared r.1.news (Step.externalRequests reqs) a.state.nextId ∧
          X.den M r.1.queued.id = .int ((q0 + (Step.queuedOf reqs).length : Nat) : Int) ∧
          OwnRel X M L r.1.owns (Step.queuedOf reqs) q0 ∧
          ∀ ps, (hps : Forall2 (Step.Writes v.declared) ((Step.externalRequests reqs).zipIdx a.state.nextId) ps) →
            Step.applyEvents a evs = (((a.reacted evs).wrote ps (a.state.nextId + (Step.externalRequests reqs).length)
              (Nat.le_trans (Nat.le_of_eq (Step.reactAll_nextId a.state evs)) (Nat.le_add_right _ _))
              (Step.writes_lt hps) (fun p hp => (Step.reactAll_nextId a.state evs).symm ▸ Step.writes_ge hps p hp)
              (Step.writes_nodup hps)).queued (Step.queuedOk reqs (Step.reactAll_ok _ _))) :=
  (encodeEvents_made chk hshs hshp senv hap S h0 hs0 hSv hnv hdv hxs hn hq).mono
    fun X r _ h M hf a sv hS evs hev hnow hdata hms q0 hn0 hq0 hc => by
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (h.2.2.2 M hf sv hS evs hev a.state hnow hdata hms).2 _ _ hn0 hq0 hc
      exact ⟨r1, r2, r3, r4, r5, r6, fun ps hps => Step.applyEvents_requests evs a ps hps⟩

def AccRel (X : TermTable) (M : SolverModel) (L : Layout) (lf : LayoutFacts v) (a : Step.Acc v)
    (o : EventsOut L v lf) (fresh : Tm .int) (q0 : Nat) (r : Except Fault (Step.Acc v)) : Prop :=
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
    RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M o.data.id) ∧
    MachinesRel X M L v.machines o.tables ms ∧
    X.den M fresh.id = .int (fr : Int) ∧
    X.den M o.nextId.id = .int ((a.state.nextId + reqs.length : Nat) : Int) ∧
    NewsRel X M L lf v.declared o.news reqs a.state.nextId ∧
    X.den M o.queued.id = .int ((q0 + os.length : Nat) : Int) ∧ OwnRel X M L o.owns (os.map (·.1)) q0 ∧
    EventsRel X M L o.events evs

def QueueCoded (L : Layout) (a : Step.Acc v) : Prop :=
  ∀ y ∈ a.own, ∃ z, RelV L (.dsl .request [v.event]) (RequestV.own y.1) z

theorem AccRel.queueCoded {lf : LayoutFacts v} {a : Step.Acc v} {o : EventsOut L v lf} {fresh : Tm .int}
    {q0 : Nat} {r : Except Fault (Step.Acc v)} (h : AccRel X M L lf a o fresh q0 r) (hown : a.own = []) :
    ∀ a1, r = .ok a1 → QueueCoded L a1 := by
  intro a1 hr
  obtain ⟨_, _, _, _, _, os, hr1, -, -, -, -, e5, -, e7, -⟩ := h
  obtain ⟨ps, hps⟩ := newsRel_writes e5
  rw [hr1 ps hps] at hr
  cases hr
  simpa [QueueCoded, hown] using ownRel_coded e7

/-- `loop_apply` as an accumulator's relation. -/
theorem loop_acc [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P)
    (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} {X0 : TermTable}
    (hap : apply.Ok X0 v.apply.toClosure) {now : Tm .int} (S : List (Slot [L.sort v.event])) {st : TermTable}
    (h0 : X0.Le st) (hs0 : senv.tab.Le st) (hSv : SlotsValid st S) (hnv : now.Valid st)
    {data : Tm (L.sort v.data)} (hdv : data.Valid st) {xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines}
    (hxs : ∀ p ∈ xs.toSigma, p.2.Valid st) {n q : Tm .int} (hn : n.Valid st) (hq : q.Valid st) :
    Made st (encodeEvents L v lf senv apply now S data xs n q st) fun X r =>
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ (a : Step.Acc v) sv, SlotsDen X M S sv →
        ∀ evs : List (v.event.den0 T),
        Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv →
        X.den M now.id = .int a.state.now →
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M data.id) →
        MachinesRel X M L v.machines xs a.state.machines → ∀ (fresh : Tm .int) (q0 : Nat),
        X.den M n.id = .int (Int.ofNat a.state.nextId) → X.den M q.id = .int q0 →
        X.den M fresh.id = .int (Int.ofNat a.state.fresh) → X.Holds M r.2 →
        AccRel X M L lf a r.1 fresh q0 (.ok (Step.applyEvents a evs)) :=
  (Made.and (encodeEvents_made chk hshs hshp senv hap S h0 hs0 hSv hnv hdv hxs hn hq)
    (loop_apply chk hshs hshp senv hap S h0 hs0 hSv hnv hdv hxs hn hq)).mono
    fun X r _ h M hf a sv hS evs hev hnow hdata hms fresh q0 hn0 hq0 hfresh hc => by
      obtain ⟨r1, r2, r3, r4, r5, r6, hr⟩ := h.2 M hf a sv hS evs hev hnow hdata hms q0 hn0 hq0 hc
      refine ⟨_, _, a.state.fresh, evs, Step.externalRequests (Step.reactAll a.state evs).2,
        Step.queuedOk (Step.reactAll a.state evs).2 (Step.reactAll_ok _ _), fun ps hps => ?_, r1, r2, hfresh, r3, r4,
        by rw [← Step.queuedOk_val _ (Step.reactAll_ok _ _), List.length_map] at r5; exact r5,
        by rw [Step.queuedOk_val]; exact r6, ⟨sv, by rw [h.1.1]; exact hS, hev⟩⟩
      rw [hr ps hps]
      have hl := forall2_zipIdx_length _ _ hps
      simp only [Step.Acc.wrote, Step.Acc.queued, Step.Acc.reacted, hl, Step.reactAll_pending, Step.reactAll_now,
        Step.reactAll_fresh]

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
    (h : AccRel X M L lf { a with state := { a.state with fresh := k } } o f q0 r) : AccRel X M L lf a o f q0 r := h

theorem AccRel.ends {lf : LayoutFacts v} {a a' : Step.Acc v} {o : EventsOut L v lf} {f : Tm .int} {q0 : Nat}
    (h : AccRel X M L lf a o f q0 (.ok a')) :
    RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a'.state.data) (X.den M o.data.id) ∧
      MachinesRel X M L v.machines o.tables a'.state.machines ∧ X.den M f.id = .int (Int.ofNat a'.state.fresh) ∧
      X.den M o.nextId.id = .int (Int.ofNat a'.state.nextId) ∧ a'.state.now = a.state.now ∧
      ∃ os : List (OwnSend v), a'.own = a.own ++ os ∧ X.den M o.queued.id = .int ((q0 + os.length : Nat) : Int) ∧
        OwnRel X M L o.owns (os.map (·.1)) q0 := by
  obtain ⟨dat, ms, fr, evs, reqs, os, hr, r1, r2, r3, r4, r5, r6, r7, -⟩ := h
  obtain ⟨ps, hps⟩ := newsRel_writes r5
  obtain rfl := Except.ok.inj (hr ps hps)
  exact ⟨r1, r2, r3, by rw [r4]; simp only [forall2_zipIdx_length _ _ hps]; rfl, rfl, os, rfl, r6, r7⟩

theorem AccRel.ok {lf : LayoutFacts v} {a : Step.Acc v} {o : EventsOut L v lf} {f : Tm .int} {q0 : Nat}
    {r : Except Fault (Step.Acc v)} (h : AccRel X M L lf a o f q0 r) : ∃ a', r = .ok a' := by
  obtain ⟨_, _, _, _, _, _, hr, -, -, -, -, r5, -, -, -⟩ := h
  obtain ⟨ps, hps⟩ := newsRel_writes r5
  exact ⟨_, hr ps hps⟩

theorem AccRel.bind {lf : LayoutFacts v} {a : Step.Acc v} {o1 o2 : EventsOut L v lf} {f1 f2 : Tm .int}
    {q0 : Nat} {r : Except Fault (Step.Acc v)} {g : Step.Acc v → Except Fault (Step.Acc v)}
    (h1 : AccRel X M L lf a o1 f1 q0 r)
    (h2 : ∀ a1 (os : List (OwnSend v)), r = .ok a1 → a1.own = a.own ++ os →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a1.state.data) (X.den M o1.data.id) →
      MachinesRel X M L v.machines o1.tables a1.state.machines → X.den M f1.id = .int (Int.ofNat a1.state.fresh) →
      X.den M o1.nextId.id = .int (Int.ofNat a1.state.nextId) →
      X.den M o1.queued.id = .int ((q0 + os.length : Nat) : Int) →
      OwnRel X M L o1.owns (os.map (·.1)) q0 → AccRel X M L lf a1 o2 f2 (q0 + os.length) (g a1)) :
    AccRel X M L lf a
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

theorem list_viewV {t : Ty} {xs : (Ty.list t).den T} {w : Val} (hb : RelV L (.list t) xs w) {d n dt : Nat}
    (hc : collD L T (.list t) [t] = .ok (d, n, dt)) :
    ∃ sv, w = slotsVal (L.dtOf (.list t)) dt sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      Holds2 (EBag L t) xs sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, hh⟩ := (RelWith_list L).1 hb
  rw [collD_coll hc] at hc'; cases hc'
  obtain rfl := collD_dtOf hc
  exact ⟨sv, hv, hl, hw, hh⟩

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

/-- The decision's terms are in `X`: its test, its rejection, the outputs of its events and its `ensures`. -/
def DecideOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} (X : TermTable)
    (o : DecideOut L v lf rej) : Prop :=
  o.ok.Valid X ∧ o.rejection.Valid X ∧ o.after.Valid X ∧ ∀ p ∈ o.ensures, p.2.Valid X

/-- A decision's outputs whose terms are in `u`: the plain record with one proof. -/
structure DecideIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (rej : Ty) (u : TermTable) where
  val : DecideOut L v lf rej
  valid : val.Valid u

theorem DecideOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} {o : DecideOut L v lf rej}
    {X X' : TermTable} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, fun p hp => (h.2.2.2 p hp).le hle⟩

section
variable (L : Layout) {P : List (AnySite T)}

/-- A command's decision at the context `ctx`, and the events it returns applied to the state's terms, with the
condition that both and its `ensures` fit. -/
def encodeDecide {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {side : Side} (x : CommandEntry T v.data v.event side) {cc : CommandCode L x} (hcc : cc.Ok senv.tab)
    (D : Found L (Ty.result (.list v.event) x.rejection)) (A : Found L (side.after v.data x.payload)) {t : TermTable}
    (h0 : senv.tab.Le t) (ctx : CodeIn L (side.commandContext v.data x.payload) t) (now : TmIn t .int)
    (data : TmIn t (L.sort v.data)) (xs : TablesIn L v.machines t) (n q : TmIn t .int) :
    Grown t (fun u => DecideIn L v lf x.rejection u × TmIn u .bool) :=
  have hap : senv.code.service.apply.Ok senv.tab v.apply.toClosure := senv.ok.code.1.1
  (B.grown (P := fun X o => Code.Valid X (Ty.result (.list v.event) x.rejection) o.1 ∧ o.2.Valid X)
    (cc.decide.callOpen (ctx.val, ()))
    ((HandlerDef.callOpen_exact hcc.2.1 h0 (cs := (ctx.val, ())) ⟨ctx.valid, trivial⟩).mono
      fun _ _ _ h => ⟨h.1, h.2.1⟩)).bind fun h1 oc =>
  have hoc := oc.holds _ (.refl _)
  have r : TmIn _ (.dt D.d) := ⟨(D.view oc.val.1).id, found_view_valid D (hs := rfl)
    (hoc.1.sorted (Code.sorted?_eq (h := rfl)))⟩
  (G.testK D.d 0 r).bind fun h2 ok =>
  (B.grown (P := fun X S => SlotsValid X S)
    (knownOkSlots D.d (L.dtOf (.list v.event)) senv.events.dt senv.events.n [L.sort v.event] (r.lift h2).tm)
    ((knownOkSlots_made (r.lift h2).valid).mono fun _ _ _ h => h.1)).bind fun h3 S =>
  have l3 := h1.trans (h2.trans h3)
  (B.grown (P := fun X o => o.1.Valid X ∧ o.2.Valid X)
    (encodeEvents L v lf senv senv.code.service.apply now.tm S.val data.tm xs.val n.tm q.tm)
    ((encodeEvents_made chk (lf.inSites chk.reach) (lf.shapesHold chk.sites chk.reach) senv hap S.val (h0.trans l3)
      (h0.trans l3) (S.holds _ (.refl _)) (now.valid.le l3) (data.valid.le l3) (fun p hp => (xs.valid p hp).le l3)
      (n.valid.le l3) (q.valid.le l3)).mono fun _ _ _ h => ⟨h.2.1, h.2.2.1⟩)).bind fun h4 eo =>
  have heo := eo.holds _ (.refl _)
  have l4 := l3.trans h4
  (B.grown (P := fun X cx => Code.Valid X (side.after v.data x.payload) cx)
    (encodeAfter L A (Code.sorted (side.commandContext v.data x.payload) ctx.val (Side.commandContext_termCoded side))
      eo.val.1.data)
    ((encodeAfter_made x.structureFree.context v.data_isStructureFree x.structureFree.after A fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (ctx.valid.le l4).sorted (Code.sorted?_eq (h := Side.commandContext_termCoded side))
      · exact heo.1.1).mono fun _ _ _ h => h.1)).bind fun h5 af =>
  (B.grown (P := fun X o => o.2.Valid X ∧ ∀ p ∈ o.1, p.2.Valid X) (cc.ensures.apply af.val)
    ((RulesCode.apply_made x.structureFree.after hcc.2.2 (h0.trans (l4.trans h5)) (af.holds _ (.refl _))).mono
      fun _ _ _ h => ⟨h.1, h.2.1⟩)).bind fun h6 ec =>
  have l26 := h3.trans (h4.trans (h5.trans h6))
  (G.caseK (s := L.sort x.rejection) D.d 1 0 (r.lift (h2.trans l26))).bind fun h7 gj =>
  (G.lit true).bind fun h8 tt =>
  have hec := ec.holds _ (h7.trans h8)
  (G.ite (ok.lift (l26.trans (h7.trans h8))) ⟨ec.val.2.id, hec.1⟩ tt).bind fun h9 i =>
  have l49 := h5.trans (h6.trans (h7.trans (h8.trans h9)))
  (G.andT ⟨eo.val.2.id, heo.2.le l49⟩ i).bind fun h10 a3 =>
  (G.andT ⟨oc.val.2.id, hoc.2.le (h2.trans (h3.trans (h4.trans (l49.trans h10))))⟩ a3).bind fun h11 a2 =>
  have l911 := h9.trans (h10.trans h11)
  .pure (⟨⟨ok.tm, gj.2.tm, eo.val.1, ec.val.1⟩, ok.valid.le (l26.trans (h7.trans (h8.trans l911))),
    gj.2.valid.le (h8.trans l911), heo.1.le (l49.trans (h10.trans h11)), fun p hp => (hec.2 p hp).le l911⟩, a2)

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

open TermTable in
/-- A command's decision and the events it returns: the condition is exact for the decision fitting at the context
and, where it returns events, for their fitting and the ensures' at the state after; where it holds, `ok` tells which
it returned, and the events' outputs, the broken ensures and the rejection are the decision's. -/
theorem encodeDecide_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {side : Side} (x : CommandEntry T v.data v.event side) {cc : CommandCode L x} (hcc : cc.Ok senv.tab)
    (D : Found L (Ty.result (.list v.event) x.rejection)) (A : Found L (side.after v.data x.payload)) {t : TermTable}
    (h0 : senv.tab.Le t) (ctx : CodeIn L (side.commandContext v.data x.payload) t) (now : TmIn t .int)
    (data : TmIn t (L.sort v.data)) (xs : TablesIn L v.machines t) (n q : TmIn t .int) :
    (encodeDecide L chk senv x hcc D A h0 ctx now data xs n q).Keeps fun X r =>
      ∀ M, (x.decide.toClosure.fits L.count).1 → RuleV.fits L.count x.ensures → (v.apply.toClosure.fits L.count).1 →
        ∀ (a : Step.Acc v) cv, Smt.Rel (T := T) M L t _ (Ty.up _ x.structureFree.context cv) ctx.val →
        ∀ (fresh : Tm .int) (q0 : Nat), X.den M now.id = .int a.state.now →
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M data.id) →
        MachinesRel X M L v.machines xs.val a.state.machines → X.den M n.id = .int (Int.ofNat a.state.nextId) →
        X.den M q.id = .int q0 → X.den M fresh.id = .int (Int.ofNat a.state.fresh) →
        (X.Holds M r.2.tm ↔ x.decide.appFits L.count (cv, ()) ∧ decideFits L.count a.state x cv (x.decide.fn (cv, ()))) ∧
        (X.Holds M r.2.tm → match x.decide.fn (cv, ()) with
          | .inl (events, ()) => X.den M r.1.val.ok.id = .bool true ∧
            brokenIn X M r.1.val.ensures =
              Step.broken (rulesAt x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data)) ∧
            AccRel X M L lf a r.1.val.after fresh q0 (.ok (Step.applyEvents a events)) ∧
            (Step.applyEvents a events).state.data = (Step.reactAll a.state events).1.data ∧
            RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll a.state events).1.data)
              (X.den M r.1.val.after.data.id) ∧
            MachinesRel X M L v.machines r.1.val.after.tables (Step.reactAll a.state events).1.machines
          | .inr (.inl (j, ())) => X.den M r.1.val.ok.id = .bool false ∧
            RelV (T := T) L x.rejection (Ty.up _ x.structureFree.rejection j) (X.den M r.1.val.rejection.id) ∧
            AccRel X M L lf a r.1.val.after fresh q0 (.ok a)
          | .inr (.inr e) => e.elim) := by
  have hap : senv.code.service.apply.Ok senv.tab v.apply.toClosure := senv.ok.code.1.1
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  unfold encodeDecide
  refine Grown.Keeps.bind (B.grown_holds _ _ (HandlerDef.callOpen_exact hcc.2.1 h0 (cs := (ctx.val, ()))
    ⟨ctx.valid, trivial⟩)) fun {t1} h1 oc hoc => ?_
  refine Grown.Keeps.bind (G.testK_keeps _) fun {t2} h2 ok hok => ?_
  refine Grown.Keeps.bind (B.grown_holds _ _ (knownOkSlots_made (TmIn.valid _))) fun {t3} h3 S hS => ?_
  have l03 := h1.trans (h2.trans h3)
  have hSv := S.holds _ (.refl _)
  have hxs := fun p hp => (xs.valid p hp).le l03
  refine Grown.Keeps.bind (B.grown_holds _ _ (Made.and
    (encodeEvents_made chk hshs hshp senv hap S.val (h0.trans l03) (h0.trans l03) hSv (now.valid.le l03)
      (data.valid.le l03) hxs (n.valid.le l03) (q.valid.le l03))
    (loop_acc chk hshs hshp senv hap S.val (h0.trans l03) (h0.trans l03) hSv (now.valid.le l03)
      (data.valid.le l03) hxs (n.valid.le l03) (q.valid.le l03)))) fun {t4} h4 eo hoc4 => ?_
  have l04 := l03.trans h4
  have ho4 := eo.holds _ (.refl _)
  have hcs : (Code.sorted _ ctx.val (Side.commandContext_termCoded side)).Valid t4 :=
    (ctx.valid.le l04).sorted Code.sorted?_eq
  refine Grown.Keeps.bind (B.grown_holds _ _ (encodeAfter_made x.structureFree.context v.data_isStructureFree
    x.structureFree.after A (by simp [AllValid, hcs, ho4.1.1]))) fun {t5} h5 af haf => ?_
  refine Grown.Keeps.bind (B.grown_holds _ _ (RulesCode.apply_made x.structureFree.after hcc.2.2
    (h0.trans (l04.trans h5)) (af.holds _ (.refl _)))) fun {t6} h6 ec hec => ?_
  refine Grown.Keeps.bind (G.caseK_keeps _) fun {t7} h7 gj hgj => ?_
  refine Grown.Keeps.bind (G.lit_holds _) fun {t8} h8 tt ht => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      if (X.den M ok.id).toBool then X.den M ec.val.2.id else X.den M tt.id)
    (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t9} h9 i hi => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t10} h10 a3 ha3 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t11} h11 a2 ha2 => fun X hX => ?_
  dsimp only [Grown.pure]
  obtain ⟨⟨o, c2⟩, ocv⟩ := oc
  obtain ⟨⟨o1, c3⟩, eov⟩ := eo
  obtain ⟨⟨ensures, c4⟩, ecv⟩ := ec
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
  intro M hfD hfE hfA a cv hctxR fresh q0 hnow hdata hms hn0 hq0 hfresh
  have hargs := rels1 x.structureFree.context x.structureFree.contextArgs hctxR
  obtain ⟨e2, e2r⟩ := (hoc X x1).2.2 M (((hcc.2.1.2 M).1).2 hfD) _ hargs
  have hres : X.Holds M c2 → RelV (T := T) L _ (Ty.up _ x.structureFree.result (x.decide.fn (cv, ())))
      (X.den M (D.view o).id) := fun hc2 => by
    have hr := e2r hc2
    have e0 : x.decide.eval = Ty.up _ x.decide.ht x.decide.fn := by unfold Fun.fn; rw [Ty.up_down]
    erw [e0, Ty.up_fn _ _ _ x.structureFree.contextArgs x.structureFree.result] at hr
    exact ((rel_sorted (h := rfl) _).1 hr).2
  have hA2 : X.Holds M a2.tm ↔ X.Holds M c2 ∧ X.Holds M c3 ∧ (X.den M ok.id = .bool true → X.Holds M c4) := by
    rw [ha2 X hX M, ha3 X x10 M]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [holds_ite (r := i.tm) (c := ok.tm) (a := c4) (b := tt.tm) (hi X x9 M)]
    have htt : X.Holds M tt.tm := (ht X x8 M).2 rfl
    rw [Holds, show X.den M ok.tm.id = _ from hok X x2 M, hok X x2 M]
    simp [htt]
  have EV := fun sv hS' evs hev => (hoc4 X x4).1.2.2.2 M hfA sv hS' evs hev a.state hnow hdata hms
  have LA := fun sv hS' evs hev => (hoc4 X x4).2 M hfA a sv hS' evs hev hnow hdata hms fresh q0 hn0 hq0 hfresh
  have hctx5 : RelV (T := T) L _ (Ty.up _ x.structureFree.context cv)
      (t5.den M (Code.sorted _ ctx.val (Side.commandContext_termCoded side)).id) := by
    obtain ⟨hv0, hr0⟩ := (rel_sorted _).1 hctxR
    rw [den_le (l04.trans h5) M hv0.1]; exact hr0
  have key : X.Holds M c2 →
      ((X.Holds M c3 ∧ (X.den M ok.id = .bool true → X.Holds M c4)) ↔
        decideFits L.count a.state x cv (x.decide.fn (cv, ()))) ∧
      ((X.Holds M c3 ∧ (X.den M ok.id = .bool true → X.Holds M c4)) → match x.decide.fn (cv, ()) with
        | .inl (events, ()) => X.den M ok.id = .bool true ∧
          brokenIn X M ensures =
            Step.broken (rulesAt x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data)) ∧
          AccRel X M L lf a o1 fresh q0 (.ok (Step.applyEvents a events)) ∧
          (Step.applyEvents a events).state.data = (Step.reactAll a.state events).1.data ∧
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll a.state events).1.data)
            (X.den M o1.data.id) ∧
          MachinesRel X M L v.machines o1.tables (Step.reactAll a.state events).1.machines
        | .inr (.inl (j, ())) => X.den M ok.id = .bool false ∧
          RelV (T := T) L x.rejection (Ty.up _ x.structureFree.rejection j) (X.den M gj.2.id) ∧
          AccRel X M L lf a o1 fresh q0 (.ok a)
        | .inr (.inr e) => e.elim) := by
    intro hc2
    have hres' := hres hc2
    have hrd : X.den M (D.view o).id = X.den M o.id := rfl
    have hle : (Ty.list v.event).isStructureFree T = true := by
      rw [Ty.isStructureFree_list]; exact v.event_isStructureFree
    rcases hdv : x.decide.fn (cv, ()) with ⟨events, ⟨⟩⟩ | ⟨j, ⟨⟩⟩ | y
    · rw [hdv] at hres'
      obtain ⟨u, hu, hur⟩ := result_view hle x.structureFree.rejection x.structureFree.result D.h _ _ hres'
      replace hu : X.den M o.id = _ := hu
      have hokT : X.den M ok.id = .bool true := by rw [hok X x2 M, hrd, hu]; simp [Val.is]
      obtain ⟨sv, hsv, hl, hw, hh⟩ := list_viewV hur senv.events.h
      erw [Ty.up_list _ _ v.event_isStructureFree] at hh
      have hsel : M.sel D.d 0 0 (X.den M (D.view o).id) = slotsVal (L.dtOf (.list v.event)) senv.events.dt sv := by
        erw [hu, SolverModel.sel_self M (by simp)]; exact hsv
      obtain ⟨sv', hS', hocc⟩ := ((hS X x3).2 M).2 sv hsel hl hw (by erw [hu]; simp [Val.is])
      have hev : Holds2 (EBag (T := T) L v.event) (events.map (Ty.up _ v.event_isStructureFree)) sv' := by
        unfold Holds2; rw [hocc]; exact hh
      have E3 := EV sv' hS' events hev
      have hens : X.Holds M c3 → (X.Holds M c4 ↔
            RuleV.appFits L.count x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data)) ∧
          (X.Holds M c4 → brokenIn X M ensures =
            Step.broken (rulesAt x.ensures (Step.afterCtx cv (Step.reactAll a.state events).1.data))) := by
        intro hc3
        obtain ⟨r1, -⟩ := E3.2 _ _ hn0 hq0 hc3
        have r1' : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll a.state events).1.data)
            (t5.den M o1.data.id) := by
          rw [← den_le x5 M (ho4.1.1.le h5).1]; exact r1
        exact (hec X x6).2.2 M hfE _ ((haf t5 (.refl _)).2 M cv _ hctx5 r1')
      refine ⟨?_, fun ⟨hc3, hc4⟩ => ?_⟩
      · simp only [decideFits, hokT, true_implies]
        exact ⟨fun ⟨p3, p4⟩ => ⟨E3.1.1 p3, ((hens p3).1).1 p4⟩,
          fun ⟨p3, p4⟩ => ⟨E3.1.2 p3, ((hens (E3.1.2 p3)).1).2 p4⟩⟩
      have hc4' := hc4 hokT
      obtain ⟨r1, r2, -, r4, -, -⟩ := E3.2 _ _ hn0 hq0 hc3
      refine ⟨hokT, (hens hc3).2 hc4', LA sv' hS' events hev hc3, ?_, r1, r2⟩
      obtain ⟨ps, hps⟩ := newsRel_writes r4
      have := (Step.applyEvents_requests events a ps hps)
      rw [this]
      rfl
    · rw [hdv] at hres'
      obtain ⟨u, hu, hur⟩ := result_view hle x.structureFree.rejection x.structureFree.result D.h _ _ hres'
      replace hu : X.den M o.id = _ := hu
      have hokF : X.den M ok.id = .bool false := by rw [hok X x2 M, hrd, hu]; simp [Val.is]
      obtain ⟨sv', hS', hocc⟩ := ((hS X x3).2 M).1 (by erw [hu]; simp [Val.is])
      have hev : Holds2 (EBag (T := T) L v.event) (([] : List (v.event.den0 T)).map (Ty.up _ v.event_isStructureFree))
          sv' := by unfold Holds2; rw [hocc]; trivial
      have E3 := EV sv' hS' [] hev
      refine ⟨iff_of_true ⟨E3.1.2 trivial, fun h => absurd (hokF.symm.trans h) (by simp)⟩ trivial,
        fun ⟨hc3, _⟩ => ⟨hokF, ?_, ?_⟩⟩
      · have hg := hgj X x7 M
        unfold B.CaseOk at hg
        dsimp only [TmIn.tm] at hg
        erw [hu] at hg
        rw [hg.2 (by rw [hg.1]; simp [Val.is]), SolverModel.sel_self M (by simp)]
        simpa using hur
      · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := E3.2 _ _ hn0 hq0 hc3
        simp only [Step.reactAll, Step.externalRequests, Step.queuedOf, List.filter_nil, List.filterMap_nil,
          List.length_nil, Nat.add_zero] at p1 p2 p3 p4 p5 p6
        refine ⟨a.state.data, a.state.machines, a.state.fresh, [], [], [], fun ps hps => ?_, p1, p2, hfresh, p3, p4,
          by simpa using p5, p6, ⟨sv', by rw [(hoc4 X x4).1.1]; exact hS', hev⟩⟩
        cases ps with
        | nil => simp
        | cons => exact hps.elim
    · exact y.elim
  refine ⟨?_, fun hc => ?_⟩
  · rw [hA2]
    exact ⟨fun ⟨hc2, hx⟩ => ⟨e2.1 hc2, ((key hc2).1).1 hx⟩, fun ⟨p2, px⟩ => ⟨e2.2 p2, ((key (e2.2 p2)).1).2 px⟩⟩
  · obtain ⟨hc2, hx⟩ := hA2.1 hc
    exact (key hc2).2 hx

end

end Tazuna.Smt
