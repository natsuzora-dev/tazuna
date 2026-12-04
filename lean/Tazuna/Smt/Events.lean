import Tazuna.Semantics.ReactAll
import Tazuna.Semantics.Checked
import Tazuna.Smt.Reactions
import Tazuna.Smt.EventMachines
import Tazuna.Smt.Admit

/-! A list of events in one step, as a command's events, an answer's or one event: each event in turn is applied, every
machine reacts to it, then every reaction, and the requests they start are written at the next wire ids. The encoding
runs over the list's slots (`encodeEvents`); an occupied slot takes the records, instance tables and next id the slot
before it left, an empty one passes them on, and its requests' flags are and-ed with its own, so whatever its free
item holds starts nothing. The invariants are the caller's: a step checks them once, after all its events. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- What a list of events encodes: the records and instance tables after them, the next wire id after the requests
they start, those requests' pending slots, the own slots of the own commands and queries they queue, the queue
place after them, and the slots of the events applied, in order. -/
structure EventsOut (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  records : TTerm (L.sort v.records)
  tables : PerMachine (fun m => TTerm (L.sort m.table)) v.machines
  nextId : TTerm .int
  news : List (PendingSlot L shs)
  owns : List (OwnSlot L v.event)
  queued : TTerm .int
  events : List (Slot [L.sort v.event])

/-- The slots with each flag and-ed with `f`. -/
def gateSlots {ss : List SmtSort} (f : TTerm .bool) (S : List (Slot ss)) : List (Slot ss) :=
  S.map fun (g, xs) => (TTerm.share (.and f g), xs)

section
variable (L : Layout) (T : List TypeDecl)

/-- The events of a list's slots in turn, from the records, instance tables, next id and queue place terms: each
occupied slot's event is applied, every machine reacts, its starts are ranked from the next id (requests) and the queue
place (own commands and queries), then every reaction's effects follow; the condition asks for each occupied slot's
applications. -/
def encodeEvents (v : ServiceV) (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs)
    (apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)) (now : TTerm .int) :
    List (Slot [L.sort v.event]) → (records : TTerm (L.sort v.records)) → (xs : PerMachine (fun m => TTerm (L.sort m.table)) v.machines) → (n q : TTerm .int) →
    Except EncodeGap (EventsOut L v shs × TTerm .bool)
  | [], records, xs, n, q => pure (⟨records, xs, n, [], [], q, []⟩, tt)
  | (f, y, ()) :: S, records, xs, n, q => do
    let ev := TTerm.share y
    let rc := Code.ofSorted (Ty.applyContext v.records) (← applyContextT (r := v.records) L records.raw now)
    let (r', ca) ← apply (rc, Code.ofSorted v.event ev senv.tys.event, ())
    let rt := TTerm.share (Code.sorted v.records r' senv.tys.records)
    let (outs, cm) ← encodeMachines L senv.tys.records senv.tys.event v.machines senv.machines xs rt now ev
    let (news, nT, oS, qT) ← encodeStarts L T shs v.declared senv.toStepEnv v.machines senv.machines (outs.map (·.starts)) n q
    let (rnews, nR, rown, qR, cr) ← encodeReactions L shs v.declared senv.toStepEnv senv.tys.event v.reactions rt.raw now ev
      nT qT
    let (o, c) ← encodeEvents v shs senv apply now S (TTerm.share (.ite f rt records))
      (PerMachine.zipWith (fun a x => TTerm.share (.ite f a x)) (outs.map (·.table)) xs) (TTerm.share (.ite f nR n)) (TTerm.share (.ite f qR q))
    pure (⟨o.records, o.tables, o.nextId, gatePending f (news ++ rnews) ++ o.news, gateOwns f (oS ++ rown) ++ o.owns,
      o.queued, (f, y, ()) :: o.events⟩, andT (.ite f (andT ca (andT cm cr)) tt) c)

/-- The slots of the events `on_answer` returns for the answer's code `ans`, from the site's code over the codes `σ`
of the values it captured, with the condition that its source fits and the condition that its application fits. -/
def encodeOnAnswer {e t : Ty} {Γ : List Ty} (EL : FoundColl L (.list e) [e]) (site : DataSite Γ (Ty.fn [t] (.list e)))
    (σ : Codes L Γ) (ans : Code L t) : Except EncodeGap (List (Slot [L.sort e]) × TTerm .bool × TTerm .bool) := do
  let (oa, c1) ← site.code L σ
  let (evs, c2) ← oa (ans, ())
  pure (slotsOf (L.dtOf (.list e)) EL.dt EL.n [L.sort e] evs, c1, c2)

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

/-- `on_answer` at the answer `a`: the first condition holds exactly when the closure record's source fits, the second,
where the first holds, exactly when its application to `a` fits, and where both hold the slots hold the events it
returns. -/
theorem onAnswer_slots {t : Ty} {Γ : List Ty} (EL : FoundColl L (.list e) [e]) (site : DataSite Γ (Ty.fn [t] (.list e))) {env : (Ty.tuple Γ).den0}
    {σ : Codes L Γ} (hσ : Rels M L Γ (Ty.up _ site.hΓ env) σ) (hΓf : ∀ u ∈ Γ, u.isFn = false) (he : e.isData = true)
    (ht : t.isData = true) (hnf : t.isFn = false) {a : t.den0} {ac : Code L t} (hac : Rel M L t (Ty.up _ ht a) ac)
    {S : List (Slot [L.sort e])} {c1 c2 : TTerm .bool} (h : encodeOnAnswer L EL site σ ac = .ok (S, c1, c2)) :
    (Holds M c1 ↔ ((site.fn env).fits L.count).1) ∧
      (Holds M c1 → (Holds M c2 ↔ (site.fn env).appFits L.count ⟨a, ()⟩)) ∧
      (Holds M c1 → Holds M c2 →
        ∃ sv, SlotsDen M S sv ∧ Holds2 (EBag L e) (((site.fn env).fn ⟨a, ()⟩).map (Ty.up _ he)) sv) := by
  obtain ⟨⟨oa, c1'⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨evs, c2'⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  have hta : (Ty.tuple [t]).isData = true := by simp [Ty.isData, Ty.isDatas, ht]
  have hle : (Ty.list e).isData = true := by simp [Ty.isData, he]
  have hargs := rels1 ht hta hac
  refine ⟨(site.code_exact hσ hΓf h1).1,
    fun hc1 => site.app_exact hσ hΓf h1 hc1 (by simpa using hnf) _ _ hargs h2, fun hc1 hc2 => ?_⟩
  have hevs := site.code_rel hσ h1 hc1 _ (ac, ()) hargs _ _ h2 hc2
  erw [Ty.up_fn _ _ _ hta hle] at hevs
  have hevt := (rel_term (Code.term?_eq (h := rfl)) _).1 hevs
  obtain ⟨sv, hS, -, -, hh⟩ := list_view (show Rel M L (.list e) (Ty.up _ hle _) evs from hevt) EL.h
  erw [Ty.up_list _ _ he] at hh
  exact ⟨sv, hS, hh⟩

theorem gate_true {f : TTerm .bool} (hf : f.raw.denote M = .bool true) {ss : List SmtSort} :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen M S sv → SlotsDen M (gateSlots f S) sv
  | [], [], _ => trivial
  | (g, xs) :: S, (b, vs) :: sv, ⟨hg, hxs, hS⟩ =>
    ⟨by simp [Term.denote, hf, hg, Val.toBool], hxs, gate_true hf (S := S) (sv := sv) hS⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem gateOwns_true {f : TTerm .bool} (hf : f.raw.denote M = .bool true) : {S : List (OwnSlot L e)} →
    {sv : List (Bool × List Val)} → SlotsDen M (S.map OwnSlot.slot) sv → SlotsDen M ((gateOwns f S).map OwnSlot.slot) sv
  | [], [], _ => trivial
  | _ :: _, (_, _) :: _, ⟨hg, hxs, hS⟩ =>
    ⟨by simp [Term.denote, hf, hg, Val.toBool], hxs,
      gateOwns_true hf hS⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem gatePending_true {shs : List (PendingShape e)} {f : TTerm .bool} (hf : f.raw.denote M = .bool true) :
    {S : List (PendingSlot L shs)} → {sv : List (Bool × List Val)} → SlotsDen M (S.map PendingSlot.slot) sv →
    SlotsDen M ((gatePending f S).map PendingSlot.slot) sv
  | [], [], _ => trivial
  | _ :: _, (_, _) :: _, ⟨hg, hxs, hS⟩ => ⟨by simp [Term.denote, hf, hg, Val.toBool], hxs, gatePending_true hf hS⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem newsRel_gate {shs : List (PendingShape e)} {ds : List (String × ExternalDeclaredV)} {f : TTerm .bool}
    (hf : f.raw.denote M = .bool true) {S : List (PendingSlot L shs)} {effs : List (Requester × EffectV e)} {n0 : Nat}
    (h : NewsRel M L shs ds S effs n0) : NewsRel M L shs ds (gatePending f S) effs n0 := by
  obtain ⟨sv, zs, hS, hw, hh, xs, hp, hq⟩ := h
  exact ⟨sv, zs, gatePending_true hf hS, hw, hh, xs, hp, hq⟩

theorem denotes_length : (xs : List Term) → (Term.denotes M xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (denotes_length xs)

/-- Slots gated by a false flag hold nothing. -/
theorem newsRel_gate_false {shs : List (PendingShape e)} {ds : List (String × ExternalDeclaredV)} {f : TTerm .bool}
    (hf : f.raw.denote M = .bool false) {S : List (PendingSlot L shs)} (n0 : Nat) :
    NewsRel M L shs ds (gatePending f S) [] n0 := by
  have hS : SlotsDen M ((gatePending f S).map PendingSlot.slot)
      (S.map fun s => (false, Term.denotes M [s.id.raw, s.entry.raw])) := by
    induction S with
    | nil => trivial
    | cons sl S ih => exact ⟨by simp [Term.denote, hf, Val.toBool], rfl, ih⟩
  have hocc : occupied (S.map fun s => (false, Term.denotes M [s.id.raw, s.entry.raw])) = [] := by
    induction S with
    | nil => rfl
    | cons sl S ih => simp [occupied]
  refine ⟨_, [], hS, ?_, by rw [Holds2, hocc]; trivial, [], by simp, trivial⟩
  intro p hp
  obtain ⟨sl, -, rfl⟩ := List.mem_map.1 hp
  simp [Term.denotes]

theorem ownRel_gate {f : TTerm .bool} (hf : f.raw.denote M = .bool true) {S : List (OwnSlot L e)} {os : List (OwnEffectV e)}
    {q0 : Nat} (h : OwnRel M L S os q0) : OwnRel M L (gateOwns f S) os q0 := by
  obtain ⟨sv, zs, hS, hw, hh, hp⟩ := h
  exact ⟨sv, zs, gateOwns_true hf hS, hw, hh, hp⟩

/-- Own slots gated by a false flag hold nothing. -/
theorem ownRel_gate_false {f : TTerm .bool} (hf : f.raw.denote M = .bool false) {S : List (OwnSlot L e)}
    (q0 : Nat) : OwnRel M L (gateOwns f S) ([] : List (OwnEffectV e)) q0 := by
  have hS : SlotsDen M ((gateOwns f S).map OwnSlot.slot) (S.map fun s => (false, Term.denotes M s.slot.2.raws)) := by
    induction S with
    | nil => trivial
    | cons s S ih => exact ⟨by simp [Term.denote, hf, Val.toBool], rfl, ih⟩
  have hocc : occupied (S.map fun s => (false, Term.denotes M s.slot.2.raws)) = [] := by
    induction S with
    | nil => rfl
    | cons sl S ih => simp [occupied]
  refine ⟨_, [], hS, ?_, by rw [Holds2, hocc]; trivial, by simp⟩
  intro p hp
  obtain ⟨sl, -, rfl⟩ := List.mem_map.1 hp
  simp [denotes_length, OwnSlot.slot]

/-- Tables picked by a flag denote the first tables where it is true and the second where it is false. -/
theorem machinesRel_pick {v : ServiceV} {f : TTerm .bool} {b : Bool} (hf : f.raw.denote M = .bool b) :
    (ms : List (MachineV v.records v.event)) → (as xs : PerMachine (fun m => TTerm (L.sort m.table)) ms) →
    (sms : Step.Machines ms) → MachinesRel M L T ms (if b then as else xs) sms →
    MachinesRel M L T ms (PerMachine.zipWith (fun a x => TTerm.share (.ite f a x)) as xs) sms
  | [], .nil, .nil, .nil, _ => trivial
  | m :: ms, .cons a as, .cons x xs, .cons insts sms, h => by
    have hd : (TTerm.share (.ite f a x)).raw.denote M = (if b then a else x).raw.denote M := by
      cases b <;> simp [Term.denote, hf, Val.toBool]
    have h' : (∃ tbl, RelV L m.table (Ty.up _ m.table_data tbl) ((if b then a else x).raw.denote M) ∧
        insts = instancesIn T m tbl) ∧ MachinesRel M L T ms (if b then as else xs) sms := by
      cases b <;> exact h
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := h'
    exact ⟨⟨tbl, hd ▸ htbl, hsm⟩, machinesRel_pick hf ms as xs sms hrest⟩

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model}


end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- The events loop's event slots are the slots it ran over. -/
theorem encodeEvents_events {v : ServiceV} {shs : List (PendingShape v.event)} {senv : ServiceEnv L v shs}
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} {now : TTerm .int} :
    (S : List (Slot [L.sort v.event])) → {records : TTerm (L.sort v.records)} → {xs : PerMachine (fun m => TTerm (L.sort m.table)) v.machines} → {n q : TTerm .int} →
    {o : EventsOut L v shs} → {c : TTerm .bool} → encodeEvents L T v shs senv apply now S records xs n q = .ok (o, c) →
    o.events = S
  | [], _, _, _, _, _, _, h => by
    simp only [encodeEvents, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | (f, y, ()) :: S, _, _, _, _, _, _, h => by
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨⟨o', c'⟩, h8, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    rw [encodeEvents_events S h8]

/-- Whether the functions a list of events applies fit, event by event on the state the events before it left: the
records' `apply`, every machine's reaction and every reaction. -/
def eventsFit (S : Ty → Nat) (T : List TypeDecl) : State v → List v.event.den0 → Prop
  | _, [] => True
  | s, ev :: evs =>
    (v.apply.appFits S (.inl (s.records, s.now, ()), ev, ()) ∧
      (∀ sm ∈ s.machines.toSigma, machineFits S sm (v.apply.fn (.inl (s.records, s.now, ()), ev, ())) s.now ev) ∧
      ∀ x ∈ v.reactions, (x.react.fits S).1 ∧
        x.react.appFits S (.inl (v.apply.fn (.inl (s.records, s.now, ()), ev, ()), s.now, ()), ev, ())) ∧
    eventsFit S T (Step.react T s ev).1 evs

/-- A list of events: the condition holds exactly when the functions every event applies fit, on the state the
events before it left (`eventsFit`); wherever it holds, the records and instance table terms denote the state after
every event's reaction in turn, the next id term the id after the requests they start, the pending slots hold, where
flagged, those requests at the ids from `n0`, the queue place term the place after the own commands and queries they
start, and the own slots hold those at the places from `q0`. -/
theorem events_encode {P : List AnySite} (chk : Checked P T v) {shs : List (PendingShape v.event)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} {ca0 : TTerm .bool} (hap : v.apply.code L = .ok (apply, ca0))
    (hca0 : Holds M ca0) (senv : ServiceEnv L v shs) {now : TTerm .int} :
    (S : List (Slot [L.sort v.event])) → (sv : List (Bool × List Val)) → SlotsDen M S sv →
    (evs : List v.event.den0) → Holds2 (EBag L v.event) (evs.map (Ty.up _ v.event_data)) sv →
    (s : State v) → now.raw.denote M = .int s.now →
    {records : TTerm (L.sort v.records)} → RelV L v.records (Ty.up _ v.records_data s.records) (records.raw.denote M) →
    {xs : PerMachine (fun m => TTerm (L.sort m.table)) v.machines} → MachinesRel M L T v.machines xs s.machines → {n q : TTerm .int} →
    {o : EventsOut L v shs} → {c : TTerm .bool} → encodeEvents L T v shs senv apply now S records xs n q = .ok (o, c) →
    (Holds M c ↔ eventsFit L.count T s evs) ∧
    (∀ {n0 q0 : Nat}, n.raw.denote M = .int n0 → q.raw.denote M = .int q0 → Holds M c →
      RelV L v.records (Ty.up _ v.records_data (Step.reactAll T s evs).1.records) (o.records.raw.denote M) ∧
      MachinesRel M L T v.machines o.tables (Step.reactAll T s evs).1.machines ∧
      o.nextId.raw.denote M = .int ((n0 + (Step.reqsOf (Step.reactAll T s evs).2).length : Nat) : Int) ∧
      NewsRel M L shs v.declared o.news (Step.reqsOf (Step.reactAll T s evs).2) n0 ∧
      o.queued.raw.denote M = .int ((q0 + (Step.queuedOf (Step.reactAll T s evs).2).length : Nat) : Int) ∧
      OwnRel M L o.owns (Step.queuedOf (Step.reactAll T s evs).2) q0)
  | [], [], _, evs, hev, s, _, records, hrec, xs, hms, n, q, o, c, henc => by
    cases evs with
    | cons _ _ => exact hev.elim
    | nil =>
      simp only [encodeEvents, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
      obtain ⟨rfl, rfl⟩ := henc
      refine ⟨by simp [holds_tt, eventsFit], fun hn hq _ => ?_⟩
      exact ⟨hrec, hms, by simpa [Step.reactAll] using hn, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2],
        [], by simp [Step.reactAll], trivial⟩, by simpa [Step.reactAll] using hq, ownRel_nil _⟩
  | (f, ⟨y⟩, ()) :: S, (b, vs) :: sv, ⟨hf, hys, hS⟩, evs, hev, s, hnow, ⟨records⟩, hrec, xs, hms, ⟨n⟩, ⟨q⟩, o, c, henc => by
    change f.raw.denote M = .bool b at hf
    change Term.denotes M [y] = vs at hys
    have hor : ∀ m ∈ v.machines, m.key.orderable = true := fun m hm => (chk.keys m hm).1
    have happ := v.apply.code_fn hap hca0
    have hcd : (Ty.applyContext v.records).isData = true := by
      have h := v.apply.ht
      simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
      exact h.1.1
    obtain ⟨ctxT, h0, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨r', ca⟩, h3, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨outs, cm⟩, h5, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨news, nT, oS, qT⟩, h6, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨rnews, nR, rown, qR, cr⟩, h7, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o', c'⟩, h8, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    generalize hrcE : Code.ofSorted (L := L) (Ty.applyContext v.records) ctxT rfl = rc at h3
    generalize hecE : Code.ofSorted (L := L) v.event (TTerm.share ⟨y⟩) senv.tys.event = ec at h3
    generalize hrtE : Code.sorted v.records r' senv.tys.records = rtT at *
    obtain ⟨rt⟩ := rtT
    have h1 : Code.ofTerm? (L := L) _ ctxT.raw = some rc := hrcE ▸ Code.ofTerm?_ofSorted (t := Ty.applyContext v.records)
    have h2 : Code.ofTerm? (L := L) v.event (Term.share (L.sort v.event) y) = some ec := by
      rw [← hecE]; exact Code.ofTerm?_ofSorted
    have h4 : Code.term? v.records r' = some rt := by
      rw [Code.term?_eq (h := senv.tys.records), ← Code.sorted_raw, hrtE]
    refine ⟨?_, fun {n0 q0} hn hq hc => ?_⟩
    · rw [holds_andT]
      cases b with
      | false =>
        have hrec' : RelV L v.records (Ty.up _ v.records_data s.records)
            ((Term.share (L.sort v.records) (.ite f.raw (Term.share (L.sort v.records) rt) records)).denote M) := by
          simpa [Term.denote, hf, Val.toBool] using hrec
        have hms' := machinesRel_pick (T := T) hf v.machines (outs.map (·.table)) xs s.machines
          (by simpa using hms)
        rw [holds_ite_tt (b := false) (by simp [hf, Val.toBool])]
        simp only [Bool.false_eq_true, false_implies, true_and]
        exact (events_encode chk hshs hshp hap hca0 senv S sv hS evs (by simpa [Holds2, occupied] using hev) s hnow hrec'
          hms' h8).1
      | true =>
        match evs, hev with
        | ev :: evs, ⟨⟨z, hz, hez⟩, hrest⟩ =>
          have ht : y.denote M = z := by simpa [Term.denotes] using hys.trans hz
          rw [holds_ite_tt (b := true) (by simp [hf, Val.toBool])]
          simp only [true_implies, eventsFit]
          have hevT : RelV L v.event (Ty.up _ v.event_data ev) ((Term.share (L.sort v.event) y).denote M) := by
            simpa [ht] using hez
          let recs' := v.apply.fn (.inl (s.records, s.now, ()), ev, ())
          have hrc : Smt.Rel M L (Ty.applyContext v.records) (Ty.up _ hcd (.inl (s.records, s.now, ()))) rc :=
            (rel_ofTerm h1 _).2 (rctx_rel hcd v.records_data hrec hnow h0)
          have hec : Smt.Rel M L v.event (Ty.up _ v.event_data ev) ec := (rel_ofTerm h2 _).2 hevT
          have e1 : Holds M ca ↔ v.apply.appFits L.count (.inl (s.records, s.now, ()), ev, ()) :=
            v.apply.app_exact hap hca0 (by
              intro t ht
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl
              · exact ofTerm_notFn h1
              · exact ofTerm_notFn h2) _ _ (rels2 hcd v.event_data v.apply.args_data hrc hec) h3
          have hrt : Holds M ca → RelV L v.records (Ty.up _ v.records_data recs') ((Term.share (L.sort v.records) rt).denote M) := fun hca => by
            have hr' := happ (Ty.up _ hcd (.inl (s.records, s.now, ())), Ty.up _ v.event_data ev, ()) (rc, ec, ()) ⟨hrc, hec, trivial⟩ r' ca h3 hca
            erw [up_app2 hcd v.event_data v.records_data v.apply.ht] at hr'
            rw [Term.denote_share]; exact (rel_term h4 _).1 hr'
          have e2 : ∀ hca : Holds M ca, (Holds M cm ↔ ∀ sm ∈ s.machines.toSigma, machineFits L.count sm recs' s.now ev) :=
            fun hca => (machines_encode (T := T) recs' s.now ev (hrt hca) hnow hevT v.machines senv.machines xs s.machines outs hms
              hor h5).1
          have e3 : ∀ hca : Holds M ca, (Holds M cr ↔ ∀ x ∈ v.reactions, (x.react.fits L.count).1 ∧
              x.react.appFits L.count (.inl (recs', s.now, ()), ev, ())) :=
            fun hca => (reactions_encode chk.sites hshs senv.toStepEnv recs' s.now ev v.records_data v.event_data
              (hrt hca) hnow hevT v.reactions chk.reactions (fun x hx eff he => hshp _ (Step.reaction_from hx he)) h7).1
          have e4 : ∀ (hca : Holds M ca) (hcm : Holds M cm), (Holds M c' ↔ eventsFit L.count T (Step.react T s ev).1 evs) :=
            fun hca hcm => by
              have hrel := (machines_encode (T := T) recs' s.now ev (hrt hca) hnow hevT v.machines senv.machines xs s.machines
                outs hms hor h5).2 hcm
              have hrec' : RelV L v.records (Ty.up _ v.records_data recs')
                  ((Term.share (L.sort v.records) (.ite f.raw (Term.share (L.sort v.records) rt) records)).denote M) := by
                simpa [Term.denote, hf, Val.toBool] using hrt hca
              have hms' := machinesRel_pick (T := T) hf v.machines (outs.map (·.table)) xs _
                (by simpa using hrel)
              have hre := react_eq (T := T) s ev
              exact (events_encode chk hshs hshp hap hca0 senv S sv hS evs hrest (Step.react T s ev).1 hnow
                (by rw [hre]; exact hrec') (by rw [hre]; exact hms') h8).1
          rw [holds_andT, holds_andT]
          constructor
          · rintro ⟨⟨p0, p1, p2⟩, p3⟩
            exact ⟨⟨e1.1 p0, (e2 p0).1 p1, (e3 p0).1 p2⟩, (e4 p0 p1).1 p3⟩
          · rintro ⟨⟨p0, p1, p2⟩, p3⟩
            have hca := e1.2 p0
            have hcm := (e2 hca).2 p1
            exact ⟨⟨hca, hcm, (e3 hca).2 p2⟩, (e4 hca hcm).2 p3⟩
    · obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
      have hfl : ∀ a b : List (Requester × EffectV v.event), Step.reqsOf (a ++ b) = Step.reqsOf a ++ Step.reqsOf b ∧
          Step.queuedOf (a ++ b) = Step.queuedOf a ++ Step.queuedOf b := fun _ _ => by
        simp [Step.reqsOf, Step.queuedOf, List.filter_append, List.filterMap_append]
      cases b with
      | false =>
        have hrec' : RelV L v.records (Ty.up _ v.records_data s.records)
            ((Term.share (L.sort v.records) (.ite f.raw (Term.share (L.sort v.records) rt) records)).denote M) := by
          simpa [Term.denote, hf, Val.toBool] using hrec
        have hms' := machinesRel_pick (T := T) hf v.machines (outs.map (·.table)) xs s.machines
          (by simpa using hms)
        have hn' : (Term.share .int (.ite f.raw nR.raw n)).denote M = .int n0 := by simpa [Term.denote, hf, Val.toBool] using hn
        have hq' : (Term.share .int (.ite f.raw qR.raw q)).denote M = .int q0 := by simpa [Term.denote, hf, Val.toBool] using hq
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (events_encode chk hshs hshp hap hca0 senv S sv hS evs
          (by simpa [Holds2, occupied] using hev) s hnow hrec' hms' h8).2 hn' hq' hc2
        refine ⟨r1, r2, r3, ?_, r5, ?_⟩
        · have := newsRel_append (newsRel_gate_false (L := L) (shs := shs) (ds := v.declared) hf (S := news ++ rnews) n0) (by simpa using r4)
          simpa using this
        · have := ownRel_append (ownRel_gate_false (M := M) (L := L) (e := v.event) hf (S := oS ++ rown) q0) (by simpa using r6)
          simpa using this
      | true =>
        match evs, hev with
        | ev :: evs, ⟨⟨z, hz, hez⟩, hrest⟩ =>
          have ht : y.denote M = z := by simpa [Term.denotes] using hys.trans hz
          have hc1' : Holds M (andT ca (andT cm cr)) := by simpa [Holds, Term.denote, hf, Val.toBool] using hc1
          obtain ⟨hca, hcm, hcr⟩ : Holds M ca ∧ Holds M cm ∧ Holds M cr := by
            rw [holds_andT, holds_andT] at hc1'; exact hc1'
          have hevT : RelV L v.event (Ty.up _ v.event_data ev) ((Term.share (L.sort v.event) y).denote M) := by
            simpa [ht] using hez
          let recs' := v.apply.fn (.inl (s.records, s.now, ()), ev, ())
          have hrc : Smt.Rel M L (Ty.applyContext v.records) (Ty.up _ hcd (.inl (s.records, s.now, ()))) rc :=
            (rel_ofTerm h1 _).2 (rctx_rel hcd v.records_data hrec hnow h0)
          have hec : Smt.Rel M L v.event (Ty.up _ v.event_data ev) ec := (rel_ofTerm h2 _).2 hevT
          have hr' := happ (Ty.up _ hcd (.inl (s.records, s.now, ())), Ty.up _ v.event_data ev, ()) (rc, ec, ()) ⟨hrc, hec, trivial⟩ r' ca h3 hca
          erw [up_app2 hcd v.event_data v.records_data v.apply.ht] at hr'
          have hrt : RelV L v.records (Ty.up _ v.records_data recs') ((Term.share (L.sort v.records) rt).denote M) := by
            rw [Term.denote_share]; exact (rel_term h4 _).1 hr'
          have hrel := (machines_encode (T := T) recs' s.now ev hrt hnow hevT v.machines senv.machines xs s.machines outs hms
            (fun m hm => (chk.keys m hm).1) h5).2 hcm
          obtain ⟨effss, hstarts, hfls⟩ := machines_starts (T := T) recs' s.now ev hrt hnow hevT v.machines senv.machines xs
            s.machines outs hms chk.keys h5 hcm
          have hreach : ∀ x ∈ effss.toList.flatten, x.2.Reach P := by
            intro x hx
            rw [hfls] at hx
            obtain ⟨effs, he, hx⟩ := List.mem_flatten.1 hx
            obtain ⟨sm, hsm, rfl⟩ := List.mem_map.1 he
            exact Step.machineStep_reach T recs' s.now ev sm.1 sm.2 (chk.machines _ (PerMachine.fst_mem hsm)) x hx
          have hshaped : ∀ x ∈ effss.toList.flatten, ShapedFrom shs v.declared x.1 x.2 := by
            intro x hx
            rw [hfls] at hx
            obtain ⟨effs, he, hx⟩ := List.mem_flatten.1 hx
            obtain ⟨sm, hsm, rfl⟩ := List.mem_map.1 he
            exact hshp x (Step.machineStep_from T recs' s.now ev sm.1 sm.2 (PerMachine.fst_mem hsm) x hx)
          obtain ⟨hnT, hnews1, hqT, hown1⟩ := starts_rel chk.sites hshs senv.toStepEnv v.machines senv.machines _ _ hstarts hreach hshaped hn hq
            h6
          rw [hfls] at hnT hnews1 hqT hown1
          have hnews1' : NewsRel M L shs v.declared news (Step.reqsOf (startedBy T s recs' ev)) n0 := hnews1
          have hown1' : OwnRel M L oS (Step.queuedOf (startedBy T s recs' ev)) q0 := hown1
          obtain ⟨hnR, hnews2, hqR, hown2⟩ := (reactions_encode chk.sites hshs senv.toStepEnv recs' s.now ev
            v.records_data v.event_data hrt hnow hevT v.reactions chk.reactions
            (fun x hx eff he => hshp _ (Step.reaction_from hx he)) h7).2 hnT hqT hcr
          have hrec' : RelV L v.records (Ty.up _ v.records_data recs')
              ((Term.share (L.sort v.records) (.ite f.raw (Term.share (L.sort v.records) rt) records)).denote M) := by
            simpa [Term.denote, hf, Val.toBool] using hrt
          have hms' := machinesRel_pick (T := T) hf v.machines (outs.map (·.table)) xs _
            (by simpa using hrel)
          have e1 : (Step.reqsOf (startedBy T s recs' ev)).length =
              (Step.reqsOf (s.machines.toSigma.map fun sm => (Step.machineStep T recs' s.now ev sm.1 sm.2).2).flatten).length := rfl
          have e2 : (Step.queuedOf (startedBy T s recs' ev)).length =
              (Step.queuedOf (s.machines.toSigma.map fun sm => (Step.machineStep T recs' s.now ev sm.1 sm.2).2).flatten).length := rfl
          have e3 : reactedBy s recs' ev = reactionEffects v.reactions ev recs' s.now := rfl
          have hn' : (Term.share .int (.ite f.raw nR.raw n)).denote M =
              .int ((n0 + (Step.reqsOf (startedBy T s recs' ev ++ reactedBy s recs' ev)).length : Nat) : Int) := by
            simp only [Term.denote_share, Term.denote, hf, Val.toBool, ite_true, hnR, (hfl _ _).1, List.length_append, e3]
            congr 2
            omega
          have hq' : (Term.share .int (.ite f.raw qR.raw q)).denote M =
              .int ((q0 + (Step.queuedOf (startedBy T s recs' ev ++ reactedBy s recs' ev)).length : Nat) : Int) := by
            simp only [Term.denote_share, Term.denote, hf, Val.toBool, ite_true, hqR, (hfl _ _).2, List.length_append, e3]
            congr 2
            omega
          have hre := react_eq (T := T) s ev
          obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (events_encode chk hshs hshp hap hca0 senv S sv hS evs
            hrest (Step.react T s ev).1 hnow (by rw [hre]; exact hrec') (by rw [hre]; exact hms')
            h8).2 hn' hq' hc2
          have hlen : (Step.react T s ev).2 = startedBy T s recs' ev ++ reactedBy s recs' ev := by rw [hre]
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
            exact newsRel_append (newsRel_gate hf hA) r4
          · rw [r5, hlen]
            simp only [List.length_append]
            congr 2
            omega
          · rw [hlen]
            have hA := ownRel_append hown1' (e3 ▸ hown2)
            rw [← (hfl _ _).2] at hA
            exact ownRel_append (ownRel_gate hf hA) r6
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _, _, _, _, _
  | _ :: _, [], h, _, _, _, _, _, _, _, _, _, _, _, _, _ => h.elim

end

end Tazuna.Smt
