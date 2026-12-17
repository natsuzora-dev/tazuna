import Tazuna.Semantics.ReactAll
import Tazuna.Semantics.Checked
import Tazuna.Smt.Reactions
import Tazuna.Smt.EventMachines
import Tazuna.Smt.Admit

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure EventsOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  data : Term (L.sort v.data)
  tables : PerMachine (fun m => Term (L.sort m.table)) v.machines
  nextId : Term .int
  news : List (PendingSlot L T)
  owns : List (OwnSlot L v.event)
  queued : Term .int
  events : List (Slot [L.sort v.event])

def gateSlots {ss : List SmtSort} (f : Term .bool) (S : List (Slot ss)) : List (Slot ss) :=
  S.map fun (g, xs) => (Term.share (.and f g), xs)

section
variable (L : Layout) {P : List (AnySite T)}

def encodeEvents (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data) (now : Term .int) :
    List (Slot [L.sort v.event]) → (data : Term (L.sort v.data)) → (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) → (n q : Term .int) →
    EventsOut L v lf × Term .bool
  | [], data, xs, n, q => (⟨data, xs, n, [], [], q, []⟩, tt)
  | (f, y, ()) :: S, data, xs, n, q =>
    let ev := Term.share y
    let rc := Code.ofSorted (Ty.applyContext v.data) (applyContextT L senv.applyContext data now)
    let (r', ca) := apply.call (rc, Code.ofSorted v.event ev senv.tys.event, ())
    let rt := Term.share (Code.sorted v.data r' senv.tys.data)
    let (outs, cm) := encodeMachines L senv.tys.data senv.tys.event v.machines senv.machines xs rt now ev
    let (news, nT, oS, qT) := encodeStarts L lf senv.owners senv.toStepEnv v.machines senv.machines (outs.map (·.starts)) n q
    let (rnews, nR, rown, qR, cr) := encodeReactions L lf senv.owners senv.toStepEnv senv.tys.event v.reactions senv.code.reactions
      senv.reactions rt now ev nT qT
    let (o, c) := encodeEvents v lf senv apply now S (Term.share (.ite f rt data))
      (PerMachine.zipWith (fun a x => Term.share (.ite f a x)) (outs.map (·.table)) xs) (Term.share (.ite f nR n)) (Term.share (.ite f qR q))
    (⟨o.data, o.tables, o.nextId, gatePending f (news ++ rnews) ++ o.news, gateOwns f (oS ++ rown) ++ o.owns,
      o.queued, (f, y, ()) :: o.events⟩, andT (.ite f (andT ca (andT cm cr)) tt) c)

/-- What a step makes of its events, slot by slot from the data, tables, next id and queue before them
(`encodeEvents`). -/
abbrev EventsFn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) : Type :=
  Term .int → List (Slot [L.sort v.event]) → Term (L.sort v.data) → PerMachine (fun m => Term (L.sort m.table)) v.machines →
    Term .int → Term .int → EventsOut L v lf × Term .bool

/-- A request's `on_response` at the captured environment `σ` and the answer `ans`: the events it returns as slots,
its environment's fitting condition, and its application's. -/
def encodeOnResponse {e t : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e]) (d : SiteDef T L Γ [t] (.list e))
    (σ : Codes L Γ) (ans : Code L t) : List (Slot [L.sort e]) × Term .bool × Term .bool :=
  let o := d.call σ (ans, ())
  (knownSlots (L.dtOf (.list e)) EL.dt EL.n [L.sort e] (d.callOpen σ (ans, ())), o.2.1, o.2.2)

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {d e : Ty}

theorem onResponse_slots {t : Ty} {Γ : List Ty} (EL : FoundColl L T (.list e) [e]) (site : StructureFreeSite T Γ (Ty.fn [t] (.list e)))
    {hps : [t].all Ty.termCoded = true} {d : SiteDef T L Γ [t] (.list e)} (hd : site.define L hps rfl = .ok d) {env : (Ty.tuple Γ).den0 T}
    {σ : Codes L Γ} (hσ : Rels (T := T) M L Γ (Ty.up _ site.hΓ env) σ) (he : e.isStructureFree T = true)
    (ht : t.isStructureFree T = true) {a : t.den0 T} {ac : Code L t} (hac : Rel (T := T) M L t (Ty.up _ ht a) ac)
    {S : List (Slot [L.sort e])} {c1 c2 : Term .bool} (h : encodeOnResponse L EL d σ ac = (S, c1, c2)) :
    (Holds M c1 ↔ ((site.fn env).fits L.count).1) ∧
      (Holds M c1 → (Holds M c2 ↔ (site.fn env).appFits L.count ⟨a, ()⟩)) ∧
      (Holds M c1 → Holds M c2 →
        ∃ sv, SlotsDen M S sv ∧ Holds2 (EBag (T := T) L e) (((site.fn env).fn ⟨a, ()⟩).map (Ty.up _ he)) sv) := by
  simp only [encodeOnResponse, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hta : (Ty.tuple [t]).isStructureFree T = true := by simp [ht]
  have hle : (Ty.list e).isStructureFree T = true := by simp [he]
  have hargs := rels1 ht hta hac
  have E := SiteDef.call_exact hd hσ (a, ()) hargs
  refine ⟨E.1, E.2.1, fun hc1 hc2 => ?_⟩
  have hevs := E.2.2 hc1 hc2 _ hargs
  erw [Ty.up_fn _ _ _ hta hle] at hevs
  have hevt := (rel_sorted (h := rfl) _).1 hevs
  obtain ⟨sv, hS, -, -, hh⟩ := list_view (show Rel M L (.list e) (Ty.up _ hle _) _ from hevt) EL.h
  erw [Ty.up_list _ _ he] at hh
  exact (knownSlots_agree _ _ _ _ (SiteDef.callOpen_denote d σ (ac, ()))).holds2 ⟨sv, hS, hh⟩

theorem gate_true {f : Term .bool} (hf : f.denote M = .bool true) {ss : List SmtSort} :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → SlotsDen M S sv → SlotsDen M (gateSlots f S) sv
  | [], [], _ => trivial
  | (g, xs) :: S, (b, vs) :: sv, ⟨hg, hxs, hS⟩ =>
    ⟨by simp [Term.denote, hf, hg, Val.toBool], hxs, gate_true hf (S := S) (sv := sv) hS⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem gateOwns_true {f : Term .bool} (hf : f.denote M = .bool true) : {S : List (OwnSlot L e)} →
    {sv : List (Bool × List Val)} → SlotsDen M (S.map OwnSlot.slot) sv → SlotsDen M ((gateOwns f S).map OwnSlot.slot) sv
  | [], [], _ => trivial
  | _ :: _, (_, _) :: _, ⟨hg, hxs, hS⟩ =>
    ⟨by simp [Term.denote, hf, hg, Val.toBool], hxs,
      gateOwns_true hf hS⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem gatePending_true {f : Term .bool} (hf : f.denote M = .bool true) :
    {S : List (PendingSlot L T)} → {sv : List (Bool × List Val)} → SlotsDen M (S.map PendingSlot.slot) sv →
    SlotsDen M ((gatePending f S).map PendingSlot.slot) sv
  | [], [], _ => trivial
  | _ :: _, (_, _) :: _, ⟨hg, hxs, hS⟩ => ⟨by simp [Term.denote, hf, hg, Val.toBool], hxs, gatePending_true hf hS⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem newsRel_gate {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} {f : Term .bool}
    (hf : f.denote M = .bool true) {S : List (PendingSlot L T)} {reqs : List (Requester T × RequestV T v.event)} {n0 : Nat}
    (h : NewsRel M L lf ds S reqs n0) : NewsRel M L lf ds (gatePending f S) reqs n0 := by
  obtain ⟨sv, zs, hS, hw, hh, xs, hp, hq⟩ := h
  exact ⟨sv, zs, gatePending_true hf hS, hw, hh, xs, hp, hq⟩

theorem newsRel_gate_false {v : ServiceV T} {lf : LayoutFacts v} {ds : List (String × (ExternalDeclaredV T))} {f : Term .bool}
    (hf : f.denote M = .bool false) {S : List (PendingSlot L T)} (n0 : Nat) :
    NewsRel M L lf ds (gatePending f S) [] n0 := by
  have hS : SlotsDen M ((gatePending f S).map PendingSlot.slot)
      (S.map fun s => (false, [s.id.denote M, s.entry.denote M])) := by
    induction S with
    | nil => trivial
    | cons sl S ih => exact ⟨by simp [Term.denote, hf, Val.toBool], rfl, ih⟩
  have hocc : occupied (S.map fun s => (false, [s.id.denote M, s.entry.denote M])) = [] := by
    induction S with
    | nil => rfl
    | cons sl S ih => simp [occupied]
  refine ⟨_, [], hS, ?_, by rw [Holds2, hocc]; trivial, [], by simp, trivial⟩
  intro p hp
  obtain ⟨sl, -, rfl⟩ := List.mem_map.1 hp
  simp

theorem ownRel_gate {f : Term .bool} (hf : f.denote M = .bool true) {S : List (OwnSlot L e)} {os : List (OwnRequestV T e)}
    {q0 : Nat} (h : OwnRel M L S os q0) : OwnRel M L (gateOwns f S) os q0 := by
  obtain ⟨sv, zs, hS, hw, hh, hp⟩ := h
  exact ⟨sv, zs, gateOwns_true hf hS, hw, hh, hp⟩

theorem ownRel_gate_false {f : Term .bool} (hf : f.denote M = .bool false) {S : List (OwnSlot L e)}
    (q0 : Nat) : OwnRel M L (gateOwns f S) ([] : List (OwnRequestV T e)) q0 := by
  have hS : SlotsDen M ((gateOwns f S).map OwnSlot.slot) (S.map fun s => (false, SlotItems.denotes M s.slot.2)) := by
    induction S with
    | nil => trivial
    | cons s S ih => exact ⟨by simp [Term.denote, hf, Val.toBool], rfl, ih⟩
  have hocc : occupied (S.map fun s => (false, SlotItems.denotes M s.slot.2)) = [] := by
    induction S with
    | nil => rfl
    | cons sl S ih => simp [occupied]
  refine ⟨_, [], hS, ?_, by rw [Holds2, hocc]; trivial, by simp⟩
  intro p hp
  obtain ⟨sl, -, rfl⟩ := List.mem_map.1 hp
  simp [OwnSlot.slot]

theorem machinesRel_pick {v : ServiceV T} {f : Term .bool} {b : Bool} (hf : f.denote M = .bool b) :
    (ms : List (MachineV T v.data v.event)) → (as xs : PerMachine (fun m => Term (L.sort m.table)) ms) →
    (sms : Step.Machines ms) → MachinesRel M L ms (if b then as else xs) sms →
    MachinesRel M L ms (PerMachine.zipWith (fun a x => Term.share (.ite f a x)) as xs) sms
  | [], .nil, .nil, .nil, _ => trivial
  | m :: ms, .cons a as, .cons x xs, .cons insts sms, h => by
    have hd : (Term.share (.ite f a x)).denote M = (if b then a else x).denote M := by
      cases b <;> simp [Term.denote, hf, Val.toBool]
    have h' : (∃ tbl, RelV (T := T) L m.table (Ty.up _ m.table_isStructureFree tbl) ((if b then a else x).denote M) ∧
        insts = instancesIn m tbl) ∧ MachinesRel M L ms (if b then as else xs) sms := by
      cases b <;> exact h
    obtain ⟨⟨tbl, htbl, hsm⟩, hrest⟩ := h'
    exact ⟨⟨tbl, hd ▸ htbl, hsm⟩, machinesRel_pick hf ms as xs sms hrest⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel}


end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

theorem encodeEvents_events {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} {now : Term .int} :
    (S : List (Slot [L.sort v.event])) → {data : Term (L.sort v.data)} → {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines} → {n q : Term .int} →
    {o : EventsOut L v lf} → {c : Term .bool} → encodeEvents L v lf senv apply now S data xs n q = (o, c) →
    o.events = S
  | [], _, _, _, _, _, _, h => by
    simp only [encodeEvents, Prod.mk.injEq] at h
    rw [← h.1]
  | (f, y, ()) :: S, _, _, _, _, _, _, h => by
    rw [encodeEvents] at h
    dsimp only at h
    generalize h8 : encodeEvents L v lf senv apply now S _ _ _ _ = oc at h
    obtain ⟨o', c'⟩ := oc
    simp only [Prod.mk.injEq] at h
    rw [← h.1, encodeEvents_events S h8]

def eventsFit (S : Ty → Nat) : State v → List (v.event.den0 T) → Prop
  | _, [] => True
  | s, ev :: evs =>
    (v.apply.appFits S (.inl (s.data, s.now, ()), ev, ()) ∧
      (∀ sm ∈ s.machines.toSigma, machineFits S sm (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) s.now ev) ∧
      ∀ x ∈ v.reactions, (x.react.fits S).1 ∧
        x.react.appFits S (.inl (v.apply.fn (.inl (s.data, s.now, ()), ev, ()), s.now, ()), ev, ())) ∧
    eventsFit S (Step.react s ev).1 evs

theorem events_encode {v : ServiceV T} {P : List (AnySite T)} (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} (hap : v.apply.define L apply.hps apply.hr = .ok apply)
    (hca0 : Holds M apply.fits) (senv : ServiceEnv L P v lf) {now : Term .int} :
    (S : List (Slot [L.sort v.event])) → (sv : List (Bool × List Val)) → SlotsDen M S sv →
    (evs : List (v.event.den0 T)) → Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv →
    (s : State v) → now.denote M = .int s.now →
    {data : Term (L.sort v.data)} → RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (data.denote M) →
    {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines} → MachinesRel M L v.machines xs s.machines → {n q : Term .int} →
    {o : EventsOut L v lf} → {c : Term .bool} → encodeEvents L v lf senv apply now S data xs n q = (o, c) →
    (Holds M c ↔ eventsFit L.count s evs) ∧
    (∀ {n0 q0 : Nat}, n.denote M = .int n0 → q.denote M = .int q0 → Holds M c →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.reactAll s evs).1.data) (o.data.denote M) ∧
      MachinesRel M L v.machines o.tables (Step.reactAll s evs).1.machines ∧
      o.nextId.denote M = .int ((n0 + (Step.externalRequests (Step.reactAll s evs).2).length : Nat) : Int) ∧
      NewsRel M L lf v.declared o.news (Step.externalRequests (Step.reactAll s evs).2) n0 ∧
      o.queued.denote M = .int ((q0 + (Step.queuedOf (Step.reactAll s evs).2).length : Nat) : Int) ∧
      OwnRel M L o.owns (Step.queuedOf (Step.reactAll s evs).2) q0)
  | [], [], _, evs, hev, s, _, data, hdata, xs, hms, n, q, o, c, henc => by
    cases evs with
    | cons _ _ => exact hev.elim
    | nil =>
      simp only [encodeEvents, Prod.mk.injEq] at henc
      obtain ⟨rfl, rfl⟩ := henc
      refine ⟨by simp [holds_tt, eventsFit], fun hn hq _ => ?_⟩
      exact ⟨hdata, hms, by simpa [Step.reactAll] using hn, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2],
        [], by simp [Step.reactAll], trivial⟩, by simpa [Step.reactAll] using hq, ownRel_nil _⟩
  | (f, yT, ()) :: S, (b, vs) :: sv, ⟨hf, hys, hS⟩, evs, hev, s, hnow, dataT, hdata, xs, hms, nI, qI, o, c, henc => by
    change f.denote M = .bool b at hf
    change [yT.denote M] = vs at hys
    have hor : ∀ m ∈ v.machines, m.key.orderable T = true := fun m hm => chk.keys m hm
    have happ := v.apply.code_fn hap hca0
    have hcd : (Ty.applyContext v.data).isStructureFree T = true := by
      have h := v.apply.ht
      simp only [Ty.isStructureFree_fn, Ty.isStructureFrees_cons, Bool.and_eq_true] at h
      exact h.1.1
    rw [encodeEvents] at henc
    dsimp only at henc
    generalize hctxT : applyContextT L senv.applyContext dataT now = ctxT at henc
    generalize hrcE : Code.ofSorted (L := L) (Ty.applyContext v.data) ctxT rfl = rc at henc
    generalize hecE : Code.ofSorted (L := L) v.event (Term.share yT) senv.tys.event = ec at henc
    generalize hb : apply.call (rc, ec, ()) = bc at henc
    obtain ⟨r', ca⟩ := bc
    have h3 := congrArg (Except.ok (ε := EncodeGaps)) hb
    dsimp only at henc
    generalize h5 : encodeMachines L senv.tys.data senv.tys.event v.machines senv.machines xs
      (Code.sorted v.data r' senv.tys.data).share now yT.share = om at henc
    obtain ⟨outs, cm⟩ := om
    dsimp only at henc
    generalize h6 : encodeStarts L lf senv.owners senv.toStepEnv v.machines senv.machines
      (PerMachine.map (fun {m} x => x.starts) outs) nI qI = rs at henc
    obtain ⟨news, nT, oS, qT⟩ := rs
    dsimp only at henc
    generalize h7 : encodeReactions L lf senv.owners senv.toStepEnv senv.tys.event v.reactions senv.code.reactions
      senv.reactions _ now _ nT qT = rr at henc
    obtain ⟨rnews, nR, rown, qR, cr⟩ := rr
    dsimp only at henc
    generalize h8 : encodeEvents L v lf senv apply now S _ _ _ _ = oc at henc
    obtain ⟨o', c'⟩ := oc
    simp only [Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    generalize hrtE : Code.sorted v.data r' senv.tys.data = rtT at *
    have h1 : Code.ofSorted? (L := L) _ ctxT = some rc := hrcE ▸ Code.ofSorted?_some (t := Ty.applyContext v.data)
    have h2 : Code.ofSorted? (L := L) v.event (Term.share yT) = some ec := by
      rw [← hecE]; exact Code.ofSorted?_some
    have h4 : Code.sorted? v.data r' = some rtT := by
      rw [← hrtE]; exact Code.sorted?_eq
    refine ⟨?_, fun {n0 q0} hn hq hc => ?_⟩
    · rw [holds_andT]
      cases b with
      | false =>
        have hdata' : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data)
            ((Term.share (.ite f rtT.share dataT)).denote M) := by
          simpa [Term.denote, hf, Val.toBool] using hdata
        have hms' := machinesRel_pick hf v.machines (outs.map (·.table)) xs s.machines
          (by simpa using hms)
        rw [holds_ite_tt (b := false) (by simp [hf, Val.toBool])]
        simp only [Bool.false_eq_true, false_implies, true_and]
        exact (events_encode chk hshs hshp hap hca0 senv S sv hS evs (by simpa [Holds2, occupied] using hev) s hnow hdata'
          hms' h8).1
      | true =>
        match evs, hev with
        | ev :: evs, ⟨⟨z, hz, hez⟩, hrest⟩ =>
          have ht : yT.denote M = z := by simpa [Term.denotes] using hys.trans hz
          rw [holds_ite_tt (b := true) (by simp [hf, Val.toBool])]
          simp only [true_implies, eventsFit]
          have hevT : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (yT.share.denote M) := by
            simpa [ht] using hez
          let dat' := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
          have hrc : Smt.Rel M L (Ty.applyContext v.data) (Ty.up _ hcd (.inl (s.data, s.now, ()))) rc :=
            (rel_ofSorted? h1 _).2 (hctxT ▸ actx_rel hcd v.data_isStructureFree senv.applyContext hdata hnow)
          have hec : Smt.Rel M L v.event (Ty.up _ v.event_isStructureFree ev) ec := (rel_ofSorted? h2 _).2 hevT
          have e1 : Holds M ca ↔ v.apply.appFits L.count (.inl (s.data, s.now, ()), ev, ()) :=
            v.apply.app_exact hap hca0 (by
              intro t ht
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl
              · exact ofSorted_notFn h1
              · exact ofSorted_notFn h2) _ _ (rels2 hcd v.event_isStructureFree v.apply.args_isStructureFree hrc hec) h3
          have hrt : Holds M ca → RelV L v.data (Ty.up _ v.data_isStructureFree dat') (rtT.share.denote M) := fun hca => by
            have hr' := happ (Ty.up _ hcd (.inl (s.data, s.now, ())), Ty.up _ v.event_isStructureFree ev, ()) (rc, ec, ()) ⟨hrc, hec, trivial⟩ r' ca h3 hca
            erw [up_app2 hcd v.event_isStructureFree v.data_isStructureFree v.apply.ht] at hr'
            rw [Term.denote_share]; exact (rel_sorted? h4 _).1 hr'
          have e2 : ∀ hca : Holds M ca, (Holds M cm ↔ ∀ sm ∈ s.machines.toSigma, machineFits L.count sm dat' s.now ev) :=
            fun hca => (machines_encode dat' s.now ev (hrt hca) hnow hevT v.machines senv.machines xs s.machines outs hms
              hor h5).1
          have e3 : ∀ hca : Holds M ca, (Holds M cr ↔ ∀ x ∈ v.reactions, (x.react.fits L.count).1 ∧
              x.react.appFits L.count (.inl (dat', s.now, ()), ev, ())) :=
            fun hca => (reactions_encode chk.sites hshs senv.owners senv.toStepEnv dat' s.now ev v.data_isStructureFree v.event_isStructureFree
              (hrt hca) hnow hevT v.reactions senv.code.reactions senv.reactions chk.reactions (fun x hx req he => hshp _ (Step.reaction_from hx he)) h7).1
          have e4 : ∀ (hca : Holds M ca) (hcm : Holds M cm), (Holds M c' ↔ eventsFit L.count (Step.react s ev).1 evs) :=
            fun hca hcm => by
              have hrel := (machines_encode dat' s.now ev (hrt hca) hnow hevT v.machines senv.machines xs s.machines
                outs hms hor h5).2 hcm
              have hdata' : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat')
                  ((Term.share (.ite f rtT.share dataT)).denote M) := by
                simpa [Term.denote, hf, Val.toBool] using hrt hca
              have hms' := machinesRel_pick hf v.machines (outs.map (·.table)) xs _
                (by simpa using hrel)
              have hre := react_eq s ev
              exact (events_encode chk hshs hshp hap hca0 senv S sv hS evs hrest (Step.react s ev).1 hnow
                (by rw [hre]; exact hdata') (by rw [hre]; exact hms') h8).1
          rw [holds_andT, holds_andT]
          constructor
          · rintro ⟨⟨p0, p1, p2⟩, p3⟩
            exact ⟨⟨e1.1 p0, (e2 p0).1 p1, (e3 p0).1 p2⟩, (e4 p0 p1).1 p3⟩
          · rintro ⟨⟨p0, p1, p2⟩, p3⟩
            have hca := e1.2 p0
            have hcm := (e2 hca).2 p1
            exact ⟨⟨hca, hcm, (e3 hca).2 p2⟩, (e4 hca hcm).2 p3⟩
    · obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
      have hfl : ∀ a b : List (Requester T × RequestV T v.event), Step.externalRequests (a ++ b) = Step.externalRequests a ++ Step.externalRequests b ∧
          Step.queuedOf (a ++ b) = Step.queuedOf a ++ Step.queuedOf b := fun _ _ => by
        simp [Step.externalRequests, Step.queuedOf, List.filter_append, List.filterMap_append]
      cases b with
      | false =>
        have hdata' : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data)
            ((Term.share (.ite f rtT.share dataT)).denote M) := by
          simpa [Term.denote, hf, Val.toBool] using hdata
        have hms' := machinesRel_pick hf v.machines (outs.map (·.table)) xs s.machines
          (by simpa using hms)
        have hn' : (Term.share (.ite f nR nI)).denote M = .int n0 := by simpa [Term.denote, hf, Val.toBool] using hn
        have hq' : (Term.share (.ite f qR qI)).denote M = .int q0 := by simpa [Term.denote, hf, Val.toBool] using hq
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (events_encode chk hshs hshp hap hca0 senv S sv hS evs
          (by simpa [Holds2, occupied] using hev) s hnow hdata' hms' h8).2 hn' hq' hc2
        refine ⟨r1, r2, r3, ?_, r5, ?_⟩
        · have := newsRel_append (newsRel_gate_false (L := L) (lf := lf) (ds := v.declared) hf (S := news ++ rnews) n0) (by simpa using r4)
          simpa using this
        · have := ownRel_append (ownRel_gate_false (M := M) (L := L) (e := v.event) hf (S := oS ++ rown) q0) (by simpa using r6)
          simpa using this
      | true =>
        match evs, hev with
        | ev :: evs, ⟨⟨z, hz, hez⟩, hrest⟩ =>
          have ht : yT.denote M = z := by simpa [Term.denotes] using hys.trans hz
          have hc1' : Holds M (andT ca (andT cm cr)) := by simpa [Holds, Term.denote, hf, Val.toBool] using hc1
          obtain ⟨hca, hcm, hcr⟩ : Holds M ca ∧ Holds M cm ∧ Holds M cr := by
            rw [holds_andT, holds_andT] at hc1'; exact hc1'
          have hevT : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (yT.share.denote M) := by
            simpa [ht] using hez
          let dat' := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
          have hrc : Smt.Rel M L (Ty.applyContext v.data) (Ty.up _ hcd (.inl (s.data, s.now, ()))) rc :=
            (rel_ofSorted? h1 _).2 (hctxT ▸ actx_rel hcd v.data_isStructureFree senv.applyContext hdata hnow)
          have hec : Smt.Rel M L v.event (Ty.up _ v.event_isStructureFree ev) ec := (rel_ofSorted? h2 _).2 hevT
          have hr' := happ (Ty.up _ hcd (.inl (s.data, s.now, ())), Ty.up _ v.event_isStructureFree ev, ()) (rc, ec, ()) ⟨hrc, hec, trivial⟩ r' ca h3 hca
          erw [up_app2 hcd v.event_isStructureFree v.data_isStructureFree v.apply.ht] at hr'
          have hrt : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat') (rtT.share.denote M) := by
            rw [Term.denote_share]; exact (rel_sorted? h4 _).1 hr'
          have hrel := (machines_encode dat' s.now ev hrt hnow hevT v.machines senv.machines xs s.machines outs hms
            (fun m hm => chk.keys m hm) h5).2 hcm
          obtain ⟨reqss, hstarts, hfls⟩ := machines_starts dat' s.now ev hrt hnow hevT v.machines senv.machines xs
            s.machines outs hms chk.keys h5 hcm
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
          obtain ⟨hnT, hnews1, hqT, hown1⟩ := starts_rel chk.sites hshs senv.owners senv.toStepEnv v.machines senv.machines _ _ hstarts hreach hshaped hn hq
            h6
          rw [hfls] at hnT hnews1 hqT hown1
          have hnews1' : NewsRel M L lf v.declared news (Step.externalRequests (startedBy s dat' ev)) n0 := hnews1
          have hown1' : OwnRel M L oS (Step.queuedOf (startedBy s dat' ev)) q0 := hown1
          obtain ⟨hnR, hnews2, hqR, hown2⟩ := (reactions_encode chk.sites hshs senv.owners senv.toStepEnv dat' s.now ev
            v.data_isStructureFree v.event_isStructureFree hrt hnow hevT v.reactions senv.code.reactions senv.reactions chk.reactions
            (fun x hx req he => hshp _ (Step.reaction_from hx he)) h7).2 hnT hqT hcr
          have hdata' : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat')
              ((Term.share (.ite f rtT.share dataT)).denote M) := by
            simpa [Term.denote, hf, Val.toBool] using hrt
          have hms' := machinesRel_pick hf v.machines (outs.map (·.table)) xs _
            (by simpa using hrel)
          have e1 : (Step.externalRequests (startedBy s dat' ev)).length =
              (Step.externalRequests (s.machines.toSigma.map fun sm => (Step.machineStep dat' s.now ev sm.1 sm.2).2).flatten).length := rfl
          have e2 : (Step.queuedOf (startedBy s dat' ev)).length =
              (Step.queuedOf (s.machines.toSigma.map fun sm => (Step.machineStep dat' s.now ev sm.1 sm.2).2).flatten).length := rfl
          have e3 : reactedBy s dat' ev = reactionRequests v.reactions ev dat' s.now := rfl
          have hn' : (Term.share (.ite f nR nI)).denote M =
              .int ((n0 + (Step.externalRequests (startedBy s dat' ev ++ reactedBy s dat' ev)).length : Nat) : Int) := by
            simp only [Term.denote_share, Term.denote, hf, Val.toBool, ite_true, hnR, (hfl _ _).1, List.length_append, e3]
            congr 2
            omega
          have hq' : (Term.share (.ite f qR qI)).denote M =
              .int ((q0 + (Step.queuedOf (startedBy s dat' ev ++ reactedBy s dat' ev)).length : Nat) : Int) := by
            simp only [Term.denote_share, Term.denote, hf, Val.toBool, ite_true, hqR, (hfl _ _).2, List.length_append, e3]
            congr 2
            omega
          have hre := react_eq s ev
          obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (events_encode chk hshs hshp hap hca0 senv S sv hS evs
            hrest (Step.react s ev).1 hnow (by rw [hre]; exact hdata') (by rw [hre]; exact hms')
            h8).2 hn' hq' hc2
          have hlen : (Step.react s ev).2 = startedBy s dat' ev ++ reactedBy s dat' ev := by rw [hre]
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
