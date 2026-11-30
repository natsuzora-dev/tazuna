import Tazuna.Smt.Cascade

/-! How a step that applies events ends, as `Step.finish` says: the cascade runs the own commands and queries the
events queued (`encodeSettle`), every request the events and the internal steps start is written into the pending table
in one pass, and the service's and every machine's invariants are checked on the state the cascade leaves, where every
machine's `instances` must fit the slots too. The step kinds differ only in what comes before (`loop_acc` for a list of
events). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The codes of the service's functions a step applies, each with its condition: `apply` to each event and
`invariants` at the step's end. A step builds them once and every part of it reads them; a query reads only the
invariants'. -/
structure ServiceCode (v : ServiceV) where
  apply : Code (Ty.fn [Ty.applyCtx v.records, v.event] v.records)
  applyFits : Term
  invariants : Code (Ty.fn [v.records] Ty.rules)
  invariantsFits : Term

/-- The service's codes, from the sources it keeps. -/
def ServiceCode.of (L : Layout) (v : ServiceV) : Except Refusal (ServiceCode v) := do
  let (apply, ca) ← v.apply.code L
  let (inv, ci) ← v.invariants.code L
  pure ⟨apply, ca, inv, ci⟩

/-- Both codes' conditions. -/
abbrev ServiceCode.fits {v : ServiceV} (fin : ServiceCode v) : Term := andT fin.applyFits fin.invariantsFits

section
variable {L : Layout} {v : ServiceV}

theorem ServiceCode.of_ok {fin : ServiceCode v} (h : ServiceCode.of L v = .ok fin) :
    v.apply.code L = .ok (fin.apply, fin.applyFits) ∧ v.invariants.code L = .ok (fin.invariants, fin.invariantsFits) := by
  obtain ⟨⟨a, ca⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, ci⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨h1, h2⟩

/-- The service's codes' own condition is exact: it holds exactly when `apply` and `invariants` fit. -/
theorem serviceCode_exact {M : Model} {fin : ServiceCode v} (h : ServiceCode.of L v = .ok fin) :
    Holds M fin.fits ↔ (v.apply.fits L.count).1 ∧ (v.invariants.fits L.count).1 := by
  obtain ⟨h1, h2⟩ := ServiceCode.of_ok h
  rw [holds_andT, (v.apply.code_exact (M := M) h1).1, (v.invariants.code_exact (M := M) h2).1]

end

section
variable (L : Layout)

/-- The service's invariants on the records term: each rule's name and whether it holds, with the condition. -/
def encodeInvariants {r : Ty} (inv : Code (Ty.fn [r] Ty.rules)) (records : Term) :
    Except Refusal (List (String × Term) × Term) := do
  let rc ← Code.ofDataE r records
  let (invs, c) ← inv (rc, ())
  let rules ← ruleTerms L invs
  pure (rules, c)

/-- Whether every machine's `instances` fits at the records term: its code's condition and its application's. -/
def instFitsT {r e : Ty} : (ms : List (MachineV r e)) → (records : Term) → Except Refusal Term
  | [], _ => pure tt
  | m :: ms, records => do
    let (ic, c1) ← m.instances.code L
    let (_, c0) ← ic (← Code.ofDataE r records, ())
    pure (andT (andT c1 c0) (← instFitsT ms records))

end

/-- Every machine's `instances` fits at the records: its source and its application. -/
def instFitsAt (S : Ty → Nat) {r e : Ty} (ms : List (MachineV r e)) (recs : r.den0) : Prop :=
  ∀ m ∈ ms, (m.instances.fits S).1 ∧ m.instances.appFits S (recs, ())

section
variable {L : Layout} {M : Model}

/-- The invariant terms name the rules the records break. -/
theorem invariants_rel {r : Ty} (f : Fun (Ty.fn [r] Ty.rules)) (hr : r.isData = true) (hf : (Ty.fn [r] Ty.rules).isData = true)
    {inv : Code (Ty.fn [r] Ty.rules)} (hinv : Smt.Rel M L _ (Ty.up _ hf f.fn) inv) (recs : r.den0) {records : Term}
    (hrec : RelV L r (Ty.up _ hr recs) (records.denote M)) {rules : List (String × Term)} {c : Term}
    (henc : encodeInvariants L inv records = .ok (rules, c)) (hc : Holds M c) :
    brokenIn M rules = Step.broken (f.fn (recs, ())) := by
  obtain ⟨rc, h1, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨invs, c1⟩, h2, henc⟩ := bind_ok.1 henc
  obtain ⟨rules', h3, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have hrc : Smt.Rel M L r (Ty.up _ hr recs) rc := (rel_ofTerm (need_ok.1 h1) _).2 hrec
  have hargs : (Ty.tuple [r]).isData = true := by simp [Ty.isData, Ty.isDatas, hr]
  have hiv := hinv _ _ (rels1 hr hargs hrc) invs c h2 hc
  erw [Ty.up_fn _ Ty.rules _ hargs rfl] at hiv
  exact rules_broken h3 _ hiv

/-- The instances' condition is exact: it holds exactly when every machine's `instances` fits at the records. -/
theorem instFitsT_exact {r e : Ty} (hr : r.isData = true) (recs : r.den0) {records : Term}
    (hrec : RelV L r (Ty.up _ hr recs) (records.denote M)) :
    (ms : List (MachineV r e)) → {c : Term} → instFitsT L ms records = .ok c → (Holds M c ↔ instFitsAt L.count ms recs)
  | [], _, henc => by cases pure_ok.1 henc; simp [holds_tt, instFitsAt]
  | m :: ms, _, henc => by
    obtain ⟨⟨ic, c1⟩, h1, henc⟩ := bind_ok.1 henc
    obtain ⟨rc, h2, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c0⟩, h3, henc⟩ := bind_ok.1 henc
    obtain ⟨rest, h4, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have hrc : Smt.Rel M L r (Ty.up _ hr recs) rc := (rel_ofTerm (need_ok.1 h2) _).2 hrec
    have hargs : (Ty.tuple [r]).isData = true := by simp [Ty.isData, Ty.isDatas, hr]
    have e1 := (m.instances.code_exact (M := M) h1).1
    rw [holds_andT, holds_andT, instFitsT_exact hr recs hrec ms h4]
    simp only [instFitsAt, List.mem_cons, forall_eq_or_imp]
    refine and_congr_left fun _ => ⟨fun ⟨hc1, hc0⟩ => ⟨e1.1 hc1, ?_⟩, fun ⟨hf1, hf0⟩ => ⟨e1.2 hf1, ?_⟩⟩
    · exact (m.instances.app_exact h1 hc1 (by simpa using ofTerm_notFn (need_ok.1 h2)) _ _
        (rels1 hr hargs hrc) h3).1 hc0
    · exact (m.instances.app_exact h1 (e1.2 hf1) (by simpa using ofTerm_notFn (need_ok.1 h2)) _ _
        (rels1 hr hargs hrc) h3).2 hf0

/-- The invariants' condition is exact: it holds exactly when they fit at the records. -/
theorem invariants_exact {r : Ty} (f : Fun (Ty.fn [r] Ty.rules)) (hr : r.isData = true)
    {inv : Code (Ty.fn [r] Ty.rules)} {ci : Term} (hf : f.code L = .ok (inv, ci)) (hci : Holds M ci) (recs : r.den0)
    {records : Term} (hrec : RelV L r (Ty.up _ hr recs) (records.denote M)) {rules : List (String × Term)} {c : Term}
    (henc : encodeInvariants L inv records = .ok (rules, c)) :
    Holds M c ↔ f.appFits L.count (recs, ()) := by
  obtain ⟨rc, h1, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨invs, c1⟩, h2, henc⟩ := bind_ok.1 henc
  obtain ⟨rules', -, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have hrc : Smt.Rel M L r (Ty.up _ hr recs) rc := (rel_ofTerm (need_ok.1 h1) _).2 hrec
  exact f.app_exact hf hci (by simpa using ofTerm_notFn (need_ok.1 h1)) _ _ (rels1 hr f.args_data hrc) h2

end

/-- The terms of a step's end: the cascade, the new pending table, the invariants and instance checks on the state
the cascade leaves, and the slots of every event the step applies and of every request it writes, each in order (the
events loop's, then the cascade's). -/
structure FinishOut (v : ServiceV) where
  settle : SettleOut v
  pending : Term
  events : List (Slot 1)
  news : List PendingSlot
  invariants : List (String × Term)
  checks : PerMachine (fun _ => InstChecks) v.machines

section
variable (L : Layout) (T : List TypeDecl)

/-- A step's end after the events loop `o`, from the pending table term the step began with: its terms, its condition
and the codes' condition. The pending write and the invariants are asked only where the cascade does not fault, since
the step then leaves the state it began with. -/
def encodeFinish (P : List AnySite) (live : Option (List SiteId)) (v : ServiceV) (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs)
    (apply : Code (Ty.fn [Ty.applyCtx v.records, v.event] v.records)) (inv : Code (Ty.fn [v.records] Ty.rules))
    (now fresh pending : Term) (o : EventsOut v) : Except Refusal (Encoded (FinishOut v)) := do
  let ⟨so, cs, cx⟩ ← encodeSettle L T P live v shs senv apply senv.dflt now v.cascadeNat 0 o.owns
    ⟨.bool false, o, fresh⟩
  let (pT, cp) ← encodePending L shs pending (o.news ++ so.terms.done.news)
  let (rules, ci) ← encodeInvariants L inv so.terms.done.records
  let (checks, ck) ← encodeInstChecks L T v.machines senv.machines so.terms.done.tables so.terms.done.records now
  let cf ← instFitsT L v.machines so.terms.done.records
  pure ⟨⟨so, pT, o.events ++ so.terms.done.events, o.news ++ so.terms.done.news, rules, checks⟩,
    andT cs (.ite so.faultT tt (andT cp (andT ci (andT ck cf)))), cx⟩

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- The values a step's end that does not fault leaves: the records, machines and fresh counter, the events applied
and the requests written. -/
structure EndVals (v : ServiceV) where
  records : v.records.den0
  machines : Step.Machines v.machines
  fresh : Nat
  events : List v.event.den0
  written : List (Step.Pending v.event)

/-- The result of a step in progress `a` whose end leaves `e` with the outcome. -/
def EndVals.result {v : ServiceV} (e : EndVals v) (a : Step.Acc v) (outcome : Outcome) : Result v :=
  ⟨{ a.state with records := e.records, machines := e.machines, fresh := e.fresh, pending := a.state.pending ++ e.written,
                  nextId := a.state.nextId + e.written.length },
    outcome, a.events ++ e.events, a.out ++ e.written.map Step.Pending.line⟩

/-- What a step's end terms say of its result `r` where the step does not fault, from the step in progress `a` before
its events: the outcome with the records, machines and fresh counter the terms denote, the events applied as the event
slots hold, the requests written for the requests `effs` the step starts, at wire ids from the next id in order, and
sent, as the news slots hold, and the pending table and next id terms denoting what follows (pending as a multiset). -/
structure Ended (M : Model) (L : Layout) (T : List TypeDecl) (shs : List (PendingShape v.event)) (fo : FinishOut v)
    (a : Step.Acc v) (outcome : Outcome) (r : Result v) (e : EndVals v) : Prop where
  result : r = e.result a outcome
  records : RelV L v.records (Ty.up _ v.records_data e.records) (fo.settle.terms.done.records.denote M)
  machines : MachinesRel M L T v.machines fo.settle.terms.done.tables e.machines
  fresh : fo.settle.terms.fresh.denote M = .int (e.fresh : Int)
  nextId : fo.settle.terms.done.nextId.denote M = .int ((a.state.nextId + e.written.length : Nat) : Int)
  pending : PendingRel L shs (fo.pending.denote M) (a.state.pending ++ e.written)
  events : EventsRel M L fo.events e.events
  news : ∃ effs, NewsRel M L shs v.declared fo.news effs a.state.nextId ∧
    Forall2 (Step.Writes v.declared) (effs.zipIdx a.state.nextId) e.written
  /-- Every machine's `instances` fits at the records the end leaves, as the end's condition asks. -/
  fits : instFitsAt L.count v.machines e.records

/-- What a step's end terms say of its result `r`: whether the cascade faults, as its term says; the cascade's fault,
else every broken invariant (the service's, then each machine's instances in key order), else what the step's end
leaves (`Ended`). A fault leaves `s0`. -/
def Finished (M : Model) (L : Layout) (T : List TypeDecl)
    (shs : List (PendingShape v.event)) (fo : FinishOut v) (s0 : State v) (a : Step.Acc v) (outcome : Outcome)
    (r : Result v) : Prop :=
  fo.settle.faultT.denote M = .bool (fo.settle.fault? M).isSome ∧
  match fo.settle.fault? M with
  | some f => r = ⟨s0, .fault f, [], []⟩
  | none => match (brokenIn M fo.invariants).map (InvariantRule.mk none) ++ checksBroken M v.machines fo.checks with
    | b :: bs => r = ⟨s0, .fault (.invariant (b :: bs)), [], []⟩
    | [] => ∃ e, Ended M L T shs fo a outcome r e

/-- Whether a step's end fits, for the result `r` of its events: the internal steps the cascade runs
(`settleFits`) and, where it does not fault, every pending request in the pending table, the service's and every
machine's invariants on the state it leaves, and every machine's `instances` at the records it leaves, which the next
step's questions read the instance shape by. -/
def finishFits (S : Ty → Nat) (T : List TypeDecl) (shs : List (PendingShape v.event)) (r : Except Fault (Step.Acc v)) :
    Prop :=
  ∀ a1, r = .ok a1 → settleFits S T v.cascadeNat 0 a1 ∧
    ∀ a2, Step.settleFrom T v.cascadeNat 0 a1 = .ok a2 →
      a2.state.pending.length ≤ S (pendingTable shs) ∧ v.invariants.appFits S (a2.state.records, ()) ∧
      instChecksFit S a2.state.records a2.state.now a2.state.machines ∧ instFitsAt S v.machines a2.state.records

/-- A step's end: its condition holds exactly when the step's end fits (`finishFits`), and wherever it holds the result
`Step.finish` gives for the result `r` of the step's events is what the terms say (`Finished`). -/
theorem finish_encode {P : List AnySite} {E : List AnyEffectSite} (chk : Checked P E T v) {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    {apply : Code (Ty.fn [Ty.applyCtx v.records, v.event] v.records)} {ca : Term} (happ : v.apply.code L = .ok (apply, ca))
    (hca : Holds M ca)
    {inv : Code (Ty.fn [v.records] Ty.rules)} {ci0 : Term} (hinvc : v.invariants.code L = .ok (inv, ci0))
    (hci0 : Holds M ci0)
    (senv : ServiceEnv L v shs)
    (s0 : State v) (outcome : Outcome) (a : Step.Acc v) (hown : a.own = []) (hinv : Step.Inv P a.state)
    {now fresh pending : Term} (hnow : now.denote M = .int a.state.now)
    (hpend : PendingRel L shs (pending.denote M) a.state.pending)
    {o : EventsOut v} {r : Except Fault (Step.Acc v)} (hdone : AccRel M L T shs a o fresh 0 r)
    (hr : ∀ a1, r = .ok a1 → Step.Inv P a1.state ∧ Step.QueueOk P a1)
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn T b o = .ok b' → J b') (hrJ : ∀ a1, r = .ok a1 → J a1)
    {fo : FinishOut v} {c cx : Term}
    (henc : encodeFinish L T P live v shs senv apply inv now fresh pending o = .ok ⟨fo, c, cx⟩)
    (hcx : Holds M cx) :
    (Holds M c ↔ finishFits L.count T shs r) ∧
    (Holds M c → Finished M L T shs fo s0 a outcome (Step.finish T s0 r outcome)) := by
  obtain ⟨recs1, ms1, fr1, evs1, effs1, os1, hr1, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hdone
  obtain ⟨ps1, hps1⟩ := newsRel_writes e5
  have hl1 := forall2_zipIdx_length _ _ hps1
  have hra := hr1 ps1 hps1
  obtain ⟨⟨so, cs, cx'⟩, hset, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨pT, cp⟩, hpe, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨rules, ci⟩, hi, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨checks, ck⟩, hck, henc⟩ := bind_ok.1 henc
  obtain ⟨cf, hcf, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  refine ⟨?_, fun hc => ?_⟩
  · revert hra
    generalize hA : ({ state := { a.state with records := recs1, machines := ms1, fresh := fr1,
                                               pending := a.state.pending ++ ps1, nextId := a.state.nextId + ps1.length },
                       events := a.events ++ evs1, out := a.out ++ ps1.map Step.Pending.line,
                       own := a.own ++ os1 } : Step.Acc v) = a1
    intro hra
    obtain ⟨hinv1, hq1⟩ := hr _ hra
    have hJ1 := hrJ _ hra
    have hS1 : OwnRel M L o.owns a1.own 0 := by rw [← hA]; simpa [hown] using e7
    have hn1 : o.nextId.denote M = .int (Int.ofNat a1.state.nextId) := by rw [← hA, e4, ← hl1]; rfl
    have hq1' : o.queued.denote M = .int ((a1.own.length : Nat) : Int) := by rw [← hA]; simpa [hown] using e6
    have e1' : RelV L v.records (Ty.up _ v.records_data a1.state.records) (o.records.denote M) := by rw [← hA]; exact e1
    have e2' : MachinesRel M L T v.machines o.tables a1.state.machines := by rw [← hA]; exact e2
    have e3' : fresh.denote M = .int (Int.ofNat a1.state.fresh) := by rw [← hA]; exact e3
    have hnow1 : now.denote M = .int a1.state.now := by rw [← hA]; exact hnow
    obtain ⟨es, hrel⟩ := settle_encode chk hshs hshp happ hca senv J hJl hJr
      v.cascadeNat 0 o.owns ⟨.bool false, o, fresh⟩ _ hinv1 hq1 hJ1 hS1 hnow1 rfl e1' e2' e3' hn1 hq1' hset hcx
    have hfits : finishFits L.count T shs r ↔ settleFits L.count T v.cascadeNat 0 a1 ∧
        ∀ a2, Step.settleFrom T v.cascadeNat 0 a1 = .ok a2 →
          a2.state.pending.length ≤ L.count (pendingTable shs) ∧ v.invariants.appFits L.count (a2.state.records, ()) ∧
          instChecksFit L.count a2.state.records a2.state.now a2.state.machines ∧
          instFitsAt L.count v.machines a2.state.records := by
      rw [hra]
      exact ⟨fun h => h _ rfl, fun h a1 e => by cases e; exact h⟩
    rw [hfits, holds_andT]
    have key : ∀ hcs : Holds M cs, (Holds M (.ite so.faultT tt (andT cp (andT ci (andT ck cf)))) ↔
        ∀ a2, Step.settleFrom T v.cascadeNat 0 a1 = .ok a2 →
          a2.state.pending.length ≤ L.count (pendingTable shs) ∧ v.invariants.appFits L.count (a2.state.records, ()) ∧
          instChecksFit L.count a2.state.records a2.state.now a2.state.machines ∧
          instFitsAt L.count v.machines a2.state.records) := by
      intro hcs
      obtain ⟨hF, hm⟩ := hrel hcs
      revert hm
      cases hfo : so.fault? M with
      | some f =>
        intro hm
        have hFt : so.faultT.denote M = .bool true := by rw [hF, hfo]; rfl
        rw [holds_ite, hFt]
        simp only [toBool_bool, ite_true]
        refine iff_of_true holds_tt fun a2 h => ?_
        simp only at hm
        rw [hm] at h
        cases h
      | none =>
        intro hm
        subst hA
        have hFf : so.faultT.denote M = .bool false := by rw [hF, hfo]; rfl
        rw [holds_ite, hFf]
        simp only [toBool_bool, Bool.false_eq_true, ite_false]
        obtain ⟨recs2, ms2, fr2, evs2, effs2, os2, hr2, f1, f2, f3, f4, f5, -, -⟩ := hm
        obtain ⟨ps2, hps2⟩ := newsRel_writes f5
        have hl2 := forall2_zipIdx_length _ _ hps2
        have hnews : NewsRel M L shs v.declared (o.news ++ so.terms.done.news) (effs1 ++ effs2) a.state.nextId :=
          newsRel_append e5 (by simpa [hl1] using f5)
        obtain ⟨sv, zs, hS, hw, hh, xs, hp, hq⟩ := hnews
        have ep := pending_exact hpend hS hw hh hp hq hpe
        have ei := invariants_exact v.invariants v.records_data hinvc hci0 recs2 f1 hi
        have ek := (instChecks_encode recs2 _ f1 hnow v.machines _ _ _ f2 (fun m hm => (chk.keys m hm).2) hck).1
        have hall : ∀ a2, Step.settleFrom T v.cascadeNat 0 _ = .ok a2 ↔ a2 = _ := fun a2 => by
          rw [hr2 ps2 hps2]; exact ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩
        have ef := instFitsT_exact v.records_data recs2 f1 v.machines hcf
        simp only [hall, forall_eq]
        rw [holds_andT, holds_andT, holds_andT, ep, ei, ek, ef]
        simp [hl1, hl2]
    constructor
    · rintro ⟨hcs, hrest⟩
      exact ⟨es.1 hcs, (key hcs).1 hrest⟩
    · rintro ⟨hsf, hrest⟩
      have hcs := es.2 hsf
      exact ⟨hcs, (key hcs).2 hrest⟩
  · obtain ⟨hinv1, hq1⟩ := hr _ hra
    have hJ1 := hrJ _ hra
    obtain ⟨hcs, hrest⟩ := (holds_andT _ _).1 hc
    have hfd : (Ty.fn [v.records] Ty.rules).isData = true := by
      simp [Ty.isData, Ty.isDatas, Ty.rules, v.records_data]
    have hinvR := v.invariants.code_fn hfd hinvc hci0
    obtain ⟨hF, hm⟩ := (settle_encode chk hshs hshp happ hca senv J hJl hJr
      v.cascadeNat 0 o.owns ⟨.bool false, o, fresh⟩ _ hinv1 hq1 hJ1 (by simpa [hown] using e7) hnow rfl e1 e2 e3
      (by rw [e4, ← hl1]; rfl) (by simpa [hown] using e6) hset hcx).2 hcs
    unfold Finished
    refine ⟨hF, ?_⟩
    unfold Step.finish
    rw [hra]
    simp only [bind, Except.bind]
    rw [Step.settle_eq_from]
    revert hm
    cases hfo : so.fault? M with
    | some f =>
      intro hm
      simp only at hm
      rw [hm]
      rfl
    | none =>
      intro hm
      obtain ⟨recs2, ms2, fr2, evs2, effs2, os2, hr2, f1, f2, f3, f4, f5, -, -, f8⟩ := hm
      obtain ⟨ps2, hps2⟩ := newsRel_writes f5
      have hl2 := forall2_zipIdx_length _ _ hps2
      rw [hr2 ps2 hps2]
      simp only [Except.map]
      have hFf : so.faultT.denote M = .bool false := by rw [hF, hfo]; rfl
      obtain ⟨hcp, hci, hck', hcf'⟩ : Holds M cp ∧ Holds M ci ∧ Holds M ck ∧ Holds M cf := by
        have := (holds_ite _ _ _).1 hrest
        rw [hFf] at this
        simp only [toBool_bool, Bool.false_eq_true, ite_false] at this
        rw [holds_andT, holds_andT, holds_andT] at this
        exact this
      have hnews : NewsRel M L shs v.declared (o.news ++ so.terms.done.news) (effs1 ++ effs2) a.state.nextId :=
        newsRel_append e5 (by simpa [hl1] using f5)
      have hnews' := hnews
      obtain ⟨sv, zs, hS, hw, hh, xs, hp, hq⟩ := hnews
      obtain ⟨ps, hps, ps', hperm, hrelP⟩ := pending_rel hpend hinv.below hinv.nodup hS hw hh hp hq hpe hcp
      have hps0 := hps
      rw [List.zipIdx_append] at hps
      obtain ⟨ps1', ps2', rfl, hps1', hps2'⟩ := forall2_split _ _ hps
      obtain rfl := writes_unique hps1 hps1'
      obtain rfl := writes_unique hps2 (by simpa [hl1] using hps2')
      have hb := invariants_rel v.invariants v.records_data hfd hinvR recs2 f1 hi hci
      have hbs := (instChecks_encode recs2 a.state.now f1 hnow v.machines _ _ _ f2 (fun m hm => (chk.keys m hm).2) hck).2 hck'
      have hinvs : Step.invariants ({ a.state with records := recs2, machines := ms2, fresh := fr2,
                                                   pending := a.state.pending ++ ps1 ++ ps2,
                                                   nextId := a.state.nextId + ps1.length + ps2.length } : State v) =
          (brokenIn M rules).map (InvariantRule.mk none) ++ checksBroken M v.machines checks := by
        simp only [Step.invariants]
        rw [hb, hbs]
        rfl
      simp only [List.append_assoc, Nat.add_assoc] at hinvs ⊢
      rw [hl1, hl2] at hinvs ⊢
      rw [hinvs]
      cases (brokenIn M rules).map (InvariantRule.mk none) ++ checksBroken M v.machines checks with
      | cons n ns => rfl
      | nil =>
        refine ⟨⟨recs2, ms2, fr2, evs1 ++ evs2, ps1 ++ ps2⟩, ?_, f1, f2, f3, ?_, ⟨ps', by simpa using hperm, hrelP⟩,
          eventsRel_append e8 f8, ⟨_, hnews', hps0⟩, (instFitsT_exact v.records_data recs2 f1 v.machines hcf).1 hcf'⟩
        · simp [EndVals.result, hl1, hl2]
        · rw [f4]; simp [hl1, hl2, Nat.add_assoc]

/-- What `finish_encode` asks of a list of events' result besides the terms: the step invariant and a queue of own
effects that reach the program, which `applyEvents` keeps. -/
theorem applyEvents_ok {P : List AnySite} {E : List AnyEffectSite} (hv : v.Reach P E) (a : Step.Acc v) (hown : a.own = [])
    (hinv : Step.Inv P a.state) (evs : List v.event.den0) :
    ∀ a1, Step.applyEvents T a evs = .ok a1 → Step.Inv P a1.state ∧ Step.QueueOk P a1 := fun _ h =>
  ⟨Step.applyEvents_inv T hv evs a hinv h,
    Step.applyEvents_queue T hv evs a h hinv (by simp [Step.QueueOk, hown])⟩

end

end Tazuna.Smt
