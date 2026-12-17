import Tazuna.Smt.Cascade
import Tazuna.Smt.Written
import Tazuna.Smt.ServiceCode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable (L : Layout) {P : List (AnySite T)}

def encodeInvariants {d : Ty} (hd : d.termCoded = true) (inv : RulesCode L d)
    (data : Term (L.sort d)) : List (String × Term .bool) × Term .bool :=
  inv.apply (Code.ofSorted d data hd)

def instFitsT {d e : Ty} (hd : d.termCoded = true) : (ms : List (MachineV T d e)) → PerMachine (MachineEnv L) ms →
    (data : Term (L.sort d)) → Term .bool
  | [], .nil, _ => tt
  | _ :: ms, .cons me mes, data =>
    let ic := me.code.instances.1
    let (_, c0) := ic.call (Code.ofSorted d data hd, ())
    andT (andT ic.fits c0) (instFitsT hd ms mes data)

end

def instFitsAt (S : Ty → Nat) {d e : Ty} (ms : List (MachineV T d e)) (dat : d.den0 T) : Prop :=
  ∀ m ∈ ms, (m.instances.fits S).1 ∧ m.instances.appFits S (dat, ())

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel}

theorem invariants_rel {d : Ty} (rs : List (RuleV T d)) (hd : d.isStructureFree T = true) {inv : RulesCode L d}
    (hinv : RulesCode.Rel M L rs inv) (dat : d.den0 T) {data : Term (L.sort d)}
    (hdata : RelV (T := T) L d (Ty.up _ hd dat) (data.denote M)) {rules : List (String × Term .bool)} {c : Term .bool}
    {hdT : d.termCoded = true} (henc : encodeInvariants L hdT inv data = (rules, c))
    (hc : Holds M c) : brokenIn M rules = Step.broken (rulesAt rs dat) :=
  RulesCode.apply_broken hd dat ((rel_ofSorted _).2 hdata) hinv henc hc

theorem instFitsT_exact {d e : Ty} (hd : d.isStructureFree T = true) (dat : d.den0 T) {data : Term (L.sort d)}
    (hdata : RelV (T := T) L d (Ty.up _ hd dat) (data.denote M)) {hdT : d.termCoded = true} :
    (ms : List (MachineV T d e)) → (mes : PerMachine (MachineEnv L) ms) → {c : Term .bool} → instFitsT L hdT ms mes data = c →
      (Holds M c ↔ instFitsAt L.count ms dat)
  | [], .nil, _, henc => by subst henc; simp [instFitsT, holds_tt, instFitsAt]
  | m :: ms, .cons me mes, _, henc => by
    simp only [instFitsT] at henc
    generalize me.code.instances = Dx at henc
    obtain ⟨ic, h1⟩ := Dx
    dsimp only at henc
    generalize hb : ic.call (Code.ofSorted d data hdT, ()) = bc at henc
    obtain ⟨o, c0⟩ := bc
    have h3 : ic.code (Code.ofSorted d data hdT, ()) = .ok (o, c0) := congrArg Except.ok hb
    dsimp only at henc
    have h4 : instFitsT L hdT ms mes data = _ := rfl
    subst henc
    have h2 : Code.ofSorted? (L := L) d data = some (Code.ofSorted d data hdT) := Code.ofSorted?_some
    have hrc : Smt.Rel M L d (Ty.up _ hd dat) (Code.ofSorted d data hdT) := (rel_ofSorted _).2 hdata
    have hargs : (Ty.tuple [d]).isStructureFree T = true := by simp [hd]
    have e1 := (m.instances.code_exact (M := M) h1).1
    rw [holds_andT, holds_andT, instFitsT_exact hd dat hdata ms mes h4]
    simp only [instFitsAt, List.mem_cons, forall_eq_or_imp]
    refine and_congr_left fun _ => ⟨fun ⟨hc1, hc0⟩ => ⟨e1.1 hc1, ?_⟩, fun ⟨hf1, hf0⟩ => ⟨e1.2 hf1, ?_⟩⟩
    · exact (m.instances.app_exact h1 hc1 (by simpa using ofSorted_notFn h2) _ _
        (rels1 hd hargs hrc) h3).1 hc0
    · exact (m.instances.app_exact h1 (e1.2 hf1) (by simpa using ofSorted_notFn h2) _ _
        (rels1 hd hargs hrc) h3).2 hf0

theorem invariants_exact {d : Ty} (rs : List (RuleV T d)) (hd : d.isStructureFree T = true)
    {hdT : d.termCoded = true} {inv : RulesCode L d} {ci : Term .bool} (hf : RuleV.codes L hdT rs = .ok (inv, ci)) (hci : Holds M ci) (dat : d.den0 T)
    {data : Term (L.sort d)} (hdata : RelV (T := T) L d (Ty.up _ hd dat) (data.denote M)) {rules : List (String × Term .bool)} {c : Term .bool}
    (henc : encodeInvariants L hdT inv data = (rules, c)) :
    Holds M c ↔ RuleV.appFits L.count rs dat := by
  have h1 : Code.ofSorted? (L := L) d data = some (Code.ofSorted d data hdT) := Code.ofSorted?_some
  exact RulesCode.apply_exact hd (ofSorted_notFn h1) dat ((rel_ofSorted _).2 hdata) hf hci henc

end

structure FinishOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  settle : SettleOut L v lf
  pending : Term (L.sort (pendingTable T))
  events : List (Slot [L.sort v.event])
  news : List (PendingSlot L T)
  invariants : List (String × Term .bool)
  checks : PerMachine (fun _ => InstanceChecks) v.machines

/-- A step's second half, from the time, the counter before it, the pending table and the first half's events: the
cascade of own requests, the pending table, the invariants and the instance checks (`encodeFinish`). -/
abbrev FinishFn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) : Type :=
  Term .int → Term .int → Term (L.sort (pendingTable T)) → EventsOut L v lf → Encoded (FinishOut L v lf)

section
variable (L : Layout) {P : List (AnySite T)}

def encodeFinish (P : List (AnySite T)) (live : Option (List SiteId)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data) (inv : RulesCode L v.data)
    (now : Term .int) (fresh : Term .int) (pending : Term (L.sort (pendingTable T))) (o : EventsOut L v lf) : Encoded (FinishOut L v lf) :=
  let ⟨so, cs⟩ := encodeSettle L P live v lf senv apply senv.dflt now v.cascadeLimit 0 o.owns
    ⟨.bool false, o, fresh⟩
  let (pT, cp) := encodePending L senv.toStepEnv pending (o.news ++ so.terms.done.news)
  let (rules, ci) := encodeInvariants L senv.tys.data inv so.terms.done.data
  let (checks, ck) := encodeInstChecks L v.machines senv.machines so.terms.done.tables so.terms.done.data now
  let cf := instFitsT L senv.tys.data v.machines senv.machines so.terms.done.data
  let cb := boundsT L so.terms.done.data so.terms.done.tables
  ⟨⟨so, pT, o.events ++ so.terms.done.events, o.news ++ so.terms.done.news, rules, checks⟩,
    andT cs (.ite so.faultT tt (andT cp (andT ci (andT ck (andT cf cb)))))⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

structure EndVals (v : ServiceV T) where
  data : v.data.den0 T
  machines : Step.Machines v.machines
  fresh : Nat
  events : List (v.event.den0 T)
  written : List (Step.Pending T v.event)

def EndVals.result {v : ServiceV T} (e : EndVals v) (a : Step.Acc v)
    (hw : ∃ reqs : List (Requester T × RequestV T v.event), Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) e.written) :
    Stepped v :=
  ⟨{ a.state with data := e.data, machines := e.machines, fresh := e.fresh, pending := a.state.pending ++ e.written,
                  nextId := a.state.nextId + e.written.length,
                  pending_lt := hw.elim fun _ h =>
                    Step.lt_of_append a.state.pending_lt (Nat.le_add_right _ _) (Step.writes_lt_length h),
                  pending_nodup := hw.elim fun _ h =>
                    Step.nodup_of_append a.state.pending_nodup a.state.pending_lt (Step.writes_nodup h) (Step.writes_ge h) },
    .accepted, a.events ++ e.events, a.out ++ e.written.map Step.Pending.line⟩

structure Ended {v : ServiceV T} (M : SolverModel) (L : Layout) (lf : LayoutFacts v) (fo : FinishOut L v lf)
    (a : Step.Acc v) (r : Stepped v) (e : EndVals v) : Prop where
  written : ∃ reqs : List (Requester T × RequestV T v.event), Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) e.written
  result : r = e.result a written
  data : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree e.data) (fo.settle.terms.done.data.denote M)
  machines : MachinesRel M L v.machines fo.settle.terms.done.tables e.machines
  fresh : fo.settle.terms.fresh.denote M = .int (e.fresh : Int)
  nextId : fo.settle.terms.done.nextId.denote M = .int ((a.state.nextId + e.written.length : Nat) : Int)
  pending : PendingRel L lf (fo.pending.denote M) (a.state.pending ++ e.written)
  events : EventsRel M L fo.events e.events
  news : ∃ reqs, NewsRel M L lf v.declared fo.news reqs a.state.nextId ∧
    Forall2 (Step.Writes v.declared) (reqs.zipIdx a.state.nextId) e.written
  fits : instFitsAt L.count v.machines e.data
  bounded : (L.written.data v.data e.data && L.written.instances v.machines e.machines) = true

def Finished {v : ServiceV T} (M : SolverModel) (L : Layout)
    (lf : LayoutFacts v) (fo : FinishOut L v lf) (s0 : State v) (a : Step.Acc v)
    (r : Stepped v) : Prop :=
  fo.settle.faultT.denote M = .bool (fo.settle.fault? M).isSome ∧
  match fo.settle.fault? M with
  | some f => r = ⟨s0, .halted (.fault f), [], []⟩
  | none => match (brokenIn M fo.invariants).map (InvariantRule.mk none) ++ checksBroken M v.machines fo.checks with
    | b :: bs => r = ⟨s0, .halted (.fault (.invariant (b :: bs))), [], []⟩
    | [] => ∃ e, Ended M L lf fo a r e

def finishFits {v : ServiceV T} [Runnable v] (S : Ty → Nat) (w : Written) (a1 : Step.Acc v) :
    Prop :=
  settleFits S v.cascadeLimit 0 a1 ∧
    ∀ a2, Step.settleFrom v.cascadeLimit 0 a1 = .ok a2 →
      a2.state.pending.length ≤ S (pendingTable T) ∧ RuleV.appFits S v.invariants a2.state.data ∧
      instChecksFit S a2.state.data a2.state.now a2.state.machines ∧ instFitsAt S v.machines a2.state.data ∧
      w.state a2.state = true

theorem finish_encode {v : ServiceV T} [Runnable v] {P : List (AnySite T)} (chk : Checked P v) {lf : LayoutFacts v} (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} (happ : v.apply.define L apply.hps apply.hr = .ok apply)
    (hca : Holds M apply.fits)
    {hdT : v.data.termCoded = true} {inv : RulesCode L v.data} {ci0 : Term .bool} (hinvc : RuleV.codes L hdT v.invariants = .ok (inv, ci0))
    (hci0 : Holds M ci0)
    (senv : ServiceEnv L P v lf)
    (s0 : State v) (a : Step.Acc v) (hown : a.own = [])
    {now : Term .int} {fresh : Term .int} {pending : Term (L.sort (pendingTable T))} (hnow : now.denote M = .int a.state.now)
    (hpend : PendingRel L lf (pending.denote M) a.state.pending)
    {o : EventsOut L v lf} {r : Step.Acc v} (hdone : AccRel M L lf a o fresh 0 (.ok r))
    (hr : Step.PendingInv P r.state ∧ Step.QueueOk P r)
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') (hrJ : J r)
    {fo : FinishOut L v lf} {c : Term .bool}
    (henc : encodeFinish L P live v lf senv apply inv now fresh pending o = ⟨fo, c⟩)
    (hcx : SitesFit L P v) :
    (Holds M c ↔ finishFits L.count L.written r) ∧
    (Holds M c → Finished M L lf fo s0 a (Step.finish s0 r)) := by
  obtain ⟨dat1, ms1, fr1, evs1, reqs1, os1, hr1, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hdone
  obtain ⟨ps1, hps1⟩ := newsRel_writes e5
  have hl1 := forall2_zipIdx_length _ _ hps1
  have hra := Except.ok.inj (hr1 ps1 hps1)
  unfold encodeFinish at henc
  generalize hset : encodeSettle L P live v lf senv apply senv.dflt now v.cascadeLimit 0 o.owns _ = sc at henc
  obtain ⟨so, cs⟩ := sc
  dsimp only at henc
  generalize hpe : encodePending L senv.toStepEnv pending (o.news ++ so.terms.done.news) = rp at henc
  obtain ⟨pT, cp⟩ := rp
  dsimp only at henc
  generalize hi : encodeInvariants _ _ _ _ = ri at henc
  obtain ⟨rules, ci⟩ := ri
  generalize hck : encodeInstChecks L v.machines senv.machines so.terms.done.tables so.terms.done.data now = rk at henc
  obtain ⟨checks, ck⟩ := rk
  dsimp only at henc
  generalize hcf : instFitsT L senv.tys.data v.machines senv.machines so.terms.done.data = cf at henc
  cases henc
  refine ⟨?_, fun hc => ?_⟩
  · revert hra
    generalize hA : ({ state := { a.state with data := dat1, machines := ms1, fresh := fr1,
                                               pending := a.state.pending ++ ps1, nextId := a.state.nextId + ps1.length,
                                               pending_lt := Step.lt_of_append a.state.pending_lt
                                                 (Nat.le_add_right _ _) (Step.writes_lt_length hps1),
                                               pending_nodup := Step.nodup_of_append a.state.pending_nodup
                                                 a.state.pending_lt (Step.writes_nodup hps1) (Step.writes_ge hps1) },
                       events := a.events ++ evs1, out := a.out ++ ps1.map Step.Pending.line,
                       out_lt := Step.lt_of_append a.out_lt (Nat.le_add_right _ _)
                         (Step.lines_lt (Step.writes_lt_length hps1)),
                       own := a.own ++ os1 } : Step.Acc v) = a1
    intro hra
    rw [hra] at hr hrJ ⊢
    obtain ⟨hinv1, hq1⟩ := hr
    have hJ1 := hrJ
    have hS1 : OwnRel M L o.owns (a1.own.map (·.1)) 0 := by rw [← hA]; simpa [hown] using e7
    have hn1 : o.nextId.denote M = .int (Int.ofNat a1.state.nextId) := by rw [← hA, e4, ← hl1]; rfl
    have hq1' : o.queued.denote M = .int ((a1.own.length : Nat) : Int) := by rw [← hA]; simpa [hown] using e6
    have e1' : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a1.state.data) (o.data.denote M) := by rw [← hA]; exact e1
    have e2' : MachinesRel M L v.machines o.tables a1.state.machines := by rw [← hA]; exact e2
    have e3' : fresh.denote M = .int (Int.ofNat a1.state.fresh) := by rw [← hA]; exact e3
    have hnow1 : now.denote M = .int a1.state.now := by rw [← hA]; exact hnow
    obtain ⟨es, hrel⟩ := settle_encode chk hshs hshp happ hca senv J hJl hJr
      v.cascadeLimit 0 o.owns ⟨.bool false, o, fresh⟩ _ hinv1 hq1 hJ1 hS1 hnow1 rfl e1' e2' e3' hn1 hq1' hset hcx
    rw [finishFits, holds_andT]
    have key : ∀ hcs : Holds M cs, (Holds M (.ite so.faultT tt (andT cp (andT ci (andT ck (andT cf
        (boundsT L so.terms.done.data so.terms.done.tables)))))) ↔
        ∀ a2, Step.settleFrom v.cascadeLimit 0 a1 = .ok a2 →
          a2.state.pending.length ≤ L.count (pendingTable T) ∧ RuleV.appFits L.count v.invariants a2.state.data ∧
          instChecksFit L.count a2.state.data a2.state.now a2.state.machines ∧
          instFitsAt L.count v.machines a2.state.data ∧ L.written.state a2.state = true) := by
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
        obtain ⟨dat2, ms2, fr2, evs2, reqs2, os2, hr2, f1, f2, f3, f4, f5, -, -⟩ := hm
        obtain ⟨ps2, hps2⟩ := newsRel_writes f5
        have hl2 := forall2_zipIdx_length _ _ hps2
        have hnews : NewsRel M L lf v.declared (o.news ++ so.terms.done.news) (reqs1 ++ reqs2) a.state.nextId :=
          newsRel_append e5 (by simpa [hl1] using f5)
        obtain ⟨sv, zs, hS, hw, hh, xs, hp, hq⟩ := hnews
        have ep := pending_exact hpend hS hw hh hp hq hpe
        have ei := invariants_exact v.invariants v.data_isStructureFree hinvc hci0 dat2 f1 hi
        have ek := (instChecks_encode dat2 _ f1 hnow v.machines _ _ _ f2 (fun m hm => chk.keyComparable m hm) hck).1
        have hall : ∀ a2, Step.settleFrom v.cascadeLimit 0 _ = .ok a2 ↔ a2 = _ := fun a2 => by
          rw [hr2 ps2 hps2]; exact ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩
        have ef := instFitsT_exact v.data_isStructureFree dat2 f1 v.machines senv.machines hcf
        have eb := boundsT_iff (L := L) f1 f2
        simp only [hall, forall_eq]
        rw [holds_andT, holds_andT, holds_andT, holds_andT, ep, ei, ek, ef, eb]
        simp [hl1, hl2, Written.state]
    constructor
    · rintro ⟨hcs, hrest⟩
      exact ⟨es.1 hcs, (key hcs).1 hrest⟩
    · rintro ⟨hsf, hrest⟩
      have hcs := es.2 hsf
      exact ⟨hcs, (key hcs).2 hrest⟩
  · rw [hra] at hr hrJ
    obtain ⟨hinv1, hq1⟩ := hr
    have hJ1 := hrJ
    obtain ⟨hcs, hrest⟩ := (holds_andT _ _).1 hc
    have hinvR := RuleV.codes_rel hinvc hci0
    obtain ⟨hF, hm⟩ := (settle_encode chk hshs hshp happ hca senv J hJl hJr
      v.cascadeLimit 0 o.owns ⟨.bool false, o, fresh⟩ _ hinv1 hq1 hJ1 (by simpa [hown] using e7) hnow rfl e1 e2 e3
      (by rw [e4, ← hl1]; rfl) (by simpa [hown] using e6) hset hcx).2 hcs
    unfold Finished
    refine ⟨hF, ?_⟩
    unfold Step.finish Step.ended
    rw [hra, Step.settle_eq_from]
    revert hm
    cases hfo : so.fault? M with
    | some f =>
      intro hm
      simp only at hm
      rw [hm]
      rfl
    | none =>
      intro hm
      obtain ⟨dat2, ms2, fr2, evs2, reqs2, os2, hr2, f1, f2, f3, f4, f5, -, -, f8⟩ := hm
      obtain ⟨ps2, hps2⟩ := newsRel_writes f5
      have hl2 := forall2_zipIdx_length _ _ hps2
      rw [hr2 ps2 hps2]
      simp only [Except.map]
      have hFf : so.faultT.denote M = .bool false := by rw [hF, hfo]; rfl
      obtain ⟨hcp, hci, hck', hcf', hcb⟩ : Holds M cp ∧ Holds M ci ∧ Holds M ck ∧ Holds M cf ∧
          Holds M (boundsT L so.terms.done.data so.terms.done.tables) := by
        have := (holds_ite _ _ _).1 hrest
        rw [hFf] at this
        simp only [toBool_bool, Bool.false_eq_true, ite_false] at this
        rw [holds_andT, holds_andT, holds_andT, holds_andT] at this
        exact this
      have hnews : NewsRel M L lf v.declared (o.news ++ so.terms.done.news) (reqs1 ++ reqs2) a.state.nextId :=
        newsRel_append e5 (by simpa [hl1] using f5)
      have hnews' := hnews
      obtain ⟨sv, zs, hS, hw, hh, xs, hp, hq⟩ := hnews
      obtain ⟨ps, hps, ps', hperm, hrelP⟩ := pending_rel hpend a.state.pending_lt a.state.pending_nodup hS hw hh hp hq hpe hcp
      have hps0 := hps
      rw [List.zipIdx_append] at hps
      obtain ⟨ps1', ps2', rfl, hps1', hps2'⟩ := forall2_split _ _ hps
      obtain rfl := writes_unique hps1 hps1'
      obtain rfl := writes_unique hps2 (by simpa [hl1] using hps2')
      have hb := invariants_rel v.invariants v.data_isStructureFree hinvR dat2 f1 hi hci
      have hbs := (instChecks_encode dat2 a.state.now f1 hnow v.machines _ _ _ f2 (fun m hm => chk.keyComparable m hm) hck).2 hck'
      have hinvs : Step.invariants ({ a.state with data := dat2, machines := ms2, fresh := fr2,
                                                   pending := a.state.pending ++ ps1 ++ ps2,
                                                   nextId := a.state.nextId + ps1.length + ps2.length,
                                                   pending_lt := by
                                                     simpa [Nat.add_assoc] using Step.lt_of_append a.state.pending_lt
                                                       (Nat.le_add_right _ _) (Step.writes_lt_length hps0),
                                                   pending_nodup := by
                                                     simpa using Step.nodup_of_append a.state.pending_nodup
                                                       a.state.pending_lt (Step.writes_nodup hps0) (Step.writes_ge hps0) } :
                                                   State v) =
          (brokenIn M rules).map (InvariantRule.mk none) ++ checksBroken M v.machines checks := by
        simp only [Step.invariants]
        rw [hb, hbs]
        rfl
      simp only [List.append_assoc, Nat.add_assoc] at hinvs ⊢
      simp only [hl1, hl2] at hinvs ⊢
      rw [hinvs]
      cases (brokenIn M rules).map (InvariantRule.mk none) ++ checksBroken M v.machines checks with
      | cons n ns => rfl
      | nil =>
        refine ⟨⟨dat2, ms2, fr2, evs1 ++ evs2, ps1 ++ ps2⟩, ⟨_, hps0⟩, ?_, f1, f2, f3, ?_, ⟨ps', by simpa using hperm, hrelP⟩,
          eventsRel_append e8 f8, ⟨_, hnews', hps0⟩, (instFitsT_exact v.data_isStructureFree dat2 f1 v.machines senv.machines hcf).1 hcf',
          (boundsT_iff f1 f2).1 hcb⟩
        · simp [EndVals.result, hl1, hl2]
        · rw [f4]; simp [hl1, hl2, Nat.add_assoc]

theorem applyEvents_ok [Runnable v] {P : List (AnySite T)} (hP : SitesUnique P) (hv : v.Reach P) (a : Step.Acc v)
    (hown : a.own = []) (hinv : Step.PendingInv P a.state) (evs : List (v.event.den0 T)) :
    Step.PendingInv P (Step.applyEvents a evs).state ∧ Step.QueueOk P (Step.applyEvents a evs) :=
  ⟨Step.applyEvents_inv hP hv evs a hinv, Step.applyEvents_queue hP hv evs a hinv (by simp [Step.QueueOk, hown])⟩

end

end Tazuna.Smt
