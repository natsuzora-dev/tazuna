import Tazuna.Smt.Finish

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

structure CommandOut (L : Layout) (v : ServiceV T) (shs : List (PendingShape T v.event)) (rej : Ty) extends AdmitOut where
  decided : DecideOut L v shs rej
  finish : FinishOut L v shs

structure CommandEnv (L : Layout) (v : ServiceV T) (x : CommandV T v.data v.event v.caller) where
  code : CommandCode L x
  callers : List (Term (L.sort v.caller))

def CommandEnv.of (L : Layout) (v : ServiceV T) (x : CommandV T v.data v.event v.caller) :
    Except EncodeGap (CommandEnv L v x × Term .bool) := do
  let (cc, cx) ← CommandCode.of L x
  let ks ← need (.unencodable (.slots v.caller)) (callerTerms (T := T) L x.caller_isStructureFree x.callers)
  pure (⟨cc, ks⟩, cx)

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem CommandEnv.of_ok {x : CommandV T v.data v.event v.caller} {cc : CommandCode L x} {ks : List (Term (L.sort v.caller))} {c : Term .bool}
    (h : CommandEnv.of L v x = .ok (⟨cc, ks⟩, c)) :
    CommandCode.of L x = .ok (cc, c) ∧ callerTerms (T := T) L x.caller_isStructureFree x.callers = some ks := by
  obtain ⟨⟨cc', cx⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ks', h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨h1, need_ok.1 h2⟩

theorem commandEnv_exact {M : SolverModel} {x : CommandV T v.data v.event v.caller} {ce : CommandEnv L v x} {c : Term .bool}
    (h : CommandEnv.of L v x = .ok (ce, c)) :
    Holds M c ↔ RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures := by
  obtain ⟨cc, ks⟩ := ce
  exact commandCode_exact (CommandEnv.of_ok h).1

end

section
variable (L : Layout) {P : List (AnySite T)}

def encodeCommandWith (P : List (AnySite T)) (v : ServiceV T) (shs : List (PendingShape T v.event)) (senv : ServiceEnv L P v shs)
    (events : EventsFn L v shs) (finish : FinishFn L v shs)
    (x : CommandV T v.data v.event v.caller) (hx : x ∈ v.commands) (ce : CommandEnv L v x)
    (S : SymState L v shs) (caller : Term (L.sort v.caller)) (payload : Term (L.sort x.payload)) :
    Except EncodeGap (Encoded (CommandOut L v shs x.rejection)) := do
  let (a, c1) ← encodeAdmit (c := v.caller) L (senv.tys.commands x hx) senv.tys.caller ce.code.validates ce.callers
    caller payload
  let cx := encodeContext L (senv.commandContexts x hx) S.data S.now S.fresh caller payload
  let (dc, cd) ← encodeDecideWith L v shs senv events x ce.code (senv.commandResults x hx) (senv.afters x hx) cx S.now
    S.data S.machines S.nextId (.int 0)
  let ⟨fo, cf⟩ ← finish S.now (.add S.fresh (.int 1)) S.pending dc.after
  pure ⟨⟨a, dc, fo⟩, a.gate c1 (andT cd (.ite (.and dc.ok (allT (dc.ensures.map (·.2)))) cf tt))⟩

def encodeCommand (P : List (AnySite T)) (live : Option (List SiteId)) (v : ServiceV T) (shs : List (PendingShape T v.event)) (senv : ServiceEnv L P v shs)
    (x : CommandV T v.data v.event v.caller) (hx : x ∈ v.commands) (ce : CommandEnv L v x) (fin : ServiceCode L v)
    (S : SymState L v shs) (caller : Term (L.sort v.caller)) (payload : Term (L.sort x.payload)) :
    Except EncodeGap (Encoded (CommandOut L v shs x.rejection)) :=
  encodeCommandWith L P v shs senv (encodeEvents L v shs senv fin.apply)
    (encodeFinish L P live v shs senv fin.apply fin.invariants) x hx ce S caller payload

end

section
variable {v : ServiceV T}

def decidedFits [Runnable v] (S : Ty → Nat) (w : Written) (shs : List (PendingShape T v.event)) (s : State v)
    (x : CommandV T v.data v.event v.caller) (ctx : (Ty.commandContext v.data v.caller x.payload).den0) :
    (Ty.result (.list v.event) x.rejection).den0 → Prop
  | .inl (events, ()) =>
    decideFits S s x ctx (.inl (events, ())) ∧
      (Step.broken (rulesAt x.ensures (Step.afterCtx ctx (Step.reactAll s events).1.data)) = [] →
        finishFits S w shs (Step.applyEvents { state := s } events))
  | .inr r => decideFits S s x ctx (.inr r)

end

def CommandOut.Rel (M : SolverModel) (L : Layout) {v : ServiceV T} (shs : List (PendingShape T v.event))
    (s : State v) (i : Fin v.commands.length) {rej : Ty} (o : CommandOut L v shs rej) (r : Stepped v) : Prop :=
  if (o.callerOk.denote M).toBool then
    match brokenIn M o.rules with
    | n :: ns => r = ⟨s, .halted (.invalid (.rules (n :: ns))), [], []⟩
    | [] =>
      if (o.decided.ok.denote M).toBool then
        match brokenIn M o.decided.ensures with
        | n :: ns => r = ⟨s, .halted (.fault (.ensures (v.commands.get i).name (n :: ns))), [], []⟩
        | [] => Finished M L shs o.finish s { state := { s with fresh := s.fresh + 1 } } r
      else r.state = { s with fresh := s.fresh + 1 } ∧
        ∃ j, r.outcome = .halted (.rejected ⟨(v.commands.get i).rejection, j⟩) ∧
        RelV (T := T) L _ (Ty.up _ ((v.commands.get i).structureFree).rejection j) (o.decided.rejection.denote M)
  else r = ⟨s, .halted (.invalid .callers), [], []⟩

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)}

theorem command_encode {P : List (AnySite T)} {v : ServiceV T} [Runnable v] (chk : Checked P v)
    {shs : List (PendingShape T v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (s : State v) (hsinv : Step.PendingInv P s)
    (i : Fin v.commands.length) (caller : v.caller.den0) (payload : (v.commands.get i).payload.den0)
    {ce : CommandEnv L v (v.commands.get i)} {cx : Term .bool} (hce : CommandEnv.of L v _ = .ok (ce, cx)) (hccx : Holds M cx)
    {fin : ServiceCode L v} (hfin : ServiceCode.of L v = .ok fin) (hcf : Holds M fin.fits)
    (senv : ServiceEnv L P v shs)
    {S : SymState L v shs} (hR : StateRel M L shs S s) {sc : Term (L.sort _)} {si : Term (L.sort _)}
    (hsc : RelV (T := T) L v.caller (Ty.up _ (v.commands.get i).caller_isStructureFree caller) (sc.denote M))
    (hsi : RelV (T := T) L (v.commands.get i).payload (Ty.up _ ((v.commands.get i).structureFree).payload payload) (si.denote M))
    {o : CommandOut L v shs (v.commands.get i).rejection} {cond : Term .bool}
    {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b')
    (hJ : ∀ events, (v.commands.get i).decide.fn (Step.ctx s s.data caller payload, ()) = .inl (events, ()) →
      J (Step.applyEvents { state := { s with fresh := s.fresh + 1 } } events))
    {hx : v.commands.get i ∈ v.commands}
    (henc : encodeCommand L P live v shs senv (v.commands.get i) hx ce fin S sc si = .ok ⟨o, cond⟩) (hcfx : SitesFit L P v) :
    let x := v.commands.get i
    let ctx := Step.ctx s s.data caller payload
    let r := step v s (.command i caller payload)
    (Holds M cond ↔ (x.callers.1.any ((Ty.semWith Dsl.base v.caller).2 caller) = true →
      RuleV.appFits L.count x.validates payload ∧
      (Step.broken (rulesAt x.validates payload) = [] →
        x.decide.appFits L.count (ctx, ()) ∧
          decidedFits L.count L.written shs { s with fresh := s.fresh + 1 } x ctx (x.decide.fn (ctx, ()))))) ∧
    (Holds M cond → o.Rel M L shs s i r) ∧
    (Holds M cond → ∀ a, Step.admit x.callers x.validates caller payload = none →
      Step.execCommand { state := s } x (Step.ctx s s.data caller payload) = .ok (.accepted a) → QueueCoded L a) := by
  intro x ctx r
  obtain ⟨cc, ks⟩ := ce
  obtain ⟨apply, ca, inv, ci⟩ := fin
  obtain ⟨hcc, hks⟩ := CommandEnv.of_ok hce
  obtain ⟨happ, hinv⟩ := ServiceCode.of_ok hfin
  obtain ⟨hca, hci⟩ := (holds_andT _ _).1 hcf
  have hcR := CommandCode.rel_of hcc hccx
  obtain ⟨⟨adm, c1⟩, h1, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨dc, cd⟩, h2, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨fo, cf⟩, h3, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨hok, hbr⟩ := admit_rel ((v.commands.get i).structureFree).payload (v.commands.get i).caller_isStructureFree _
    hcR.validates _ hks caller payload hsc hsi h1
  have hcx := commandContext_rel v.data_isStructureFree ((v.commands.get i).structureFree).payload
    (v.commands.get i).caller_isStructureFree ((v.commands.get i).structureFree).context s caller payload hR.data hR.now
    hR.fresh hsc hsi (senv.commandContexts _ hx)
  let s1 : State v := { s with fresh := s.fresh + 1 }
  have hinv1 : Step.PendingInv P s1 := hsinv.congr rfl
  have D := decide_encode chk hshs hshp x hcc hccx happ hca senv { state := s1 } ctx hcx hR.now hR.data hR.machines
    hR.nextId (q := .int 0) (q0 := 0) rfl (fresh := .add S.fresh (.int 1)) (by simp [Term.denote, hR.fresh, s1, Val.toInt])
    h2
  have hfin := fun events (hdv : x.decide.fn (ctx, ()) = .inl (events, ()))
      (hacc : AccRel M L shs { state := s1 } dc.after (.add S.fresh (.int 1)) 0
      (.ok (Step.applyEvents { state := s1 } events))) =>
    finish_encode chk hshs hshp happ hca hinv hci senv s { state := s1 } rfl hR.now hR.pending hacc
      (applyEvents_ok chk.sites chk.reach _ rfl hinv1 events) J hJl hJr (hJ events hdv) h3 hcfx
  refine ⟨?_, fun hc => ?_, fun hc a hadm hex => ?_⟩
  · obtain ⟨⟨_, c1'⟩, g1, hcc0⟩ := bind_ok.1 hcc
    obtain ⟨_, -, hcc0⟩ := bind_ok.1 hcc0
    obtain ⟨_, -, hcc0⟩ := bind_ok.1 hcc0
    cases pure_ok.1 hcc0
    obtain ⟨hca1, -⟩ := (holds_andT _ _).1 hccx
    rw [holds_ite_tt (by rw [hok])]
    refine imp_congr_right fun _ => ?_
    rw [holds_andT]
    have e1 := admit_exact ((v.commands.get i).structureFree).payload x.validates g1 hca1 payload hsi h1
    have hrest : Holds M c1 → (Holds M (.ite (allT (adm.rules.map (·.2)))
        (andT cd (.ite (.and dc.ok (allT (dc.ensures.map (·.2)))) cf tt)) tt) ↔
        (Step.broken (rulesAt x.validates payload) = [] →
          x.decide.appFits L.count (ctx, ()) ∧ decidedFits L.count L.written shs s1 x ctx (x.decide.fn (ctx, ())))) := fun hc1 => by
      have hall : ((allT (adm.rules.map (·.2))).denote M).toBool = decide (Step.broken (rulesAt x.validates payload) = []) := by
        rw [toBool_allT_rules, hbr hc1]
      rw [holds_ite_tt hall, decide_eq_true_iff]
      refine imp_congr_right fun _ => ?_
      rw [holds_andT, D.1]
      have R := D.2
      have E := D.1
      revert R E
      cases hdv : x.decide.fn (ctx, ()) with
      | inr q =>
        match q, hdv with
        | .inl (j, ()), _ =>
          intro R E
          simp only [decidedFits]
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          obtain ⟨hokf, -, -⟩ := R (E.2 h)
          rw [holds_ite_tt (b := false) (by simp only [Term.denote, toBool_bool, hokf, Bool.false_and])]
          simp
        | .inr e, _ => exact e.elim
      | inl p =>
        obtain ⟨events, ⟨⟩⟩ := p
        intro R E
        simp only [decidedFits]
        have tail : x.decide.appFits L.count (ctx, ()) ∧ decideFits L.count s1 x ctx (.inl (events, ())) →
            (Holds M (.ite (.and dc.ok (allT (dc.ensures.map (·.2)))) cf tt) ↔
              (Step.broken (rulesAt x.ensures (Step.afterCtx ctx (Step.reactAll s1 events).1.data)) = [] →
                finishFits L.count L.written shs (Step.applyEvents { state := s1 } events))) := fun h => by
          obtain ⟨hokt, hbe, hacc, -⟩ := R (E.2 h)
          rw [holds_ite_tt (b := decide (Step.broken (rulesAt x.ensures (Step.afterCtx ctx (Step.reactAll s1 events).1.data)) = []))
            (by simp only [Term.denote, toBool_bool, hokt, toBool_allT_rules, hbe, Bool.true_and]), decide_eq_true_iff]
          exact imp_congr_right fun _ => (hfin events hdv hacc).1
        exact ⟨fun ⟨⟨p2, pd⟩, ht⟩ => ⟨p2, pd, (tail ⟨p2, pd⟩).1 ht⟩,
          fun ⟨p2, pd, pt⟩ => ⟨⟨p2, pd⟩, (tail ⟨p2, pd⟩).2 pt⟩⟩
    constructor
    · rintro ⟨hc1, hx⟩
      exact ⟨e1.1 hc1, (hrest hc1).1 hx⟩
    · rintro ⟨p1, px⟩
      have hc1 := e1.2 p1
      exact ⟨hc1, (hrest hc1).2 px⟩
  · simp only [CommandOut.Rel, r, step, Step.begin, Step.execCommand, Step.admit]
    cases hin : (v.commands.get i).callers.1.any ((Ty.semWith Dsl.base v.caller).2 caller)
    case false => simp only [hok, hin, Val.toBool, Bool.false_eq_true, ite_false, Step.Begun.finish_done, Step.haltState]
    simp only [hok, hin, Val.toBool, ite_true]
    have hc' : Holds M (andT c1 (.ite (allT (adm.rules.map (·.2)))
        (andT cd (.ite (.and dc.ok (allT (dc.ensures.map (·.2)))) cf tt)) tt)) := by
      simpa only [Holds, AdmitOut.gate, Term.denote, hok, hin, Val.toBool, ite_true, Term.denotes_eq_map] using hc
    rw [holds_andT] at hc'
    have hbroken := hbr hc'.1
    rw [hbroken]
    cases hb : Step.broken (rulesAt (v.commands.get i).validates payload) with
    | cons n ns => rfl
    | nil =>
      simp only
      have hallT : ((allT (adm.rules.map (·.2))).denote M).toBool = true := by
        rw [toBool_allT_rules, hbroken, hb]; rfl
      have hcd' := (holds_ite_tt hallT).1 hc'.2 rfl
      obtain ⟨hcd, hct⟩ := (holds_andT _ _).1 hcd'
      have R := D.2 hcd
      revert R
      cases hdec : (v.commands.get i).decide.fn (Step.ctx s s.data caller payload, ()) with
      | inr q =>
        match q, hdec with
        | .inl (j, ()), _ =>
          rintro ⟨hokf, hrj, -⟩
          simp only [hokf, Bool.false_eq_true, ite_false]
          exact ⟨by trivial, j, by trivial, hrj⟩
        | .inr e, _ => exact e.elim
      | inl p =>
        obtain ⟨events, ⟨⟩⟩ := p
        rintro ⟨hokt, hbe, hacc, hdatas, -⟩
        simp only [hokt, ite_true]
        obtain ⟨dat1, ms1, fr1, evs1, reqs1, os1, hr1, -, -, -, -, e5, -, -⟩ := id hacc
        obtain ⟨ps1, hps1⟩ := newsRel_writes e5
        have happly := Except.ok.inj (hr1 ps1 hps1)
        have hr := happly ▸ hdatas
        rw [happly]
        dsimp only at hr ⊢
        rw [hbe, ← hr]
        cases hbe' : Step.broken (rulesAt (v.commands.get i).ensures (Step.afterCtx (Step.ctx s s.data caller payload) dat1)) with
        | cons n ns => rfl
        | nil =>
          simp only
          have hcf : Holds M cf := (holds_ite_tt (b := true)
            (by
              simp only [Term.denote, toBool_bool, hokt, toBool_allT_rules, hbe, Bool.true_and]
              exact decide_eq_true (by rw [← hr]; exact hbe'))).1 hct rfl
          rw [happly] at hacc
          exact (finish_encode chk hshs hshp happ hca hinv hci senv s { state := s1 } rfl hR.now hR.pending hacc
            (happly ▸ applyEvents_ok chk.sites chk.reach _ rfl hinv1 events) J hJl hJr
            (happly ▸ hJ events hdec) h3 hcfx).2 hcf
  · simp only [Step.execCommand, x] at hex hadm
    have hin : (v.commands.get i).callers.1.any ((Ty.semWith Dsl.base v.caller).2 caller) = true := by
      cases h : (v.commands.get i).callers.1.any ((Ty.semWith Dsl.base v.caller).2 caller)
      · rw [Step.admit, h] at hadm; cases hadm
      · rfl
    have hb : Step.broken (rulesAt (v.commands.get i).validates payload) = [] := by
      cases hbb : Step.broken (rulesAt (v.commands.get i).validates payload) with
      | nil => rfl
      | cons r rs => rw [Step.admit, hin, ite_eq_left rfl, hbb] at hadm; cases hadm
    have hc' : Holds M (andT c1 (.ite (allT (adm.rules.map (·.2)))
        (andT cd (.ite (.and dc.ok (allT (dc.ensures.map (·.2)))) cf tt)) tt)) := by
      simpa only [Holds, AdmitOut.gate, Term.denote, hok, hin, Val.toBool, ite_true, Term.denotes_eq_map] using hc
    rw [holds_andT] at hc'
    have hallT : ((allT (adm.rules.map (·.2))).denote M).toBool = true := by
      rw [toBool_allT_rules, hbr hc'.1, hb]; rfl
    obtain ⟨hcd, -⟩ := (holds_andT _ _).1 ((holds_ite_tt hallT).1 hc'.2 rfl)
    have R := D.2 hcd
    revert R hex
    cases hdec : (v.commands.get i).decide.fn (Step.ctx s s.data caller payload, ()) with
    | inr q =>
      match q, hdec with
      | .inl (j, ()), _ => intro hex; cases hex
      | .inr e, _ => exact e.elim
    | inl p =>
      obtain ⟨events, ⟨⟩⟩ := p
      rintro hex ⟨-, -, hacc, -⟩
      simp only at hex
      split at hex
      · cases hex
      · cases hex
        exact hacc.queueCoded rfl _ rfl

end

end Tazuna.Smt
