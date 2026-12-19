import Tazuna.Smt.Finish

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure CommandOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (rej : Ty) extends AdmitOut where
  decided : DecideOut L v lf rej
  finish : FinishOut L v lf

section
variable (L : Layout) {P : List (AnySite T)}

def encodeCommandWith (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (events : EventsFn L v lf) (finish : FinishFn L v lf)
    (x : CommandV T v.data v.event v.caller) (hx : x ∈ v.commands) (ce : CommandEnv L v x)
    (S : SymState L v) (caller : Tm (L.sort v.caller)) (payload : Tm (L.sort x.payload)) :
    B (Encoded (CommandOut L v lf x.rejection)) := do
  let (a, c1) ← encodeAdmit (c := v.caller) L (senv.tys.commands x hx) (senv.callerEq (.inl (List.ne_nil_of_mem hx)))
    ce.code.validates ce.callers caller payload
  let cx ← encodeContext L (senv.commandContexts x hx) S.data S.now S.fresh caller payload
  let (dc, cd) ← encodeDecideWith L v lf senv events x ce.code (senv.commandResults x hx) (senv.afters x hx) cx S.now
    S.data S.machines S.nextId (← B.int 0)
  let ⟨fo, cf⟩ ← finish S.now (← B.add S.fresh (← B.int 1)) S.pending dc.after
  let good ← B.and dc.ok (← B.allT (dc.ensures.map (·.2)))
  pure ⟨⟨a, dc, fo⟩, ← a.gate c1 (← B.andT cd (← B.ite good cf (← tt)))⟩

def encodeCommand (P : List (AnySite T)) (live : Option (List SiteId)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (x : CommandV T v.data v.event v.caller) (hx : x ∈ v.commands) (ce : CommandEnv L v x) (fin : ServiceCode L v)
    (S : SymState L v) (caller : Tm (L.sort v.caller)) (payload : Tm (L.sort x.payload)) :
    B (Encoded (CommandOut L v lf x.rejection)) :=
  encodeCommandWith L P v lf senv (encodeEvents L v lf senv fin.apply)
    (encodeFinish L P live v lf senv fin.apply fin.invariants) x hx ce S caller payload

end

section
variable {v : ServiceV T}

def decidedFits {v : ServiceV T} [Runnable v] (S : Ty → Nat) (w : Written) (s : State v)
    (x : CommandV T v.data v.event v.caller) (ctx : (Ty.commandContext v.data v.caller x.payload).den0 T) :
    (Ty.result (.list v.event) x.rejection).den0 T → Prop
  | .inl (events, ()) =>
    decideFits S s x ctx (.inl (events, ())) ∧
      (Step.broken (rulesAt x.ensures (Step.afterCtx ctx (Step.reactAll s events).1.data)) = [] →
        finishFits S w (Step.applyEvents { state := s } events))
  | .inr r => decideFits S s x ctx (.inr r)

end

def CommandOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} (X : TermTable)
    (o : CommandOut L v lf rej) : Prop :=
  o.callerOk.Valid X ∧ (∀ p ∈ o.rules, p.2.Valid X) ∧ o.decided.ok.Valid X ∧ o.decided.rejection.Valid X ∧
    (∀ p ∈ o.decided.ensures, p.2.Valid X) ∧ o.decided.after.Valid X ∧ o.finish.Valid X

def CommandOut.Rel (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v)
    (s : State v) (i : Fin v.commands.length) {rej : Ty} (o : CommandOut L v lf rej) (r : Stepped v) : Prop :=
  if (X.den M o.callerOk.id).toBool then
    match brokenIn X M o.rules with
    | n :: ns => r = ⟨s, .halted (.invalid (.rules (n :: ns))), [], []⟩
    | [] =>
      if (X.den M o.decided.ok.id).toBool then
        match brokenIn X M o.decided.ensures with
        | n :: ns => r = ⟨s, .halted (.fault (.ensures (v.commands.get i).name (n :: ns))), [], []⟩
        | [] => Finished X M L lf o.finish s { state := { s with fresh := s.fresh + 1 } } r
      else r.state = { s with fresh := s.fresh + 1 } ∧
        ∃ j, r.outcome = .halted (.rejected ⟨(v.commands.get i).rejection, j⟩) ∧
        RelV (T := T) L _ (Ty.up _ ((v.commands.get i).structureFree).rejection j) (X.den M o.decided.rejection.id)
  else r = ⟨s, .halted (.invalid .callers), [], []⟩

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}
open TermTable

/-- A command step: the condition is exact for the step fitting where the caller may call, and where it holds the
terms read off are the step's (`CommandOut.Rel`) and an accepted command's queue is coded. -/
theorem encodeCommand_made [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    (i : Fin v.commands.length) {hx : v.commands.get i ∈ v.commands} {ce : CommandEnv L v (v.commands.get i)}
    {fin : ServiceCode L v} (hce : ce.Ok senv.tab) (hfin : fin.Ok senv.tab) {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b')
    {S : SymState L v} {sc : Tm (L.sort v.caller)} {si : Tm (L.sort (v.commands.get i).payload)} {st : Interning}
    (hs0 : senv.tab.Le st.tab) (hS : S.Valid st.tab) (hscv : sc.Valid st.tab) (hsiv : si.Valid st.tab) :
    Made st (encodeCommand L P live v lf senv (v.commands.get i) hx ce fin S sc si st) fun X r =>
      r.out.Valid X ∧ r.cond.Valid X ∧
      ∀ M, RuleV.fits L.count (v.commands.get i).validates → ((v.commands.get i).decide.toClosure.fits L.count).1 →
        RuleV.fits L.count (v.commands.get i).ensures → (v.apply.toClosure.fits L.count).1 →
        RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s : State v), Step.PendingInv P s → StateRel X M L lf S s → ∀ caller payload,
        RelV (T := T) L v.caller (Ty.up _ (v.commands.get i).caller_isStructureFree caller) (X.den M sc.id) →
        RelV (T := T) L (v.commands.get i).payload (Ty.up _ ((v.commands.get i).structureFree).payload payload)
          (X.den M si.id) →
        (∀ events, (v.commands.get i).decide.fn (Step.ctx s s.data caller payload, ()) = .inl (events, ()) →
          J (Step.applyEvents { state := { s with fresh := s.fresh + 1 } } events)) →
        let x := v.commands.get i
        let ctx := Step.ctx s s.data caller payload
        (X.Holds M r.cond ↔ (x.callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true →
          RuleV.appFits L.count x.validates payload ∧
          (Step.broken (rulesAt x.validates payload) = [] →
            x.decide.appFits L.count (ctx, ()) ∧
              decidedFits L.count L.written { s with fresh := s.fresh + 1 } x ctx (x.decide.fn (ctx, ()))))) ∧
        (X.Holds M r.cond → r.out.Rel X M L lf s i (step v s (.command i caller payload))) ∧
        (X.Holds M r.cond → ∀ a, Step.admit x.callers x.validates caller payload = none →
          Step.execCommand { state := s } x ctx = .ok (.accepted a) → QueueCoded L a) := by
  simp only [encodeCommand, encodeCommandWith]
  refine Made.bind' (encodeAdmit_made ((v.commands.get i).structureFree).payload
    (v.commands.get i).caller_isStructureFree (fun M => senv.ok.callerEq _ M) hce.1.1 hce.2.1 hce.2.2 hs0 hscv
    hsiv) fun ac st1 h1 hac => ?_
  obtain ⟨adm, c1⟩ := ac
  refine Made.bind' (encodeContext_made v.data_isStructureFree ((v.commands.get i).structureFree).payload
    (v.commands.get i).caller_isStructureFree ((v.commands.get i).structureFree).context (senv.commandContexts _ hx)
    (by simp [AllValid, hS.1.le h1, hscv.le h1, hsiv.le h1, hS.2.1.le h1, hS.2.2.1.le h1])) fun cx st2 h2 hcx => ?_
  have hcx2 := hcx _ (Le.refl _)
  refine Made.bind' (B.int_made 0) fun q st3 h3 hq => ?_
  have hq3 := hq _ (Le.refl _)
  refine Made.bind' (encodeDecide_made chk hshs hshp (v.commands.get i) hce.1 senv hfin.1 (senv.commandResults _ hx)
    (senv.afters _ hx) (by le_chain) (by le_chain) (hcx2.1.le h3) (hS.2.1.le (by le_chain)) (hS.1.le (by le_chain))
    (fun p hp => (hS.2.2.2.2.2 p hp).le (by le_chain)) (hS.2.2.2.1.le (by le_chain)) hq3.1) fun dd st4 h4 hdd => ?_
  obtain ⟨dc, cd⟩ := dd
  have hd4 := hdd _ (Le.refl _)
  refine Made.bind' (B.int_made 1) fun one st5 h5 hone => ?_
  refine Made.bind' (B.add_made (hS.2.2.1.le (by le_chain)) (hone _ (Le.refl _)).1) fun f1 st6 h6 hf1 => ?_
  have hf16 := hf1 _ (Le.refl _)
  refine Made.bind' (encodeFinish_made chk hshs hshp senv hfin.1 hfin.2.1 J hJl hJr (by le_chain)
    (by le_chain) (hS.2.1.le (by le_chain)) hf16.1 (hS.2.2.2.2.1.le (by le_chain)) (hd4.2.2.1.le (by le_chain)))
    fun fr st7 h7 hfr => ?_
  obtain ⟨fo, cf⟩ := fr
  have hfr7 := hfr _ (Le.refl _)
  refine Made.bind' (B.allT_made fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact (hd4.2.2.2.1 p hp).le (by le_chain)) fun al st8 h8 hal => ?_
  refine Made.bind' (B.and_made (hd4.1.le (by le_chain)) (hal _ (Le.refl _)).1) fun good st9 h9 hgood => ?_
  refine Made.bind' tt_made fun t st10 h10 ht => ?_
  refine Made.bind' (B.ite_made ((hgood _ (by le_chain)).1) (hfr7.2.1.le (by le_chain)) (ht _ (Le.refl _)).1)
    fun ie st11 h11 hie => ?_
  refine Made.bind' (B.andT_holds (hd4.2.2.2.2.1.le (by le_chain)) (hie _ (Le.refl _)).1) fun rest st12 h12 hrest => ?_
  have ha12 := hac st12.tab (by le_chain)
  refine Made.bind' (AdmitOut.gate_made ha12.1 ha12.2.1 ha12.2.2.1 (hrest _ (Le.refl _)).1) fun g st13 h13 hg =>
    Made.pure' fun X hX => ?_
  have x3 : st3.tab.Le X := by le_chain
  have haX := hac X (by le_chain)
  have hdX := hdd X (by le_chain)
  refine ⟨⟨haX.1, haX.2.1, hdX.1, hdX.2.1, hdX.2.2.2.1, hdX.2.2.1, (hfr X (by le_chain)).1⟩, (hg X hX).1,
    fun M hfV hfD hfE hfA hfI hcfx s hsinv hR caller payload hscR hsiR hJ => ?_⟩
  let s1 : State v := { s with fresh := s.fresh + 1 }
  have hinv1 : Step.PendingInv P s1 := hsinv.congr rfl
  have hok := haX.2.2.2.1 M caller hscR
  have hokH : X.Holds M adm.callerOk ↔ (v.commands.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true := by
    unfold Holds; rw [hok]; rfl
  have hrules := haX.2.2.2.2 M hfV payload hsiR
  have l3 : st.tab.Le st3.tab := h1.trans (h2.trans h3)
  have hctxR := (hcx st3.tab h3).2 M s caller payload (by rw [← den_le x3 M (hS.1.le l3).1]; exact hR.data)
    (by rw [← den_le x3 M (hS.2.1.le l3).1]; exact hR.now)
    (by rw [← den_le x3 M (hS.2.2.1.le l3).1]; exact hR.fresh)
    (by rw [← den_le x3 M (hscv.le l3).1]; exact hscR)
    (by rw [← den_le x3 M (hsiv.le l3).1]; exact hsiR)
  have hf1X : X.den M f1.id = .int (Int.ofNat s1.fresh) := by
    rw [(hf1 X (by le_chain)).2 M, hR.fresh, (hone X (by le_chain)).2 M]
    simp [Val.toInt, s1]
  have D := hdX.2.2.2.2.2 M hfD hfE hfA { state := s1 } _ hctxR f1 0 hR.now hR.data hR.machines hR.nextId
    ((hq X (by le_chain)).2 M) hf1X
  have F := fun events (hdv : (v.commands.get i).decide.fn ((Step.ctx s s.data caller payload), ()) = .inl (events, ()))
      (hacc : AccRel X M L lf { state := s1 } dc.after f1 0 (.ok (Step.applyEvents { state := s1 } events))) =>
    (hfr X (by le_chain)).2.2.2 M hfA hfI hcfx s { state := s1 } _ rfl hR.now hR.pending hacc
      (applyEvents_ok chk.sites chk.reach _ rfl hinv1 events).1 (applyEvents_ok chk.sites chk.reach _ rfl hinv1 events).2
      (hJ events hdv)
  have htX : X.Holds M t := holds_of_true (ht X (by le_chain)).2 M
  have hgoodH : X.Holds M good ↔ X.Holds M dc.ok ∧ brokenIn X M dc.ensures = [] := by
    have e3 : X.Holds M al ↔ brokenIn X M dc.ensures = [] := by
      rw [(hal X (by le_chain)).2 M, brokenIn_nil]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [← e3]
    simp only [Holds, (hgood X (by le_chain)).2 M, toBool_bool, Bool.and_eq_true]
  have hrestH : X.Holds M rest ↔ X.Holds M cd ∧ (X.Holds M good → X.Holds M cf) := by
    rw [(hrest X (by le_chain)).2 M, holds_ite ((hie X (by le_chain)).2 M)]
    simp only [htX, implies_true, and_true]
  have hgH := (hg X hX).2 M
  refine ⟨?_, fun hc => ?_, fun hc a hadm hex => ?_⟩
  · rw [hgH, hokH]
    refine imp_congr_right fun _ => ?_
    have hrestC : X.Holds M c1 → ((brokenIn X M adm.rules = [] → X.Holds M rest) ↔
        (Step.broken (rulesAt (v.commands.get i).validates payload) = [] →
          (v.commands.get i).decide.appFits L.count ((Step.ctx s s.data caller payload), ()) ∧ decidedFits L.count L.written s1 (v.commands.get i) (Step.ctx s s.data caller payload) ((v.commands.get i).decide.fn ((Step.ctx s s.data caller payload), ())))) :=
        fun hc1 => by
      rw [hrules.2 hc1]
      refine imp_congr_right fun _ => ?_
      rw [hrestH, D.1]
      have R := D.2
      have E := D.1
      revert R E
      cases hdv : (v.commands.get i).decide.fn ((Step.ctx s s.data caller payload), ()) with
      | inr qq =>
        match qq, hdv with
        | .inl (j, ()), _ =>
          intro R E
          simp only [decidedFits]
          refine ⟨fun h => h.1, fun h => ⟨h, fun hgd => ?_⟩⟩
          obtain ⟨hokf, -, -⟩ := R (E.2 h)
          have := (hgoodH.1 hgd).1
          simp [Holds, hokf] at this
        | .inr e, _ => exact e.elim
      | inl p =>
        obtain ⟨events, ⟨⟩⟩ := p
        intro R E
        simp only [decidedFits]
        have tail : (v.commands.get i).decide.appFits L.count ((Step.ctx s s.data caller payload), ()) ∧ decideFits L.count s1 (v.commands.get i) (Step.ctx s s.data caller payload) (.inl (events, ())) →
            ((X.Holds M good → X.Holds M cf) ↔
              (Step.broken (rulesAt (v.commands.get i).ensures (Step.afterCtx (Step.ctx s s.data caller payload) (Step.reactAll s1 events).1.data)) = [] →
                finishFits L.count L.written (Step.applyEvents { state := s1 } events))) := fun h => by
          obtain ⟨hokt, hbe, hacc, -⟩ := R (E.2 h)
          have hokH' : X.Holds M dc.ok := by simp [Holds, hokt]
          rw [hgoodH, hbe]
          simp only [hokH', true_and]
          exact imp_congr_right fun _ => (F events hdv hacc).1
        exact ⟨fun ⟨⟨p2, pd⟩, ht⟩ => ⟨p2, pd, (tail ⟨p2, pd⟩).1 ht⟩,
          fun ⟨p2, pd, pt⟩ => ⟨⟨p2, pd⟩, (tail ⟨p2, pd⟩).2 pt⟩⟩
    constructor
    · rintro ⟨hc1, hx⟩
      exact ⟨hrules.1.1 hc1, (hrestC hc1).1 hx⟩
    · rintro ⟨p1, px⟩
      have hc1 := hrules.1.2 p1
      exact ⟨hc1, (hrestC hc1).2 px⟩
  · simp only [CommandOut.Rel, step, Step.begin, Step.execCommand, Step.admit, Ty.eqWith_eq]
    cases hin : (v.commands.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller)
    case false => simp only [hok, hin, Val.toBool, Bool.false_eq_true, ite_false, Step.Begun.finish_done, Step.haltState]
    simp only [hok, hin, Val.toBool, ite_true]
    have hc' := hgH.1 hc (hokH.2 hin)
    have hbroken := hrules.2 hc'.1
    rw [hbroken]
    cases hb : Step.broken (rulesAt (v.commands.get i).validates payload) with
    | cons n ns => rfl
    | nil =>
      simp only
      obtain ⟨hcd, hct⟩ := hrestH.1 (hc'.2 (hbroken.trans hb))
      have R := D.2 hcd
      revert R
      cases hdec : (v.commands.get i).decide.fn (Step.ctx s s.data caller payload, ()) with
      | inr qq =>
        match qq, hdec with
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
        have hbe0 := hbe
        rw [happly]
        dsimp only at hr ⊢
        rw [hbe, ← hr]
        cases hbe' : Step.broken (rulesAt (v.commands.get i).ensures (Step.afterCtx (Step.ctx s s.data caller payload) dat1)) with
        | cons n ns => rfl
        | nil =>
          simp only
          have hcfH : X.Holds M cf := hct (hgoodH.2 ⟨by simp [Holds, hokt], by rw [hbe0, ← hr]; exact hbe'⟩)
          have Fin := (F events hdec hacc).2 hcfH
          rw [happly] at Fin
          exact Fin
  · simp only [Step.execCommand] at hex hadm
    have hin : (v.commands.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true := by
      cases h : (v.commands.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller)
      · rw [Step.admit, Ty.eqWith_eq, h] at hadm; cases hadm
      · rfl
    have hb : Step.broken (rulesAt (v.commands.get i).validates payload) = [] := by
      cases hbb : Step.broken (rulesAt (v.commands.get i).validates payload) with
      | nil => rfl
      | cons r rs => rw [Step.admit, Ty.eqWith_eq, hin, ite_eq_left rfl, hbb] at hadm; cases hadm
    have hc' := hgH.1 hc (hokH.2 hin)
    obtain ⟨hcd, -⟩ := hrestH.1 (hc'.2 ((hrules.2 hc'.1).trans hb))
    have R := D.2 hcd
    revert R hex
    cases hdec : (v.commands.get i).decide.fn (Step.ctx s s.data caller payload, ()) with
    | inr qq =>
      match qq, hdec with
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
