import Tazuna.Smt.Finish

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure CommandOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (rej : Ty) extends AdmitOut where
  decided : DecideOut L v lf rej
  finish : FinishOut L v lf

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
  o.toAdmitOut.Valid X ∧ o.decided.ok.Valid X ∧ o.decided.rejection.Valid X ∧
    (∀ p ∈ o.decided.ensures, p.2.Valid X) ∧ o.decided.after.Valid X ∧ o.finish.Valid X

theorem CommandOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} {o : CommandOut L v lf rej}
    {X X' : TermTable} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, fun p hp => (h.2.2.2.1 p hp).le hle, h.2.2.2.2.1.le hle,
    h.2.2.2.2.2.le hle⟩

/-- A command's out lines whose terms are in `u`: the plain record with one proof. -/
structure CommandIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (rej : Ty) (u : TermTable) where
  val : CommandOut L v lf rej
  valid : val.Valid u

section
variable (L : Layout) {P : List (AnySite T)}

/-- A command's step from `S`: its admission, decision and second half, and its condition. -/
def encodeCommand {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (i : Fin v.commands.length) {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (sc : TmIn t (L.sort v.caller)) (si : TmIn t (L.sort (v.commands.get i).payload)) :
    Grown t (fun u => CommandIn L v lf (v.commands.get i).rejection u × TmIn u .bool) :=
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hfin := senv.ok.code.1
  have hx := List.get_mem v.commands i
  have hce := (senv.ok.code.2.1 _ (PerItem.get_mem _ i)).1
  (B.grown _ (encodeAdmit_made (hit := senv.tys.commands _ hx) (eq := senv.callerEq (.inl (List.ne_nil_of_mem hx)))
    ((v.commands.get i).structureFree).payload (v.commands.get i).caller_isStructureFree
    (fun M => senv.ok.callerEq _ M) hce.1.1 hce.2.1 hce.2.2 h0 sc.valid si.valid)).bind fun h1 ac =>
  (B.grown _ (encodeContext_made v.data_isStructureFree ((v.commands.get i).structureFree).payload
    (v.commands.get i).caller_isStructureFree ((v.commands.get i).structureFree).context (senv.commandContexts _ hx)
    (data := S.val.data) (now := S.val.now) (fresh := S.val.fresh) (sc := sc.tm) (si := si.tm)
    fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact S.valid.1.le h1
      · exact sc.valid.le h1
      · exact si.valid.le h1
      · exact S.valid.2.1.le h1
      · exact S.valid.2.2.1.le h1)).bind fun h2 cx =>
  (G.int 0).bind fun h3 q =>
  have l3 := h1.trans (h2.trans h3)
  (B.grown _ (encodeDecide_made chk hshs hshp (v.commands.get i) hce.1 senv hfin.1 (senv.commandResults _ hx)
    (senv.afters _ hx) (h0.trans l3) (h0.trans l3) ((cx.holds _ h3).1) (S.valid.2.1.le l3) (S.valid.1.le l3)
    (fun p hp => (S.valid.2.2.2.2.2 p hp).le l3) (S.valid.2.2.2.1.le l3) q.valid)).bind fun h4 dd =>
  have hd := dd.holds _ (.refl _)
  (G.int 1).bind fun h5 one =>
  (G.add ⟨S.val.fresh.id, S.valid.2.2.1.le (l3.trans (h4.trans h5))⟩ one).bind fun h6 f1 =>
  have l6 := l3.trans (h4.trans (h5.trans h6))
  (B.grown _ (encodeFinish_made (live := live) chk hshs hshp senv hfin.1 hfin.2.1 J hJl hJr (h0.trans l6)
    (h0.trans l6) (S.valid.2.1.le l6) f1.valid (S.valid.2.2.2.2.1.le l6)
    (hd.2.2.1.le (h5.trans h6)))).bind fun h7 fr =>
  have l47 := h5.trans (h6.trans h7)
  (G.allT (dd.val.1.ensures.map (·.2)) fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact (hd.2.2.2.1 p hp).le l47).bind fun h8 al =>
  (G.and ⟨dd.val.1.ok.id, hd.1.le (l47.trans h8)⟩ al).bind fun h9 good =>
  (G.lit true).bind fun h10 tt =>
  have hfr := fr.holds _ (h8.trans (h9.trans h10))
  (G.ite (good.lift h10) ⟨fr.val.cond.id, hfr.2.1⟩ tt).bind fun h11 ie =>
  (G.andT ⟨dd.val.2.id, hd.2.2.2.2.1.le (l47.trans (h8.trans (h9.trans (h10.trans h11))))⟩ ie).bind fun h12 rest =>
  have l412 := l47.trans (h8.trans (h9.trans (h10.trans (h11.trans h12))))
  have ha := ac.holds _ (h2.trans (h3.trans (h4.trans l412)))
  (B.grown _ (AdmitOut.gate_made ha.1 ha.2.1 (ha.2.2.1) rest.valid)).bind fun h13 g =>
  have hfr13 := fr.holds _ (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans h13)))))
  have ha13 := ac.holds _ (h2.trans (h3.trans (h4.trans (l412.trans h13))))
  have hd13 := dd.holds _ (l412.trans h13)
  .pure (⟨⟨ac.val.1, dd.val.1, fr.val.out⟩, ⟨ha13.1, ha13.2.1⟩, hd13.1, hd13.2.1, hd13.2.2.2.1, hd13.2.2.1,
    hfr13.1⟩, ⟨g.val.id, (g.holds _ (.refl _)).1⟩)

end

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
theorem encodeCommand_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (i : Fin v.commands.length) {live : Option (List SiteId)} (J : Step.Acc v → Prop)
    (hJl : ∀ b, J b → ∀ o ∈ b.own, ∀ l, live = some l → o.1.site ∈ l)
    (hJr : ∀ b o b', J b → o ∈ b.own → Step.runOwn b o = .ok b' → J b') {t : TermTable} (h0 : senv.tab.Le t)
    (S : StateIn L v t) (sc : TmIn t (L.sort v.caller)) (si : TmIn t (L.sort (v.commands.get i).payload)) :
    (encodeCommand L chk senv i J hJl hJr h0 S sc si).Keeps fun X r =>
      ∀ M, RuleV.fits L.count (v.commands.get i).validates → ((v.commands.get i).decide.toClosure.fits L.count).1 →
        RuleV.fits L.count (v.commands.get i).ensures → (v.apply.toClosure.fits L.count).1 →
        RuleV.fits L.count v.invariants → SitesFit L P v →
      ∀ (s : State v), Step.PendingInv P s → StateRel X M L lf S.val s → ∀ caller payload,
        RelV (T := T) L v.caller (Ty.up _ (v.commands.get i).caller_isStructureFree caller) (X.den M sc.id) →
        RelV (T := T) L (v.commands.get i).payload (Ty.up _ ((v.commands.get i).structureFree).payload payload)
          (X.den M si.id) →
        (∀ events, (v.commands.get i).decide.fn (Step.ctx s s.data caller payload, ()) = .inl (events, ()) →
          J (Step.applyEvents { state := { s with fresh := s.fresh + 1 } } events)) →
        let x := v.commands.get i
        let ctx := Step.ctx s s.data caller payload
        (X.Holds M r.2.tm ↔ (x.callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true →
          RuleV.appFits L.count x.validates payload ∧
          (Step.broken (rulesAt x.validates payload) = [] →
            x.decide.appFits L.count (ctx, ()) ∧
              decidedFits L.count L.written { s with fresh := s.fresh + 1 } x ctx (x.decide.fn (ctx, ()))))) ∧
        (X.Holds M r.2.tm → r.1.val.Rel X M L lf s i (step v s (.command i caller payload))) ∧
        (X.Holds M r.2.tm → ∀ a, Step.admit x.callers x.validates caller payload = none →
          Step.execCommand { state := s } x ctx = .ok (.accepted a) → QueueCoded L a) := by
  unfold encodeCommand
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 ac hac => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t2} h2 cx hcx => ?_
  refine Grown.Keeps.bind (G.int_keeps _) fun {t3} h3 q hq => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t4} h4 dd hdd => ?_
  refine Grown.Keeps.bind (G.int_keeps _) fun {t5} h5 one hone => ?_
  refine Grown.Keeps.bind (G.add_keeps _ _) fun {t6} h6 f1 hf1 => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t7} h7 fr hfr => ?_
  refine Grown.Keeps.bind (G.allT_holds _ _) fun {t8} h8 al hal => ?_
  refine Grown.Keeps.bind (G.and_holds _ _) fun {t9} h9 good hgood => ?_
  refine Grown.Keeps.bind (G.lit_holds _) fun {t10} h10 tt htt => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      if (X.den M good.id).toBool then X.den M fr.val.cond.id else X.den M tt.id)
    (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t11} h11 ie hie => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t12} h12 rest hrest => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t13} h13 g hg => fun X hX => ?_
  dsimp only [Grown.pure]
  obtain ⟨⟨adm, c1⟩, ach⟩ := ac
  obtain ⟨⟨dc, cd⟩, ddh⟩ := dd
  obtain ⟨⟨fo, cf⟩, frh⟩ := fr
  intro M hfV hfD hfE hfA hfI hcfx s hsinv hR caller payload hscR hsiR hJ
  simp only [TmIn.tm_mk]
  have x3 : t3.Le X := by le_chain
  have haX := hac X (by le_chain)
  have hdX := hdd X (by le_chain)
  let s1 : State v := { s with fresh := s.fresh + 1 }
  have hinv1 : Step.PendingInv P s1 := hsinv.congr rfl
  have hok := haX.2.2.2.1 M caller hscR
  have hokH : X.Holds M adm.callerOk ↔ (v.commands.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true := by
    unfold Holds; rw [hok]; rfl
  have hrules := haX.2.2.2.2 M hfV payload hsiR
  have l3 : t.Le t3 := h1.trans (h2.trans h3)
  have hctxR := (hcx t3 h3).2 M s caller payload (by rw [← den_le x3 M (S.valid.1.le l3).1]; exact hR.data)
    (by rw [← den_le x3 M (S.valid.2.1.le l3).1]; exact hR.now)
    (by rw [← den_le x3 M (S.valid.2.2.1.le l3).1]; exact hR.fresh)
    (by rw [← den_le x3 M (show sc.tm.id < t3.size from (sc.valid.le l3).1)]; exact hscR)
    (by rw [← den_le x3 M (show si.tm.id < t3.size from (si.valid.le l3).1)]; exact hsiR)
  have hf1X : X.den M f1.id = .int (Int.ofNat s1.fresh) := by
    rw [hf1 X (by le_chain) M]
    dsimp only
    rw [hR.fresh, hone X (by le_chain) M]
    simp [Val.toInt, s1]
  have D := hdX.2.2.2.2.2 M hfD hfE hfA { state := s1 } _ hctxR f1.tm 0 hR.now hR.data hR.machines hR.nextId
    (hq X (by le_chain) M) hf1X
  have F := fun events (hdv : (v.commands.get i).decide.fn ((Step.ctx s s.data caller payload), ()) = .inl (events, ()))
      (hacc : AccRel X M L lf { state := s1 } dc.after f1.tm 0 (.ok (Step.applyEvents { state := s1 } events))) =>
    (hfr X (by le_chain)).2.2.2 M hfA hfI hcfx s { state := s1 } _ rfl hR.now hR.pending hacc
      (applyEvents_ok chk.sites chk.reach _ rfl hinv1 events).1 (applyEvents_ok chk.sites chk.reach _ rfl hinv1 events).2
      (hJ events hdv)
  have htX : X.Holds M tt.tm := (htt X (by le_chain) M).2 rfl
  have hgoodH : X.Holds M good.tm ↔ X.Holds M dc.ok ∧ brokenIn X M dc.ensures = [] := by
    rw [hgood X (by le_chain) M, TmIn.tm_mk, hal X (by le_chain) M, brokenIn_nil, List.forall_mem_map]
  have hrestH : X.Holds M rest.tm ↔ X.Holds M cd ∧ (X.Holds M good.tm → X.Holds M cf) := by
    rw [hrest X (by le_chain) M, TmIn.tm_mk,
      holds_ite (r := ie.tm) (c := good.tm) (a := cf) (b := tt.tm) (hie X (by le_chain) M)]
    simp only [htX, implies_true, and_true]
  have hgH := (hg X hX).2 M
  refine ⟨?_, fun hc => ?_, fun hc a hadm hex => ?_⟩
  · rw [hgH, hokH]
    refine imp_congr_right fun _ => ?_
    have hrestC : X.Holds M c1 → ((brokenIn X M adm.rules = [] → X.Holds M rest.tm) ↔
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
            ((X.Holds M good.tm → X.Holds M cf) ↔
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
