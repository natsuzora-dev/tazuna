import Tazuna.Smt.Decide
import Tazuna.Smt.Query
import Tazuna.Semantics.Settle

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure OwnCommandOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (rej : Ty) extends AdmitOut where
  decided : DecideOut L v lf rej
  responded : EventsOut L v lf

def OwnCommandOut.done {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} (o : OwnCommandOut L v lf rej) : EventsOut L v lf :=
  { o.responded with news := o.decided.after.news ++ o.responded.news, owns := o.decided.after.owns ++ o.responded.owns,
                     events := o.decided.after.events ++ o.responded.events }

structure OwnQueryOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) extends AdmitOut where
  responded : EventsOut L v lf

section
variable (L : Layout) {P : List (AnySite T)}

def encodeOwnCommand (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands) (cc : CommandCode L x) (N : Found L Ty.nil)
    (R : Found L (Ty.result Ty.nil x.rejection)) {Γ : List Ty}
    (d : SiteDef T L Γ [Ty.result Ty.nil x.rejection] (.list v.event)) (σ : Codes L Γ)
    (apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data)
    (data : Tm (L.sort v.data)) (now : Tm .int) (fresh n q : Tm .int) (payload : Tm (L.sort x.payload))
    (xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines) : B (OwnCommandOut L v lf x.rejection × Tm .bool) := do
  let (a, c1) ← encodeOwnAdmit L (senv.tys.ownCommands x hx) cc.validates payload
  let cx ← encodeOwnContext L (senv.ownCommandContexts x hx) data now fresh payload
  let (dc, cd) ← encodeDecide L v lf senv x cc (senv.ownCommandResults x hx) (senv.ownAfters x hx) apply cx now data xs n q
  let okNil : Tm (.dt R.d) ← B.ctor R.d 0 [⟨_, ← B.ctor N.d 0 []⟩]
  let err : Tm (.dt R.d) ← B.ctor R.d 1 [⟨_, dc.rejection⟩]
  let ac := Code.ofSorted (Ty.result Ty.nil x.rejection) (R.term (← B.ite dc.ok okNil err))
  let (evs, c5, c6) ← encodeOnResponse L senv.events d σ ac
  let (o2, c7) ← encodeEvents L v lf senv apply now evs dc.after.data dc.after.tables dc.after.nextId
    dc.after.queued
  let bad ← B.and dc.ok (← B.not (← B.allT (dc.ensures.map (·.2))))
  pure (⟨a, dc, o2⟩,
    ← a.gate c1 (← B.andT cd (← B.ite bad (← tt) (← B.andT c5 (← B.andT c6 c7)))))

def encodeOwnQuery (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf)
    (x : OwnQueryV T v.data) (hx : x ∈ v.ownQueries) (qc : QueryCode L x) {Γ : List Ty}
    (d : SiteDef T L Γ [x.result] (.list v.event))
    (σ : Codes L Γ) (apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data)
    (data : Tm (L.sort v.data)) (now : Tm .int) (n q : Tm .int) (payload : Tm (L.sort x.payload))
    (xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines) : B (OwnQueryOut L v lf × Tm .bool) := do
  let (a, c1) ← encodeOwnAdmit L (senv.tys.ownQueries x hx).1 qc.validates payload
  let (out, c2) ← qc.resolve.callOpen (← encodeOwnQueryContext L (senv.ownQueryContexts x hx) data now payload, ())
  let (evs, c3, c4) ← encodeOnResponse L senv.events d σ out
  let (o, c5) ← encodeEvents L v lf senv apply now evs data xs n q
  pure (⟨a, o⟩, ← a.gate c1 (← B.andT c2 (← B.andT c3 (← B.andT c4 c5))))

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem up_nil (h : Ty.nil.isStructureFree T = true) :
    Ty.up (T := T) Ty.nil h (.inl () : Ty.nil.den0 T) =
      Adt.ofAlts (D := Dsl.val T) (i := 0) (args := []) (Alts.inj (T := T) ⟨0, by simp⟩ ()) := by
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1

theorem up_okNil {j : Ty} (h : (Ty.result Ty.nil j).isStructureFree T = true) :
    Ty.up (T := T) _ h (Step.okNil : (Ty.result Ty.nil j).den0 T) =
      Adt.ofAlts (D := Dsl.val T) (i := 1) (args := [Ty.nil, j])
        (Alts.inj (T := T) ⟨0, by simp⟩ (Ty.up Ty.nil (by simp [Ty.nil, Alt.tys]) (.inl ()), ())) := by
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp [Ty.instFields, Ty.inst, Ty.nil]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  exact congrArg _ (Ty.up_tuple _ _ _ (by simp [Ty.inst, Ty.nil, Alt.tys]) (by simp [Ty.instFields]) _)

theorem up_err {j : Ty} (h : (Ty.result Ty.nil j).isStructureFree T = true) (hj : j.isStructureFree T = true) (y : j.den0 T) :
    Ty.up (T := T) _ h (.inr (.inl (y, ())) : (Ty.result Ty.nil j).den0 T) =
      Adt.ofAlts (D := Dsl.val T) (i := 1) (args := [Ty.nil, j]) (Alts.inj (T := T) ⟨1, by simp⟩ (Ty.up j hj y, ())) := by
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inr ⟨"Ok", [⟨none, Ty.nil⟩]⟩ [⟨"Error", [⟨none, j⟩]⟩] _ (by simp [hj]) _).trans ?_
  show Sum.inr _ = Sum.inr _
  refine congrArg Sum.inr ((Ty.upAlts_inl ⟨"Error", [⟨none, j⟩]⟩ [] _ (by simp [hj]) _).trans ?_)
  show Sum.inl _ = Sum.inl _
  exact congrArg _ (Ty.up_tuple _ _ _ hj rfl _)

def onResponseFits {t : Ty} (S : Ty → Nat) (s : State v) (oa : Fun T (Ty.fn [t] (.list v.event)))
    (ans : t.den0 T) : Prop :=
  (oa.fits S).1 ∧ oa.appFits S ⟨ans, ()⟩ ∧ eventsFit S s (oa.fn ⟨ans, ()⟩)

def ownDecidedFits (S : Ty → Nat) (s : State v) (x : OwnCommandV T v.data v.event)
    (ctx : (Ty.ownCommandContext v.data x.payload).den0 T) (oa : Fun T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) :
    (Ty.result (.list v.event) x.rejection).den0 T → Prop
  | .inl (events, ()) =>
    decideFits S s x ctx (.inl (events, ())) ∧
      (Step.broken (rulesAt x.ensures (Step.afterCtx ctx (Step.reactAll s events).1.data)) = [] →
        onResponseFits S (Step.reactAll s events).1 oa Step.okNil)
  | .inr (.inl (j, ())) => onResponseFits S s oa (.inr (.inl (j, ())))
  | .inr (.inr e) => e.elim

open TermTable in
/-- An own command: its callers' check holds; the condition is exact for its validations and, where none is broken,
for its decision and what follows it; where it holds, a broken validation or `ensures` rule is the command's fault and
otherwise the outputs are those of the decision's events and then its `on_response` events. -/
theorem encodeOwnCommand_made [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands) {cc : CommandCode L x} {X0 : TermTable}
    (hcc : cc.Ok X0) (N : Found L Ty.nil) (R : Found L (Ty.result Ty.nil x.rejection))
    {Γ : List Ty} (site : StructureFreeSite T Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)))
    {d : SiteDef T L Γ [Ty.result Ty.nil x.rejection] (.list v.event)} (hd : d.Ok X0 site) {σ : Codes L Γ}
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} (hap : apply.Ok X0 v.apply.toClosure)
    {data : Tm (L.sort v.data)} {now fresh n q : Tm .int}
    {si : Tm (L.sort x.payload)} {xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines} {st : Interning}
    (h0 : X0.Le st.tab) (hs0 : senv.tab.Le st.tab) (hσ : Codes.Valid st.tab Γ σ) (hdv : data.Valid st.tab)
    (hnv : now.Valid st.tab) (hfv : fresh.Valid st.tab) (hn : n.Valid st.tab) (hq : q.Valid st.tab)
    (hsi : si.Valid st.tab) (hxs : ∀ p ∈ xs.toSigma, p.2.Valid st.tab) :
    Made st (encodeOwnCommand L v lf senv x hx cc N R d σ apply data now fresh n q si xs st) fun X r =>
      r.1.callerOk.Valid X ∧ (∀ p ∈ r.1.rules, p.2.Valid X) ∧ r.1.decided.ok.Valid X ∧
      (∀ p ∈ r.1.decided.ensures, p.2.Valid X) ∧ r.1.done.Valid X ∧ r.2.Valid X ∧
      ∀ M, RuleV.fits L.count x.validates → (x.decide.toClosure.fits L.count).1 → RuleV.fits L.count x.ensures →
        (v.apply.toClosure.fits L.count).1 → ∀ (a : Step.Acc v) payload env, Rels (T := T) M L st.tab Γ (Ty.up _ site.hΓ env) σ →
        ∀ (f1 : Tm .int) (q0 : Nat),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M data.id) →
        X.den M now.id = .int a.state.now → X.den M fresh.id = .int (Int.ofNat a.state.fresh) →
        X.den M n.id = .int (Int.ofNat a.state.nextId) → X.den M q.id = .int q0 →
        MachinesRel X M L v.machines xs a.state.machines →
        RelV (T := T) L x.payload (Ty.up _ x.structureFree.payload payload) (X.den M si.id) →
        X.den M f1.id = .int (Int.ofNat (a.state.fresh + 1)) →
        X.den M r.1.callerOk.id = .bool true ∧
        (X.Holds M r.2 ↔ RuleV.appFits L.count x.validates payload ∧
          (Step.broken (rulesAt x.validates payload) = [] →
            x.decide.appFits L.count (Step.ownCtx a.state a.state.data payload, ()) ∧
              ownDecidedFits L.count { a.state with fresh := a.state.fresh + 1 } x
                (Step.ownCtx a.state a.state.data payload) (site.fn env)
                (x.decide.fn (Step.ownCtx a.state a.state.data payload, ())))) ∧
        (X.Holds M r.2 →
          match brokenIn X M r.1.rules with
          | n :: ns => Step.runCommand a x payload (site.fn env) = .error (.invalidOwnRequest x.name (n :: ns))
          | [] =>
            match (X.den M r.1.decided.ok.id).toBool, brokenIn X M r.1.decided.ensures with
            | true, n :: ns => Step.runCommand a x payload (site.fn env) = .error (.ensures x.name (n :: ns))
            | _, _ => AccRel X M L lf a r.1.done f1 q0 (Step.runCommand a x payload (site.fn env))) := by
  simp only [encodeOwnCommand]
  refine Made.bind' (encodeOwnAdmit_made x.structureFree.payload hcc.1 h0 hsi) fun ac st1 h1 hac => ?_
  obtain ⟨adm, c1⟩ := ac
  refine Made.bind' (encodeOwnContext_made v.data_isStructureFree x.structureFree.payload x.structureFree.context
    (senv.ownCommandContexts x hx) (by simp [AllValid, hdv.le h1, hsi.le h1, hnv.le h1, hfv.le h1]))
    fun cx st2 h2 hcx => ?_
  have hcx2 := hcx _ (Le.refl _)
  have l02 := h1.trans h2
  refine Made.bind' (encodeDecide_made chk hshs hshp x hcc senv hap (senv.ownCommandResults x hx)
    (senv.ownAfters x hx) (h0.trans l02) (hs0.trans l02) hcx2.1 (hnv.le l02) (hdv.le l02)
    (fun p hp => (hxs p hp).le l02) (hn.le l02) (hq.le l02)) fun dd st3 h3 hdd => ?_
  obtain ⟨dc, cd⟩ := dd
  have hd3 := hdd _ (Le.refl _)
  refine Made.bind' (Made.and (B.ctor_made (by simp [AllValid])) (found_ctor_made (T := T) N ⟨0, by simp⟩ (fs := [])
    (by simp [AllValid]))) fun cn st4 h4 hcn => ?_
  have hcn4 := (hcn _ (Le.refl _)).1
  refine Made.bind' (Made.and (B.ctor_made (args := [⟨_, cn⟩]) (by simp [AllValid, hcn4.1]))
    (found_ctor_made (T := T) R ⟨0, by simp⟩ (fs := [⟨_, cn⟩]) (by simp [AllValid, hcn4.1]))) fun okc st5 h5 hok5 => ?_
  have hd5 := hd3.2.1.le (h4.trans h5)
  refine Made.bind' (Made.and (B.ctor_made (args := [⟨_, dc.rejection⟩]) (by simp [AllValid, hd5]))
    (found_ctor_made (T := T) R ⟨1, by simp⟩ (fs := [⟨_, dc.rejection⟩]) (by simp [AllValid, hd5]))) fun erc st6 h6 her6 => ?_
  have l36 := h4.trans (h5.trans h6)
  refine Made.bind' (B.ite_made (hd3.1.le l36) (hok5 _ h6).1.1 (her6 _ (Le.refl _)).1.1) fun ite st7 h7 hite => ?_
  have hrn : (Ty.result Ty.nil x.rejection).isStructureFree T = true := by
    simp [Ty.result, Ty.nil, x.structureFree.rejection]
  have hite7 := hite _ (Le.refl _)
  have l07 := l02.trans (h3.trans (l36.trans h7))
  refine Made.bind' (encodeOnResponse_made senv.events site hd v.event_isStructureFree hrn (h0.trans l07) (hσ.le l07)
    (Code.Valid.ofSorted rfl (hite7.1.cast _))) fun E st8 h8 hE => ?_
  obtain ⟨evS, c5, c6⟩ := E
  have hE8 := hE _ (Le.refl _)
  have l38 := l36.trans (h7.trans h8)
  have hA8 := hd3.2.2.1.le l38
  refine Made.bind' (Made.and (encodeEvents_made chk hshs hshp senv hap evS (h0.trans (l02.trans (h3.trans l38)))
    (hs0.trans (l02.trans (h3.trans l38))) hE8.1 (hnv.le (l02.trans (h3.trans l38))) hA8.1 hA8.2.1 hA8.2.2.1
    hA8.2.2.2.2.2.1)
    (loop_acc chk hshs hshp senv hap evS (h0.trans (l02.trans (h3.trans l38)))
    (hs0.trans (l02.trans (h3.trans l38))) hE8.1 (hnv.le (l02.trans (h3.trans l38))) hA8.1 hA8.2.1 hA8.2.2.1
    hA8.2.2.2.2.2.1)) fun oc st9 h9 hoc9 => ?_
  obtain ⟨o2, c7⟩ := oc
  have ho9 := (hoc9 _ (Le.refl _)).1
  have l39 := l38.trans h9
  refine Made.bind' (B.allT_made fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact (hd3.2.2.2.1 p hp).le l39) fun al st10 h10 hal => ?_
  refine Made.bind' (B.not_made (hal _ (Le.refl _)).1) fun nal st11 h11 hnal => ?_
  refine Made.bind' (B.and_made (hd3.1.le (l39.trans (h10.trans h11))) (hnal _ (Le.refl _)).1)
    fun bad st12 h12 hbad => ?_
  refine Made.bind' tt_made fun t st13 h13 ht => ?_
  have l813 := h9.trans (h10.trans (h11.trans (h12.trans h13)))
  refine Made.bind' (B.andT_holds (hE8.2.2.1.le l813) (ho9.2.2.1.le (h10.trans (h11.trans (h12.trans h13)))))
    fun a67 st14 h14 ha67 => ?_
  refine Made.bind' (B.andT_holds (hE8.2.1.le (l813.trans h14)) (ha67 _ (Le.refl _)).1) fun a5 st15 h15 ha5 => ?_
  refine Made.bind' (B.ite_made ((hbad _ (h13.trans (h14.trans h15))).1) ((ht _ (h14.trans h15)).1)
    (ha5 _ (Le.refl _)).1) fun i5 st16 h16 hi5 => ?_
  refine Made.bind' (B.andT_holds (hd3.2.2.2.2.1.le (l39.trans (h10.trans (h11.trans (h12.trans (h13.trans
    (h14.trans (h15.trans h16)))))))) (hi5 _ (Le.refl _)).1) fun rest st17 h17 hrest => ?_
  have l117 := h2.trans (h3.trans (l36.trans (h7.trans (h8.trans (l813.trans (h14.trans (h15.trans (h16.trans h17))))))))
  have ha17 := hac _ l117
  refine Made.bind' (AdmitOut.gate_made ha17.1 ha17.2.1 ha17.2.2.1 (hrest _ (Le.refl _)).1) fun g st18 h18 hg =>
    Made.pure' fun X hX => ?_
  have x17 := h18.trans hX
  have x16 := h17.trans x17
  have x15 := h16.trans x16
  have x14 := h15.trans x15
  have x13 := h14.trans x14
  have x12 := h13.trans x13
  have x11 := h12.trans x12
  have x10 := h11.trans x11
  have x9 := h10.trans x10
  have x8 := h9.trans x9
  have x7 := h8.trans x8
  have x6 := h7.trans x7
  have x5 := h6.trans x6
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  have x1 := h2.trans x2
  have haX := hac X x1
  have hdX := hdd X x3
  have hoX := (hoc9 X x9).1
  have hAX := hdX.2.2.1
  have hOX := hoX.2.1
  refine ⟨haX.1, haX.2.1, hdX.1, hdX.2.2.2.1, ⟨hOX.1, hOX.2.1, hOX.2.2.1,
    slotsValid_append_map hAX.2.2.2.1 hOX.2.2.2.1, slotsValid_append_map hAX.2.2.2.2.1 hOX.2.2.2.2.1,
    hOX.2.2.2.2.2.1, slotsValid_append.2 ⟨hAX.2.2.2.2.2.2, hOX.2.2.2.2.2.2⟩⟩, (hg X hX).1,
    fun M hfV hfD hfE hfA a payload env hσR f1 q0 hdata hnow hfresh hn0 hq0 hms hpay hf1 => ?_⟩
  have hok := haX.2.2.2.1 M
  have hrules := haX.2.2.2.2 M hfV payload hpay
  have hctxR := hcx2.2 M a.state payload (by rw [← den_le x2 M (hdv.le l02).1]; exact hdata)
    (by rw [← den_le x2 M (hnv.le l02).1]; exact hnow) (by rw [← den_le x2 M (hfv.le l02).1]; exact hfresh)
    (by rw [← den_le x2 M (hsi.le l02).1]; exact hpay)
  let a1 : Step.Acc v := { a with state := { a.state with fresh := a.state.fresh + 1 } }
  have D := hdX.2.2.2.2.2 M hfD hfE hfA a1 _ hctxR f1 q0 hnow hdata hms hn0 hq0 hf1
  have htX : X.Holds M t := by simp [Holds, (ht X x13).2 M, Val.toBool]
  have hokH : X.Holds M adm.callerOk := by simp [Holds, hok, Val.toBool]
  have hbadH : X.Holds M bad ↔ X.Holds M dc.ok ∧ brokenIn X M dc.ensures ≠ [] := by
    have e3 : X.Holds M al ↔ brokenIn X M dc.ensures = [] := by
      rw [(hal X x10).2 M, brokenIn_nil]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [ne_eq, ← e3]
    simp only [Holds, (hbad X x12).2 M, (hnal X x11).2 M, toBool_bool, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_eq_true]
  have hrestH : X.Holds M rest ↔ X.Holds M cd ∧
      (¬ X.Holds M bad → X.Holds M c5 ∧ X.Holds M c6 ∧ X.Holds M c7) := by
    rw [(hrest X x17).2 M, holds_ite ((hi5 X x16).2 M), (ha5 X x15).2 M, (ha67 X x14).2 M]
    simp only [htX, implies_true, true_and]
  have l7 := hd3.1.le (l36.trans h7)
  have hite' : ∀ M', st7.tab.den M' (R.term ite).id =
      if (st7.tab.den M' dc.ok.id).toBool then st7.tab.den M' okc.id else st7.tab.den M' erc.id := hite7.2
  have hacA : X.den M dc.ok.id = .bool true → Smt.Rel (T := T) M L st7.tab _ (Ty.up _ hrn Step.okNil)
      (Code.ofSorted (Ty.result Ty.nil x.rejection) (R.term ite)) := fun hokt => by
    refine (rel_ofSorted _).2 ⟨hite7.1.cast _, ?_⟩
    rw [hite', ← den_le x7 M l7.1, hokt, toBool_bool]
    simp only [↓reduceIte]
    have hnil := (hcn _ (h5.trans (h6.trans h7))).2.2 M () (by trivial)
    rw [← up_nil (by simp [Ty.nil, Alt.tys])] at hnil
    erw [up_okNil hrn]
    exact (hok5 _ (h6.trans h7)).2.2 M (Ty.up Ty.nil (by simp [Ty.nil, Alt.tys]) (.inl ()), ()) ⟨_, _, rfl, hnil, rfl⟩
  have hacR : ∀ j, RelV (T := T) L x.rejection (Ty.up _ x.structureFree.rejection j) (X.den M dc.rejection.id) →
      X.den M dc.ok.id = .bool false → Smt.Rel (T := T) M L st7.tab _ (Ty.up _ hrn (.inr (.inl (j, ()))))
        (Code.ofSorted (Ty.result Ty.nil x.rejection) (R.term ite)) := fun j hrj hokf => by
    refine (rel_ofSorted _).2 ⟨hite7.1.cast _, ?_⟩
    rw [hite', ← den_le x7 M l7.1, hokf, toBool_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    erw [den_le x7 M (hd5.le (h6.trans h7)).1] at hrj
    erw [up_err hrn x.structureFree.rejection j]
    exact (her6 _ h7).2.2 M (Ty.up _ x.structureFree.rejection j, ()) ⟨_, _, rfl, hrj, rfl⟩
  have OA := fun ans hac => (hE X x8).2.2.2 M env ans (hσR.le l07) hac
  have etail : ∀ (s : State v) ans, Smt.Rel (T := T) M L st7.tab _ (Ty.up _ hrn ans)
      (Code.ofSorted (Ty.result Ty.nil x.rejection) (R.term ite)) → X.den M now.id = .int s.now →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (X.den M dc.after.data.id) →
      MachinesRel X M L v.machines dc.after.tables s.machines →
      (X.Holds M c5 ∧ X.Holds M c6 ∧ X.Holds M c7 ↔ onResponseFits L.count s (site.fn env) ans) :=
    fun s ans hac hnw hr hm => by
      have O := OA ans hac
      unfold onResponseFits
      constructor
      · rintro ⟨hc5, hc6, hc7⟩
        obtain ⟨sv, hS, hh⟩ := O.2.2 hc5 hc6
        exact ⟨O.1.1 hc5, (O.2.1 hc5).1 hc6, (hoX.2.2.2 M hfA sv hS _ hh s hnw hr hm).1.1 hc7⟩
      · rintro ⟨p5, p6, p7⟩
        have hc5 := O.1.2 p5
        have hc6 := (O.2.1 hc5).2 p6
        obtain ⟨sv, hS, hh⟩ := O.2.2 hc5 hc6
        exact ⟨hc5, hc6, (hoX.2.2.2 M hfA sv hS _ hh s hnw hr hm).1.2 p7⟩
  have erel : ∀ (a2 : Step.Acc v) (q1 : Nat) ans, Smt.Rel (T := T) M L st7.tab _ (Ty.up _ hrn ans)
      (Code.ofSorted (Ty.result Ty.nil x.rejection) (R.term ite)) → X.den M now.id = .int a2.state.now →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a2.state.data) (X.den M dc.after.data.id) →
      MachinesRel X M L v.machines dc.after.tables a2.state.machines →
      X.den M f1.id = .int (Int.ofNat a2.state.fresh) →
      X.den M dc.after.nextId.id = .int (Int.ofNat a2.state.nextId) → X.den M dc.after.queued.id = .int q1 →
      X.Holds M c5 ∧ X.Holds M c6 ∧ X.Holds M c7 →
      AccRel X M L lf a2 o2 f1 q1 (.ok (Step.applyEvents a2 ((site.fn env).fn ⟨ans, ()⟩))) :=
    fun a2 q1 ans hac hnw hr hm hf hn2 hq2 ⟨hc5, hc6, hc7⟩ => by
      obtain ⟨sv, hS, hh⟩ := (OA ans hac).2.2 hc5 hc6
      exact (hoc9 X x9).2 M hfA a2 sv hS _ hh hnw hr hm f1 q1 hn2 hq2 hf hc7
  have hgH := (hg X hX).2 M
  refine ⟨hok, ?_, fun hc => ?_⟩
  · rw [hgH]
    simp only [hokH, true_implies]
    have hrestC : X.Holds M c1 → ((brokenIn X M adm.rules = [] → X.Holds M rest) ↔
        (Step.broken (rulesAt x.validates payload) = [] →
          x.decide.appFits L.count (Step.ownCtx a.state a.state.data payload, ()) ∧
            ownDecidedFits L.count a1.state x (Step.ownCtx a.state a.state.data payload) (site.fn env)
              (x.decide.fn (Step.ownCtx a.state a.state.data payload, ())))) := fun hc1 => by
      rw [hrules.2 hc1]
      refine imp_congr_right fun _ => ?_
      rw [hrestH, D.1]
      have R := D.2
      have E := D.1
      revert R E
      cases hdv : x.decide.fn (Step.ownCtx a.state a.state.data payload, ()) with
      | inr qq =>
        match qq, hdv with
        | .inr e, _ => exact e.elim
        | .inl (j, ()), _ =>
          intro R E
          simp only [ownDecidedFits]
          have tail : x.decide.appFits L.count (Step.ownCtx a.state a.state.data payload, ()) →
              ((¬ X.Holds M bad → X.Holds M c5 ∧ X.Holds M c6 ∧ X.Holds M c7) ↔
                onResponseFits L.count a1.state (site.fn env) (.inr (.inl (j, ())))) := fun p2 => by
            obtain ⟨hokf, hrj, hacc⟩ := R (E.2 ⟨p2, trivial⟩)
            obtain ⟨r1, r2, -⟩ := hacc.ends
            have hnb : ¬ X.Holds M bad := fun h => by
              have := (hbadH.1 h).1
              simp [Holds, hokf, Val.toBool] at this
            rw [← etail a1.state _ (hacR j hrj hokf) hnow r1 r2]
            exact ⟨fun h => h hnb, fun h _ => h⟩
          exact ⟨fun ⟨⟨p2, _⟩, ht⟩ => ⟨p2, (tail p2).1 ht⟩, fun ⟨p2, pt⟩ => ⟨⟨p2, trivial⟩, (tail p2).2 pt⟩⟩
      | inl pr =>
        obtain ⟨events, ⟨⟩⟩ := pr
        intro R E
        simp only [ownDecidedFits]
        let sA := (Step.reactAll a1.state events).1
        have tail : x.decide.appFits L.count (Step.ownCtx a.state a.state.data payload, ()) ∧
            decideFits L.count a1.state x (Step.ownCtx a.state a.state.data payload) (.inl (events, ())) →
            ((¬ X.Holds M bad → X.Holds M c5 ∧ X.Holds M c6 ∧ X.Holds M c7) ↔
              (Step.broken (rulesAt x.ensures (Step.afterCtx (Step.ownCtx a.state a.state.data payload) sA.data)) = [] →
                onResponseFits L.count sA (site.fn env) Step.okNil)) := fun h => by
          obtain ⟨hokt, hbe, -, -, hrA, hmA⟩ := R (E.2 h)
          have hnA : X.den M now.id = .int sA.now := by
            rw [show sA.now = a.state.now from Step.reactAll_now a1.state events]; exact hnow
          have hokH' : X.Holds M dc.ok := by simp [Holds, hokt, Val.toBool]
          rw [hbadH, ← hbe, ← etail sA _ (hacA hokt) hnA hrA hmA]
          simp only [hokH', true_and, ne_eq, Decidable.not_not]
        exact ⟨fun ⟨⟨p2, pd⟩, ht⟩ => ⟨p2, pd, (tail ⟨p2, pd⟩).1 ht⟩,
          fun ⟨p2, pd, pt⟩ => ⟨⟨p2, pd⟩, (tail ⟨p2, pd⟩).2 pt⟩⟩
    constructor
    · rintro ⟨hc1, hx⟩
      exact ⟨hrules.1.1 hc1, (hrestC hc1).1 hx⟩
    · rintro ⟨p1, px⟩
      have hc1 := hrules.1.2 p1
      exact ⟨hc1, (hrestC hc1).2 px⟩
  · obtain ⟨hc1, hx⟩ := hgH.1 hc hokH
    have hbroken := hrules.2 hc1
    simp only [Step.runCommand, Step.rulesBroken, Step.execCommand, bind, Except.bind]
    rw [hbroken]
    cases hb : Step.broken (rulesAt x.validates payload) with
    | cons n ns => rfl
    | nil =>
    simp only
    obtain ⟨hcd, hct⟩ := hrestH.1 (hx (hbroken.trans hb))
    have R := D.2 hcd
    revert R
    cases hdec : x.decide.fn (Step.ownCtx a.state a.state.data payload, ()) with
    | inr qq =>
      match qq, hdec with
      | .inr e, _ => exact e.elim
      | .inl (j, ()), _ =>
      rintro ⟨hokf, hrj, hacc⟩
      simp only [hokf, toBool_bool]
      have h567 : X.Holds M c5 ∧ X.Holds M c6 ∧ X.Holds M c7 := hct fun h => by
        have := (hbadH.1 h).1
        simp [Holds, hokf, Val.toBool] at this
      exact AccRel.of_fresh (AccRel.bind (o2 := o2) (f2 := f1)
        (g := fun a2 => .ok (Step.applyEvents a2 ((site.fn env).fn ⟨.inr (.inl (j, ())), ()⟩))) hacc
        fun a2 os hra _ r1 r2 r3 r4 r6 _ => by
        cases hra
        exact erel a1 _ _ (hacR j hrj hokf) hnow r1 r2 r3 r4 r6 h567)
    | inl pr =>
      obtain ⟨events, ⟨⟩⟩ := pr
      rintro ⟨hokt, hbe, hacc, hdatas, -⟩
      simp only [hokt, hbe, toBool_bool]
      obtain ⟨dat1, ms1, fr1, evs1, reqs1, os1, hr1, -, -, -, -, e5, -, -⟩ := id hacc
      obtain ⟨ps1, hps1⟩ := newsRel_writes e5
      have happly := Except.ok.inj (hr1 ps1 hps1)
      have hrs := happly ▸ hdatas
      dsimp only at hrs
      cases hbe' : Step.broken (rulesAt x.ensures (Step.afterCtx (Step.ownCtx a.state a.state.data payload)
          (Step.reactAll a1.state events).1.data)) with
      | cons n ns =>
        rw [happly]
        dsimp only
        rw [hrs, hbe']
      | nil =>
        have hokH' : X.Holds M dc.ok := by simp [Holds, hokt, Val.toBool]
        have h567 : X.Holds M c5 ∧ X.Holds M c6 ∧ X.Holds M c7 := hct fun h => by
          have := (hbadH.1 h).2
          rw [hbe, hbe'] at this
          exact this rfl
        have H := AccRel.of_fresh (AccRel.bind (g := fun a2 => .ok (Step.applyEvents a2 ((site.fn env).fn ⟨Step.okNil, ()⟩)))
          hacc fun a2 os hra _ r1 r2 r3 r4 r6 _ => by
            have hnw : X.den M now.id = .int a2.state.now := by
              cases hra; rw [happly]; exact hnow
            exact erel a2 _ _ (hacA hokt) hnw r1 r2 r3 r4 r6 h567)
        have hbe'' : Step.broken (rulesAt x.ensures (Step.afterCtx (Step.ownCtx a.state a.state.data payload) dat1)) = [] := by
          rw [hrs]; exact hbe'
        rw [happly] at H ⊢
        dsimp only at H ⊢
        rw [hbe'']
        exact H

open TermTable in
/-- An own query: its callers' check holds; the condition is exact for its validations and, where none is broken,
for its resolution, its `on_response` and the events it returns fitting; where it holds, a broken validation is the
query's fault and otherwise the outputs are those of applying the events. -/
theorem encodeOwnQuery_made [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    (x : OwnQueryV T v.data) (hx : x ∈ v.ownQueries) {qc : QueryCode L x} {X0 : TermTable} (hqc : qc.Ok X0)
    {Γ : List Ty}
    (site : StructureFreeSite T Γ (Ty.fn [x.result] (.list v.event))) {d : SiteDef T L Γ [x.result] (.list v.event)}
    (hd : d.Ok X0 site) {σ : Codes L Γ} {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data}
    (hap : apply.Ok X0 v.apply.toClosure)
    {data : Tm (L.sort v.data)} {now n q : Tm .int} {si : Tm (L.sort x.payload)}
    {xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines} {st : Interning} (h0 : X0.Le st.tab)
    (hs0 : senv.tab.Le st.tab) (hσ : Codes.Valid st.tab Γ σ) (hdv : data.Valid st.tab) (hnv : now.Valid st.tab)
    (hn : n.Valid st.tab) (hq : q.Valid st.tab) (hsi : si.Valid st.tab) (hxs : ∀ p ∈ xs.toSigma, p.2.Valid st.tab) :
    Made st (encodeOwnQuery L v lf senv x hx qc d σ apply data now n q si xs st) fun X r =>
      r.1.callerOk.Valid X ∧ (∀ p ∈ r.1.rules, p.2.Valid X) ∧ r.1.responded.Valid X ∧ r.2.Valid X ∧
      ∀ M, RuleV.fits L.count x.validates → (x.resolve.toClosure.fits L.count).1 → (v.apply.toClosure.fits L.count).1 →
        ∀ (a : Step.Acc v) payload env, Rels (T := T) M L st.tab Γ (Ty.up _ site.hΓ env) σ →
        ∀ (fresh : Tm .int) (q0 : Nat),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M data.id) →
        X.den M now.id = .int a.state.now → X.den M fresh.id = .int (Int.ofNat a.state.fresh) →
        X.den M n.id = .int (Int.ofNat a.state.nextId) → X.den M q.id = .int q0 →
        MachinesRel X M L v.machines xs a.state.machines →
        RelV (T := T) L x.payload (Ty.up _ x.structureFree.payload payload) (X.den M si.id) →
        let ctx := Step.ownQueryContext a.state a.state.data payload
        X.den M r.1.callerOk.id = .bool true ∧
        (X.Holds M r.2 ↔ RuleV.appFits L.count x.validates payload ∧
          (Step.broken (rulesAt x.validates payload) = [] →
            x.resolve.appFits L.count (ctx, ()) ∧
              onResponseFits L.count a.state (site.fn env) (x.resolve.fn (ctx, ())))) ∧
        (X.Holds M r.2 →
          match brokenIn X M r.1.rules with
          | n :: ns => Step.runQuery a x payload (site.fn env) = .error (.invalidOwnRequest x.name (n :: ns))
          | [] => AccRel X M L lf a r.1.responded fresh q0 (Step.runQuery a x payload (site.fn env))) := by
  simp only [encodeOwnQuery]
  refine Made.bind' (encodeOwnAdmit_made x.structureFree.payload hqc.1 h0 hsi) fun ac st1 h1 hac => ?_
  obtain ⟨adm, c1⟩ := ac
  refine Made.bind' (encodeOwnQueryContext_made v.data_isStructureFree x.structureFree.payload x.structureFree.context
    (senv.ownQueryContexts x hx) (by simp [AllValid, hdv.le h1, hsi.le h1, hnv.le h1])) fun cx st2 h2 hcx => ?_
  have hcx2 := hcx _ (Le.refl _)
  refine Made.bind' (HandlerDef.callOpen_exact hqc.2 (h0.trans (h1.trans h2)) (cs := (cx, ())) ⟨hcx2.1, trivial⟩)
    fun oc st3 h3 hoc => ?_
  obtain ⟨out, c2⟩ := oc
  have ho3 := hoc _ (Le.refl _)
  have l03 := h1.trans (h2.trans h3)
  refine Made.bind' (encodeOnResponse_made senv.events site hd v.event_isStructureFree x.structureFree.result
    (h0.trans l03) (hσ.le l03) ho3.1) fun E st4 h4 hE => ?_
  obtain ⟨evS, c3, c4⟩ := E
  have hE4 := hE _ (Le.refl _)
  have l04 := l03.trans h4
  refine Made.bind' (Made.and (encodeEvents_made chk hshs hshp senv hap evS (h0.trans l04) (hs0.trans l04) hE4.1
    (hnv.le l04) (hdv.le l04) (fun p hp => (hxs p hp).le l04) (hn.le l04) (hq.le l04))
    (loop_acc chk hshs hshp senv hap evS (h0.trans l04) (hs0.trans l04) hE4.1
    (hnv.le l04) (hdv.le l04) (fun p hp => (hxs p hp).le l04) (hn.le l04) (hq.le l04))) fun oc st5 h5 hoc5 => ?_
  obtain ⟨o1, c5⟩ := oc
  have ho5 := (hoc5 _ (Le.refl _)).1
  refine Made.bind' (B.andT_holds (hE4.2.2.1.le h5) ho5.2.2.1) fun a45 st6 h6 ha45 => ?_
  refine Made.bind' (B.andT_holds (hE4.2.1.le (h5.trans h6)) (ha45 _ (Le.refl _)).1) fun a35 st7 h7 ha35 => ?_
  refine Made.bind' (B.andT_holds (ho3.2.1.le (h4.trans (h5.trans (h6.trans h7)))) (ha35 _ (Le.refl _)).1)
    fun a25 st8 h8 ha25 => ?_
  have l18 := h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))
  have ha8 := hac _ l18
  refine Made.bind' (AdmitOut.gate_made ha8.1 ha8.2.1 ha8.2.2.1 (ha25 _ (Le.refl _)).1) fun g st9 h9 hg =>
    Made.pure' fun X hX => ?_
  have x8 := h9.trans hX
  have x7 := h8.trans x8
  have x6 := h7.trans x7
  have x5 := h6.trans x6
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  have x1 := h2.trans x2
  have haX := hac X x1
  refine ⟨haX.1, haX.2.1, (hoc5 X x5).1.2.1, (hg X hX).1,
    fun M hfV hfR hfA a payload env hσR fresh q0 hdata hnow hfresh hn0 hq0 hms hpay => ?_⟩
  have hok := haX.2.2.2.1 M
  have hrules := haX.2.2.2.2 M hfV payload hpay
  have hctxR := hcx2.2 M a.state payload (by rw [← den_le x2 M (hdv.le (h1.trans h2)).1]; exact hdata)
    (by rw [← den_le x2 M (hnv.le (h1.trans h2)).1]; exact hnow) (by rw [← den_le x2 M (hsi.le (h1.trans h2)).1]; exact hpay)
  have hargs := rels1 x.structureFree.context x.structureFree.contextArgs hctxR
  have e0 : x.resolve.eval = Ty.up _ x.resolve.ht x.resolve.fn := by unfold Fun.fn; rw [Ty.up_down]
  have hres3 := ho3.2.2 M (((hqc.2.2 M).1).2 hfR) _ hargs
  have hresX := (hoc X x3).2.2 M (((hqc.2.2 M).1).2 hfR) _ hargs
  erw [e0, Ty.up_fn _ _ _ x.structureFree.contextArgs x.structureFree.result] at hres3 hresX
  have hc2v := ho3.2.1
  have OA := fun hc2 : X.Holds M c2 => (hE X x4).2.2.2 M env (x.resolve.fn (Step.ownQueryContext a.state a.state.data payload, ())) (hσR.le l03)
    (hres3.2 ((Holds.le x3 hc2v.1).1 hc2))
  have EV := fun sv hS evs hev => (hoc5 X x5).1.2.2.2 M hfA sv hS evs hev a.state hnow hdata hms
  have hgH := (hg X hX).2 M
  have hokH : X.Holds M adm.callerOk := by simp [Holds, hok, Val.toBool]
  have hA : X.Holds M a25 ↔ X.Holds M c2 ∧ X.Holds M c3 ∧ X.Holds M c4 ∧ X.Holds M c5 := by
    rw [(ha25 X x8).2 M, (ha35 X x7).2 M, (ha45 X x6).2 M]
  have hrest : X.Holds M c2 → (X.Holds M c3 ∧ X.Holds M c4 ∧ X.Holds M c5 ↔
      onResponseFits L.count a.state (site.fn env) (x.resolve.fn (Step.ownQueryContext a.state a.state.data payload, ()))) := fun hc2 => by
    have O := OA hc2
    unfold onResponseFits
    constructor
    · rintro ⟨hc3, hc4, hc5⟩
      obtain ⟨sv, hS, hh⟩ := O.2.2 hc3 hc4
      exact ⟨O.1.1 hc3, (O.2.1 hc3).1 hc4, (EV sv hS _ hh).1.1 hc5⟩
    · rintro ⟨p3, p4, p5⟩
      have hc3 := O.1.2 p3
      have hc4 := (O.2.1 hc3).2 p4
      obtain ⟨sv, hS, hh⟩ := O.2.2 hc3 hc4
      exact ⟨hc3, hc4, (EV sv hS _ hh).1.2 p5⟩
  refine ⟨hok, ?_, fun hc => ?_⟩
  · rw [hgH, hA]
    simp only [hokH, true_implies]
    constructor
    · rintro ⟨hc1, hx⟩
      refine ⟨hrules.1.1 hc1, fun hb => ?_⟩
      obtain ⟨hc2, hx⟩ := hx (by rw [hrules.2 hc1]; exact hb)
      exact ⟨hresX.1.1 hc2, (hrest hc2).1 hx⟩
    · rintro ⟨p1, px⟩
      have hc1 := hrules.1.2 p1
      refine ⟨hc1, fun hb => ?_⟩
      obtain ⟨p2, pr⟩ := px (by rw [← hrules.2 hc1]; exact hb)
      have hc2 := hresX.1.2 p2
      exact ⟨hc2, (hrest hc2).2 pr⟩
  · obtain ⟨hc1, hx⟩ := hgH.1 hc hokH
    have hbroken := hrules.2 hc1
    simp only [Step.runQuery, Step.rulesBroken]
    rw [hbroken]
    cases hb : Step.broken (rulesAt x.validates payload) with
    | cons n ns => rfl
    | nil =>
    simp only
    obtain ⟨hc2, hc3, hc4, hc5⟩ := hA.1 (hx (hbroken.trans hb))
    obtain ⟨sv, hS, hh⟩ := (OA hc2).2.2 hc3 hc4
    exact (hoc5 X x5).2 M hfA a sv hS _ hh hnow hdata hms fresh q0 hn0 hq0 hfresh hc5

end

end Tazuna.Smt
