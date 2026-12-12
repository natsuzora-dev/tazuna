import Tazuna.Smt.Decide
import Tazuna.Smt.Query
import Tazuna.Semantics.Settle

namespace Tazuna.Smt

open Tazuna.Ir

structure OwnCommandOut (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) (rej : Ty) extends AdmitOut where
  decided : DecideOut L v shs rej
  responded : EventsOut L v shs

def OwnCommandOut.done {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {rej : Ty} (o : OwnCommandOut L v shs rej) : EventsOut L v shs :=
  { o.responded with news := o.decided.after.news ++ o.responded.news, owns := o.decided.after.owns ++ o.responded.owns,
                     events := o.decided.after.events ++ o.responded.events }

structure OwnQueryOut (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) extends AdmitOut where
  responded : EventsOut L v shs

section
variable (L : Layout) {P : List AnySite} (T : List TypeDecl)

def encodeOwnCommand (v : ServiceV) (shs : List (PendingShape v.event)) (senv : ServiceEnv L P v shs)
    (x : CommandV v.records v.event v.caller) (hx : x ∈ v.commands) (cc : CommandCode L x) (N : Found L Ty.nil)
    (R : Found L (Ty.result Ty.nil x.rejection)) {Γ : List Ty}
    (site : StructureFreeSite Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) (σ : Codes L Γ)
    (apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)) (callers : List (Term (L.sort (Ty.origin v.caller))))
    (records : Term (L.sort v.records)) (now : Term .int) (fresh n q : Term .int) (caller : Term (L.sort (Ty.origin v.caller))) (payload : Term (L.sort x.payload)) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) : Except EncodeGap (OwnCommandOut L v shs x.rejection × Term .bool) := do
  let (a, c1) ← encodeAdmit (c := Ty.origin v.caller) L (senv.tys.commands x hx) rfl cc.validates callers caller
    payload
  let cx := encodeContext L (senv.commandContexts x hx) records now fresh caller payload
  let (dc, cd) ← encodeDecide L v shs senv x hx cc apply cx now records xs n q
  let okNil : Term (.dt R.d) := .ctor R.d 0 [⟨_, .ctor N.d 0 []⟩]
  let err : Term (.dt R.d) := .ctor R.d 1 [⟨_, dc.rejection⟩]
  let ac := Code.ofSorted (Ty.result Ty.nil x.rejection) (R.term (Term.share (.ite dc.ok okNil err)))
  let (evs, c5, c6) ← encodeOnResponse L senv.events site σ ac
  let (o2, c7) ← encodeEvents L v shs senv apply now evs dc.after.records dc.after.tables dc.after.nextId
    dc.after.queued
  pure (⟨a, dc, o2⟩,
    a.gate c1 (andT cd (.ite (.and dc.ok (.not (allT (dc.ensures.map (·.2))))) tt (andT c5 (andT c6 c7)))))


def encodeOwnQuery (v : ServiceV) (shs : List (PendingShape v.event)) (senv : ServiceEnv L P v shs)
    (x : QueryV v.records v.caller) (hx : x ∈ v.queries) (qc : QueryCode L x) {Γ : List Ty}
    (site : StructureFreeSite Γ (Ty.fn [x.result] (.list v.event)))
    (σ : Codes L Γ) (apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)) (callers : List (Term (L.sort (Ty.origin v.caller))))
    (records : Term (L.sort v.records)) (now : Term .int) (n q : Term .int) (caller : Term (L.sort (Ty.origin v.caller))) (payload : Term (L.sort x.payload)) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) : Except EncodeGap (OwnQueryOut L v shs × Term .bool) := do
  let (a, c1) ← encodeAdmit (c := Ty.origin v.caller) L (senv.tys.queries x hx).1 rfl qc.validates callers caller
    payload
  let (out, c2) ← qc.resolve (encodeQueryContext L (senv.queryContexts x hx) records now caller payload, ())
  let (evs, c3, c4) ← encodeOnResponse L senv.events site σ out
  let (o, c5) ← encodeEvents L v shs senv apply now evs records xs n q
  pure (⟨a, o⟩, a.gate c1 (andT c2 (andT c3 (andT c4 c5))))

end

section
variable {M : Model} {L : Layout} {P : List AnySite} {T : List TypeDecl} {v : ServiceV}

theorem up_nil (h : Ty.nil.isStructureFree = true) :
    Ty.up Ty.nil h (.inl () : Ty.nil.den0) = Alts.inj (vs := [⟨"Nil", []⟩]) ⟨0, by simp⟩ () :=
  (Ty.up_inl 0 [] [] [] h rfl _).trans rfl

theorem up_okNil {j : Ty} (h : (Ty.result Ty.nil j).isStructureFree = true) :
    Ty.up _ h (Step.okNil : (Ty.result Ty.nil j).den0) =
      Alts.inj (vs := [⟨"Ok", [⟨none, Ty.nil⟩]⟩, ⟨"Error", [⟨none, j⟩]⟩]) ⟨0, by simp⟩ (Ty.up Ty.nil rfl (.inl ()), ()) := by
  refine (Ty.up_inl 1 [Ty.nil, j] [⟨_, Ty.nil⟩] [⟨"Error", [⟨none, j⟩]⟩] h rfl _).trans ?_
  show Sum.inl _ = Sum.inl _
  exact congrArg _ (congrArg _ (Ty.up_tuple _ _ _ rfl rfl _))

theorem up_err {j : Ty} (h : (Ty.result Ty.nil j).isStructureFree = true) (hj : j.isStructureFree = true) (y : j.den0) :
    Ty.up _ h (.inr (.inl (y, ())) : (Ty.result Ty.nil j).den0) =
      Alts.inj (vs := [⟨"Ok", [⟨none, Ty.nil⟩]⟩, ⟨"Error", [⟨none, j⟩]⟩]) ⟨1, by simp⟩ (Ty.up j hj y, ()) := by
  have hj' : (Ty.adt 1 [Ty.nil, j] [⟨"Error", [⟨none, j⟩]⟩]).isStructureFree = true := by simp [Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, hj]
  refine (Ty.up_inr 1 [Ty.nil, j] [⟨_, Ty.nil⟩] [⟨"Error", [⟨none, j⟩]⟩] h hj' _).trans ?_
  show Sum.inr _ = Sum.inr _
  refine congrArg Sum.inr ((Ty.up_inl 1 [Ty.nil, j] [⟨_, j⟩] [] hj' (by simp [Ty.isStructureFree, Ty.isStructureFrees, hj]) _).trans ?_)
  show Sum.inl _ = Sum.inl _
  exact congrArg _ (congrArg _ (Ty.up_tuple _ _ _ hj rfl _))

def onResponseFits {t : Ty} (S : Ty → Nat) (s : State v) (oa : Fun (Ty.fn [t] (.list v.event)))
    (ans : t.den0) : Prop :=
  (oa.fits S).1 ∧ oa.appFits S ⟨ans, ()⟩ ∧ eventsFit S s (oa.fn ⟨ans, ()⟩)

def ownDecidedFits (S : Ty → Nat) (s : State v) (x : CommandV v.records v.event v.caller)
    (ctx : (Ty.commandContext v.records v.caller x.payload).den0) (oa : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) :
    (Ty.result (.list v.event) x.rejection).den0 → Prop
  | .inl (events, ()) =>
    decideFits S s x ctx (.inl (events, ())) ∧
      (Step.broken (rulesAt x.ensures (Step.afterCtx ctx (Step.reactAll s events).1.records)) = [] →
        onResponseFits S (Step.reactAll s events).1 oa Step.okNil)
  | .inr (.inl (j, ())) => onResponseFits S s oa (.inr (.inl (j, ())))
  | .inr (.inr e) => e.elim

theorem ownCommand_encode [Runnable v] {P : List AnySite} (chk : Checked P v)
    {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared) (a : Step.Acc v)
    (x : CommandV v.records v.event v.caller) (hown : ownIn x.callers = true) (payload : x.payload.den0) {cc : CommandCode L x}
    {cx : Term .bool} (hcc : CommandCode.of L x = .ok (cc, cx)) (hccx : Holds M cx)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} {ca : Term .bool} (happ : v.apply.code L = .ok (apply, ca))
    (hca : Holds M ca)
    {Γ : List Ty} (site : StructureFreeSite Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) (env : (Ty.tuple Γ).den0)
    {σ : Codes L Γ} (hσ : Rels M L Γ (Ty.up _ site.hΓ env) σ) (hΓf : ∀ t ∈ Γ, t.isFn = false)
    {ks : List (Term (L.sort (Ty.origin v.caller)))} (hks : callerTerms L x.structureFree.origin x.callers = some ks)
    (senv : ServiceEnv L P v shs)
    {records : Term (L.sort v.records)} {now : Term .int} {fresh n q : Term .int} {sc : Term (L.sort (Ty.origin v.caller))} {si : Term (L.sort x.payload)} {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines} {q0 : Nat}
    (hrec : RelV L v.records (Ty.up _ v.records_isStructureFree a.state.records) (records.denote M))
    (hnow : now.denote M = .int a.state.now) (hfresh : fresh.denote M = .int (Int.ofNat a.state.fresh))
    (hn : n.denote M = .int (Int.ofNat a.state.nextId)) (hq : q.denote M = .int q0)
    (hms : MachinesRel M L v.machines xs a.state.machines)
    (hsc : RelV L (Ty.origin v.caller) (Ty.up _ x.structureFree.origin Step.own) (sc.denote M))
    (hsi : RelV L x.payload (Ty.up _ x.structureFree.payload payload) (si.denote M))
    {o : OwnCommandOut L v shs x.rejection} {cond : Term .bool}
    {hx : x ∈ v.commands}
    {N : Found L Ty.nil} {R : Found L (Ty.result Ty.nil x.rejection)}
    (henc : encodeOwnCommand L v shs senv x hx cc N R site σ apply ks records now fresh n q sc si xs = .ok (o, cond)) :
    let ctx := Step.ctx a.state a.state.records Step.own payload
    let r := Step.runCommand a x payload (site.fn env)
    o.callerOk.denote M = .bool true ∧
    (Holds M cond ↔ RuleV.appFits L.count x.validates payload ∧
      (Step.broken (rulesAt x.validates payload) = [] →
        x.decide.appFits L.count (ctx, ()) ∧
          ownDecidedFits L.count { a.state with fresh := a.state.fresh + 1 } x ctx (site.fn env)
            (x.decide.fn (ctx, ())))) ∧
    (Holds M cond →
      match brokenIn M o.rules with
      | n :: ns => r = .error (.invalidOwnRequest x.name (n :: ns))
      | [] =>
        match (o.decided.ok.denote M).toBool, brokenIn M o.decided.ensures with
        | true, n :: ns => r = .error (.ensures x.name (n :: ns))
        | _, _ => AccRel M L shs a o.done (.add fresh (.int 1)) q0 r) := by
  intro ctx r
  have hcc' := CommandCode.rel_of hcc hccx
  obtain ⟨⟨adm, c1⟩, h1, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨dc, cd⟩, h2, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨evS, c5, c6⟩, h20, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨o2, c7⟩, h23, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have h16 := N.ctorOf 0 []
  have h17 := R.ctorOf 0 [⟨_, .ctor N.d 0 []⟩]
  have h18 := R.ctorOf 1 [⟨_, dc.rejection⟩]
  generalize hacE : Code.ofSorted (L := L) (Ty.result Ty.nil x.rejection)
    (R.term (Term.share (.ite dc.ok (.ctor R.d 0 [⟨_, .ctor N.d 0 []⟩]) (.ctor R.d 1 [⟨_, dc.rejection⟩])))) rfl = ac at h20
  have h19 : Code.ofSorted? (L := L) _ _ = some ac := hacE ▸ Code.ofSorted?_some
  obtain ⟨hok, hbr⟩ := admit_rel x.structureFree.payload x.structureFree.origin _ hcc'.validates _ hks Step.own payload hsc hsi h1
  rw [Step.any_own_of_ownIn hown] at hok
  have hcx := commandContext_rel v.records_isStructureFree x.structureFree.payload x.structureFree.origin x.structureFree.context a.state Step.own payload hrec hnow hfresh hsc hsi
    (senv.commandContexts x hx)
  let a1 : Step.Acc v := { a with state := { a.state with fresh := a.state.fresh + 1 } }
  have hfr1 : (Term.add fresh (.int 1)).denote M = .int (Int.ofNat a1.state.fresh) := by
    simp only [Term.denote, hfresh]; rfl
  have D := decide_encode chk hshs hshp x hcc hccx happ hca senv a1 ctx hcx hnow hrec hms hn hq hfr1 h2
  have hrn : (Ty.result Ty.nil x.rejection).isStructureFree = true := by
    simp [Ty.result, Ty.nil, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, x.structureFree.rejection]
  have OA := fun (ans : (Ty.result Ty.nil x.rejection).den0) (hac : Smt.Rel M L _ (Ty.up _ hrn ans) ac) =>
    onResponse_slots senv.events site hσ hΓf v.event_isStructureFree hrn (ofSorted_notFn h19) hac h20
  have etail : ∀ (s : State v) (ans : (Ty.result Ty.nil x.rejection).den0), Smt.Rel M L _ (Ty.up _ hrn ans) ac →
      now.denote M = .int s.now → RelV L v.records (Ty.up _ v.records_isStructureFree s.records) (dc.after.records.denote M) →
      MachinesRel M L v.machines dc.after.tables s.machines →
      (Holds M (andT c5 (andT c6 c7)) ↔ onResponseFits L.count s (site.fn env) ans) := fun s ans hac hnw hr hm => by
    rw [holds_andT, holds_andT]
    have e7 : Holds M c5 → Holds M c6 → (Holds M c7 ↔ eventsFit L.count s ((site.fn env).fn ⟨ans, ()⟩)) :=
      fun hc5 hc6 => by
        obtain ⟨sv2, hS2, hh2⟩ := (OA ans hac).2.2 hc5 hc6
        exact (events_encode chk hshs hshp happ hca senv _ sv2 hS2 _ hh2 s hnw hr hm h23).1
    constructor
    · rintro ⟨hc5, hc6, hc7⟩
      exact ⟨(OA ans hac).1.1 hc5, ((OA ans hac).2.1 hc5).1 hc6, (e7 hc5 hc6).1 hc7⟩
    · rintro ⟨p5, p6, p7⟩
      have hc5 := (OA ans hac).1.2 p5
      have hc6 := ((OA ans hac).2.1 hc5).2 p6
      exact ⟨hc5, hc6, (e7 hc5 hc6).2 p7⟩
  have erel : ∀ (a2 : Step.Acc v) (q1 : Nat) (ans : (Ty.result Ty.nil x.rejection).den0),
      Smt.Rel M L _ (Ty.up _ hrn ans) ac → now.denote M = .int a2.state.now →
      RelV L v.records (Ty.up _ v.records_isStructureFree a2.state.records) (dc.after.records.denote M) →
      MachinesRel M L v.machines dc.after.tables a2.state.machines →
      (Term.add fresh (.int 1)).denote M = .int (Int.ofNat a2.state.fresh) →
      dc.after.nextId.denote M = .int (Int.ofNat a2.state.nextId) → dc.after.queued.denote M = .int q1 →
      Holds M (andT c5 (andT c6 c7)) →
      AccRel M L shs a2 o2 (.add fresh (.int 1)) q1 (.ok (Step.applyEvents a2 ((site.fn env).fn ⟨ans, ()⟩))) :=
    fun a2 q1 ans hac hnw hr hm hf hn2 hq2 h567 => by
      obtain ⟨hc5, hc6, hc7⟩ : Holds M c5 ∧ Holds M c6 ∧ Holds M c7 := by
        rw [holds_andT, holds_andT] at h567; exact h567
      obtain ⟨sv2, hS2, hh2⟩ := (OA ans hac).2.2 hc5 hc6
      exact loop_acc chk hshs hshp happ hca senv a2 hnw hS2 hh2 hr hm hn2 hq2 hf h23 hc7
  have hacR : ∀ j, RelV L x.rejection (Ty.up _ x.structureFree.rejection j) (dc.rejection.denote M) →
      dc.ok.denote M = .bool false → Smt.Rel M L _ (Ty.up _ hrn (.inr (.inl (j, ())))) ac := fun j hrj hokf => by
    have herr := ctorOf_rel (L := L) (M := M) (vs := [⟨"Ok", [⟨none, Ty.nil⟩]⟩, ⟨"Error", [⟨none, x.rejection⟩]⟩]) ⟨1, by simp⟩ _ _ h18
      (Ty.up _ x.structureFree.rejection j, ()) ⟨_, _, rfl, hrj, rfl⟩
    rw [← up_err hrn x.structureFree.rejection j] at herr
    erw [Found.denote_term] at herr
    exact (rel_ofSorted? h19 _).2 (by simp only [Found.term, Term.ofFound, Term.denote_share, Term.denote, hokf, toBool_bool, Term.denote_cast, Term.denotes_eq_map]; exact herr)
  have hacA : dc.ok.denote M = .bool true → Smt.Rel M L _ (Ty.up _ hrn Step.okNil) ac := fun hokt => by
    have hnil := ctorOf_rel (L := L) (M := M) (vs := [⟨"Nil", []⟩]) ⟨0, by simp⟩ _ _ h16 () (by show RelVs L [] () []; trivial)
    rw [← up_nil rfl] at hnil
    erw [Found.denote_term] at hnil
    have hokn := ctorOf_rel (L := L) (M := M) (vs := [⟨"Ok", [⟨none, Ty.nil⟩]⟩, ⟨"Error", [⟨none, x.rejection⟩]⟩]) ⟨0, by simp⟩ _ _ h17
      (Ty.up Ty.nil rfl (.inl ()), ()) ⟨_, _, rfl, hnil, rfl⟩
    rw [← up_okNil hrn] at hokn
    erw [Found.denote_term] at hokn
    exact (rel_ofSorted? h19 _).2 (by simp only [Found.term, Term.ofFound, Term.denote_share, Term.denote, hokt, toBool_bool, Term.denote_cast, Term.denotes_eq_map]; exact hokn)
  refine ⟨hok, ?_, fun hc => ?_⟩
  · obtain ⟨⟨_, c1'⟩, g1, hcc0⟩ := bind_ok.1 hcc
    obtain ⟨_, -, hcc0⟩ := bind_ok.1 hcc0
    obtain ⟨_, -, hcc0⟩ := bind_ok.1 hcc0
    cases pure_ok.1 hcc0
    obtain ⟨hca1, -⟩ := (holds_andT _ _).1 hccx
    rw [holds_ite_tt (b := true) (by rw [hok]; rfl), imp_iff_right rfl, holds_andT]
    have e1 := admit_exact x.structureFree.payload x.validates g1 hca1 payload hsi h1
    have hrest : Holds M c1 → (Holds M (.ite (allT (adm.rules.map (·.2))) (andT cd
        (.ite (.and dc.ok (.not (allT (dc.ensures.map (·.2))))) tt (andT c5 (andT c6 c7)))) tt) ↔
        (Step.broken (rulesAt x.validates payload) = [] →
          x.decide.appFits L.count (ctx, ()) ∧ ownDecidedFits L.count a1.state x ctx (site.fn env)
            (x.decide.fn (ctx, ())))) := fun hc1 => by
      have hall : ((allT (adm.rules.map (·.2))).denote M).toBool = decide (Step.broken (rulesAt x.validates payload) = []) := by
        rw [toBool_allT_rules, hbr hc1]
      rw [holds_ite_tt hall, decide_eq_true_iff]
      refine imp_congr_right fun _ => ?_
      rw [holds_andT, D.1]
      have R := D.2
      have E := D.1
      revert R E
      cases hdv : x.decide.fn (ctx, ()) with
      | inr qq =>
        match qq, hdv with
        | .inr e, _ => exact e.elim
        | .inl (j, ()), _ =>
          intro R E
          simp only [ownDecidedFits]
          have tail : x.decide.appFits L.count (ctx, ()) →
              (Holds M (.ite (.and dc.ok (.not (allT (dc.ensures.map (·.2))))) tt (andT c5 (andT c6 c7))) ↔
                onResponseFits L.count a1.state (site.fn env) (.inr (.inl (j, ())))) := fun p2 => by
            obtain ⟨hokf, hrj, hacc⟩ := R (E.2 ⟨p2, trivial⟩)
            obtain ⟨r1, r2, -⟩ := hacc.ends
            rw [holds_ite, show ((Term.and dc.ok (.not (allT (dc.ensures.map (·.2))))).denote M).toBool = false by
              simp only [Term.denote, hokf, toBool_bool, Bool.false_and]]
            exact etail a1.state _ (hacR j hrj hokf) hnow r1 r2
          exact ⟨fun ⟨⟨p2, _⟩, ht⟩ => ⟨p2, (tail p2).1 ht⟩, fun ⟨p2, pt⟩ => ⟨⟨p2, trivial⟩, (tail p2).2 pt⟩⟩
      | inl pr =>
        obtain ⟨events, ⟨⟩⟩ := pr
        intro R E
        simp only [ownDecidedFits]
        let sA := (Step.reactAll a1.state events).1
        have tail : x.decide.appFits L.count (ctx, ()) ∧ decideFits L.count a1.state x ctx (.inl (events, ())) →
            (Holds M (.ite (.and dc.ok (.not (allT (dc.ensures.map (·.2))))) tt (andT c5 (andT c6 c7))) ↔
              (Step.broken (rulesAt x.ensures (Step.afterCtx ctx sA.records)) = [] →
                onResponseFits L.count sA (site.fn env) Step.okNil)) := fun h => by
          obtain ⟨hokt, hbe, -, -, hrA, hmA⟩ := R (E.2 h)
          have hnA : now.denote M = .int sA.now := by
            rw [show sA.now = a.state.now from Step.reactAll_now a1.state events]; exact hnow
          rw [holds_ite, show ((Term.and dc.ok (.not (allT (dc.ensures.map (·.2))))).denote M).toBool =
              !decide (Step.broken (rulesAt x.ensures (Step.afterCtx ctx sA.records)) = []) by
            simp only [Term.denote, hokt, toBool_bool, toBool_allT_rules, hbe, Bool.true_and]; rfl,
            ← etail sA _ (hacA hokt) hnA hrA hmA]
          by_cases hb : Step.broken (rulesAt x.ensures (Step.afterCtx ctx sA.records)) = []
          · simp [hb]
          · simp [hb, holds_tt]
        exact ⟨fun ⟨⟨p2, pd⟩, ht⟩ => ⟨p2, pd, (tail ⟨p2, pd⟩).1 ht⟩,
          fun ⟨p2, pd, pt⟩ => ⟨⟨p2, pd⟩, (tail ⟨p2, pd⟩).2 pt⟩⟩
    constructor
    · rintro ⟨hc1, hx⟩
      exact ⟨e1.1 hc1, (hrest hc1).1 hx⟩
    · rintro ⟨p1, px⟩
      have hc1 := e1.2 p1
      exact ⟨hc1, (hrest hc1).2 px⟩
  · simp only [r, Step.runCommand, Step.rulesBroken, Step.execCommand, bind, Except.bind]
    have hc' : Holds M (andT c1 (.ite (allT (adm.rules.map (·.2))) (andT cd
        (.ite (.and dc.ok (.not (allT (dc.ensures.map (·.2))))) tt (andT c5 (andT c6 c7)))) tt)) := by
      simpa only [Holds, AdmitOut.gate, Term.denote, hok, Val.toBool, ite_true, Term.denotes_eq_map] using hc
    rw [holds_andT] at hc'
    have hbroken := hbr hc'.1
    rw [hbroken]
    cases hb : Step.broken (rulesAt x.validates payload) with
    | cons n ns => rfl
    | nil =>
    simp only
    have hallT : ((allT (adm.rules.map (·.2))).denote M).toBool = true := by
      rw [toBool_allT_rules, hbroken, hb]; rfl
    obtain ⟨hcd, hct⟩ := (holds_andT _ _).1 ((holds_ite_tt hallT).1 hc'.2 rfl)
    have R := D.2 hcd
    revert R
    cases hdec : x.decide.fn (Step.ctx a.state a.state.records Step.own payload, ()) with
    | inr qq =>
      match qq, hdec with
      | .inr e, _ => exact e.elim
      | .inl (j, ()), _ =>
      rintro ⟨hokf, hrj, hacc⟩
      simp only [hokf]
      have h567 : Holds M (andT c5 (andT c6 c7)) := by
        rw [holds_ite, show ((Term.and dc.ok (.not (allT (dc.ensures.map (·.2))))).denote M).toBool = false by
          simp only [Term.denote, hokf, toBool_bool, Bool.false_and]] at hct
        exact hct
      exact AccRel.of_fresh (AccRel.bind (o2 := o2) (f2 := .add fresh (.int 1))
        (g := fun a2 => .ok (Step.applyEvents a2 ((site.fn env).fn ⟨.inr (.inl (j, ())), ()⟩))) hacc
        fun a2 os hra _ r1 r2 r3 r4 r6 _ => by
        cases hra
        exact erel a1 _ _ (hacR j hrj hokf) hnow r1 r2 r3 r4 r6 h567)
    | inl pr =>
      obtain ⟨events, ⟨⟩⟩ := pr
      rintro ⟨hokt, hbe, hacc, hrecs, -⟩
      simp only [hokt, hbe]
      obtain ⟨recs1, ms1, fr1, evs1, reqs1, os1, hr1, -, -, -, -, e5, -, -⟩ := id hacc
      obtain ⟨ps1, hps1⟩ := newsRel_writes e5
      have happly := Except.ok.inj (hr1 ps1 hps1)
      have hrs := happly ▸ hrecs
      dsimp only at hrs
      cases hbe' : Step.broken (rulesAt x.ensures (Step.afterCtx (Step.ctx a.state a.state.records Step.own payload)
          (Step.reactAll a1.state events).1.records)) with
      | cons n ns =>
        simp only [Val.toBool]
        rw [happly]
        dsimp only
        rw [hrs, hbe']
      | nil =>
        simp only [Val.toBool]
        have h567 : Holds M (andT c5 (andT c6 c7)) := by
          rw [holds_ite, show ((Term.and dc.ok (.not (allT (dc.ensures.map (·.2))))).denote M).toBool = false by
            simp only [Term.denote, hokt, toBool_bool, toBool_allT_rules, hbe]; simp [ctx, hbe']] at hct
          exact hct
        have H := AccRel.of_fresh (AccRel.bind (g := fun a2 => .ok (Step.applyEvents a2 ((site.fn env).fn ⟨Step.okNil, ()⟩)))
          hacc fun a2 os hra _ r1 r2 r3 r4 r6 _ => by
            have hnw : now.denote M = .int a2.state.now := by
              cases hra; rw [happly]; exact hnow
            exact erel a2 _ _ (hacA hokt) hnw r1 r2 r3 r4 r6 h567)
        have hbe'' : Step.broken (rulesAt x.ensures (Step.afterCtx (Step.ctx a.state a.state.records Step.own payload) recs1)) = [] := by
          rw [hrs]; exact hbe'
        rw [happly] at H ⊢
        dsimp only at H ⊢
        rw [hbe'']
        exact H

variable {L : Layout} {P : List AnySite} in
theorem ownQuery_encode [Runnable v] {P : List AnySite} (chk : Checked P v) {shs : List (PendingShape v.event)}
    (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared) (a : Step.Acc v) (x : QueryV v.records v.caller)
    (hown : ownIn x.callers = true) (payload : x.payload.den0) {qc : QueryCode L x} {cq : Term .bool} (hqc : QueryCode.of L x = .ok (qc, cq)) (hcq : Holds M cq)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} {ca : Term .bool} (happ : v.apply.code L = .ok (apply, ca))
    (hca : Holds M ca)
    {Γ : List Ty} (site : StructureFreeSite Γ (Ty.fn [x.result] (.list v.event))) (env : (Ty.tuple Γ).den0)
    {σ : Codes L Γ} (hσ : Rels M L Γ (Ty.up _ site.hΓ env) σ) (hΓf : ∀ t ∈ Γ, t.isFn = false)
    (hout : x.result.isFn = false) {ks : List (Term (L.sort (Ty.origin v.caller)))} (hks : callerTerms L x.structureFree.origin x.callers = some ks)
    (senv : ServiceEnv L P v shs)
    {records : Term (L.sort v.records)} {now : Term .int} {fresh n q : Term .int} {sc : Term (L.sort (Ty.origin v.caller))} {si : Term (L.sort x.payload)} {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines} {q0 : Nat}
    (hrec : RelV L v.records (Ty.up _ v.records_isStructureFree a.state.records) (records.denote M))
    (hnow : now.denote M = .int a.state.now) (hfresh : fresh.denote M = .int (Int.ofNat a.state.fresh))
    (hn : n.denote M = .int (Int.ofNat a.state.nextId)) (hq : q.denote M = .int q0)
    (hms : MachinesRel M L v.machines xs a.state.machines)
    (hsc : RelV L (Ty.origin v.caller) (Ty.up _ x.structureFree.origin Step.own) (sc.denote M))
    (hsi : RelV L x.payload (Ty.up _ x.structureFree.payload payload) (si.denote M))
    {o : OwnQueryOut L v shs} {cond : Term .bool}
    {hx : x ∈ v.queries}
    (henc : encodeOwnQuery L v shs senv x hx qc site σ apply ks records now n q sc si xs = .ok (o, cond)) :
    let ctx := Step.queryContext a.state a.state.records Step.own payload
    let r := Step.runQuery a x payload (site.fn env)
    o.callerOk.denote M = .bool true ∧
    (Holds M cond ↔ RuleV.appFits L.count x.validates payload ∧
      (Step.broken (rulesAt x.validates payload) = [] →
        x.resolve.appFits L.count (ctx, ()) ∧ onResponseFits L.count a.state (site.fn env) (x.resolve.fn (ctx, ())))) ∧
    (Holds M cond →
      match brokenIn M o.rules with
      | n :: ns => r = .error (.invalidOwnRequest x.name (n :: ns))
      | [] => AccRel M L shs a o.responded (.add fresh (.int 1)) q0 r) := by
  intro ctx r
  have hqc' := QueryCode.rel_of hqc hcq
  obtain ⟨⟨_, c1'⟩, g1, hqc0⟩ := bind_ok.1 hqc
  obtain ⟨⟨_, c2'⟩, g2, hqc0⟩ := bind_ok.1 hqc0
  cases pure_ok.1 hqc0
  obtain ⟨hca1, hca2⟩ := (holds_andT _ _).1 hcq
  obtain ⟨⟨adm, c1⟩, h1, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨out, c2⟩, h8, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨evS, c3, c4⟩, h9, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨o1, c5⟩, h13, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  obtain ⟨hok, hbr⟩ := admit_rel x.structureFree.payload x.structureFree.origin _ hqc'.validates _ hks Step.own payload hsc hsi h1
  rw [Step.any_own_of_ownIn hown] at hok
  have hcx := queryContext_rel v.records_isStructureFree x.structureFree.payload x.structureFree.origin x.structureFree.context a.state Step.own payload hrec hnow hsc hsi
    (senv.queryContexts x hx)
  refine ⟨hok, ?_, fun hc => ?_⟩
  · unfold onResponseFits
    rw [holds_ite_tt (b := true) (by rw [hok]; rfl), imp_iff_right rfl, holds_andT]
    have e1 := admit_exact x.structureFree.payload x.validates g1 hca1 payload hsi h1
    have hargs' := rels1 x.structureFree.context x.structureFree.contextArgs hcx
    have e2 : Holds M c2 ↔ x.resolve.appFits L.count (ctx, ()) :=
      x.resolve.app_exact g2 hca2 (by simp [Ty.queryContext, Ty.isFn]) _ _ hargs' h8
    have hrest : Holds M c2 → (Holds M (andT c3 (andT c4 c5)) ↔ ((site.fn env).fits L.count).1 ∧
        (site.fn env).appFits L.count ⟨x.resolve.fn (ctx, ()), ()⟩ ∧
        eventsFit L.count a.state ((site.fn env).fn ⟨x.resolve.fn (ctx, ()), ()⟩)) := fun hc2 => by
      have hres := hqc'.resolve _ (_, ()) hargs' out c2 h8 hc2
      erw [Ty.up_fn _ _ _ x.structureFree.contextArgs x.structureFree.result] at hres
      have OA := onResponse_slots senv.events site hσ hΓf v.event_isStructureFree x.structureFree.result hout hres h9
      have e5 : Holds M c3 → Holds M c4 →
          (Holds M c5 ↔ eventsFit L.count a.state ((site.fn env).fn ⟨x.resolve.fn (ctx, ()), ()⟩)) := fun hc3 hc4 => by
        obtain ⟨sv, hS, hh⟩ := OA.2.2 hc3 hc4
        exact (events_encode chk hshs hshp happ hca senv _ sv hS _ hh a.state hnow hrec hms h13).1
      rw [holds_andT, holds_andT]
      constructor
      · rintro ⟨hc3, hc4, hc5⟩
        exact ⟨OA.1.1 hc3, (OA.2.1 hc3).1 hc4, (e5 hc3 hc4).1 hc5⟩
      · rintro ⟨p3, p4, p5⟩
        have hc3 := OA.1.2 p3
        have hc4 := (OA.2.1 hc3).2 p4
        exact ⟨hc3, hc4, (e5 hc3 hc4).2 p5⟩
    have hrules : Holds M c1 → (Holds M (.ite (allT (adm.rules.map (·.2))) (andT c2 (andT c3 (andT c4 c5))) tt) ↔
        (Step.broken (rulesAt x.validates payload) = [] → x.resolve.appFits L.count (ctx, ()) ∧
          ((site.fn env).fits L.count).1 ∧ (site.fn env).appFits L.count ⟨x.resolve.fn (ctx, ()), ()⟩ ∧
          eventsFit L.count a.state ((site.fn env).fn ⟨x.resolve.fn (ctx, ()), ()⟩))) := fun hc1 => by
      have hbroken := hbr hc1
      have hall : ((allT (adm.rules.map (·.2))).denote M).toBool = decide (Step.broken (rulesAt x.validates payload) = []) := by
        rw [toBool_allT_rules, hbroken]
      rw [holds_ite_tt hall, decide_eq_true_iff]
      refine imp_congr_right fun _ => ?_
      rw [holds_andT]
      constructor
      · rintro ⟨hc2, hx⟩
        exact ⟨e2.1 hc2, (hrest hc2).1 hx⟩
      · rintro ⟨p2, px⟩
        have hc2 := e2.2 p2
        exact ⟨hc2, (hrest hc2).2 px⟩
    constructor
    · rintro ⟨hc1, hx⟩
      exact ⟨e1.1 hc1, (hrules hc1).1 hx⟩
    · rintro ⟨p1, px⟩
      have hc1 := e1.2 p1
      exact ⟨hc1, (hrules hc1).2 px⟩
  · have hqc := hqc'
    simp only [r, Step.runQuery, Step.rulesBroken]
    have hc' : Holds M (andT c1 (.ite (allT (adm.rules.map (·.2))) (andT c2 (andT c3 (andT c4 c5))) tt)) := by
      simpa only [Holds, AdmitOut.gate, Term.denote, hok, Val.toBool, ite_true, Term.denotes_eq_map] using hc
    rw [holds_andT] at hc'
    have hbroken := hbr hc'.1
    rw [hbroken]
    cases hb : Step.broken (rulesAt x.validates payload) with
    | cons n ns => rfl
    | nil =>
    simp only
    have hallT : (allT (adm.rules.map (·.2))).denote M = .bool true := by
      rw [allT_denote]; exact congrArg Val.bool ((brokenIn_nil adm.rules).1 (hbroken.trans hb))
    obtain ⟨hc2, hc3, hc4, hc5⟩ : Holds M c2 ∧ Holds M c3 ∧ Holds M c4 ∧ Holds M c5 := by
      have := hc'.2; simp only [Holds, tt, Term.denote, hallT, Val.toBool, ite_true] at this
      have h : Holds M (andT c2 (andT c3 (andT c4 c5))) := this
      rw [holds_andT, holds_andT, holds_andT] at h; exact h
    have hres := hqc.resolve _ (_, ()) (rels1 x.structureFree.context x.structureFree.contextArgs hcx) out c2 h8 hc2
    erw [Ty.up_fn _ _ _ x.structureFree.contextArgs x.structureFree.result] at hres
    obtain ⟨sv, hS, hh⟩ := (onResponse_slots senv.events site hσ hΓf v.event_isStructureFree x.structureFree.result hout hres h9).2.2 hc3 hc4
    let evs1 : List v.event.den0 := (site.fn env).fn ⟨x.resolve.fn ⟨Step.queryContext a.state a.state.records Step.own payload, ()⟩, ()⟩
    change Holds2 (EBag L v.event) (evs1.map (Ty.up _ v.event_isStructureFree)) sv at hh
    have hfr1 : (Term.add fresh (.int 1)).denote M = .int (Int.ofNat (a.state.fresh + 1)) := by
      simp only [Term.denote, hfresh]; rfl
    exact AccRel.of_fresh (loop_acc chk hshs hshp happ hca senv
      { a with state := { a.state with fresh := a.state.fresh + 1 } } hnow hS hh hrec hms hn hq hfr1 h13 hc5)

end

end Tazuna.Smt
