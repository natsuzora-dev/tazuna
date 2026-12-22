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

theorem ownAnswer_isStructureFree (x : OwnCommandV T v.data v.event) :
    (Ty.result Ty.nil x.rejection).isStructureFree T = true := by
  simp [Ty.result, Ty.nil, x.structureFree.rejection]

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

section
variable (L : Layout) {P : List (AnySite T)}

/-- An own request's answer `ac`: its `on_response` at the captures `σ`, and the events it returns applied to the
state's terms, with the conditions that the closure fits, that its application does and that the events do. -/
def encodeOwnAnswer {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {r : Ty} (hr : r.isStructureFree T = true) {Γ : List Ty} {site : StructureFreeSite T Γ (Ty.fn [r] (.list v.event))}
    {d : SiteDef T L Γ [r] (.list v.event)} (hd : d.Ok senv.tab site) {t : TermTable} (h0 : senv.tab.Le t)
    {σ : Codes L Γ} (hσ : Codes.Valid t Γ σ) (ac : CodeIn L r t) (data : TmIn t (L.sort v.data)) (now : TmIn t .int)
    (xs : TablesIn L v.machines t) (n q : TmIn t .int) :
    Grown t (fun u => EventsIn L v lf u × TmIn u .bool × TmIn u .bool × TmIn u .bool) :=
  have hap : senv.code.service.apply.Ok senv.tab v.apply.toClosure := senv.ok.code.1.1
  (B.grown (P := fun X o => SlotsValid X o.1 ∧ o.2.1.Valid X ∧ o.2.2.Valid X)
    (encodeOnResponse L senv.events d σ ac.val)
    ((encodeOnResponse_made senv.events site hd v.event_isStructureFree hr h0 hσ ac.valid).mono
      fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)).bind fun h1 oe =>
  have hoe := oe.holds _ (.refl _)
  (B.grown (P := fun X o => o.1.Valid X ∧ o.2.Valid X)
    (encodeEvents L v lf senv senv.code.service.apply now.tm oe.val.1 data.tm xs.val n.tm q.tm)
    ((encodeEvents_made chk (lf.inSites chk.reach) (lf.shapesHold chk.sites chk.reach) senv hap oe.val.1 (h0.trans h1)
      (h0.trans h1) hoe.1 (now.valid.le h1) (data.valid.le h1) (fun p hp => (xs.valid p hp).le h1) (n.valid.le h1)
      (q.valid.le h1)).mono fun _ _ _ h => ⟨h.2.1, h.2.2.1⟩)).bind fun h2 eo =>
  have heo := eo.holds _ (.refl _)
  .pure (⟨eo.val.1, heo.1⟩, ⟨oe.val.2.1.id, hoe.2.1.le h2⟩, ⟨oe.val.2.2.id, hoe.2.2.le h2⟩, ⟨eo.val.2.id, heo.2⟩)

end

/-- Where `ac` is the code of an answer `y`, the conditions are exact for the closure at `y` and the events it returns
fitting the state, and where they hold the outputs are those of applying the events. -/
theorem encodeOwnAnswer_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {r : Ty} (hr : r.isStructureFree T = true) {Γ : List Ty} {site : StructureFreeSite T Γ (Ty.fn [r] (.list v.event))}
    {d : SiteDef T L Γ [r] (.list v.event)} (hd : d.Ok senv.tab site) {t : TermTable} (h0 : senv.tab.Le t)
    {σ : Codes L Γ} (hσ : Codes.Valid t Γ σ) (ac : CodeIn L r t) (data : TmIn t (L.sort v.data)) (now : TmIn t .int)
    (xs : TablesIn L v.machines t) (n q : TmIn t .int) :
    (encodeOwnAnswer L chk senv hr hd h0 hσ ac data now xs n q).Keeps fun X o =>
      ∀ M, (v.apply.toClosure.fits L.count).1 → ∀ env y, Rels (T := T) M L t Γ (Ty.up _ site.hΓ env) σ →
        Smt.Rel (T := T) M L t r (Ty.up _ hr y) ac.val →
        (∀ s : State v, X.den M now.id = .int s.now →
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) (X.den M data.id) →
          MachinesRel X M L v.machines xs.val s.machines →
          (X.Holds M o.2.1.tm ∧ X.Holds M o.2.2.1.tm ∧ X.Holds M o.2.2.2.tm ↔
            onResponseFits L.count s (site.fn env) y)) ∧
        ∀ (a : Step.Acc v) (f : Tm .int) (q0 : Nat), X.den M now.id = .int a.state.now →
          RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M data.id) →
          MachinesRel X M L v.machines xs.val a.state.machines → X.den M f.id = .int (Int.ofNat a.state.fresh) →
          X.den M n.id = .int (Int.ofNat a.state.nextId) → X.den M q.id = .int q0 →
          X.Holds M o.2.1.tm ∧ X.Holds M o.2.2.1.tm ∧ X.Holds M o.2.2.2.tm →
          AccRel X M L lf a o.1.val f q0 (.ok (Step.applyEvents a ((site.fn env).fn ⟨y, ()⟩))) := by
  have hap : senv.code.service.apply.Ok senv.tab v.apply.toClosure := senv.ok.code.1.1
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  unfold encodeOwnAnswer
  refine Grown.Keeps.bind (B.grown_holds _ _
    (encodeOnResponse_made senv.events site hd v.event_isStructureFree hr h0 hσ ac.valid)) fun {t1} h1 oe hE => ?_
  have hS := (oe.holds _ (.refl _)).1
  have hxs := fun p hp => (xs.valid p hp).le h1
  refine Grown.Keeps.bind (B.grown_holds _ _ (Made.and
    (encodeEvents_made chk hshs hshp senv hap oe.val.1 (h0.trans h1) (h0.trans h1) hS (now.valid.le h1)
      (data.valid.le h1) hxs (n.valid.le h1) (q.valid.le h1))
    (loop_acc chk hshs hshp senv hap oe.val.1 (h0.trans h1) (h0.trans h1) hS (now.valid.le h1)
      (data.valid.le h1) hxs (n.valid.le h1) (q.valid.le h1)))) fun {t2} h2 eo hoc => fun X hX => ?_
  intro M hfA env y hσR hy
  have O := (hE X (h2.trans hX)).2.2.2 M env y hσR hy
  refine ⟨fun s hnow hdata hms => ⟨?_, ?_⟩, fun a f q0 hnow hdata hms hf hn hq hc => ?_⟩
  · rintro ⟨hc1, hc2, hc3⟩
    obtain ⟨sv, hS, hh⟩ := O.2.2 hc1 hc2
    exact ⟨O.1.1 hc1, (O.2.1 hc1).1 hc2, ((hoc X hX).1.2.2.2 M hfA sv hS _ hh s hnow hdata hms).1.1 hc3⟩
  · rintro ⟨p1, p2, p3⟩
    have hc1 := O.1.2 p1
    have hc2 := (O.2.1 hc1).2 p2
    obtain ⟨sv, hS, hh⟩ := O.2.2 hc1 hc2
    exact ⟨hc1, hc2, ((hoc X hX).1.2.2.2 M hfA sv hS _ hh s hnow hdata hms).1.2 p3⟩
  · obtain ⟨sv, hS, hh⟩ := O.2.2 hc.1 hc.2.1
    exact (hoc X hX).2 M hfA a sv hS _ hh hnow hdata hms f q0 hn hq hf hc.2.2

/-- The own command's terms are in `X`: its admission, its decision's test and `ensures`, and its outputs. -/
def OwnCommandOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} (X : TermTable)
    (o : OwnCommandOut L v lf rej) : Prop :=
  o.toAdmitOut.Valid X ∧ o.decided.ok.Valid X ∧ (∀ p ∈ o.decided.ensures, p.2.Valid X) ∧ o.done.Valid X

theorem OwnCommandOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty}
    {o : OwnCommandOut L v lf rej} {X X' : TermTable} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, fun p hp => (h.2.2.1 p hp).le hle, h.2.2.2.le hle⟩

/-- An own command's outputs whose terms are in `u`: the plain record with one proof. -/
structure OwnCommandIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (rej : Ty) (u : TermTable) where
  val : OwnCommandOut L v lf rej
  valid : val.Valid u

section
variable (L : Layout) {P : List (AnySite T)}

/-- An own command from the state's terms and its payload `si`: its admission, its decision, and its `on_response` at
the captures `σ`, with the condition that its run fits. -/
def encodeOwnCommand {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands) {cc : CommandCode L x} (hcc : cc.Ok senv.tab)
    (N : Found L Ty.nil) (R : Found L (Ty.result Ty.nil x.rejection)) {Γ : List Ty}
    {site : StructureFreeSite T Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))}
    {d : SiteDef T L Γ [Ty.result Ty.nil x.rejection] (.list v.event)} (hd : d.Ok senv.tab site) {t : TermTable}
    (h0 : senv.tab.Le t) {σ : Codes L Γ} (hσ : Codes.Valid t Γ σ) (data : TmIn t (L.sort v.data))
    (now fresh n q : TmIn t .int) (si : TmIn t (L.sort x.payload)) (xs : TablesIn L v.machines t) :
    Grown t (fun u => OwnCommandIn L v lf x.rejection u × TmIn u .bool) :=
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hap : senv.code.service.apply.Ok senv.tab v.apply.toClosure := senv.ok.code.1.1
  (B.grown (P := fun X r => r.1.Valid X ∧ r.2.Valid X) _ ((encodeOwnAdmit_made x.structureFree.payload
    (hit := senv.tys.ownCommands x hx) hcc.1 h0 si.valid).mono fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩)).bind
    fun {t1} h1 ac =>
  have hac := ac.holds _ (.refl _)
  (encodeOwnContext L (senv.ownCommandContexts x hx) (data.lift h1) (now.lift h1) (fresh.lift h1) (si.lift h1)).bind
    fun {t2} h2 cx =>
  have l2 := h1.trans h2
  (B.grown (P := fun X r => r.1.ok.Valid X ∧ r.1.rejection.Valid X ∧ r.1.after.Valid X ∧
      (∀ p ∈ r.1.ensures, p.2.Valid X) ∧ r.2.Valid X) _
    ((encodeDecide_made chk hshs hshp x hcc senv hap (senv.ownCommandResults x hx) (senv.ownAfters x hx)
      (h0.trans l2) (h0.trans l2) cx.valid (now.valid.le l2) (data.valid.le l2) (fun p hp => (xs.valid p hp).le l2)
      (n.valid.le l2) (q.valid.le l2)).mono fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)).bind
    fun {t3} h3 dd =>
  have hdd := dd.holds _ (.refl _)
  (B.grown (P := fun X c => c.Valid X) (B.ctor N.d 0 [])
    ((B.ctor_made (by simp [TermTable.AllValid])).mono fun _ _ _ h => h.1)).bind fun {t4} h4 cn =>
  (B.grown (P := fun X c => c.Valid X) (B.ctor R.d 0 [⟨_, cn.val⟩]) ((B.ctor_made fun y hy => by
    obtain rfl := List.mem_singleton.1 hy; exact cn.holds _ (.refl _)).mono fun _ _ _ h => h.1)).bind
    fun {t5} h5 okc =>
  (B.grown (P := fun X c => c.Valid X) (B.ctor R.d 1 [⟨_, dd.val.1.rejection⟩]) ((B.ctor_made fun y hy => by
    obtain rfl := List.mem_singleton.1 hy; exact hdd.2.1.le (h4.trans h5)).mono fun _ _ _ h => h.1)).bind
    fun {t6} h6 erc =>
  have l36 := h4.trans (h5.trans h6)
  (G.ite (s := .dt R.d) ⟨dd.val.1.ok.id, hdd.1.le l36⟩ ⟨okc.val.id, okc.holds _ h6⟩
    ⟨erc.val.id, erc.holds _ (.refl _)⟩).bind fun {t7} h7 ans =>
  have l7 := l2.trans (h3.trans (l36.trans h7))
  have hA7 := hdd.2.2.1.le (l36.trans h7)
  (encodeOwnAnswer L chk senv (ownAnswer_isStructureFree x) hd (h0.trans l7) (hσ.le l7)
    ⟨Code.ofSorted (Ty.result Ty.nil x.rejection) (R.term ans.tm), Code.Valid.ofSorted rfl (ans.valid.cast _)⟩
    ⟨dd.val.1.after.data.id, hA7.1⟩ (now.lift l7) ⟨dd.val.1.after.tables, hA7.2.1⟩ ⟨dd.val.1.after.nextId.id, hA7.2.2.1⟩
    ⟨dd.val.1.after.queued.id, hA7.2.2.2.2.2.1⟩).bind fun {t9} h9 oe =>
  have l39 := l36.trans (h7.trans h9)
  (G.allT (dd.val.1.ensures.map (·.2)) fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy; exact (hdd.2.2.2.1 p hp).le l39).bind fun {t10} h10 al =>
  (G.not al).bind fun {t11} h11 nal =>
  (G.and ⟨dd.val.1.ok.id, hdd.1.le (l39.trans (h10.trans h11))⟩ nal).bind fun {t12} h12 bad =>
  (G.lit true).bind fun {t13} h13 tt =>
  have l913 := h10.trans (h11.trans (h12.trans h13))
  (G.andT (oe.2.2.1.lift l913) (oe.2.2.2.lift l913)).bind fun {t14} h14 a67 =>
  (G.andT (oe.2.1.lift (l913.trans h14)) a67).bind fun {t15} h15 a5 =>
  (G.ite (bad.lift (h13.trans (h14.trans h15))) (tt.lift (h14.trans h15)) a5).bind fun {t16} h16 i5 =>
  have l316 := l39.trans (l913.trans (h14.trans (h15.trans h16)))
  (G.andT ⟨dd.val.2.id, hdd.2.2.2.2.le l316⟩ i5).bind fun {t17} h17 rest =>
  have l117 := h2.trans (h3.trans (l316.trans h17))
  (B.grown _ (AdmitOut.gate_made (hac.1.1.le l117) (fun p hp => (hac.1.2 p hp).le l117) (hac.2.le l117)
    rest.valid)).bind fun {t18} h18 g =>
  have hA := hdd.2.2.1.le (l316.trans (h17.trans h18))
  have hO := oe.1.valid.le (l913.trans (h14.trans (h15.trans (h16.trans (h17.trans h18)))))
  .pure (⟨⟨ac.val.1, dd.val.1, oe.1.val⟩, hac.1.le (l117.trans h18),
    hdd.1.le (l316.trans (h17.trans h18)), fun p hp => (hdd.2.2.2.1 p hp).le (l316.trans (h17.trans h18)),
    ⟨hO.1, hO.2.1, hO.2.2.1, slotsValid_append_map hA.2.2.2.1 hO.2.2.2.1, slotsValid_append_map hA.2.2.2.2.1 hO.2.2.2.2.1,
      hO.2.2.2.2.2.1, slotsValid_append.2 ⟨hA.2.2.2.2.2.2, hO.2.2.2.2.2.2⟩⟩⟩, ⟨g.val.id, (g.holds _ (.refl _)).1⟩)

end

open TermTable in
/-- An own command: its callers' check holds; the condition is exact for its validations and, where none is broken,
for its decision and what follows it; where it holds, a broken validation or `ensures` rule is the command's fault and
otherwise the outputs are those of the decision's events and then its `on_response` events. -/
theorem encodeOwnCommand_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands) {cc : CommandCode L x} (hcc : cc.Ok senv.tab)
    (N : Found L Ty.nil) (R : Found L (Ty.result Ty.nil x.rejection)) {Γ : List Ty}
    {site : StructureFreeSite T Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))}
    {d : SiteDef T L Γ [Ty.result Ty.nil x.rejection] (.list v.event)} (hd : d.Ok senv.tab site) {t : TermTable}
    (h0 : senv.tab.Le t) {σ : Codes L Γ} (hσ : Codes.Valid t Γ σ) (data : TmIn t (L.sort v.data))
    (now fresh n q : TmIn t .int) (si : TmIn t (L.sort x.payload)) (xs : TablesIn L v.machines t) :
    (encodeOwnCommand L chk senv x hx hcc N R hd h0 hσ data now fresh n q si xs).Keeps fun X r =>
      ∀ M, RuleV.fits L.count x.validates → (x.decide.toClosure.fits L.count).1 → RuleV.fits L.count x.ensures →
        (v.apply.toClosure.fits L.count).1 → ∀ (a : Step.Acc v) payload env, Rels (T := T) M L t Γ (Ty.up _ site.hΓ env) σ →
        ∀ (f1 : Tm .int) (q0 : Nat),
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M data.id) →
        X.den M now.id = .int a.state.now → X.den M fresh.id = .int (Int.ofNat a.state.fresh) →
        X.den M n.id = .int (Int.ofNat a.state.nextId) → X.den M q.id = .int q0 →
        MachinesRel X M L v.machines xs.val a.state.machines →
        RelV (T := T) L x.payload (Ty.up _ x.structureFree.payload payload) (X.den M si.id) →
        X.den M f1.id = .int (Int.ofNat (a.state.fresh + 1)) →
        X.den M r.1.val.callerOk.id = .bool true ∧
        (X.Holds M r.2.tm ↔ RuleV.appFits L.count x.validates payload ∧
          (Step.broken (rulesAt x.validates payload) = [] →
            x.decide.appFits L.count (Step.ownCtx a.state a.state.data payload, ()) ∧
              ownDecidedFits L.count { a.state with fresh := a.state.fresh + 1 } x
                (Step.ownCtx a.state a.state.data payload) (site.fn env)
                (x.decide.fn (Step.ownCtx a.state a.state.data payload, ())))) ∧
        (X.Holds M r.2.tm →
          match brokenIn X M r.1.val.rules with
          | n :: ns => Step.runCommand a x payload (site.fn env) = .error (.invalidOwnRequest x.name (n :: ns))
          | [] =>
            match (X.den M r.1.val.decided.ok.id).toBool, brokenIn X M r.1.val.decided.ensures with
            | true, n :: ns => Step.runCommand a x payload (site.fn env) = .error (.ensures x.name (n :: ns))
            | _, _ => AccRel X M L lf a r.1.val.done f1 q0 (Step.runCommand a x payload (site.fn env))) := by
  have hap : senv.code.service.apply.Ok senv.tab v.apply.toClosure := senv.ok.code.1.1
  unfold encodeOwnCommand
  refine Grown.Keeps.bind (B.grown_holds _ _ (encodeOwnAdmit_made x.structureFree.payload
    (hit := senv.tys.ownCommands x hx) hcc.1 h0 si.valid)) fun {t1} h1 ac hac => ?_
  refine Grown.Keeps.bind (encodeOwnContext_keeps v.data_isStructureFree x.structureFree.payload x.structureFree.context
    _ _ _ _ _) fun {t2} h2 cx hcx => ?_
  have l2 := h1.trans h2
  refine Grown.Keeps.bind (B.grown_holds _ _ (encodeDecide_made chk (lf.inSites chk.reach)
    (lf.shapesHold chk.sites chk.reach) x hcc senv hap (senv.ownCommandResults x hx) (senv.ownAfters x hx) (h0.trans l2)
    (h0.trans l2) cx.valid (now.valid.le l2) (data.valid.le l2) (fun p hp => (xs.valid p hp).le l2) (n.valid.le l2)
    (q.valid.le l2))) fun {t3} h3 dd hdd => ?_
  refine Grown.Keeps.bind (B.grown_holds _ _ (found_ctor_made (T := T) N ⟨0, by simp⟩ (fs := [])
    (by simp [TermTable.AllValid]))) fun {t4} h4 cn hcn => ?_
  refine Grown.Keeps.bind (B.grown_holds _ _ (found_ctor_made (T := T) R ⟨0, by simp⟩ (fs := [⟨_, cn.val⟩])
    fun y hy => by obtain rfl := List.mem_singleton.1 hy; exact cn.holds _ (.refl _))) fun {t5} h5 okc hok5 => ?_
  refine Grown.Keeps.bind (B.grown_holds _ _ (found_ctor_made (T := T) R ⟨1, by simp⟩
    (fs := [⟨_, dd.val.1.rejection⟩]) fun y hy => by
      obtain rfl := List.mem_singleton.1 hy; exact (dd.holds _ (.refl _)).2.1.le (h4.trans h5))) fun {t6} h6 erc her6 => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      if (X.den M dd.val.1.ok.id).toBool then X.den M okc.val.id else X.den M erc.val.id)
    (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t7} h7 ans hans => ?_
  refine Grown.Keeps.bind (encodeOwnAnswer_keeps chk senv (ownAnswer_isStructureFree x) hd _ _ _ _ _ _ _ _)
    fun {t9} h9 oe hE => ?_
  refine Grown.Keeps.bind (G.allT_holds _ _) fun {t10} h10 al hal => ?_
  refine Grown.Keeps.bind (G.not_holds _) fun {t11} h11 nal hnal => ?_
  refine Grown.Keeps.bind (G.and_holds _ _) fun {t12} h12 bad hbad => ?_
  refine Grown.Keeps.bind (G.lit_holds _) fun {t13} h13 tt htt => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t14} h14 a67 ha67 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t15} h15 a5 ha5 => ?_
  refine Grown.Keeps.bind (Q' := fun X c => ∀ M, X.den M c.id =
      if (X.den M bad.id).toBool then X.den M tt.id else X.den M a5.id)
    (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t16} h16 i5 hi5 => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t17} h17 rest hrest => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t18} h18 g hg => fun X hX => ?_
  dsimp only [Grown.pure]
  obtain ⟨⟨adm, c1⟩, ach⟩ := ac
  obtain ⟨⟨dc, cd⟩, ddh⟩ := dd
  obtain ⟨⟨o2, ho2⟩, c5, c6, c7⟩ := oe
  dsimp only at hans hal hbad hrest ha67 ha5 ddh hdd hE
  intro M hfV hfD hfE hfA a payload env hσR f1 q0 hdata hnow hfresh hn0 hq0 hms hpay hf1
  have l7 : t.Le t7 := by le_chain
  have x2 : t2.Le X := by le_chain
  have x7 : t7.Le X := by le_chain
  have haX := hac X (by le_chain)
  have hdX := hdd X (by le_chain)
  have hrn := ownAnswer_isStructureFree x
  have hok := haX.2.2.2.1 M
  have hrules := haX.2.2.2.2 M hfV payload hpay
  have hctxR := hcx t2 (.refl _) M a.state payload
    (by rw [TmIn.lift_id, ← den_le x2 M (data.valid.le l2).1]; exact hdata)
    (by rw [TmIn.lift_id, ← den_le x2 M (now.valid.le l2).1]; exact hnow)
    (by rw [TmIn.lift_id, ← den_le x2 M (fresh.valid.le l2).1]; exact hfresh)
    (by rw [TmIn.lift_id, ← den_le x2 M (si.valid.le l2).1]; exact hpay)
  let a1 : Step.Acc v := { a with state := { a.state with fresh := a.state.fresh + 1 } }
  have D := hdX.2.2.2.2.2 M hfD hfE hfA a1 _ hctxR f1 q0 hnow hdata hms hn0 hq0 hf1
  have htX : X.Holds M tt.tm := (htt X (by le_chain) M).2 rfl
  have hokH : X.Holds M adm.callerOk := by simp [Holds, hok, Val.toBool]
  have hbadH : X.Holds M bad.tm ↔ X.Holds M dc.ok ∧ brokenIn X M dc.ensures ≠ [] := by
    rw [hbad X (by le_chain) M, TmIn.tm_mk, hnal X (by le_chain) M, hal X (by le_chain) M, List.forall_mem_map, ne_eq,
      brokenIn_nil]
  have hrestH : X.Holds M rest.tm ↔ X.Holds M cd ∧
      (¬ X.Holds M bad.tm → X.Holds M c5.tm ∧ X.Holds M c6.tm ∧ X.Holds M c7.tm) := by
    rw [hrest X (by le_chain) M, TmIn.tm_mk,
      holds_ite (r := i5.tm) (c := bad.tm) (a := tt.tm) (b := a5.tm) (hi5 X (by le_chain) M),
      ha5 X (by le_chain) M, ha67 X (by le_chain) M]
    simp only [TmIn.lift_tm, htX, implies_true, true_and]
  have hok7 : dc.ok.Valid t7 := (ddh _ (.refl _)).1.le (by le_chain)
  have hrj7 : dc.rejection.Valid t7 := (ddh _ (.refl _)).2.1.le (by le_chain)
  have hans7 := hans t7 (.refl _)
  have hacA : X.den M dc.ok.id = .bool true → Smt.Rel (T := T) M L t7 _ (Ty.up _ hrn Step.okNil)
      (Code.ofSorted (Ty.result Ty.nil x.rejection) (R.term ans.tm)) := fun hokt => by
    refine (rel_ofSorted _).2 ⟨ans.valid.cast _, ?_⟩
    refine (?_ : RelV (T := T) L _ _ (t7.den M ans.id))
    rw [hans7, ← den_le x7 M hok7.1, hokt, toBool_bool]
    simp only [↓reduceIte]
    have hnil := (hcn _ (h5.trans (h6.trans h7))).2 M () (by trivial)
    rw [← up_nil (by simp [Ty.nil, Alt.tys])] at hnil
    erw [up_okNil hrn]
    exact (hok5 _ (h6.trans h7)).2 M (Ty.up Ty.nil (by simp [Ty.nil, Alt.tys]) (.inl ()), ()) ⟨_, _, rfl, hnil, rfl⟩
  have hacR : ∀ j, RelV (T := T) L x.rejection (Ty.up _ x.structureFree.rejection j) (X.den M dc.rejection.id) →
      X.den M dc.ok.id = .bool false → Smt.Rel (T := T) M L t7 _ (Ty.up _ hrn (.inr (.inl (j, ()))))
        (Code.ofSorted (Ty.result Ty.nil x.rejection) (R.term ans.tm)) := fun j hrj hokf => by
    refine (rel_ofSorted _).2 ⟨ans.valid.cast _, ?_⟩
    refine (?_ : RelV (T := T) L _ _ (t7.den M ans.id))
    rw [hans7, ← den_le x7 M hok7.1, hokf, toBool_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    erw [den_le x7 M hrj7.1] at hrj
    erw [up_err hrn x.structureFree.rejection j]
    exact (her6 _ h7).2 M (Ty.up _ x.structureFree.rejection j, ()) ⟨_, _, rfl, hrj, rfl⟩
  have OA := fun ans hac => hE X (by le_chain) M hfA env ans (hσR.le l7) hac
  have hgH := (hg X hX).2 M
  refine ⟨hok, ?_, fun hc => ?_⟩
  · rw [TmIn.tm_mk, hgH]
    simp only [hokH, true_implies]
    have hrestC : X.Holds M c1 → ((brokenIn X M adm.rules = [] → X.Holds M rest.tm) ↔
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
              ((¬ X.Holds M bad.tm → X.Holds M c5.tm ∧ X.Holds M c6.tm ∧ X.Holds M c7.tm) ↔
                onResponseFits L.count a1.state (site.fn env) (.inr (.inl (j, ())))) := fun p2 => by
            obtain ⟨hokf, hrj, hacc⟩ := R (E.2 ⟨p2, trivial⟩)
            obtain ⟨r1, r2, -⟩ := hacc.ends
            have hnb : ¬ X.Holds M bad.tm := fun h => by
              have := (hbadH.1 h).1
              simp [Holds, hokf, Val.toBool] at this
            rw [← (OA _ (hacR j hrj hokf)).1 a1.state hnow r1 r2]
            exact ⟨fun h => h hnb, fun h _ => h⟩
          exact ⟨fun ⟨⟨p2, _⟩, ht⟩ => ⟨p2, (tail p2).1 ht⟩, fun ⟨p2, pt⟩ => ⟨⟨p2, trivial⟩, (tail p2).2 pt⟩⟩
      | inl pr =>
        obtain ⟨events, ⟨⟩⟩ := pr
        intro R E
        simp only [ownDecidedFits]
        let sA := (Step.reactAll a1.state events).1
        have tail : x.decide.appFits L.count (Step.ownCtx a.state a.state.data payload, ()) ∧
            decideFits L.count a1.state x (Step.ownCtx a.state a.state.data payload) (.inl (events, ())) →
            ((¬ X.Holds M bad.tm → X.Holds M c5.tm ∧ X.Holds M c6.tm ∧ X.Holds M c7.tm) ↔
              (Step.broken (rulesAt x.ensures (Step.afterCtx (Step.ownCtx a.state a.state.data payload) sA.data)) = [] →
                onResponseFits L.count sA (site.fn env) Step.okNil)) := fun h => by
          obtain ⟨hokt, hbe, -, -, hrA, hmA⟩ := R (E.2 h)
          have hnA : X.den M now.id = .int sA.now := by
            rw [show sA.now = a.state.now from Step.reactAll_now a1.state events]; exact hnow
          have hokH' : X.Holds M dc.ok := by simp [Holds, hokt, Val.toBool]
          rw [hbadH, ← hbe, ← (OA _ (hacA hokt)).1 sA hnA hrA hmA]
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
      have h567 : X.Holds M c5.tm ∧ X.Holds M c6.tm ∧ X.Holds M c7.tm := hct fun h => by
        have := (hbadH.1 h).1
        simp [Holds, hokf, Val.toBool] at this
      exact AccRel.of_fresh (AccRel.bind (o2 := o2) (f2 := f1)
        (g := fun a2 => .ok (Step.applyEvents a2 ((site.fn env).fn ⟨.inr (.inl (j, ())), ()⟩))) hacc
        fun a2 os hra _ r1 r2 r3 r4 r6 _ => by
        cases hra
        exact (OA _ (hacR j hrj hokf)).2 a1 f1 _ hnow r1 r2 r3 r4 r6 h567)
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
        have h567 : X.Holds M c5.tm ∧ X.Holds M c6.tm ∧ X.Holds M c7.tm := hct fun h => by
          have := (hbadH.1 h).2
          rw [hbe, hbe'] at this
          exact this rfl
        have H := AccRel.of_fresh (AccRel.bind (g := fun a2 => .ok (Step.applyEvents a2 ((site.fn env).fn ⟨Step.okNil, ()⟩)))
          hacc fun a2 os hra _ r1 r2 r3 r4 r6 _ => by
            have hnw : X.den M now.id = .int a2.state.now := by
              cases hra; rw [happly]; exact hnow
            exact (OA _ (hacA hokt)).2 a2 f1 _ hnw r1 r2 r3 r4 r6 h567)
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
    {xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines} {st : TermTable} (h0 : X0.Le st)
    (hs0 : senv.tab.Le st) (hσ : Codes.Valid st Γ σ) (hdv : data.Valid st) (hnv : now.Valid st)
    (hn : n.Valid st) (hq : q.Valid st) (hsi : si.Valid st) (hxs : ∀ p ∈ xs.toSigma, p.2.Valid st) :
    Made st (encodeOwnQuery L v lf senv x hx qc d σ apply data now n q si xs st) fun X r =>
      r.1.callerOk.Valid X ∧ (∀ p ∈ r.1.rules, p.2.Valid X) ∧ r.1.responded.Valid X ∧ r.2.Valid X ∧
      ∀ M, RuleV.fits L.count x.validates → (x.resolve.toClosure.fits L.count).1 → (v.apply.toClosure.fits L.count).1 →
        ∀ (a : Step.Acc v) payload env, Rels (T := T) M L st Γ (Ty.up _ site.hΓ env) σ →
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
