import Tazuna.Smt.Query
import Tazuna.Smt.CommandStep
import Tazuna.Smt.Response
import Tazuna.Smt.Event
import Tazuna.Smt.Clock

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

theorem LayoutFacts.inSites {v : ServiceV T} (lf : LayoutFacts v) {P : List (AnySite T)} (hv : v.Reach P) :
    ∀ sh ∈ lf.shapes, sh.InSites P :=
  fun _ h => shapes_inSites hv (lf.mem_shapes h)

inductive StepOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) : StepKind → Type where
  | command {rej : Ty} (o : CommandOut L v lf rej) : StepOut L v lf (.command rej)
  | query {out : Ty} (o : QueryOut L out) : StepOut L v lf (.query out)
  | response (o : ResponseOut L v lf) : StepOut L v lf .response
  | event (o : FinishOut L v lf) : StepOut L v lf .event
  | clock (o : ClockOut L v lf) : StepOut L v lf .clock

/-- The case a script asks about, which its theorems assume: for a response, that the slot holds the request it names
(`hit`) or that no slot holds one of its type; other kinds have one case. -/
def StepOut.case {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind} : StepOut L v lf k → B (Tm .bool)
  | .response o => pure o.hit
  | _ => tt

structure EncodedStep (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (k : StepKind) where
  out : StepOut L v lf k
  cond : Tm .bool
  codes : Tm .bool
  sites : Tm .bool
  service : ServiceCode L v

section
variable (L : Layout) {P : List (AnySite T)}

def encodeStep (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (S : SymState L v) (inp : SymInput L v lf senv.nT) : B (EncodedStep L v lf inp.stepKind) :=
  let live := inp.live P
  let fin := senv.code.service
  let events := encodeEvents L v lf senv fin.apply
  let finish := encodeFinish L P live v lf senv fin.apply fin.invariants
  match inp with
  | .command i caller payload => do
    let x := v.commands.get i
    let ce := (senv.code.commands.get i).2
    let ⟨o, c⟩ ← encodeCommandWith L P v lf senv events finish x (List.get_mem _ i)
      ce.1 S (← B.var _ caller) (← B.var _ payload)
    pure ⟨.command o, c, ← B.andT ce.2 (← fin.fits), ← sitesT L P v senv, fin⟩
  | .query i caller payload => do
    let q := v.queries.get i
    let qe := (senv.code.queries.get i).2
    let (o, c) ← encodeQuery L (senv.callerEq (.inr (List.ne_nil_of_mem (List.get_mem _ i)))) q
      (senv.queryContexts q (List.get_mem _ i))
      (senv.tys.queries q (List.get_mem _ i)) qe.1 S (← B.var _ caller) (← B.var _ payload)
    pure ⟨.query o, c, qe.2, ← tt, fin⟩
  | .response k j to value => do
    let ⟨o, c⟩ ← encodeResponseWith L P lf k lf.shapes[k] (List.getElem_mem _)
      (senv.tys.shapes _ (lf.mem_shapes (List.getElem_mem _))) (senv.responses.get k) senv events finish j S
      (← B.var _ to) (← B.var _ value)
    pure ⟨.response o, c, ← fin.fits, ← sitesT L P v senv, fin⟩
  | .event i value => do
    let w := (senv.code.wraps.get i).2
    let ⟨o, c⟩ ← encodeEventWith L P v lf senv events finish w S (← B.var _ value)
    pure ⟨.event o, c, ← B.andT w.fits (← fin.fits), ← sitesT L P v senv, fin⟩
  | .clock advance => do
    let ⟨o, c⟩ ← encodeClockWith L P v lf senv finish S (← B.add S.now (← B.var _ advance)) none
    pure ⟨.clock o, c, ← fin.fits, ← sitesT L P v senv, fin⟩
  | .timer j key => do
    let ⟨o, c⟩ ← encodeClockWith L P v lf senv finish S S.now (some ⟨j, ← B.var _ key⟩)
    pure ⟨.clock o, c, ← fin.fits, ← sitesT L P v senv, fin⟩

end

section
variable (S : Ty → Nat) (w : Written) {v : ServiceV T}

def kindCodesFit : PickKind v → Prop
  | .command i =>
    let x := v.commands.get i
    (RuleV.fits S x.validates ∧ (x.decide.fits S).1 ∧ RuleV.fits S x.ensures) ∧ (v.apply.fits S).1 ∧ RuleV.fits S v.invariants
  | .query i => RuleV.fits S (v.queries.get i).validates ∧ ((v.queries.get i).resolve.fits S).1
  | .event i => ((v.subscriptions.get i).wrap.fits S).1 ∧ (v.apply.fits S).1 ∧ RuleV.fits S v.invariants
  | .response | .clock | .timer _ => (v.apply.fits S).1 ∧ RuleV.fits S v.invariants

def codesFit {L : Layout} {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) : Prop :=
  kindCodesFit S inp.kind

def tickFits {v : ServiceV T} [Runnable v] (s : State v) (time : Int) (t : Option (TimerRef v)) : Prop :=
  clockFit S { s with now := time } t ∧
    ∀ s' reqs, Step.fire { s with now := time } t = some (s', reqs) →
      ∀ hok, finishFits S w (Step.start { state := s' } reqs hok)

def stepFits {v : ServiceV T} [Runnable v] (s : State v) : Input v → Prop
  | .command i caller payload =>
    let x := v.commands.get i
    let ctx := Step.ctx s s.data caller payload
    x.callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true →
      RuleV.appFits S x.validates payload ∧
      (Step.broken (rulesAt x.validates payload) = [] →
        x.decide.appFits S (ctx, ()) ∧ decidedFits S w { s with fresh := s.fresh + 1 } x ctx (x.decide.fn (ctx, ())))
  | .query i caller payload => queryFits S s (v.queries.get i) caller payload
  | .response to a => ∀ p, s.pending.find? (·.id == to) = some p → responseFits S w s p to a
  | .event i value =>
    let ev := (v.subscriptions.get i).wrap.fn (value, ())
    (v.subscriptions.get i).wrap.appFits S (value, ()) ∧ eventsFit S s [ev] ∧
      finishFits S w (Step.applyEvents { state := s } [ev])
  | .clock advance => tickFits S w s (s.now + advance) none
  | .timer t => tickFits S w s s.now (some t)

end

section
variable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v}
open TermTable

def StepOut.Valid (X : TermTable) {k : StepKind} : StepOut L v lf k → Prop
  | .command o => o.Valid X
  | .query o => o.callerOk.Valid X ∧ (∀ p ∈ o.rules, p.2.Valid X) ∧ o.result.Valid X
  | .response o => o.Valid X
  | .event o => o.Valid X
  | .clock o => o.timely.Valid X ∧ o.found.Valid X ∧ o.finish.Valid X

/-- The terms a step is read through are in `X`: its out lines, its condition and its codes' and sites' conditions. -/
def EncodedStep.Valid (X : TermTable) {k : StepKind} (t : EncodedStep L v lf k) : Prop :=
  t.out.Valid X ∧ t.cond.Valid X ∧ t.codes.Valid X ∧ t.sites.Valid X

variable (L v lf) in
/-- An encoded step whose terms are in `u`: the plain step with one proof. -/
structure EncodedIn (k : StepKind) (u : TermTable) where
  val : EncodedStep L v lf k
  valid : val.Valid u

/-- The case `StepOut.case` builds holds in `M`. -/
def StepOut.Hit (X : TermTable) (M : SolverModel) {k : StepKind} : StepOut L v lf k → Prop
  | .response o => X.Holds M o.hit
  | _ => True

theorem StepOut.case_made {k : StepKind} {o : StepOut L v lf k} {st : TermTable} (ho : o.Valid st) :
    Made st (o.case st) fun X c => c.Valid X ∧ ∀ M, (X.Holds M c ↔ o.Hit X M) := by
  have htt : Made st (tt st) fun X c => c.Valid X ∧ ∀ M, (X.Holds M c ↔ True) :=
    tt_made.mono fun X _ _ h => ⟨h.1, fun M => iff_of_true (holds_of_true h.2 M) trivial⟩
  cases o with
  | response o => exact Made.pure' fun X hX => ⟨ho.1.le hX, fun M => Iff.rfl⟩
  | command => exact htt
  | query => exact htt
  | event => exact htt
  | clock => exact htt

def StepOut.Rel (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) (s : State v)
    {k : StepKind} : StepOut L v lf k → Input v → Stepped v → Prop
  | .command o, .command i _ _, r => o.Rel X M L lf s i r
  | .query o, .query i _ _, r => r.state = s ∧ o.Rel X M L ((v.queries.get i).structureFree).result r.outcome
  | .response o, .response to _, r => o.Rel X M L lf s to r
  | .event o, .event .., r => (∃ f y rest, o.events = (f, y, ()) :: rest ∧ X.den M f.id = .bool true) ∧
      Finished X M L lf o s { state := s } r
  | .clock o, .clock advance, r => o.Rel X M L lf s (s.now + advance) r
  | .clock o, .timer _, r => o.Rel X M L lf s s.now r
  | _, _, _ => False

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}
open TermTable

theorem encodeStep_service (senv : ServiceEnv L P v lf) (S : SymState L v) (inp : SymInput L v lf senv.nT)
    (st : TermTable) : (encodeStep L P v senv S inp st).1.service = senv.code.service := by
  cases inp <;> simp only [encodeStep, B.run_bind, B.run_pure]

/-- What a step's terms mean (`encodeStep_made`): its codes' condition is exact for the input kind's handlers fitting
and its sites' for the own requests' fitting; where both hold and the case holds, its condition is exact for the step
fitting and, where it holds, the terms read off are the step's and a step that begins a cascade begins it with a coded
queue. -/
abbrev StepMeans [Runnable v] (P : List (AnySite T)) (X : TermTable) {n : Nat} (S : SymState L v) (inp : SymInput L v lf n)
    (t : EncodedStep L v lf inp.stepKind) : Prop :=
  ∀ M, (X.Holds M t.codes ↔ codesFit L.count inp) ∧
    (X.Holds M t.sites ↔ match inp with
      | .query .. => True
      | _ => SitesFit L P v) ∧
    ∀ (s : State v) (x : Input v) hc, StateRel X M L lf S s → Step.PendingInv P s → inp.decode M L hc = some x →
      X.Holds M t.codes → X.Holds M t.sites → t.out.Hit X M →
      (X.Holds M t.cond ↔ stepFits L.count L.written s x) ∧
      (X.Holds M t.cond → t.out.Rel X M L lf s x (step v s x)) ∧
      (X.Holds M t.cond → ∀ a, Step.begins s x = some a → QueueCoded L a)

/-- Whether the case the step of `inp` asks about holds, at the pending table's value `w`: for a response, that the slot
it names holds the request its `to` names, of its shape (`pendingHit`); every other step has one case. -/
def SymInput.hits (senv : StepEnv L lf) (M : SolverModel) (w : Val) : SymInput L v lf senv.nT → Bool
  | .response k j to _ => pendingHit M (L.dtOf (pendingTable T)) senv.dtT senv.dP k j w (M.vars to)
  | _ => true

/-- A step: its codes' condition is exact for the input kind's handlers fitting and its sites' for the own requests'
fitting; where both hold and the case holds, its condition is exact for the step fitting and, where it holds, the
terms read off are the step's (`StepOut.Rel`) and a step that begins a cascade begins it with a coded queue. -/
theorem encodeStep_made [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {S : SymState L v}
    (inp : SymInput L v lf senv.nT) {st : TermTable} (hs0 : senv.tab.Le st) (hS : S.Valid st) :
    Made st (encodeStep L P v senv S inp st) fun X t =>
      t.out.Valid X ∧ t.cond.Valid X ∧ t.codes.Valid X ∧ t.sites.Valid X ∧ StepMeans P X S inp t ∧
        ∀ M, (t.out.Hit X M ↔ inp.hits senv.toStepEnv M (X.den M S.pending.id) = true) := by
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hfin := senv.ok.code.1
  cases inp with
  | command i sc si =>
    have hce := senv.ok.code.2.1 _ (PerItem.get_mem _ i)
    unfold encodeStep
    refine Made.bind' (B.var_made _ sc) fun scT st1 h1 hsc => ?_
    refine Made.bind' (B.var_made _ si) fun siT st2 h2 hsi => ?_
    refine Made.bind' (encodeCommand_made chk hshs hshp senv i (hce.1) hfin _ (fun _ hb => liveJ_site hb)
      (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h) (by le_chain) (hS.le (by le_chain))
      ((hsc _ (Le.refl _)).1.le h2) (hsi _ (Le.refl _)).1) fun oc st3 h3 hoc => ?_
    obtain ⟨o, c⟩ := oc
    refine Made.bind' (ServiceCode.fits_made hfin (by le_chain)) fun ff st4 h4 hff => ?_
    refine Made.bind' (B.andT_holds (hce.2.1.le (by le_chain)) (hff _ (Le.refl _)).1) fun cd st5 h5 hcd => ?_
    refine Made.bind' (sitesT_made senv (by le_chain)) fun sT st6 h6 hsT => Made.pure' fun X hX => ?_
    have hceX := (senv.ok.code.le (hs0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans hX))))))))
      |>.2.1 _ (PerItem.get_mem _ i)
    have hoX := hoc X (h4.trans (h5.trans (h6.trans hX)))
    have hcodes : ∀ M, (X.Holds M cd ↔ codesFit L.count (SymInput.command (L := L) (lf := lf) (slots := senv.nT) i sc si)) := fun M => by
      rw [(hcd X (h6.trans hX)).2 M, hceX.2.2 M, (hff X (h5.trans (h6.trans hX))).2 M]; exact Iff.rfl
    refine ⟨hoX.1, hoX.2.1, (hcd X (h6.trans hX)).1, (hsT X hX).1, fun M => ⟨hcodes M, (hsT X hX).2 M,
      fun s x hc hR hinv hx hcd' hsT' _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨caller, payload, rfl, hscR, hsiR⟩ := decode_command hx
    obtain ⟨⟨hfV, hfD, hfE⟩, hfA, hfI⟩ := (hcodes M).1 hcd'
    have ex := hoX.2.2 M hfV hfD hfE hfA hfI (((hsT X hX).2 M).1 hsT') s hinv hR caller payload
      (by rw [(hsc X (by le_chain)).2 M]; exact hscR) (by rw [(hsi X (by le_chain)).2 M]; exact hsiR)
      (fun _ hdec => liveJ_command chk.reach i s _ payload hdec rfl)
    exact ⟨ex.1, ex.2.1, fun hcond a hb => ex.2.2 hcond a (Step.begins_inv hb).1 (Step.begins_inv hb).2⟩
  | query i sc si =>
    have hqe := senv.ok.code.2.2.1 _ (PerItem.get_mem _ i)
    unfold encodeStep
    refine Made.bind' (B.var_made _ sc) fun scT st1 h1 hsc => ?_
    refine Made.bind' (B.var_made _ si) fun siT st2 h2 hsi => ?_
    refine Made.bind' (encodeQuery_made (lf := lf) i hqe.1 (fun M => senv.ok.callerEq _ M) (by le_chain)
      (hS.le (by le_chain)) ((hsc _ (Le.refl _)).1.le h2) (hsi _ (Le.refl _)).1) fun oc st3 h3 hoc => ?_
    obtain ⟨o, c⟩ := oc
    refine Made.bind' tt_made fun tT st4 h4 htT => Made.pure' fun X hX => ?_
    have hqeX := (senv.ok.code.le (hs0.trans (h1.trans (h2.trans (h3.trans (h4.trans hX))))))
      |>.2.2.1 _ (PerItem.get_mem _ i)
    have hoX := hoc X (h4.trans hX)
    refine ⟨⟨hoX.1, hoX.2.1, hoX.2.2.1⟩, hoX.2.2.2.1, hqeX.2.1, (htT X hX).1,
      fun M => ⟨hqeX.2.2 M, iff_of_true (holds_of_true (htT X hX).2 M) trivial,
      fun s x hc hR hinv hx hcq _ _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨caller, payload, rfl, hscR, hsiR⟩ := decode_query hx
    have ex := hoX.2.2.2.2 M ((hqeX.2.2 M).1 hcq) s caller payload hR
      (by rw [(hsc X (by le_chain)).2 M]; exact hscR) (by rw [(hsi X (by le_chain)).2 M]; exact hsiR)
    exact ⟨ex.1, ex.2, fun _ _ hb => (Step.begins_inv hb).elim⟩
  | response k j toT valT =>
    have hk : lf.shapes[(k : Nat)]? = some lf.shapes[k] := List.getElem?_eq_getElem k.2
    have hrd := senv.ok.responses _ (PerItem.get_mem _ k)
    unfold encodeStep
    refine Made.bind' (B.var_made _ toT) fun tT st1 h1 htT => ?_
    refine Made.bind' (B.var_made _ valT) fun vT st2 h2 hvT => ?_
    refine Made.bind' (encodeResponse_made chk hshs hshp senv hk hrd j hfin _ (fun _ hb => liveJ_site hb)
      (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h) lf.shapes[k].response_isStructureFree (by le_chain)
      (hS.le (by le_chain)) ((htT _ (Le.refl _)).1.le h2) (hvT _ (Le.refl _)).1) fun oc st3 h3 hoc => ?_
    obtain ⟨o, c⟩ := oc
    refine Made.bind' (ServiceCode.fits_made hfin (by le_chain)) fun ff st4 h4 hff => ?_
    refine Made.bind' (sitesT_made senv (by le_chain)) fun sT st5 h5 hsT => Made.pure' fun X hX => ?_
    have hoX := hoc X (h4.trans (h5.trans hX))
    refine ⟨hoX.1, hoX.2.1, (hff X (h5.trans hX)).1, (hsT X hX).1, fun M => ⟨(hff X (h5.trans hX)).2 M,
      (hsT X hX).2 M, fun s x hc hR hinv hx hcodes hsites hhit => ?_⟩, fun M => ?_⟩
    rotate_right
    · show X.Holds M o.hit ↔ _
      rw [TermTable.Holds, hoX.2.2.1 M, (htT X (by le_chain)).2 M]
      simp only [toBool_bool]; rfl
    have hx' : decodeResponse M L (responseTy lf.shapes[k].result lf.shapes[k].rejection) toT valT = some x := hx
    obtain ⟨_, to, value, rfl, hto, hval⟩ := decode_response hx'
    obtain ⟨hfA, hfI⟩ := ((hff X (h5.trans hX)).2 M).1 hcodes
    have ex := hoX.2.2.2 M hfA hfI (((hsT X hX).2 M).1 hsites) s hinv hR to value
      (by rw [(htT X (by le_chain)).2 M]; exact hto) (by rw [(hvT X (by le_chain)).2 M]; exact hval)
      (fun env => liveJ_response chk.reach (lf.inSites chk.reach _ (List.getElem_mem _)).1 _ value env rfl)
    refine ⟨by rw [ex.1]; exact ⟨fun h => h hhit, fun h _ => h⟩, fun hcond => (ex.2 hcond hhit).1,
      fun hcond a hb => ?_⟩
    obtain ⟨p, h, hp, hhold, rfl⟩ := Step.begins_inv hb
    exact (ex.2 hcond hhit).2 p hp h hhold
  | event i sv =>
    have hw := senv.ok.code.2.2.2.2.2.1 _ (PerItem.get_mem _ i)
    unfold encodeStep
    refine Made.bind' (B.var_made _ sv) fun vT st1 h1 hvT => ?_
    refine Made.bind' (encodeEvent_made chk hshs hshp senv i hfin hw _ (fun _ hb => liveJ_site hb)
      (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h) (by le_chain) (hS.le h1) (hvT _ (Le.refl _)).1)
      fun oc st2 h2 hoc => ?_
    obtain ⟨o, c⟩ := oc
    refine Made.bind' (ServiceCode.fits_made hfin (by le_chain)) fun ff st3 h3 hff => ?_
    refine Made.bind' (B.andT_holds (hw.1.2.1.le (by le_chain)) (hff _ (Le.refl _)).1) fun cd st4 h4 hcd => ?_
    refine Made.bind' (sitesT_made senv (by le_chain)) fun sT st5 h5 hsT => Made.pure' fun X hX => ?_
    have hwX := hw.le (hs0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans hX))))))
    have hoX := hoc X (h3.trans (h4.trans (h5.trans hX)))
    have hcodes : ∀ M, (X.Holds M cd ↔ codesFit L.count (SymInput.event (L := L) (lf := lf) (slots := senv.nT) i sv)) :=
      fun M => by rw [(hcd X (h5.trans hX)).2 M, (hwX.2 M).1, (hff X (h4.trans (h5.trans hX))).2 M]; exact Iff.rfl
    obtain ⟨f, y, rest, hev, hf⟩ := hoX.2.2.1
    refine ⟨hoX.1, hoX.2.1, (hcd X (h5.trans hX)).1, (hsT X hX).1, fun M => ⟨hcodes M, (hsT X hX).2 M,
      fun s x hc hR hinv hx hcd' hsT' _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨value, rfl, hsv⟩ := decode_event hx
    obtain ⟨hfW, hfA, hfI⟩ := (hcodes M).1 hcd'
    have ex := hoX.2.2.2 M hfW hfA hfI (((hsT X hX).2 M).1 hsT') s hinv hR value
      (by rw [(hvT X (by le_chain)).2 M]; exact hsv) (liveJ_event chk.reach i s value rfl)
    refine ⟨ex.1, fun hcond => ⟨⟨f, y, rest, hev, hf M⟩, ex.2.1 hcond⟩, fun hcond a hb => ?_⟩
    obtain rfl := Step.begins_inv hb
    exact ex.2.2 hcond
  | clock a =>
    unfold encodeStep
    refine Made.bind' (B.var_made _ a) fun aT st1 h1 haT => ?_
    refine Made.bind' (B.add_made (hS.2.1.le h1) (haT _ (Le.refl _)).1) fun tT st2 h2 htT => ?_
    refine Made.bind' (encodeClock_made chk hshs hshp senv hfin _ (fun _ hb => liveJ_site hb)
      (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h) (by le_chain) (hS.le (by le_chain))
      (htT _ (Le.refl _)).1 (tm := none) (fun _ h => nomatch h)) fun oc st3 h3 hoc => ?_
    obtain ⟨o, c⟩ := oc
    refine Made.bind' (ServiceCode.fits_made hfin (by le_chain)) fun ff st4 h4 hff => ?_
    refine Made.bind' (sitesT_made senv (by le_chain)) fun sT st5 h5 hsT => Made.pure' fun X hX => ?_
    have hoX := hoc X (h4.trans (h5.trans hX))
    refine ⟨⟨hoX.1, hoX.2.1, hoX.2.2.1⟩, hoX.2.2.2.1, (hff X (h5.trans hX)).1, (hsT X hX).1,
      fun M => ⟨(hff X (h5.trans hX)).2 M, (hsT X hX).2 M, fun s x hc hR hinv hx hcodes hsites _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨n, rfl, ha⟩ := decode_clock hx
    obtain ⟨hfA, hfI⟩ := ((hff X (h5.trans hX)).2 M).1 hcodes
    have htime : X.den M tT.id = .int (s.now + n) := by
      rw [(htT X (by le_chain)).2 M, hR.now, (haT X (by le_chain)).2 M, ha]; rfl
    have ex := hoX.2.2.2.2 M hfA hfI (((hsT X hX).2 M).1 hsites) s hinv hR (s.now + n) none htime trivial
      (fun _ _ hok hf => liveJ_clock chk.reach rfl _ _ hf hok)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨s', reqs, -, hf, rfl⟩ := Step.begins_inv hb
    exact ex.2.2 hcond s' reqs hf _
  | timer j k =>
    unfold encodeStep
    refine Made.bind' (B.var_made _ k) fun kT st1 h1 hkT => ?_
    refine Made.bind' (encodeClock_made chk hshs hshp senv hfin _ (fun _ hb => liveJ_site hb)
      (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h) (by le_chain) (hS.le h1) (hS.2.1.le h1)
      (tm := some ⟨j, kT⟩) (fun _ h => by cases h; exact (hkT _ (Le.refl _)).1)) fun oc st2 h2 hoc => ?_
    obtain ⟨o, c⟩ := oc
    refine Made.bind' (ServiceCode.fits_made hfin (by le_chain)) fun ff st3 h3 hff => ?_
    refine Made.bind' (sitesT_made senv (by le_chain)) fun sT st4 h4 hsT => Made.pure' fun X hX => ?_
    have hoX := hoc X (h3.trans (h4.trans hX))
    refine ⟨⟨hoX.1, hoX.2.1, hoX.2.2.1⟩, hoX.2.2.2.1, (hff X (h4.trans hX)).1, (hsT X hX).1,
      fun M => ⟨(hff X (h4.trans hX)).2 M, (hsT X hX).2 M, fun s x hc hR hinv hx hcodes hsites _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨tm, rfl, htm, hkey⟩ := decode_timer hx
    obtain ⟨hfA, hfI⟩ := ((hff X (h4.trans hX)).2 M).1 hcodes
    have ex := hoX.2.2.2.2 M hfA hfI (((hsT X hX).2 M).1 hsites) s hinv hR s.now (some tm) hR.now
      ⟨htm.symm, by rw [(hkT X (by le_chain)).2 M]; exact hkey⟩
      (fun _ _ hok hf => liveJ_clock chk.reach rfl _ _ hf hok)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨s', reqs, -, hf, rfl⟩ := Step.begins_inv hb
    exact ex.2.2 hcond s' reqs hf _

end

end Tazuna.Smt
