import Tazuna.Smt.Query
import Tazuna.Smt.CommandStep
import Tazuna.Smt.Response
import Tazuna.Smt.Event
import Tazuna.Smt.Clock

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

inductive StepOut (L : Layout T) (v : ServiceV T) (lf : LayoutFacts v) : StepKind v → Type where
  | command {i : Fin v.commands.length} (o : CommandOut L v lf (v.commands.get i).rejection) : StepOut L v lf (.command i)
  | query {i : Fin v.queries.length} (o : QueryOut L (v.queries.get i).result) : StepOut L v lf (.query i)
  | response {k : Fin (shapes v).length} (o : ResponseOut L v lf) : StepOut L v lf (.response k)
  | event {i : Fin v.subscriptions.length} (o : FinishOut L v lf) : StepOut L v lf (.event i)
  | clock (o : ClockOut L v lf) : StepOut L v lf .clock
  | timer {j : Fin v.machines.length} {timed : (v.machines.get j).timers.isSome = true} (o : ClockOut L v lf) :
    StepOut L v lf (.timer j timed)

structure EncodedStep (L : Layout T) (v : ServiceV T) (lf : LayoutFacts v) (k : StepKind v) where
  out : StepOut L v lf k
  cond : Tm .bool
  /-- What is left of the condition without the invariants' side conditions (`StepCondIn`). -/
  free : Tm .bool
  codes : Tm .bool
  sites : Tm .bool

section
variable (S : Ty → Nat) (w : Written) {v : ServiceV T}

def _root_.Tazuna.Ir.PickKind.codesFit : PickKind v → Prop
  | .command i =>
    let x := v.commands.get i
    (RuleV.fits S x.validates ∧ (x.decide.fits S).1 ∧ RuleV.fits S x.ensures) ∧ (v.apply.fits S).1 ∧ RuleV.fits S v.invariants
  | .query i => RuleV.fits S (v.queries.get i).validates ∧ ((v.queries.get i).resolve.fits S).1
  | .event i => ((v.subscriptions.get i).wrap.fits S).1 ∧ (v.apply.fits S).1 ∧ RuleV.fits S v.invariants
  | .response | .clock | .timer _ => (v.apply.fits S).1 ∧ RuleV.fits S v.invariants

def tickFits {v : ServiceV T} [Runnable v] (s : State v) (time : Int) (t : Option (TimerRef v)) : Prop :=
  clockFit S { s with now := time } t ∧
    ∀ s' reqs, Step.fire { s with now := time } t = some (s', reqs) →
      ∀ hok, finishFits S w (Step.start { state := s' } reqs hok)

def stepFits {v : ServiceV T} [Runnable v] (s : State v) : Input v → Prop
  | .command i caller payload => commandFits S w s (v.commands.get i) caller payload
  | .query i caller payload => queryFits S s (v.queries.get i) caller payload
  | .response to a => ∀ p, s.pending.find? (·.id == to) = some p → responseFits S w s p to a
  | .event i value => eventStepFits S w s i value
  | .clock advance => tickFits S w s (s.now + advance) none
  | .timer t => tickFits S w s s.now (some t)

end

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}
open TermTable

def StepOut.Valid (X : TermTable) {k : StepKind v} : StepOut L v lf k → Prop
  | .command o => o.Valid X
  | .query o => o.Valid X
  | .response o => o.Valid X
  | .event o => o.Valid X
  | .clock o | .timer o => o.Valid X

/-- The terms a step is read through are in `X`: its out lines, its condition, with what is left of it holding wherever
it does, and its codes' and sites' conditions. -/
structure EncodedStep.Valid (X : TermTable) {k : StepKind v} (t : EncodedStep L v lf k) : Prop where
  out : t.out.Valid X
  cond : t.cond.Valid X
  free : t.free.Valid X
  frees : ∀ X', X.Le X' → ∀ M, X'.Holds M t.cond → X'.Holds M t.free
  codes : t.codes.Valid X
  sites : t.sites.Valid X

theorem StepOut.Valid.le {k : StepKind v} {o : StepOut L v lf k} {X X' : TermTable} (h : o.Valid X) (hle : X.Le X') :
    o.Valid X' := by
  cases o with
  | command o => exact CommandOut.Valid.le h hle
  | query o => exact QueryOut.Valid.le h hle
  | response o => exact ResponseOut.Valid.le h hle
  | event o => exact FinishOut.Valid.le h hle
  | clock o | timer o => exact ClockOut.Valid.le h hle

instance {k : StepKind v} : Stays (α := StepOut L v lf k) (StepOut.Valid ·) := ⟨fun h hle => h.le hle⟩

theorem EncodedStep.Valid.le {k : StepKind v} {e : EncodedStep L v lf k} {X X' : TermTable} (h : e.Valid X)
    (hle : X.Le X') : e.Valid X' :=
  ⟨h.out.le hle, h.cond.le hle, h.free.le hle, fun X hX => h.frees X (hle.trans hX), h.codes.le hle, h.sites.le hle⟩

instance {k : StepKind v} : Stays (α := EncodedStep L v lf k) (EncodedStep.Valid ·) := ⟨fun h hle => h.le hle⟩

variable (L v lf) in
/-- An encoded step whose terms are in `u`: the plain step with one proof. -/
abbrev EncodedIn (k : StepKind v) := In (α := EncodedStep L v lf k) (EncodedStep.Valid ·)

variable (L v lf) in
/-- A step's out lines whose terms are in `u`: the plain lines with one proof. -/
abbrev StepOutIn (k : StepKind v) := In (α := StepOut L v lf k) (StepOut.Valid ·)

@[inline] def EncodedIn.out {k : StepKind v} {u : TermTable} (e : EncodedIn L v lf k u) : StepOutIn L v lf k u :=
  ⟨e.val.out, e.valid.out⟩

/-- The case `StepOutIn.case` builds holds in `M`. -/
def StepOut.Hit (X : TermTable) (M : SolverModel) {k : StepKind v} : StepOut L v lf k → Prop
  | .response o => X.Holds M o.hit
  | .command _ | .query _ | .event _ | .clock _ | .timer _ => True

/-- The case a script asks about, which its theorems assume: for a response, that the slot holds the request it names
(`hit`) or that no slot holds one of its type; other kinds have one case. -/
def StepOutIn.case {k : StepKind v} {t : TermTable} (o : StepOutIn L v lf k t) : Build t (TmIn · .bool) :=
  match o.val, o.valid with
  | .response r, h => .pure ⟨r.hit.id, h.1⟩
  | .command _, _ | .query _, _ | .event _, _ | .clock _, _ | .timer _, _ => G.lit true

theorem StepOutIn.case_keeps {k : StepKind v} {t : TermTable} (o : StepOutIn L v lf k t) :
    o.case.Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.val.Hit X M) := by
  have hlit : (G.lit (t := t) true).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ True) :=
    (G.lit_holds true).mono fun _ _ h M => iff_of_true ((h M).2 rfl) trivial
  obtain ⟨o, ho⟩ := o
  unfold StepOutIn.case
  cases o with
  | response o => exact fun _ _ _ => Iff.rfl
  | command => exact hlit
  | query => exact hlit
  | event => exact hlit
  | clock => exact hlit
  | timer => exact hlit

def StepOut.Rel (X : TermTable) (M : SolverModel) (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) (s : State v)
    {k : StepKind v} : StepOut L v lf k → Input v → Stepped v → Prop
  | .command o, .command i _ _, r => o.Rel X M L lf s i r
  | .query o, .query i _ _, r => r.state = s ∧ o.Rel X M L ((v.queries.get i).structureFree).result r.outcome
  | .response o, .response to _, r => o.Rel X M L lf s to r
  | .event o, .event .., r => (∃ f y rest, o.events = (f, y, ()) :: rest ∧ X.den M f.id = .bool true) ∧
      Finished X M L lf o s { state := s } r
  | .clock o, .clock advance, r => o.Rel X M L lf s (s.now + advance) r
  | .timer o, .timer _, r => o.Rel X M L lf s s.now r
  | _, _, _ => False

end

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}
open TermTable

/-- What a step's terms mean (`encodeStep_keeps`): its codes' condition is exact for the input kind's handlers fitting
and its sites' for the own requests' fitting; where both hold and the case holds, its condition is exact for the step
fitting and, where it holds, the terms read off are the step's and a step that begins a cascade begins it with a coded
queue. -/
abbrev StepMeans [Runnable v] (X : TermTable) {n : Nat} (S : SymState L v) (inp : SymInput lf n)
    (t : EncodedStep L v lf inp.kind) : Prop :=
  ∀ M, (X.Holds M t.codes ↔ inp.kind.pick.codesFit L.count) ∧
    (X.Holds M t.sites ↔ match inp.kind with
      | .query _ => True
      | _ => SitesFit L v) ∧
    ∀ (s : State v) (x : Input v) hc, StateRel X M L lf S s → inp.decode M L hc = some x →
      X.Holds M t.codes → X.Holds M t.sites → t.out.Hit X M →
      (X.Holds M t.cond ↔ stepFits L.count L.written s x) ∧
      (X.Holds M t.cond → t.out.Rel X M L lf s x (step v s x)) ∧
      (X.Holds M t.cond → ∀ a, Step.begins s x = some a → QueueCoded L a)

/-- Whether the case the step of `inp` asks about holds, at the pending table's value `w`: for a response, that the slot
it names holds the request its `to` names, of its shape (`pendingHit`); every other step has one case. -/
def SymInput.hits (senv : StepEnv L lf) (M : SolverModel) (w : Val) : SymInput lf senv.nT → Bool
  | ⟨⟨.response k, j⟩, b⟩ => pendingHit M (L.dtOf pendingTable) senv.dtT senv.pending.d k j w (M.vars b)
  | _ => true

variable (L v) in
/-- The step of the input `inp` from the state `S`: its output and condition, and the conditions that the handlers' and the
own requests' codes fit. -/
def encodeStep [Runnable v] (senv : ServiceEnv L v lf) (inp : SymInput lf senv.nT)
    {t : TermTable} (h0 : senv.tab.Le t) (S : StateIn L v t) : Build t (EncodedIn L v lf inp.kind) :=
  have hfin := senv.ok.code.service
  match inp with
  | ⟨⟨.command i, _⟩, b⟩ =>
    have hce := senv.ok.code.commands _ (PerItem.get_mem _ i)
    (G.var (L.sort v.caller) b).bind fun {t1} h1 sc =>
    (G.var (L.sort (v.commands.get i).payload) (b + 1)).bind fun {t2} h2 si =>
    (encodeCommand L senv i (inp.kind.live lf) (by le_chain) (S.lift (by le_chain)) (sc.lift h2)
      si).bind fun {t3} h3 oc =>
    (ServiceCode.fits _ hfin (by le_chain)).bind fun {t4} h4 ff =>
    (G.andT ⟨(senv.code.commands.get i).2.id, hce.2.1.le (by le_chain)⟩ ff).bind
      fun {t5} h5 cd =>
    (sitesT senv (by le_chain)).bind fun {t6} h6 sT =>
    .pure ⟨⟨.command oc.1.val, oc.2.full.tm, oc.2.free.tm, cd.tm, sT.tm⟩, oc.1.valid.le (by le_chain), (oc.2.full.lift (by le_chain)).valid,
      (oc.2.free.lift (by le_chain)).valid, fun X hX => oc.2.frees X (by le_chain), (cd.lift h6).valid,
      sT.valid⟩
  | ⟨⟨.query i, _⟩, b⟩ =>
    have hqe := senv.ok.code.queries _ (PerItem.get_mem _ i)
    (G.var (L.sort v.caller) b).bind fun {t1} h1 sc =>
    (G.var (L.sort (v.queries.get i).payload) (b + 1)).bind fun {t2} h2 si =>
    (encodeQuery L i (hq := senv.tys.queries _ (List.get_mem _ i)) _ hqe.1
      ⟨_, (senv.ok.callerEq (.inr (List.ne_nil_of_mem (List.get_mem _ i)))).1⟩
      (senv.queryContexts _ (List.get_mem _ i)) (by le_chain) (S.lift (by le_chain))
      (sc.lift h2) si).bind fun {t3} h3 oc =>
    (G.lit true).bind fun {t4} h4 tT =>
    .pure ⟨⟨.query oc.1.val, oc.2.tm, oc.2.tm, (senv.code.queries.get i).2, tT.tm⟩, oc.1.valid.le h4, (oc.2.lift h4).valid, (oc.2.lift h4).valid, fun _ _ _ h => h,
      hqe.2.1.le (by le_chain), tT.valid⟩
  | ⟨⟨.response k, j⟩, b⟩ =>
    (G.var .int b).bind fun {t1} h1 tT =>
    (G.var (L.sort (responseTy (lf.shape k).result (lf.shape k).rejection)) (b + 1)).bind fun {t2} h2 vT =>
    (encodeResponse L senv k j (inp.kind.live lf) (by le_chain) (S.lift (by le_chain)) (tT.lift h2)
      vT).bind fun {t3} h3 oc =>
    (ServiceCode.fits _ hfin (by le_chain)).bind fun {t4} h4 ff =>
    (sitesT senv (by le_chain)).bind fun {t5} h5 sT =>
    .pure ⟨⟨.response oc.1.val, oc.2.full.tm, oc.2.free.tm, ff.tm, sT.tm⟩, oc.1.valid.le (by le_chain), (oc.2.full.lift (by le_chain)).valid,
      (oc.2.free.lift (by le_chain)).valid, fun X hX => oc.2.frees X (by le_chain), (ff.lift h5).valid,
      sT.valid⟩
  | ⟨⟨.event i, _⟩, b⟩ =>
    have hw := senv.ok.code.wraps _ (PerItem.get_mem _ i)
    (G.var (L.sort (v.subscriptions.get i).event) b).bind fun {t1} h1 vT =>
    (encodeEvent L senv i (inp.kind.live lf) (by le_chain) (S.lift h1) vT).bind fun {t2} h2 oc =>
    (ServiceCode.fits _ hfin (by le_chain)).bind fun {t3} h3 ff =>
    (G.andT ⟨(senv.code.wraps.get i).fits.id, hw.built.fits.le (by le_chain)⟩ ff).bind
      fun {t4} h4 cd =>
    (sitesT senv (by le_chain)).bind fun {t5} h5 sT =>
    .pure ⟨⟨.event oc.1.val, oc.2.full.tm, oc.2.free.tm, cd.tm, sT.tm⟩, oc.1.valid.le (by le_chain),
      (oc.2.full.lift (by le_chain)).valid,
      (oc.2.free.lift (by le_chain)).valid, fun X hX => oc.2.frees X (by le_chain), (cd.lift h5).valid, sT.valid⟩
  | ⟨⟨.clock, _⟩, b⟩ =>
    (G.var .int b).bind fun {t1} h1 aT =>
    (G.add (S.now.lift h1) aT).bind fun {t2} h2 tT =>
    (encodeClock L senv (inp.kind.live lf) (by le_chain) (S.lift (by le_chain)) tT none).bind
      fun {t3} h3 oc =>
    (ServiceCode.fits _ hfin (by le_chain)).bind fun {t4} h4 ff =>
    (sitesT senv (by le_chain)).bind fun {t5} h5 sT =>
    .pure ⟨⟨.clock oc.1.val, oc.2.full.tm, oc.2.free.tm, ff.tm, sT.tm⟩, oc.1.valid.le (by le_chain), (oc.2.full.lift (by le_chain)).valid,
      (oc.2.free.lift (by le_chain)).valid, fun X hX => oc.2.frees X (by le_chain), (ff.lift h5).valid,
      sT.valid⟩
  | ⟨⟨.timer j _, _⟩, b⟩ =>
    (G.var (L.sort (v.machines.get j).key) b).bind fun {t1} h1 kT =>
    (encodeClock L senv (inp.kind.live lf) (by le_chain) (S.lift h1) (S.now.lift h1)
      (some ⟨j, kT⟩)).bind fun {t2} h2 oc =>
    (ServiceCode.fits _ hfin (by le_chain)).bind fun {t3} h3 ff =>
    (sitesT senv (by le_chain)).bind fun {t4} h4 sT =>
    have l4 := h3.trans h4
    .pure ⟨⟨.timer oc.1.val, oc.2.full.tm, oc.2.free.tm, ff.tm, sT.tm⟩, oc.1.valid.le l4, (oc.2.full.lift l4).valid, (oc.2.free.lift l4).valid,
      fun X hX => oc.2.frees X (l4.trans hX), (ff.lift h4).valid,
      sT.valid⟩

/-- A step: its codes' condition is exact for the input kind's handlers fitting and its sites' for the own requests'
fitting; where both hold and the case holds, its condition is exact for the step fitting and, where it holds, the
terms read off are the step's (`StepOut.Rel`) and a step that begins a cascade begins it with a coded queue. -/
theorem encodeStep_keeps [Runnable v] (chk : Checked v) (senv : ServiceEnv L v lf) (inp : SymInput lf senv.nT)
    {t : TermTable} (h0 : senv.tab.Le t) (S : StateIn L v t) :
    (encodeStep L v senv inp h0 S).Keeps fun X e => StepMeans X S.val inp e.val ∧
      ∀ M, (e.val.out.Hit X M ↔ inp.hits senv.toStepEnv M (X.den M S.val.pending.id) = true) := by
  have hfin := senv.ok.code.service
  have hJ : CascadeInv (inp.kind.live lf) (inp.kind.LiveJ lf) := ⟨fun _ hb => liveJ_site hb, fun _ o _ hb ho h => liveJ_run hb o ho h⟩
  obtain ⟨⟨kd, slot⟩, b⟩ := inp
  cases kd with
  | command i =>
    unfold encodeStep
    refine Build.Keeps.bind (G.var_keeps _ _) fun h1 scT hsc => ?_
    refine Build.Keeps.bind (G.var_keeps _ _) fun h2 siT hsi => ?_
    refine Build.Keeps.bind (encodeCommand_keeps chk _ _ hJ _ _ _ _) fun h3 oc hoc => ?_
    refine Build.Keeps.bind (ServiceCode.fits_keeps _ _) fun h4 ff hff => ?_
    refine Build.Keeps.bind (G.andT_holds _ _) fun h5 cd hcd => ?_
    refine Build.Keeps.bind (sitesT_keeps _ _) fun h6 sT hsT => fun X hX => ?_
    dsimp only [Build.pure]
    have hceX := (senv.ok.code.le (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans hX))))))))
      |>.commands _ (PerItem.get_mem _ i)
    have hoX := hoc X (h4.trans (h5.trans (h6.trans hX)))
    have hcodes : ∀ M, (X.Holds M cd.tm ↔
        (PickKind.command i).codesFit L.count) := fun M => by
      rw [hcd X (h6.trans hX) M, TmIn.tm_mk, hceX.2.2 M, hff X (h5.trans (h6.trans hX)) M]; exact Iff.rfl
    refine ⟨fun M => ⟨hcodes M, hsT X hX M, fun s x hc hR hx hcd' hsT' _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨caller, payload, rfl, hscR, hsiR⟩ := decode_command hx
    obtain ⟨⟨hfV, hfD, hfE⟩, hfA, hfI⟩ := (hcodes M).1 hcd'
    have ex := hoX M hfV hfD hfE hfA hfI ((hsT X hX M).1 hsT') s hR caller payload
      (by dsimp only [TmIn.lift_id]; rw [hsc X (by le_chain) M]; exact hscR) (by rw [hsi X (by le_chain) M]; exact hsiR)
      (fun _ hdec => liveJ_command i s _ payload hdec rfl)
    exact ⟨ex.1, ex.2.1, fun hcond a hb => ex.2.2 hcond a (Step.begins_inv hb).1 (Step.begins_inv hb).2⟩
  | query i =>
    unfold encodeStep
    refine Build.Keeps.bind (G.var_keeps _ _) fun h1 scT hsc => ?_
    refine Build.Keeps.bind (G.var_keeps _ _) fun h2 siT hsi => ?_
    refine Build.Keeps.bind (encodeQuery_keeps (lf := lf) _ _ _ (senv.ok.callerEq (.inr (List.ne_nil_of_mem (List.get_mem _ i)))).2 _ _ _ _ _) fun h3 oc hoc => ?_
    refine Build.Keeps.bind (G.lit_holds _) fun h4 tT htT => fun X hX => ?_
    dsimp only [Build.pure]
    have hqeX := (senv.ok.code.le (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans hX))))))
      |>.queries _ (PerItem.get_mem _ i)
    have hoX := hoc X (h4.trans hX)
    refine ⟨fun M => ⟨hqeX.2.2 M, iff_of_true ((htT X hX M).2 rfl) trivial,
      fun s x hc hR hx hcq _ _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨caller, payload, rfl, hscR, hsiR⟩ := decode_query hx
    have ex := hoX M ((hqeX.2.2 M).1 hcq) s caller payload hR
      (by dsimp only [TmIn.lift_id]; rw [hsc X (by le_chain) M]; exact hscR) (by rw [hsi X (by le_chain) M]; exact hsiR)
    exact ⟨ex.1, ex.2, fun _ _ hb => (Step.begins_inv hb).elim⟩
  | response k =>
    unfold encodeStep
    refine Build.Keeps.bind (G.var_keeps _ _) fun h1 tT htT => ?_
    refine Build.Keeps.bind (G.var_keeps _ _) fun h2 vT hvT => ?_
    refine Build.Keeps.bind (encodeResponse_keeps chk _ _ _ hJ _ _ _ _) fun h3 oc hoc => ?_
    refine Build.Keeps.bind (ServiceCode.fits_keeps _ _) fun h4 ff hff => ?_
    refine Build.Keeps.bind (sitesT_keeps _ _) fun h5 sT hsT => fun X hX => ?_
    dsimp only [Build.pure]
    have hoX := hoc X (by le_chain)
    refine ⟨fun M => ⟨hff X (by le_chain) M, hsT X hX M, fun s x hc hR hx hcodes hsites hhit => ?_⟩,
      fun M => ?_⟩
    rotate_right
    · show X.Holds M oc.1.val.hit ↔ _
      rw [TermTable.Holds, hoX.1 M]; dsimp only [TmIn.lift_id]; rw [htT X (by le_chain) M]
      simp only [toBool_bool]; rfl
    have hx' : decodeResponse M L (responseTy (lf.shape k).result (lf.shape k).rejection) b = some x := hx
    obtain ⟨_, to, value, rfl, hto, hval⟩ := decode_response hx'
    obtain ⟨hfA, hfI⟩ := (hff X (h5.trans hX) M).1 hcodes
    have ex := hoX.2 M hfA hfI ((hsT X hX M).1 hsites) s hR to value
      (by erw [htT X (by le_chain) M]; exact hto) (by erw [hvT X (by le_chain) M]; exact hval)
      (fun env => liveJ_response _ value env rfl)
    refine ⟨by rw [ex.1]; exact ⟨fun h => h hhit, fun h _ => h⟩, fun hcond => (ex.2 hcond hhit).1,
      fun hcond a hb => ?_⟩
    obtain ⟨p, h, hp, hhold, rfl⟩ := Step.begins_inv hb
    exact (ex.2 hcond hhit).2 p hp h hhold
  | event i =>
    have hw := senv.ok.code.wraps _ (PerItem.get_mem _ i)
    unfold encodeStep
    refine Build.Keeps.bind (G.var_keeps _ _) fun h1 vT hvT => ?_
    refine Build.Keeps.bind (encodeEvent_keeps chk _ _ hJ _ _ _) fun h2 oc hoc => ?_
    refine Build.Keeps.bind (ServiceCode.fits_keeps _ _) fun h3 ff hff => ?_
    refine Build.Keeps.bind (G.andT_holds _ _) fun h4 cd hcd => ?_
    refine Build.Keeps.bind (sitesT_keeps _ _) fun h5 sT hsT => fun X hX => ?_
    dsimp only [Build.pure]
    have hwX := hw.le (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans hX))))))
    have hoX := hoc X (h3.trans (h4.trans (h5.trans hX)))
    have hcodes : ∀ M, (X.Holds M cd.tm ↔
        (PickKind.event i).codesFit L.count) :=
      fun M => by rw [hcd X (h5.trans hX) M, TmIn.tm_mk, (hwX.means M).1, hff X (h4.trans (h5.trans hX)) M]; exact Iff.rfl
    obtain ⟨f, y, rest, hev, hf⟩ := hoX.1
    refine ⟨fun M => ⟨hcodes M, hsT X hX M, fun s x hc hR hx hcd' hsT' _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨value, rfl, hsv⟩ := decode_event hx
    obtain ⟨hfW, hfA, hfI⟩ := (hcodes M).1 hcd'
    have ex := hoX.2 M hfW hfA hfI ((hsT X hX M).1 hsT') s hR value
      (by rw [hvT X (by le_chain) M]; exact hsv) (liveJ_event i s value rfl)
    refine ⟨ex.1, fun hcond => ⟨⟨f, y, rest, hev, hf M⟩, ex.2.1 hcond⟩, fun hcond a hb => ?_⟩
    obtain rfl := Step.begins_inv hb
    exact ex.2.2 hcond
  | clock =>
    unfold encodeStep
    refine Build.Keeps.bind (G.var_keeps _ _) fun h1 aT haT => ?_
    refine Build.Keeps.bind (G.add_keeps _ _) fun h2 tT htT => ?_
    refine Build.Keeps.bind (encodeClock_keeps chk _ hJ _ _ _ _) fun h3 oc hoc => ?_
    refine Build.Keeps.bind (ServiceCode.fits_keeps _ _) fun h4 ff hff => ?_
    refine Build.Keeps.bind (sitesT_keeps _ _) fun h5 sT hsT => fun X hX => ?_
    dsimp only [Build.pure]
    have hoX := hoc X (by le_chain)
    refine ⟨fun M => ⟨hff X (by le_chain) M, hsT X hX M, fun s x hc hR hx hcodes hsites _ => ?_⟩,
      fun M => iff_of_true trivial rfl⟩
    obtain ⟨n, rfl, ha⟩ := decode_clock hx
    obtain ⟨hfA, hfI⟩ := (hff X (by le_chain) M).1 hcodes
    have htime : X.den M tT.id = .int (s.now + n) := by
      rw [htT X (by le_chain) M, TmIn.lift_id, show X.den M S.now.id = _ from hR.now, haT X (by le_chain) M, ha]; rfl
    have ex := hoX M hfA hfI ((hsT X hX M).1 hsites) s hR (s.now + n) none htime trivial
      (fun _ _ hok hf => liveJ_clock rfl _ _ hf hok)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨s', reqs, -, hf, rfl⟩ := Step.begins_inv hb
    exact ex.2.2 hcond s' reqs hf _
  | timer j =>
    unfold encodeStep
    refine Build.Keeps.bind (G.var_keeps _ _) fun h1 kT hkT => ?_
    refine Build.Keeps.bind (encodeClock_keeps chk _ hJ _ _ _ _) fun h2 oc hoc => ?_
    refine Build.Keeps.bind (ServiceCode.fits_keeps _ _) fun h3 ff hff => ?_
    refine Build.Keeps.bind (sitesT_keeps _ _) fun h4 sT hsT => fun X hX => ?_
    dsimp only [Build.pure]
    have hoX := hoc X (by le_chain)
    refine ⟨fun M => ⟨hff X (by le_chain) M, hsT X hX M, fun s x hc hR hx hcodes hsites _ => ?_⟩,
      fun M => iff_of_true trivial rfl⟩
    obtain ⟨tm, rfl, htm, hkey⟩ := decode_timer hx
    obtain ⟨hfA, hfI⟩ := (hff X (by le_chain) M).1 hcodes
    have ex := hoX M hfA hfI ((hsT X hX M).1 hsites) s hR s.now (some tm) hR.now
      ⟨htm.symm, by rw [show kT.tm.id = kT.id from rfl, hkT X (by le_chain) M]; exact hkey⟩
      (fun _ _ hok hf => liveJ_clock rfl _ _ hf hok)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨s', reqs, -, hf, rfl⟩ := Step.begins_inv hb
    exact ex.2.2 hcond s' reqs hf _

end

end Tazuna.Smt
