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

structure EncodedStep (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (k : StepKind) where
  out : StepOut L v lf k
  cond : Tm .bool
  codes : Tm .bool
  sites : Tm .bool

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

theorem StepOut.Valid.le {k : StepKind} {o : StepOut L v lf k} {X X' : TermTable} (h : o.Valid X) (hle : X.Le X') :
    o.Valid X' := by
  cases o with
  | command o =>
    exact ⟨h.1.le hle, fun p hp => (h.2.1 p hp).le hle, h.2.2.1.le hle, h.2.2.2.1.le hle,
      fun p hp => (h.2.2.2.2.1 p hp).le hle, h.2.2.2.2.2.1.le hle, h.2.2.2.2.2.2.le hle⟩
  | query o => exact ⟨h.1.le hle, fun p hp => (h.2.1 p hp).le hle, h.2.2.le hle⟩
  | response o => exact ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩
  | event o => exact FinishOut.Valid.le h hle
  | clock o => exact ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩

theorem EncodedStep.Valid.le {k : StepKind} {e : EncodedStep L v lf k} {X X' : TermTable} (h : e.Valid X)
    (hle : X.Le X') : e.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.le hle⟩

variable (L v lf) in
/-- An encoded step whose terms are in `u`: the plain step with one proof. -/
structure EncodedIn (k : StepKind) (u : TermTable) where
  val : EncodedStep L v lf k
  valid : val.Valid u

@[inline] def EncodedIn.lift {k : StepKind} {u u' : TermTable} (e : EncodedIn L v lf k u) (h : u.Le u') :
    EncodedIn L v lf k u' :=
  ⟨e.val, e.valid.le h⟩

@[simp] theorem EncodedIn.lift_val {k : StepKind} {u u' : TermTable} (e : EncodedIn L v lf k u) (h : u.Le u') :
    (e.lift h).val = e.val := rfl

variable (L v lf) in
/-- A step's out lines whose terms are in `u`: the plain lines with one proof. -/
structure StepOutIn (k : StepKind) (u : TermTable) where
  val : StepOut L v lf k
  valid : val.Valid u

@[inline] def EncodedIn.out {k : StepKind} {u : TermTable} (e : EncodedIn L v lf k u) : StepOutIn L v lf k u :=
  ⟨e.val.out, e.valid.1⟩

/-- The case `StepOutIn.case` builds holds in `M`. -/
def StepOut.Hit (X : TermTable) (M : SolverModel) {k : StepKind} : StepOut L v lf k → Prop
  | .response o => X.Holds M o.hit
  | _ => True

/-- The case a script asks about, which its theorems assume: for a response, that the slot holds the request it names
(`hit`) or that no slot holds one of its type; other kinds have one case. -/
def StepOutIn.case {k : StepKind} {t : TermTable} (o : StepOutIn L v lf k t) : Grown t (TmIn · .bool) :=
  match o.val, o.valid with
  | .response r, h => .pure ⟨r.hit.id, h.1⟩
  | _, _ => G.lit true

theorem StepOutIn.case_keeps {k : StepKind} {t : TermTable} (o : StepOutIn L v lf k t) :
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

/-- What a step's terms mean (`encodeStep_keeps`): its codes' condition is exact for the input kind's handlers fitting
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

variable (L P v) in
/-- The step of `inp` from `S`, built from `t`: its out lines and condition, its codes' condition (the input kind's
handlers and the service fitting) and its sites' (the own requests fitting). -/
def encodeStep [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (inp : SymInput L v lf senv.nT)
    {t : TermTable} (h0 : senv.tab.Le t) (S : StateIn L v t) : Grown t (EncodedIn L v lf inp.stepKind) :=
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hfin := senv.ok.code.1
  have hJl : ∀ b, inp.LiveJ P b → ∀ o ∈ b.own, ∀ l, inp.live P = some l → o.1.site ∈ l := fun _ hb => liveJ_site hb
  have hJr : ∀ b o b', inp.LiveJ P b → o ∈ b.own → Step.runOwn b o = .ok b' → inp.LiveJ P b' :=
    fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h
  match inp with
  | .command i caller payload =>
    have hce := senv.ok.code.2.1 _ (PerItem.get_mem _ i)
    (G.var (L.sort v.caller) caller).bind fun {t1} h1 sc =>
    (G.var (L.sort (v.commands.get i).payload) payload).bind fun {t2} h2 si =>
    (B.grown (t := t2) _ (encodeCommand_made chk hshs hshp senv i (hx := List.get_mem _ i) hce.1 hfin _ hJl hJr
      (h0.trans (h1.trans h2)) (S.valid.le (h1.trans h2)) (sc.lift h2).valid si.valid)).bind fun {t3} h3 oc =>
    (ServiceCode.fits _ hfin (h0.trans (h1.trans (h2.trans h3)))).bind fun {t4} h4 ff =>
    (G.andT ⟨(senv.code.commands.get i).2.2.id, hce.2.1.le (h0.trans (h1.trans (h2.trans (h3.trans h4))))⟩ ff).bind
      fun {t5} h5 cd =>
    (sitesT senv (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h5)))))).bind fun {t6} h6 sT =>
    have hoc := oc.holds t6 (h4.trans (h5.trans h6))
    .pure ⟨⟨.command oc.val.out, oc.val.cond, cd.tm, sT.tm⟩, hoc.1, hoc.2.1, (cd.lift h6).valid, sT.valid⟩
  | .query i caller payload =>
    have hqe := senv.ok.code.2.2.1 _ (PerItem.get_mem _ i)
    (G.var (L.sort v.caller) caller).bind fun {t1} h1 sc =>
    (G.var (L.sort (v.queries.get i).payload) payload).bind fun {t2} h2 si =>
    (B.grown (t := t2) _ (encodeQuery_made (lf := lf) i (hq := senv.tys.queries _ (List.get_mem _ i)) hqe.1
      (eq := senv.callerEq (.inr (List.ne_nil_of_mem (List.get_mem _ i)))) (fun M => senv.ok.callerEq _ M)
      (C := senv.queryContexts _ (List.get_mem _ i)) (h0.trans (h1.trans h2)) (S.valid.le (h1.trans h2))
      (sc.lift h2).valid si.valid)).bind fun {t3} h3 oc =>
    (G.lit true).bind fun {t4} h4 tT =>
    have hoc := oc.holds t4 h4
    .pure ⟨⟨.query oc.val.1, oc.val.2, (senv.code.queries.get i).2.2, tT.tm⟩, ⟨hoc.1, hoc.2.1, hoc.2.2.1⟩, hoc.2.2.2.1,
      hqe.2.1.le (h0.trans (h1.trans (h2.trans (h3.trans h4)))), tT.valid⟩
  | .response k j to value =>
    have hk : lf.shapes[(k : Nat)]? = some lf.shapes[k] := List.getElem?_eq_getElem k.2
    have hrd := senv.ok.responses _ (PerItem.get_mem _ k)
    (G.var .int to).bind fun {t1} h1 tT =>
    (G.var (L.sort (responseTy lf.shapes[k].result lf.shapes[k].rejection)) value).bind fun {t2} h2 vT =>
    (B.grown (t := t2) _ (encodeResponse_made chk hshs hshp senv hk (hm := List.getElem_mem _)
      (hsh := senv.tys.shapes _ (lf.mem_shapes (List.getElem_mem _))) hrd j hfin _ hJl hJr
      lf.shapes[k].response_isStructureFree (h0.trans (h1.trans h2)) (S.valid.le (h1.trans h2)) (tT.lift h2).valid
      vT.valid)).bind fun {t3} h3 oc =>
    (ServiceCode.fits _ hfin (h0.trans (h1.trans (h2.trans h3)))).bind fun {t4} h4 ff =>
    (sitesT senv (h0.trans (h1.trans (h2.trans (h3.trans h4))))).bind fun {t5} h5 sT =>
    have hoc := oc.holds t5 (h4.trans h5)
    .pure ⟨⟨.response oc.val.out, oc.val.cond, ff.tm, sT.tm⟩, by exact hoc.1, hoc.2.1, (ff.lift h5).valid, sT.valid⟩
  | .event i value =>
    have hw := senv.ok.code.2.2.2.2.2.1 _ (PerItem.get_mem _ i)
    (G.var (L.sort (v.subscriptions.get i).event) value).bind fun {t1} h1 vT =>
    (B.grown (t := t1) _ (encodeEvent_made chk hshs hshp senv i hfin hw _ hJl hJr (h0.trans h1) (S.valid.le h1)
      vT.valid)).bind fun {t2} h2 oc =>
    (ServiceCode.fits _ hfin (h0.trans (h1.trans h2))).bind fun {t3} h3 ff =>
    (G.andT ⟨(senv.code.wraps.get i).2.fits.id, hw.1.2.1.le (h0.trans (h1.trans (h2.trans h3)))⟩ ff).bind
      fun {t4} h4 cd =>
    (sitesT senv (h0.trans (h1.trans (h2.trans (h3.trans h4))))).bind fun {t5} h5 sT =>
    have hoc := oc.holds t5 (h3.trans (h4.trans h5))
    .pure ⟨⟨.event oc.val.out, oc.val.cond, cd.tm, sT.tm⟩, hoc.1, hoc.2.1, (cd.lift h5).valid, sT.valid⟩
  | .clock advance =>
    (G.var .int advance).bind fun {t1} h1 aT =>
    (G.add ⟨S.val.now.id, S.valid.2.1.le h1⟩ aT).bind fun {t2} h2 tT =>
    (B.grown (t := t2) _ (encodeClock_made chk hshs hshp senv hfin _ hJl hJr (h0.trans (h1.trans h2))
      (S.valid.le (h1.trans h2)) tT.valid (tm := none) (fun _ h => nomatch h))).bind fun {t3} h3 oc =>
    (ServiceCode.fits _ hfin (h0.trans (h1.trans (h2.trans h3)))).bind fun {t4} h4 ff =>
    (sitesT senv (h0.trans (h1.trans (h2.trans (h3.trans h4))))).bind fun {t5} h5 sT =>
    have hoc := oc.holds t5 (h4.trans h5)
    .pure ⟨⟨.clock oc.val.out, oc.val.cond, ff.tm, sT.tm⟩, ⟨hoc.1, hoc.2.1, hoc.2.2.1⟩, hoc.2.2.2.1,
      (ff.lift h5).valid, sT.valid⟩
  | .timer j key =>
    (G.var (L.sort (v.machines.get j).key) key).bind fun {t1} h1 kT =>
    (B.grown (t := t1) _ (encodeClock_made chk hshs hshp senv hfin _ hJl hJr (h0.trans h1) (S.valid.le h1)
      (S.valid.2.1.le h1) (tm := some ⟨j, kT.tm⟩) (fun _ h => by cases h; exact kT.valid))).bind fun {t2} h2 oc =>
    (ServiceCode.fits _ hfin (h0.trans (h1.trans h2))).bind fun {t3} h3 ff =>
    (sitesT senv (h0.trans (h1.trans (h2.trans h3)))).bind fun {t4} h4 sT =>
    have hoc := oc.holds t4 (h3.trans h4)
    .pure ⟨⟨.clock oc.val.out, oc.val.cond, ff.tm, sT.tm⟩, ⟨hoc.1, hoc.2.1, hoc.2.2.1⟩, hoc.2.2.2.1,
      (ff.lift h4).valid, sT.valid⟩

/-- A step: its codes' condition is exact for the input kind's handlers fitting and its sites' for the own requests'
fitting; where both hold and the case holds, its condition is exact for the step fitting and, where it holds, the
terms read off are the step's (`StepOut.Rel`) and a step that begins a cascade begins it with a coded queue. -/
theorem encodeStep_keeps [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (inp : SymInput L v lf senv.nT)
    {t : TermTable} (h0 : senv.tab.Le t) (S : StateIn L v t) :
    (encodeStep L P v chk senv inp h0 S).Keeps fun X e => StepMeans P X S.val inp e.val ∧
      ∀ M, (e.val.out.Hit X M ↔ inp.hits senv.toStepEnv M (X.den M S.val.pending.id) = true) := by
  have hfin := senv.ok.code.1
  cases inp with
  | command i sc si =>
    unfold encodeStep
    refine Grown.Keeps.bind (G.var_keeps _ _) fun h1 scT hsc => ?_
    refine Grown.Keeps.bind (G.var_keeps _ _) fun h2 siT hsi => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h3 oc hoc => ?_
    refine Grown.Keeps.bind (ServiceCode.fits_keeps _ _) fun h4 ff hff => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h5 cd hcd => ?_
    refine Grown.Keeps.bind (sitesT_keeps _ _) fun h6 sT hsT => fun X hX => ?_
    dsimp only [Grown.pure]
    have hceX := (senv.ok.code.le (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans hX))))))))
      |>.2.1 _ (PerItem.get_mem _ i)
    have hoX := hoc X (h4.trans (h5.trans (h6.trans hX)))
    have hcodes : ∀ M, (X.Holds M cd.tm ↔
        codesFit L.count (SymInput.command (L := L) (lf := lf) (slots := senv.nT) i sc si)) := fun M => by
      rw [hcd X (h6.trans hX) M, TmIn.tm_mk, hceX.2.2 M, hff X (h5.trans (h6.trans hX)) M]; exact Iff.rfl
    refine ⟨fun M => ⟨hcodes M, hsT X hX M, fun s x hc hR hinv hx hcd' hsT' _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨caller, payload, rfl, hscR, hsiR⟩ := decode_command hx
    obtain ⟨⟨hfV, hfD, hfE⟩, hfA, hfI⟩ := (hcodes M).1 hcd'
    have ex := hoX.2.2 M hfV hfD hfE hfA hfI ((hsT X hX M).1 hsT') s hinv hR caller payload
      (by dsimp only [TmIn.lift_id]; rw [hsc X (by le_chain) M]; exact hscR) (by dsimp only [TmIn.lift_id]; rw [hsi X (by le_chain) M]; exact hsiR)
      (fun _ hdec => liveJ_command chk.reach i s _ payload hdec rfl)
    exact ⟨ex.1, ex.2.1, fun hcond a hb => ex.2.2 hcond a (Step.begins_inv hb).1 (Step.begins_inv hb).2⟩
  | query i sc si =>
    unfold encodeStep
    refine Grown.Keeps.bind (G.var_keeps _ _) fun h1 scT hsc => ?_
    refine Grown.Keeps.bind (G.var_keeps _ _) fun h2 siT hsi => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h3 oc hoc => ?_
    refine Grown.Keeps.bind (G.lit_holds _) fun h4 tT htT => fun X hX => ?_
    dsimp only [Grown.pure]
    have hqeX := (senv.ok.code.le (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans hX))))))
      |>.2.2.1 _ (PerItem.get_mem _ i)
    have hoX := hoc X (h4.trans hX)
    refine ⟨fun M => ⟨hqeX.2.2 M, iff_of_true ((htT X hX M).2 rfl) trivial,
      fun s x hc hR hinv hx hcq _ _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨caller, payload, rfl, hscR, hsiR⟩ := decode_query hx
    have ex := hoX.2.2.2.2 M ((hqeX.2.2 M).1 hcq) s caller payload hR
      (by dsimp only [TmIn.lift_id]; rw [hsc X (by le_chain) M]; exact hscR) (by dsimp only [TmIn.lift_id]; rw [hsi X (by le_chain) M]; exact hsiR)
    exact ⟨ex.1, ex.2, fun _ _ hb => (Step.begins_inv hb).elim⟩
  | response k j toT valT =>
    unfold encodeStep
    refine Grown.Keeps.bind (G.var_keeps _ _) fun h1 tT htT => ?_
    refine Grown.Keeps.bind (G.var_keeps _ _) fun h2 vT hvT => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h3 oc hoc => ?_
    refine Grown.Keeps.bind (ServiceCode.fits_keeps _ _) fun h4 ff hff => ?_
    refine Grown.Keeps.bind (sitesT_keeps _ _) fun h5 sT hsT => fun X hX => ?_
    dsimp only [Grown.pure]
    have hoX := hoc X (h4.trans (h5.trans hX))
    refine ⟨fun M => ⟨hff X (h5.trans hX) M, hsT X hX M, fun s x hc hR hinv hx hcodes hsites hhit => ?_⟩,
      fun M => ?_⟩
    rotate_right
    · show X.Holds M oc.val.out.hit ↔ _
      rw [TermTable.Holds, hoX.2.2.1 M]; dsimp only [TmIn.lift_id]; rw [htT X (by le_chain) M]
      simp only [toBool_bool]; rfl
    have hx' : decodeResponse M L (responseTy lf.shapes[k].result lf.shapes[k].rejection) toT valT = some x := hx
    obtain ⟨_, to, value, rfl, hto, hval⟩ := decode_response hx'
    obtain ⟨hfA, hfI⟩ := (hff X (h5.trans hX) M).1 hcodes
    have ex := hoX.2.2.2 M hfA hfI ((hsT X hX M).1 hsites) s hinv hR to value
      (by dsimp only [TmIn.lift_id]; rw [htT X (by le_chain) M]; exact hto) (by dsimp only [TmIn.lift_id]; rw [hvT X (by le_chain) M]; exact hval)
      (fun env => liveJ_response chk.reach (lf.inSites chk.reach _ (List.getElem_mem _)).1 _ value env rfl)
    refine ⟨by rw [ex.1]; exact ⟨fun h => h hhit, fun h _ => h⟩, fun hcond => (ex.2 hcond hhit).1,
      fun hcond a hb => ?_⟩
    obtain ⟨p, h, hp, hhold, rfl⟩ := Step.begins_inv hb
    exact (ex.2 hcond hhit).2 p hp h hhold
  | event i sv =>
    have hw := senv.ok.code.2.2.2.2.2.1 _ (PerItem.get_mem _ i)
    unfold encodeStep
    refine Grown.Keeps.bind (G.var_keeps _ _) fun h1 vT hvT => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 oc hoc => ?_
    refine Grown.Keeps.bind (ServiceCode.fits_keeps _ _) fun h3 ff hff => ?_
    refine Grown.Keeps.bind (G.andT_holds _ _) fun h4 cd hcd => ?_
    refine Grown.Keeps.bind (sitesT_keeps _ _) fun h5 sT hsT => fun X hX => ?_
    dsimp only [Grown.pure]
    have hwX := hw.le (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans hX))))))
    have hoX := hoc X (h3.trans (h4.trans (h5.trans hX)))
    have hcodes : ∀ M, (X.Holds M cd.tm ↔
        codesFit L.count (SymInput.event (L := L) (lf := lf) (slots := senv.nT) i sv)) :=
      fun M => by rw [hcd X (h5.trans hX) M, TmIn.tm_mk, (hwX.2 M).1, hff X (h4.trans (h5.trans hX)) M]; exact Iff.rfl
    obtain ⟨f, y, rest, hev, hf⟩ := hoX.2.2.1
    refine ⟨fun M => ⟨hcodes M, hsT X hX M, fun s x hc hR hinv hx hcd' hsT' _ => ?_⟩, fun M => iff_of_true trivial rfl⟩
    obtain ⟨value, rfl, hsv⟩ := decode_event hx
    obtain ⟨hfW, hfA, hfI⟩ := (hcodes M).1 hcd'
    have ex := hoX.2.2.2 M hfW hfA hfI ((hsT X hX M).1 hsT') s hinv hR value
      (by dsimp only [TmIn.lift_id]; rw [hvT X (by le_chain) M]; exact hsv) (liveJ_event chk.reach i s value rfl)
    refine ⟨ex.1, fun hcond => ⟨⟨f, y, rest, hev, hf M⟩, ex.2.1 hcond⟩, fun hcond a hb => ?_⟩
    obtain rfl := Step.begins_inv hb
    exact ex.2.2 hcond
  | clock a =>
    unfold encodeStep
    refine Grown.Keeps.bind (G.var_keeps _ _) fun h1 aT haT => ?_
    refine Grown.Keeps.bind (G.add_keeps _ _) fun h2 tT htT => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h3 oc hoc => ?_
    refine Grown.Keeps.bind (ServiceCode.fits_keeps _ _) fun h4 ff hff => ?_
    refine Grown.Keeps.bind (sitesT_keeps _ _) fun h5 sT hsT => fun X hX => ?_
    dsimp only [Grown.pure]
    have hoX := hoc X (h4.trans (h5.trans hX))
    refine ⟨fun M => ⟨hff X (h5.trans hX) M, hsT X hX M, fun s x hc hR hinv hx hcodes hsites _ => ?_⟩,
      fun M => iff_of_true trivial rfl⟩
    obtain ⟨n, rfl, ha⟩ := decode_clock hx
    obtain ⟨hfA, hfI⟩ := (hff X (h5.trans hX) M).1 hcodes
    have htime : X.den M tT.id = .int (s.now + n) := by
      rw [htT X (by le_chain) M, hR.now, haT X (by le_chain) M, ha]; rfl
    have ex := hoX.2.2.2.2 M hfA hfI ((hsT X hX M).1 hsites) s hinv hR (s.now + n) none htime trivial
      (fun _ _ hok hf => liveJ_clock chk.reach rfl _ _ hf hok)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨s', reqs, -, hf, rfl⟩ := Step.begins_inv hb
    exact ex.2.2 hcond s' reqs hf _
  | timer j k =>
    unfold encodeStep
    refine Grown.Keeps.bind (G.var_keeps _ _) fun h1 kT hkT => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun h2 oc hoc => ?_
    refine Grown.Keeps.bind (ServiceCode.fits_keeps _ _) fun h3 ff hff => ?_
    refine Grown.Keeps.bind (sitesT_keeps _ _) fun h4 sT hsT => fun X hX => ?_
    dsimp only [Grown.pure]
    have hoX := hoc X (h3.trans (h4.trans hX))
    refine ⟨fun M => ⟨hff X (h4.trans hX) M, hsT X hX M, fun s x hc hR hinv hx hcodes hsites _ => ?_⟩,
      fun M => iff_of_true trivial rfl⟩
    obtain ⟨tm, rfl, htm, hkey⟩ := decode_timer hx
    obtain ⟨hfA, hfI⟩ := (hff X (h4.trans hX) M).1 hcodes
    have ex := hoX.2.2.2.2 M hfA hfI ((hsT X hX M).1 hsites) s hinv hR s.now (some tm) hR.now
      ⟨htm.symm, by rw [show kT.tm.id = kT.id from rfl, hkT X (by le_chain) M]; exact hkey⟩
      (fun _ _ hok hf => liveJ_clock chk.reach rfl _ _ hf hok)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨s', reqs, -, hf, rfl⟩ := Step.begins_inv hb
    exact ex.2.2 hcond s' reqs hf _

end

end Tazuna.Smt
