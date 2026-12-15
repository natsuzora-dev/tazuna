import Tazuna.Smt.Query
import Tazuna.Smt.CommandStep
import Tazuna.Smt.Response
import Tazuna.Smt.Event
import Tazuna.Smt.Clock

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

inductive StepOut (L : Layout) (v : ServiceV T) (shs : List (PendingShape T v.event)) : StepKind → Type where
  | command {rej : Ty} (o : CommandOut L v shs rej) : StepOut L v shs (.command rej)
  | query {out : Ty} (o : QueryOut L out) : StepOut L v shs (.query out)
  | response (o : ResponseOut L v shs) : StepOut L v shs .response
  | unmatched (u : Term .bool) : StepOut L v shs .unmatched
  | event (o : FinishOut L v shs) : StepOut L v shs .event
  | clock (o : ClockOut L v shs) : StepOut L v shs .clock

/-- The case a script asks about, which its theorems assume: for a response, that the slot holds the request it names
(`hit`) or that no slot holds one of its type; other kinds have one case. -/
def StepOut.case {L : Layout} {v : ServiceV T} {shs : List (PendingShape T v.event)} {k : StepKind} : StepOut L v shs k → Term .bool
  | .response o => o.hit
  | .unmatched u => u
  | _ => tt

structure EncodedStep (L : Layout) (v : ServiceV T) (k : StepKind) where
  out : StepOut L v (shapes v) k
  cond : Term .bool
  codes : Term .bool
  sites : Term .bool
  service : ServiceCode L v

section
variable (L : Layout) {P : List (AnySite T)}

/-- What a step's encoding is given, from the service's code: what the step makes of its events, and its second half
at the input's live sites. -/
structure StepParts (L : Layout) (v : ServiceV T) where
  events : ServiceCode L v → EventsFn L v (shapes v)
  finish : Option (List SiteId) → ServiceCode L v → FinishFn L v (shapes v)

/-- A step's parts as `encodeStep` encodes them: `encodeEvents` and `encodeFinish`. -/
abbrev stepParts (P : List (AnySite T)) (v : ServiceV T) (senv : ServiceEnv L P v (shapes v)) : StepParts L v :=
  ⟨fun fin => encodeEvents L v (shapes v) senv fin.apply,
    fun live fin => encodeFinish L P live v (shapes v) senv fin.apply fin.invariants⟩

/-- A step with the parts `parts`: `encodeStep` with `stepParts`. -/
def encodeStepWith (P : List (AnySite T)) (v : ServiceV T) (senv : ServiceEnv L P v (shapes v)) (parts : StepParts L v)
    (S : SymState L v (shapes v)) (inp : SymInput L v (shapes v) senv.nT) : Except EncodeGap (EncodedStep L v inp.stepKind) :=
  let live := inp.live P
  ServiceCode.of L v >>= fun fin => match inp with
  | .command i caller payload => do
    let x := v.commands.get i
    let (ce, cx) ← CommandEnv.of L v x
    let ⟨o, c⟩ ← encodeCommandWith L P v (shapes v) senv (parts.events fin) (parts.finish live fin) x (List.get_mem _ i)
      ce S caller payload
    pure ⟨.command o, c, andT cx fin.fits, ← sitesT L P v senv, fin⟩
  | .query i caller payload => do
    let q := v.queries.get i
    let (qe, cq) ← QueryEnv.of L q
    let (o, c) ← encodeQuery L senv.tys.caller q (senv.queryContexts q (List.get_mem _ i))
      (senv.tys.queries q (List.get_mem _ i)) qe S caller payload
    pure ⟨.query o, c, cq, tt, fin⟩
  | .response k j to value => do
    let ⟨o, c⟩ ← encodeResponseWith L P (shapes v) k (shapes v)[k] (List.getElem_mem _)
      (senv.tys.shapes _ (List.getElem_mem _)) senv (parts.events fin) (parts.finish live fin) j S to value
    pure ⟨.response o, c, fin.fits, ← sitesT L P v senv, fin⟩
  | .unmatched t to _ => pure ⟨.unmatched (responseUnmatchedT L senv.toStepEnv t S.pending to), tt, tt, tt, fin⟩
  | .event i value => do
    let (w, cw) ← (v.subscriptions.get i).wrap.code L
    let ⟨o, c⟩ ← encodeEventWith L P v (shapes v) senv (parts.events fin) (parts.finish live fin) w S value
    pure ⟨.event o, c, andT cw fin.fits, ← sitesT L P v senv, fin⟩
  | .clock advance => do
    let ⟨o, c⟩ ← encodeClockWith L P v (shapes v) senv (parts.finish live fin) S (.share (.add S.now advance)) none
    pure ⟨.clock o, c, fin.fits, ← sitesT L P v senv, fin⟩
  | .timer j key => do
    let ⟨o, c⟩ ← encodeClockWith L P v (shapes v) senv (parts.finish live fin) S S.now (some ⟨j, key⟩)
    pure ⟨.clock o, c, fin.fits, ← sitesT L P v senv, fin⟩

def encodeStep (P : List (AnySite T)) (v : ServiceV T) (senv : ServiceEnv L P v (shapes v))
    (S : SymState L v (shapes v)) (inp : SymInput L v (shapes v) senv.nT) : Except EncodeGap (EncodedStep L v inp.stepKind) :=
  encodeStepWith L P v senv (stepParts L P v senv) S inp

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

def codesFit {L : Layout} {shs : List (PendingShape T v.event)} {n : Nat} : SymInput L v shs n → Prop
  | .unmatched .. => True
  | inp => kindCodesFit S inp.kind

def tickFits [Runnable v] (shs : List (PendingShape T v.event)) (s : State v) (time : Int) (t : Option (TimerRef v)) : Prop :=
  clockFit S { s with now := time } t ∧
    ∀ s' reqs, Step.fire { s with now := time } t = some (s', reqs) →
      ∀ hok, finishFits S w shs (Step.start { state := s' } reqs hok)

def stepFits [Runnable v] (shs : List (PendingShape T v.event)) (s : State v) : Input v → Prop
  | .command i caller payload =>
    let x := v.commands.get i
    let ctx := Step.ctx s s.data caller payload
    x.callers.1.any ((Ty.semWith Dsl.base v.caller).2 caller) = true →
      RuleV.appFits S x.validates payload ∧
      (Step.broken (rulesAt x.validates payload) = [] →
        x.decide.appFits S (ctx, ()) ∧ decidedFits S w shs { s with fresh := s.fresh + 1 } x ctx (x.decide.fn (ctx, ())))
  | .query i caller payload => queryFits S s (v.queries.get i) caller payload
  | .response to a => ∀ p, s.pending.find? (·.id == to) = some p → responseFits S w shs s p to a
  | .event i value =>
    let ev := (v.subscriptions.get i).wrap.fn (value, ())
    (v.subscriptions.get i).wrap.appFits S (value, ()) ∧ eventsFit S s [ev] ∧
      finishFits S w shs (Step.applyEvents { state := s } [ev])
  | .clock advance => tickFits S w shs s (s.now + advance) none
  | .timer t => tickFits S w shs s s.now (some t)

end

section
variable (M : SolverModel) (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

def StepOut.Rel (shs : List (PendingShape T v.event)) (s : State v) {k : StepKind} :
    StepOut L v shs k → Input v → Stepped v → Prop
  | .command o, .command i _ _, r => o.Rel M L shs s i r
  | .query o, .query i _ _, r => r.state = s ∧ o.Rel (T := T) M L ((v.queries.get i).structureFree).result r.outcome
  | .response o, .response to _, r => o.Rel M L shs s to r
  | .unmatched _, .response .., r => r = ⟨s, .halted (.notEnabled .unmatched), [], []⟩
  | .event o, .event .., r => (∃ y rest, o.events = (.bool true, y, ()) :: rest) ∧ Finished M L shs o s { state := s } r
  | .clock o, .clock advance, r => o.Rel M L shs s (s.now + advance) r
  | .clock o, .timer _, r => o.Rel M L shs s s.now r
  | _, _, _ => False

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)}

theorem encodeStepWith_service {P : List (AnySite T)} {v : ServiceV T} {senv : ServiceEnv L P v (shapes v)}
    {parts : StepParts L v} {S : SymState L v (shapes v)}
    {inp : SymInput L v (shapes v) senv.nT} {t : EncodedStep L v inp.stepKind}
    (h : encodeStepWith L P v senv parts S inp = .ok t) : ServiceCode.of L v = .ok t.service := by
  obtain ⟨fin, hfin, h⟩ := bind_ok.1 h
  cases inp <;> (repeat (obtain ⟨_, -, h⟩ := bind_ok.1 h)) <;> cases pure_ok.1 h <;> exact hfin

theorem step_sites {P : List (AnySite T)} {v : ServiceV T} (senv : ServiceEnv L P v (shapes v)) (S : SymState L v (shapes v))
    {inp : SymInput L v (shapes v) senv.nT} {t : EncodedStep L v inp.stepKind} (henc : encodeStep L P v senv S inp = .ok t) :
    Holds M t.sites ↔ match inp with
      | .query .. | .unmatched .. => True
      | _ => SitesFit L P v := by
  obtain ⟨_, -, henc⟩ := bind_ok.1 henc
  cases inp with
  | query =>
    iterate 2 obtain ⟨_, -, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    exact iff_of_true holds_tt trivial
  | unmatched => cases pure_ok.1 henc; exact iff_of_true holds_tt trivial
  | command | event =>
    iterate 2 obtain ⟨_, -, henc⟩ := bind_ok.1 henc
    obtain ⟨_, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    exact sitesT_exact hsit
  | response | clock | timer =>
    obtain ⟨_, -, henc⟩ := bind_ok.1 henc
    obtain ⟨_, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    exact sitesT_exact hsit

theorem step_encode {P : List (AnySite T)} {v : ServiceV T} [Runnable v] (chk : Checked P v)
    (senv : ServiceEnv L P v (shapes v))
    {S : SymState L v (shapes v)} {s : State v} (hR : StateRel M L (shapes v) S s) (hinv : Step.PendingInv P s)
    {inp : SymInput L v (shapes v) senv.nT} {hc} {x : Input v} (hx : inp.decode M L hc = some x)
    {t : EncodedStep L v inp.stepKind} (henc : encodeStep L P v senv S inp = .ok t) :
    (Holds M t.codes ↔ codesFit L.count inp) ∧
    (Holds M t.codes → Holds M t.sites → Holds M t.out.case →
      (Holds M t.cond ↔ stepFits L.count L.written (shapes v) s x) ∧
      (Holds M t.cond → t.out.Rel M L (shapes v) s x (step v s x)) ∧
      (Holds M t.cond → ∀ a, Step.begins s x = some a → QueueCoded L a)) := by
  obtain ⟨fin, hfin, henc⟩ := bind_ok.1 henc
  cases inp with
  | command i sc si =>
    obtain ⟨caller, payload, rfl, hsc, hsi⟩ := decode_command hx
    obtain ⟨⟨ce, cx⟩, hce, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c⟩, hcmd, henc⟩ := bind_ok.1 henc
    obtain ⟨cs, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    refine ⟨by rw [holds_andT, commandEnv_exact hce, serviceCode_exact hfin]; exact Iff.rfl, fun hcodes hcs _ => ?_⟩
    obtain ⟨hcx, hcf⟩ := (holds_andT _ _).1 hcodes
    have ex := command_encode chk (fun _ => shapes_inSites chk.reach) (shapesHold_shapes chk.sites chk.reach) s hinv i caller payload hce
      hcx hfin hcf senv hR hsc hsi _ (fun _ hb => liveJ_site hb) (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h)
      (fun _ hdec => liveJ_command chk.reach i s _ payload hdec rfl) hcmd ((sitesT_exact hsit).1 hcs)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    exact ex.2.2 hcond a (Step.begins_inv hb).1 (Step.begins_inv hb).2
  | query i sc si =>
    obtain ⟨caller, payload, rfl, hsc, hsi⟩ := decode_query hx
    obtain ⟨⟨qe, cq⟩, hqe, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c⟩, hq, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    exact ⟨queryEnv_exact hqe, fun hcq _ _ =>
      ⟨(query_encode s i caller payload hqe hcq hR hsc hsi hq).1,
        (query_encode s i caller payload hqe hcq hR hsc hsi hq).2, fun _ _ hb => (Step.begins_inv hb).elim⟩⟩
  | response k j toT valT =>
    have hk : (shapes v)[(k : Nat)]? = some (shapes v)[k] := List.getElem?_eq_getElem k.2
    obtain ⟨⟨o, c⟩, hans, henc⟩ := bind_ok.1 henc
    obtain ⟨cs, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    refine ⟨serviceCode_exact hfin, fun hcodes hcs hhit => ?_⟩
    have hx' : decodeResponse M L (responseTy (shapes v)[k].result (shapes v)[k].rejection) toT valT = some x := hx
    obtain ⟨hty, to, value, rfl, hto, hval⟩ := decode_response hx'
    have ex := response_encode chk (fun _ => shapes_inSites chk.reach) (shapesHold_shapes chk.sites chk.reach) s hinv hk to value hfin hcodes senv j hR hto hty hval
      _ (fun _ hb => liveJ_site hb) (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h)
      (fun env => liveJ_response chk.reach (shapes_inSites chk.reach (List.getElem_mem _)).1 _ value env rfl) hans
      ((sitesT_exact hsit).1 hcs)
    refine ⟨by rw [ex.1]; exact ⟨fun h => h hhit, fun h _ => h⟩, fun hcond => (ex.2 hcond hhit).1, fun hcond a hb => ?_⟩
    obtain ⟨p, h, hp, hhold, rfl⟩ := Step.begins_inv hb
    exact (ex.2 hcond hhit).2 p hp h hhold
  | unmatched ty toT valT =>
    cases pure_ok.1 henc
    obtain ⟨-, to, value, rfl, hto, -⟩ := decode_response hx
    refine ⟨by simp [holds_tt, codesFit], fun _ _ hcase => ⟨?_, fun _ => response_unmatched s to ty value hR.pending hto senv.toStepEnv hcase,
      fun _ a hb => ?begins⟩⟩
    case begins =>
      obtain ⟨p, h, hp, -, -⟩ := Step.begins_inv hb
      have hn := unmatched_types s to _ hR.pending hto senv.toStepEnv hcase p hp
      subst h
      rw [Ty_same_rfl] at hn
      cases hn
    refine ⟨fun _ p hf => ?_, fun _ => holds_tt⟩
    simp [responseFits, unmatched_types s to ty hR.pending hto senv.toStepEnv hcase p hf]
  | event i sv =>
    obtain ⟨value, rfl, hsv⟩ := decode_event hx
    obtain ⟨⟨w, cw⟩, hw, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c⟩, hev, henc⟩ := bind_ok.1 henc
    obtain ⟨cs, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have ex := fun hce => event_encode chk (fun _ => shapes_inSites chk.reach) (shapesHold_shapes chk.sites chk.reach) s hinv i value hfin
      ((holds_andT _ _).1 hce).2 hw ((holds_andT _ _).1 hce).1 hR hsv senv _ (fun _ hb => liveJ_site hb) (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h)
      (liveJ_event chk.reach i s value rfl) hev
    refine ⟨by rw [holds_andT, ((v.subscriptions.get i).wrap.code_exact hw).1, serviceCode_exact hfin]; exact Iff.rfl, fun hce hcs _ => ⟨(ex hce ((sitesT_exact hsit).1 hcs)).1,
      fun hcond => ⟨encodeEvent_events hev, (ex hce ((sitesT_exact hsit).1 hcs)).2.1 hcond⟩, fun hcond a hb => ?_⟩⟩
    obtain rfl := Step.begins_inv hb
    exact (ex hce ((sitesT_exact hsit).1 hcs)).2.2 hcond
  | clock a =>
    obtain ⟨n, rfl, ha⟩ := decode_clock hx
    obtain ⟨⟨o, c⟩, hcl, henc⟩ := bind_ok.1 henc
    obtain ⟨cs, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    refine ⟨serviceCode_exact hfin, fun hcodes hcs _ => ?_⟩
    have hst : (Term.share (.add S.now a)).denote M = .int (s.now + n) := by
      simp only [Term.denote_share, Term.denote, hR.now, ha, Val.toInt]; rfl
    have ex := clock_encode chk (fun _ => shapes_inSites chk.reach) (shapesHold_shapes chk.sites chk.reach) s hinv (s.now + n) none
      hfin hcodes hR hst (tm := none) trivial senv _ (fun _ hb => liveJ_site hb) (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h)
      (fun _ _ hok hf => liveJ_clock chk.reach rfl _ _ hf hok) hcl ((sitesT_exact hsit).1 hcs)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨s', reqs, -, hf, rfl⟩ := Step.begins_inv hb
    exact ex.2.2 hcond s' reqs hf _
  | timer j k =>
    obtain ⟨tm, rfl, htm⟩ := decode_timer hx
    obtain ⟨⟨o, c⟩, hcl, henc⟩ := bind_ok.1 henc
    obtain ⟨cs, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    refine ⟨serviceCode_exact hfin, fun hcodes hcs _ => ?_⟩
    have ex := clock_encode chk (fun _ => shapes_inSites chk.reach) (shapesHold_shapes chk.sites chk.reach) s hinv s.now (some tm)
      hfin hcodes hR hR.now htm senv _ (fun _ hb => liveJ_site hb) (fun _ o _ hb ho h => liveJ_run chk.reach hb o ho h)
      (fun _ _ hok hf => liveJ_clock chk.reach rfl _ _ hf hok) hcl ((sitesT_exact hsit).1 hcs)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨s', reqs, -, hf, rfl⟩ := Step.begins_inv hb
    exact ex.2.2 hcond s' reqs hf _

end

end Tazuna.Smt
