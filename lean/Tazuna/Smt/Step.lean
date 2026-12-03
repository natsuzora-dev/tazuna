import Tazuna.Smt.Query
import Tazuna.Smt.CommandStep
import Tazuna.Smt.Answer
import Tazuna.Smt.Event
import Tazuna.Smt.Clock

/-! The step encoding over every input kind. `encodeStep` hands a symbolic input to its kind's encoder, and
`step_encode` states for every kind at once, from each kind's theorem, what the terms mean: the codes' condition holds
exactly when the codes fit (`codesFit`); where it holds, the step's condition holds exactly when what the step applies
fits (`stepFits`), and then the step from the state and input a model's values decode to is the one the terms say
(`StepOut.Rel`). The internal steps of the cascade are inside each kind's end (`encodeFinish`).

The transition is a function of the state and input, so one statement gives both directions: a model's decoded state
and input step as its terms say (a decoded counterexample is a real step), and every reachable state is some model's
(`decode_run`), so a script with no model has no step that breaks it. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The terms of a step of an input of the kind. -/
inductive StepOut (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) : StepKind → Type where
  | command {rej : Ty} (o : CommandOut L v shs rej) : StepOut L v shs (.command rej)
  | query {out : Ty} (o : QueryOut L out) : StepOut L v shs (.query out)
  | answer (o : AnswerOut L v shs) : StepOut L v shs .answer
  | unmatched (u : Term) : StepOut L v shs .unmatched
  | event (o : FinishOut L v shs) : StepOut L v shs .event
  | clock (o : ClockOut L v shs) : StepOut L v shs .clock

/-- The case a script asks about, which its theorems assume: for an answer, that the slot holds the request it names
(`hit`) or that no slot holds one of its type; other kinds have one case. -/
def StepOut.case {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {k : StepKind} : StepOut L v shs k → Term
  | .answer o => o.hit
  | .unmatched u => u
  | _ => ttRaw

/-- A step's terms and conditions: the step's own (exact, `stepFits`), the codes of the functions it applies (exact,
`codesFit`), the codes the cascade's internal steps build at captured values, and the service's codes the step built
(`ServiceCode.of`), which a question reads again for the invariants at the state before. -/
structure EncodedStep (L : Layout) (v : ServiceV) (k : StepKind) where
  out : StepOut L v (shapes v) k
  cond : Term
  codes : Term
  sites : Term
  service : ServiceCode L v

section
variable (L : Layout) (T : List TypeDecl)

/-- A step's terms from the symbolic state and input, by the input's kind. -/
def encodeStep (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (S : SymState L v (shapes v)) (inp : SymInput L v (shapes v) senv.nT) : Except EncodeGap (EncodedStep L v inp.stepKind) :=
  let live := inp.live P
  ServiceCode.of L v >>= fun fin => match inp with
  | .command i caller input => do
    let x := v.commands.get i
    let (ce, cx) ← CommandEnv.of L v x
    let ⟨o, c⟩ ← encodeCommand L T P live v (shapes v) senv x (List.get_mem _ i) ce fin S caller
      input
    pure ⟨.command o, c, andTRaw cx fin.fits, ← sitesT L P v, fin⟩
  | .query i caller input => do
    let q := v.queries.get i
    let (qe, cq) ← QueryEnv.of L q
    let (o, c) ← encodeQuery L senv.rules senv.origin q (senv.queryContexts q (List.get_mem _ i))
      (senv.tys.queries q (List.get_mem _ i)) qe S caller input
    pure ⟨.query o, c, cq, ttRaw, fin⟩
  | .answer k j to value => do
    let ⟨o, c⟩ ← encodeAnswer L T P live (shapes v) k (shapes v)[k] (List.getElem_mem _)
      (senv.tys.shapes _ (List.getElem_mem _)) senv j fin S to value
    pure ⟨.answer o, c, fin.fits, ← sitesT L P v, fin⟩
  | .unmatched t to _ => pure ⟨.unmatched (answerUnmatchedT L senv.toStepEnv t S.pending to), ttRaw, ttRaw, ttRaw, fin⟩
  | .event i value => do
    let (w, cw) ← (v.subscribes.get i).wrap.code L
    let ⟨o, c⟩ ← encodeEvent L T P live v (shapes v) senv fin w S value
    pure ⟨.event o, c, andTRaw cw fin.fits, ← sitesT L P v, fin⟩
  | .clock time tm => do
    let ⟨o, c⟩ ← encodeClock L T P live v (shapes v) senv fin S time tm
    pure ⟨.clock o, c, fin.fits, ← sitesT L P v, fin⟩

end

section
variable (S : Ty → Nat) (w : Written) (T : List TypeDecl) {v : ServiceV}

/-- Whether the codes of the functions a step of the kind applies fit their slots. -/
def kindCodesFit : PickKind v → Prop
  | .command i =>
    let x := v.commands.get i
    ((x.accepts.fits S).1 ∧ (x.decide.fits S).1 ∧ (x.ensures.fits S).1) ∧ (v.apply.fits S).1 ∧ (v.invariants.fits S).1
  | .query i => ((v.queries.get i).accepts.fits S).1 ∧ ((v.queries.get i).resolve.fits S).1
  | .event i => ((v.subscribes.get i).wrap.fits S).1 ∧ (v.apply.fits S).1 ∧ (v.invariants.fits S).1
  | .answer | .clock | .timer _ => (v.apply.fits S).1 ∧ (v.invariants.fits S).1

/-- Whether the codes of the functions a step of the symbolic input's kind applies fit their slots: an answer that
matches no pending request applies none. -/
def codesFit {L : Layout} {shs : List (PendingShape v.event)} {n : Nat} : SymInput L v shs n → Prop
  | .unmatched .. => True
  | inp => kindCodesFit S inp.kind

/-- Whether what the step applies fits the slots, clause by clause as `step` runs: a command's admission, `decide`
and what follows it; a query's admission and `resolve`; an answer's request functions and what follows; an event's
wrap, its applications and the step's end; a clock line's timers and firing and the step's end. -/
def stepFits (shs : List (PendingShape v.event)) (s : State v) : Input v → Prop
  | .command i caller input =>
    let x := v.commands.get i
    let ctx := Step.ctx s s.records (Step.outside caller) input
    x.callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (Step.outside caller)) = true →
      x.accepts.appFits S (input, ()) ∧
      (Step.broken (x.accepts.fn (input, ())) = [] →
        x.decide.appFits S (ctx, ()) ∧ decidedFits S w T shs { s with fresh := s.fresh + 1 } x ctx (x.decide.fn (ctx, ())))
  | .query i caller input => queryFits S s (v.queries.get i) caller input
  | .answer to a => ∀ p, s.pending.find? (·.id == to) = some p → answerFits S w T shs s p to a
  | .event i value =>
    let ev := (v.subscribes.get i).wrap.fn (value, ())
    (v.subscribes.get i).wrap.appFits S (value, ()) ∧ eventsFit S T s [ev] ∧
      finishFits S w T shs (Step.applyEvents T { state := s } [ev])
  | .clock time t =>
    s.now ≤ time →
      clockFit S { s with now := time } t ∧
      ∀ s' effs, Step.fire { s with now := time } t = some (s', effs) →
        finishFits S w T shs (Step.start { state := s' } effs)

end

section
variable (M : Model) (L : Layout) (T : List TypeDecl) {v : ServiceV}

/-- What a step's terms say of its result `r` from the state `s` and the input. -/
def StepOut.Rel (shs : List (PendingShape v.event)) (s : State v) {k : StepKind} :
    StepOut L v shs k → Input v → Result v → Prop
  | .command o, .command i _ _, r => o.Rel M L T shs s i r
  | .query o, .query i _ _, r => r.state = s ∧ o.Rel M L ((v.queries.get i).data).output r.outcome
  | .answer o, .answer to _, r => o.Rel M L T shs s to r
  | .unmatched _, .answer .., r => r = ⟨s, .halted (.refused .unmatched), [], []⟩
  | .event o, .event .., r => Finished M L T shs o s { state := s } r
  | .clock o, .clock time _, r => o.Rel M L T shs s time r
  | _, _, _ => False

end

section
variable {M : Model} {L : Layout} {T : List TypeDecl}

/-- The service's codes a step's terms carry are the ones `ServiceCode.of` builds. -/
theorem encodeStep_service {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)} {S : SymState L v (shapes v)}
    {inp : SymInput L v (shapes v) senv.nT} {t : EncodedStep L v inp.stepKind} (h : encodeStep L T P v senv S inp = .ok t) :
    ServiceCode.of L v = .ok t.service := by
  obtain ⟨fin, hfin, h⟩ := bind_ok.1 h
  cases inp <;> (repeat (obtain ⟨_, -, h⟩ := bind_ok.1 h)) <;> cases pure_ok.1 h <;> exact hfin

/-- Exactness of the sites condition for every step kind: a step whose kind ends with a cascade has it exactly when
every own kind's functions fit wherever the cascade may run; a query and an unmatched answer ask nothing. -/
theorem step_sites {P : List AnySite} {v : ServiceV} (senv : ServiceEnv L v (shapes v)) (S : SymState L v (shapes v))
    {inp : SymInput L v (shapes v) senv.nT} {t : EncodedStep L v inp.stepKind} (henc : encodeStep L T P v senv S inp = .ok t) :
    HoldsRaw M t.sites ↔ match inp with
      | .query .. | .unmatched .. => True
      | _ => SitesFit L P v := by
  obtain ⟨_, -, henc⟩ := bind_ok.1 henc
  cases inp with
  | query =>
    iterate 2 obtain ⟨_, -, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    exact iff_of_true holds_ttRaw trivial
  | unmatched => cases pure_ok.1 henc; exact iff_of_true holds_ttRaw trivial
  | command | event =>
    iterate 2 obtain ⟨_, -, henc⟩ := bind_ok.1 henc
    obtain ⟨_, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    exact sitesT_exact hsit
  | answer | clock =>
    obtain ⟨_, -, henc⟩ := bind_ok.1 henc
    obtain ⟨_, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    exact sitesT_exact hsit

/-- `step_encode` and exactness for every step kind. Wherever a model's values of the symbolic state denote a state `s` that
keeps the step invariant (a decoded state, or the state a step's end terms denote, `StateRel`) and the input's decode
to an input: the codes' condition holds exactly when the codes fit; where it,
the cascade's codes' condition and the case the script asks about hold, the step's condition holds exactly when what
the step applies fits, and wherever it holds the step from `s` is the one the terms say and the cascade it starts
waits only on own effects a value codes (`QueueCoded`). -/
theorem step_encode {P : List AnySite} {v : ServiceV} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v))
    {S : SymState L v (shapes v)} {s : State v} (hR : StateRel M L T (shapes v) S s) (hinv : Step.PendingInv P s)
    {inp : SymInput L v (shapes v) senv.nT} {hc} {x : Input v} (hx : inp.decode M L hc = some x)
    {t : EncodedStep L v inp.stepKind} (henc : encodeStep L T P v senv S inp = .ok t) :
    (HoldsRaw M t.codes ↔ codesFit L.count inp) ∧
    (HoldsRaw M t.codes → HoldsRaw M t.sites → HoldsRaw M t.out.case →
      (HoldsRaw M t.cond ↔ stepFits L.count L.written T (shapes v) s x) ∧
      (HoldsRaw M t.cond → t.out.Rel M L T (shapes v) s x (step T v s x)) ∧
      (HoldsRaw M t.cond → ∀ a, Step.begins T s x = some a → QueueCoded L a)) := by
  obtain ⟨fin, hfin, henc⟩ := bind_ok.1 henc
  cases inp with
  | command i sc si =>
    obtain ⟨caller, input, rfl, hsc, hsi⟩ := decode_command hx
    obtain ⟨⟨ce, cx⟩, hce, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c⟩, hcmd, henc⟩ := bind_ok.1 henc
    obtain ⟨cs, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    refine ⟨by rw [holds_andTRaw, commandEnv_exact hce, serviceCode_exact hfin]; exact Iff.rfl, fun hcodes hcs _ => ?_⟩
    obtain ⟨hcx, hcf⟩ := (holds_andTRaw _ _).1 hcodes
    have ex := command_encode chk (fun _ => shapes_inSites chk.reach) (shapesHold_shapes chk.sites chk.reach) s hinv i caller input hce
      hcx hfin hcf senv hR hsc hsi _ (fun _ hb => liveJ_site hb) (fun _ o _ hb ho h => liveJ_run T chk.reach hb o ho h)
      (fun _ _ hdec h => liveJ_command T chk.reach i s _ input hdec h) hcmd ((sitesT_exact hsit).1 hcs)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨_, ⟨⟩, h⟩ := Step.begins_inv T hb
    exact ex.2.2 hcond a h
  | query i sc si =>
    obtain ⟨caller, input, rfl, hsc, hsi⟩ := decode_query hx
    obtain ⟨⟨qe, cq⟩, hqe, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c⟩, hq, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    exact ⟨queryEnv_exact hqe, fun hcq _ _ =>
      ⟨(query_encode s i caller input hqe hcq hR hsc hsi hq).1,
        (query_encode s i caller input hqe hcq hR hsc hsi hq).2, fun _ _ hb => (Step.begins_inv T hb).elim⟩⟩
  | answer k j toT valT =>
    have hk : (shapes v)[(k : Nat)]? = some (shapes v)[k] := List.getElem?_eq_getElem k.2
    obtain ⟨⟨o, c⟩, hans, henc⟩ := bind_ok.1 henc
    obtain ⟨cs, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    refine ⟨serviceCode_exact hfin, fun hcodes hcs hhit => ?_⟩
    have hx' : decodeAnswer M L (answerTy (shapes v)[k].output (shapes v)[k].rejection) toT valT = some x := hx
    obtain ⟨hty, to, value, rfl, hto, hval⟩ := decode_answer hx'
    have ex := answer_encode chk (fun _ => shapes_inSites chk.reach) (shapesHold_shapes chk.sites chk.reach) s hinv hk to value hfin hcodes senv j hR hto hty hval
      _ (fun _ hb => liveJ_site hb) (fun _ o _ hb ho h => liveJ_run T chk.reach hb o ho h)
      (fun env _ h => liveJ_answer T chk.reach (shapes_inSites chk.reach (List.getElem_mem _)).1 _ value env h) hans
      ((sitesT_exact hsit).1 hcs)
    refine ⟨by rw [ex.1]; exact ⟨fun h => h hhit, fun h _ => h⟩, fun hcond => (ex.2 hcond hhit).1, fun hcond a hb => ?_⟩
    obtain ⟨p, h, hp, hhold, happ⟩ := Step.begins_inv T hb
    exact (ex.2 hcond hhit).2 p hp h hhold a happ
  | unmatched ty toT valT =>
    cases pure_ok.1 henc
    obtain ⟨-, to, value, rfl, hto, -⟩ := decode_answer hx
    refine ⟨by simp [holds_ttRaw, codesFit], fun _ _ hcase => ⟨?_, fun _ => answer_unmatched s to ty value hR.pending hto senv.toStepEnv hcase,
      fun _ a hb => ?begins⟩⟩
    case begins =>
      obtain ⟨p, h, hp, -, -⟩ := Step.begins_inv T hb
      have hn := unmatched_types s to _ hR.pending hto senv.toStepEnv hcase p hp
      subst h
      rw [Ty_same_rfl] at hn
      cases hn
    refine ⟨fun _ p hf => ?_, fun _ => holds_ttRaw⟩
    simp [answerFits, unmatched_types s to ty hR.pending hto senv.toStepEnv hcase p hf]
  | event i sv =>
    obtain ⟨value, rfl, hsv⟩ := decode_event hx
    obtain ⟨⟨w, cw⟩, hw, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c⟩, hev, henc⟩ := bind_ok.1 henc
    obtain ⟨cs, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have ex := fun hce => event_encode chk (fun _ => shapes_inSites chk.reach) (shapesHold_shapes chk.sites chk.reach) s hinv i value hfin
      ((holds_andTRaw _ _).1 hce).2 hw ((holds_andTRaw _ _).1 hce).1 hR hsv senv _ (fun _ hb => liveJ_site hb) (fun _ o _ hb ho h => liveJ_run T chk.reach hb o ho h)
      (fun _ h => liveJ_event T chk.reach i s value h) hev
    refine ⟨by rw [holds_andTRaw, ((v.subscribes.get i).wrap.code_exact hw).1, serviceCode_exact hfin]; exact Iff.rfl, fun hce hcs _ => ⟨(ex hce ((sitesT_exact hsit).1 hcs)).1, (ex hce ((sitesT_exact hsit).1 hcs)).2.1, fun hcond a hb => ?_⟩⟩
    exact (ex hce ((sitesT_exact hsit).1 hcs)).2.2 hcond a (Step.begins_inv T hb)
  | clock st tm' =>
    obtain ⟨time, tm, rfl, hst, htm⟩ := decode_clock hx
    obtain ⟨⟨o, c⟩, hcl, henc⟩ := bind_ok.1 henc
    obtain ⟨cs, hsit, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    refine ⟨by rcases tm' with _ | ⟨_, _⟩ <;> exact serviceCode_exact hfin, fun hcodes hcs _ => ?_⟩
    have ex := clock_encode chk (fun _ => shapes_inSites chk.reach) (shapesHold_shapes chk.sites chk.reach) s hinv time tm hfin hcodes
      hR hst htm senv _ (fun _ hb => liveJ_site hb) (fun _ o _ hb ho h => liveJ_run T chk.reach hb o ho h)
      (fun _ _ _ hf h => liveJ_clock chk.reach _ _ hf h) hcl ((sitesT_exact hsit).1 hcs)
    refine ⟨ex.1, ex.2.1, fun hcond a hb => ?_⟩
    obtain ⟨s', effs, hcr, hf, h⟩ := Step.begins_inv T hb
    exact ex.2.2 hcond (Step.clockRefusal_none.1 hcr).1 s' effs hf a h


/-- The cascade a step of a kind starts keeps what the kind's encoding reads of it (`SymInput.LiveJ`): its own effects
are among those the kind can queue. -/
theorem begins_liveJ {P : List AnySite} {v : ServiceV} (hv : v.Reach P)
    {shs : List (PendingShape v.event)} {n : Nat} {s : State v} (hinv : Step.PendingInv P s) {inp : SymInput L v shs n} {hc}
    {x : Input v} (hx : inp.decode M L hc = some x) {a : Step.Acc v} (hb : Step.begins T s x = some a) : inp.LiveJ P a := by
  cases inp with
  | command k sc si =>
    obtain ⟨caller, input, rfl, -, -⟩ := decode_command hx
    obtain ⟨_, ⟨⟩, h⟩ := Step.begins_inv T hb
    simp only [Step.execCommand] at h
    split at h
    · cases h
    · split at h
      · rename_i evs hdec
        obtain ⟨a1, h1, h⟩ := bind_ok.1 h
        split at h
        · cases h
        · cases h
          exact liveJ_command T hv k s _ input hdec h1
      · cases h
  | query => obtain ⟨_, _, rfl, -, -⟩ := decode_query hx; exact (Step.begins_inv T hb).elim
  | answer k j toT valT =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_answer hx
    obtain ⟨p, h, hp, -, happ⟩ := Step.begins_inv T hb
    exact liveJ_onAnswer T hv (fun _ _ h' => by rw [← h]; simpa [SymInput.evs] using h') _
      (hinv.reach p (List.mem_of_find?_eq_some hp)).1 _ _ happ
  | unmatched t toT valT =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_answer hx
    obtain ⟨p, h, hp, -, happ⟩ := Step.begins_inv T hb
    subst h
    exact liveJ_onAnswer T hv (fun _ _ h => by simpa [SymInput.evs] using h) _
      (hinv.reach p (List.mem_of_find?_eq_some hp)).1 _ _ happ
  | event k sv =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    exact liveJ_event T hv k _ value (Step.begins_inv T hb)
  | clock st tm' =>
    obtain ⟨time, tm, rfl, -, -⟩ := decode_clock hx
    obtain ⟨s', effs, -, hf, h⟩ := Step.begins_inv T hb
    exact liveJ_clock hv _ _ hf h

end

end Tazuna.Smt
