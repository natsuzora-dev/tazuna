import Tazuna.Smt.Boundary
import Tazuna.Smt.DeadlineStepThm
import Tazuna.Smt.Cube

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- Where an encoding that prove or search builds has no terms: an input kind's step, a deadline's questions at an
input kind, or search's run of the scope's steps. -/
inductive GapAt (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  | step (inp : SymInput L v lf n)
  | deadline (deadline : String) (inp : SymInput L v lf n)
  | run

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) (coded : StateCoded L lf)
  (steps : Nat)

/-- Every encoding of the service that prove and search build has terms: each input kind's step (prove's questions,
and search's dead kinds), each deadline's questions at each kind prove asks, and search's run of `steps` steps, which holds every shorter run (`Encodes.runAt`) and every cube of
one (`extendBase_gaps`, `breakAfter_gaps`). -/
structure Encodes : Prop where
  asks : ∀ inp ∈ stepInputs (L := L) v lf senv.nT (stateWidth v), ∃ a, stepAsk L P v senv coded inp = .ok a
  deadlines : ∀ deadline ∈ v.deadlines, ∀ dc, ∀ inp ∈ proveInputs (L := L) v lf senv.nT (stateWidth v), ∀ a,
    stepAsk L P v senv coded inp = .ok a → ∃ p, deadlineQuestions L senv deadline dc inp a = .ok p
  run : ∃ B, unrollBase L P v senv (List.replicate steps none) = .ok B

/-- `kindGaps` with the step's parts `parts` (`stepAskWith`). -/
def kindGapsWith (parts : StepParts L v lf) (inp : SymInput L v lf senv.nT) :
    List (GapAt L v lf senv.nT × EncodeGap) :=
  match stepAskWith L P v senv parts coded inp with
  | .error r => [(.step inp, r)]
  | .ok a =>
    if inp.atFirst then
      senv.code.deadlines.toSigma.filterMap fun ⟨deadline, dc⟩ => match deadlineQuestions L senv deadline dc inp a with
        | .error r => some (.deadline deadline.name inp, r)
        | .ok _ => none
    else []

def kindGaps (inp : SymInput L v lf senv.nT) : List (GapAt L v lf senv.nT × EncodeGap) :=
  kindGapsWith L P v senv coded (stepParts L P v senv) inp

/-- The service's second half at stand-in terms. -/
def finishRep : Encoded (FinishOut L v lf) :=
  let fin := senv.code.service.1
  let S : SymState L v := SymState.vars (L := L) 0
  (stepParts L P v senv).finish none fin S.now S.fresh S.pending ⟨S.data, S.machines, S.nextId, [], [], .int 0, []⟩

/-- Parts that return no events, and `rep` with one event for its events as the second half, so that a deadline's
questions read their codes on one event (`fwd_deadlineQuestions`). -/
def stepStub (rep : Encoded (FinishOut L v lf)) : StepParts L v lf :=
  ⟨fun _ _ _ data xs n q => (⟨data, xs, n, [], [], q, []⟩, tt),
    fun _ _ _ _ _ _ => ⟨{ rep.out with events := [(tt, .var 0, ())] }, rep.cond⟩⟩

def runGaps : List (GapAt L v lf senv.nT × EncodeGap) :=
  match unrollBase L P v senv (List.replicate steps none) with
  | .error r => [(.run, r)]
  | .ok _ => []

/-- The encodings of `Encodes` that have no terms, each with where it is: none exactly where `Encodes` holds
(`encodes_of_gaps`). -/
def gaps : List (GapAt L v lf senv.nT × EncodeGap) :=
  (stepInputs (L := L) v lf senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded) ++
    runGaps L P v senv steps

/-- Whether search's run of the service has no gap (`runGaps_free`): it has one only at the selector's sort or a
kind's sorts. -/
def runFree : Bool :=
  (L.sort? .int).isSome && (PickKind.all v).all fun k =>
    (k.inputs (L := L) lf senv.nT true).all fun f => (f 0).tys.all (L.sort? · |>.isSome)

/-- `kindGaps` from the step's stand-in `stub` (`stepStub`): the stand-in's gap of the step itself is the step's
(`stepAskWith_fwd`), and none is none (`kindGapsWith_stub`); a deadline's gap is computed as `kindGaps` computes it,
since the step's own events may be empty where the stand-in has one (`kindGapsFast_eq`). -/
def kindGapsFast (stub : StepParts L v lf) (inp : SymInput L v lf senv.nT) : List (GapAt L v lf senv.nT × EncodeGap) :=
  match kindGapsWith L P v senv coded stub inp with
  | [] => []
  | [(.step _, r)] => [(.step inp, r)]
  | _ => kindGaps L P v senv coded inp

/-- `gaps`, each input kind's step from its stand-in (`kindGapsFast`), and without search's run where `runFree` shows
it has none (`gapsFast_eq`). -/
def gapsFast : List (GapAt L v lf senv.nT × EncodeGap) :=
  let stub := stepStub L v (finishRep L P v senv)
  (stepInputs (L := L) v lf senv.nT (stateWidth v)).flatMap (kindGapsFast L P v senv coded stub) ++
    if runFree L P v senv then [] else runGaps L P v senv steps

theorem encodes_of_gaps (h : gaps L P v senv coded steps = []) : Encodes L P v senv coded steps := by
  simp only [gaps, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨hk, hr⟩ := h
  refine ⟨fun inp hinp => ?_, fun deadline hdeadline dc inp hinp a ha => ?_, ?_⟩
  · have := hk inp hinp
    unfold kindGaps kindGapsWith at this
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · have := hk inp (proveInputs_sub hinp)
    unfold kindGaps kindGapsWith at this
    unfold stepAsk at ha
    rw [ha] at this
    simp only [(List.mem_filter.1 hinp).2, ite_true, List.filterMap_eq_nil_iff] at this
    obtain ⟨dc', hdc'⟩ := PerItem.exists_mem_toSigma senv.code.deadlines deadline hdeadline
    rw [DeadlineCode.eq dc dc']
    have := this ⟨deadline, dc'⟩ hdc'
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · unfold runGaps at hr
    split at hr
    · cases hr
    · exact ⟨_, by assumption⟩

end

def okOf {ε α : Type} (x : Except ε α) (h : ∃ a, x = .ok a) : {a // x = .ok a} :=
  match x, h with
  | .ok a, _ => ⟨a, rfl⟩
  | .error _, h => absurd h (by rintro ⟨_, ⟨⟩⟩)

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {coded : StateCoded L lf}
  {steps : Nat}

theorem unrollBase_prefix {fs1 fs2 : List (Option (PickKind v))} {B : UnrollBase L v lf senv.nT}
    (h : unrollBase L P v senv (fs1 ++ fs2) = .ok B) : ∃ B1, unrollBase L P v senv fs1 = .ok B1 := by
  simp only [unrollBase, extendBase] at h ⊢
  generalize initBase L P v senv = B0 at *
  obtain ⟨vars, hvars, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [unrollSteps_append, UnrollPart.append, List.mapM_append] at hvars
  generalize e : (unrollSteps L P v senv B0.last (B0.steps.flatMap (·.shows)) B0.steps.length B0.tys.length fs1).tys.mapM
    (fun ty => need (lacks T ty) (L.sort? ty)) = r at hvars
  cases r with
  | error _ => cases hvars
  | ok vs => exact ⟨_, rfl⟩

theorem Encodes.runAt (h : Encodes L P v senv coded steps) {d : Nat} (hd : d ≤ steps) :
    ∃ B, unrollBase L P v senv (List.replicate d none) = .ok B := by
  obtain ⟨B, hB⟩ := h.run
  rw [show steps = d + (steps - d) by omega, ← List.replicate_append_replicate] at hB
  exact unrollBase_prefix hB

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {coded : StateCoded L lf}

theorem StepOut.finish?_isSome {k : StepKind} (o o' : StepOut L v lf k) :
    o.finish?.isSome = o'.finish?.isSome := by
  cases o <;> cases o' <;> rfl

/-- What every second half of `parts` returns holds of the second half a step's out holds. -/
theorem encodeStepWith_finish {parts : StepParts L v lf} {Q : FinishOut L v lf → Prop}
    (hQ : ∀ live fin now fresh pending o, Q (parts.finish live fin now fresh pending o).out)
    (S : SymState L v) (inp : SymInput L v lf senv.nT) :
    ∀ fo, (encodeStepWith L P v senv parts S inp).out.finish? = some fo → Q fo := by
  intro fo hfo
  cases inp with
  | query i caller payload => cases hfo
  | command | response | event | clock | timer =>
    cases hfo
    exact hQ _ _ _ _ _ _

theorem stepAskWith_t {parts : StepParts L v lf} {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind}
    (h : stepAskWith L P v senv parts coded inp = .ok a) :
    encodeStepWith L P v senv parts (SymState.vars 0) inp = a.t := by
  unfold stepAskWith at h
  repeat (obtain ⟨_, -, h⟩ := bind_ok.1 h)
  cases pure_ok.1 h
  rfl

theorem stepAskWith_fwd (parts parts' : StepParts L v lf) (inp : SymInput L v lf senv.nT) :
    Fwd (fun _ _ => True) (stepAskWith L P v senv parts coded inp) (stepAskWith L P v senv parts' coded inp) := by
  unfold stepAskWith
  dsimp only
  rw [encodeStepWith_service, encodeStepWith_service]
  exact fwd_bind_same fun _ => fwd_ok trivial

theorem slotHitsT_ok {s : SmtSort} {q : Term s → Except EncodeGap (Term .bool × Term .bool)}
    (hq : ∀ y, ∃ r, q y = .ok r) : (S : List (Slot [s])) → ∃ r, slotHitsT q S = .ok r
  | [] => ⟨_, rfl⟩
  | (f, y, ()) :: S => by
    obtain ⟨⟨t, c⟩, ht⟩ := hq y
    obtain ⟨⟨h, k⟩, hS⟩ := slotHitsT_ok hq S
    refine ⟨(.or (andT f t) h, andT (.or (.not f) c) k), ?_⟩
    simp only [slotHitsT, ht, hS]
    rfl

theorem fwd_slotHitsT {s : SmtSort} {p q : Term s → Except EncodeGap (Term .bool × Term .bool)}
    (hp : ∀ x y, Fwd (fun _ _ => True) (p x) (q y)) :
    (S' S : List (Slot [s])) → S' ≠ [] → S ≠ [] → Fwd (fun _ _ => True) (slotHitsT p S') (slotHitsT q S)
  | [], _, h, _ => absurd rfl h
  | _, [], _, h => absurd rfl h
  | (f, x, ()) :: S', (g, y, ()) :: S, _, _ => by
    cases hx : p x with
    | error e =>
      have h : q y = .error e := by
        have h := hp x y
        rw [hx] at h
        exact h
      simp only [slotHitsT, hx, h]
      rfl
    | ok r =>
      have hq : ∀ y', ∃ r, q y' = .ok r := fun y' => (fwd_ok_of (hp x y') hx).imp fun _ h => h.1
      have hp' : ∀ x', ∃ r, p x' = .ok r := fun x' => by
        cases h' : p x' with
        | ok r' => exact ⟨r', rfl⟩
        | error e' =>
          obtain ⟨b, hb⟩ := hq y
          have h := hp x' y
          rw [h', hb] at h
          cases h
      obtain ⟨r1, h1⟩ := slotHitsT_ok hp' ((f, x, ()) :: S')
      obtain ⟨r2, h2⟩ := slotHitsT_ok hq ((g, y, ()) :: S)
      rw [h1, h2]
      exact fwd_ok trivial

theorem fwd_kindHitsT {k : StepKind}
    {p q : Term (L.sort v.event) → Except EncodeGap (Term .bool × Term .bool)}
    (hp : ∀ x y, Fwd (fun _ _ => True) (p x) (q y)) {out out' : StepOut L v lf k}
    (he : ∀ fo, out'.finish? = some fo → fo.events ≠ []) (he' : ∀ fo, out.finish? = some fo → fo.events ≠ []) :
    Fwd (fun _ _ => True) (kindHitsT p out') (kindHitsT q out) := by
  unfold kindHitsT
  have hk := StepOut.finish?_isSome out' out
  cases h' : out'.finish? <;> cases h : out.finish? <;>
    simp only [h, h', Option.isSome_none, Option.isSome_some, reduceCtorEq] at hk
  · exact fwd_ok trivial
  · exact fwd_bind (fwd_slotHitsT hp _ _ (he _ h') (he' _ h)) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_predT {e : Ty} (he : e.termCoded = true) (f : HandlerDef L [e] Ty.bool)
    (x y : Term (L.sort e)) : Fwd (fun _ _ => True) (predT he f x) (predT he f y) :=
  fwd_ok trivial

theorem fwd_pred2T {e : Ty} (he : e.termCoded = true) (f : HandlerDef L [e, e] Ty.bool)
    (tr tr' x y : Term (L.sort e)) : Fwd (fun _ _ => True) (pred2T he f tr x) (pred2T he f tr' y) :=
  fwd_ok trivial

theorem fwd_deadlineT (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    (fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms)))
    (data data' : Term (L.sort v.data)) (tr tr' : Term (L.sort v.event)) :
    Fwd (fun _ _ => True) (deadlineT L tys O fd data tr) (deadlineT L tys O fd data' tr') :=
  fwd_ok trivial

theorem fwd_deadlineGoalT (fa : HandlerDef L [v.event] Ty.bool) (fq : HandlerDef L [v.event, v.event] Ty.bool)
    (fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))) (within : Int) (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    {n : Nat} (S : SymState L v) (inp : SymInput L v lf n)
    {out out' : StepOut L v lf inp.stepKind} (he : ∀ fo, out'.finish? = some fo → fo.events ≠ [])
    (he' : ∀ fo, out.finish? = some fo → fo.events ≠ []) (tr : Term (L.sort v.event)) :
    Fwd (fun _ _ => True) (deadlineGoalT L fa fq fd within tys O S inp out' tr)
      (deadlineGoalT L fa fq fd within tys O S inp out tr) := by
  have hlate : ∀ data data' now now' x y, Fwd (fun _ _ => True)
      (lateOpenAt L fa fq fd within tys O out' data' now' x) (lateOpenAt L fa fq fd within tys O out data now y) := by
    intro data data' now now' x y
    unfold lateOpenAt
    exact fwd_bind (fwd_predT _ fa x y) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind (fwd_kindHitsT (fwd_pred2T _ fq x y) he he') fun ⟨_, _⟩ ⟨_, _⟩ _ =>
        fwd_bind (fwd_deadlineT tys O fd _ _ x y) fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ => fwd_ok trivial
  unfold deadlineGoalT
  have hk := StepOut.finish?_isSome out' out
  cases h' : out'.finish? <;> cases h : out.finish? <;>
    simp only [h, h', Option.isSome_none, Option.isSome_some, reduceCtorEq] at hk
  · exact fwd_ok trivial
  · refine fwd_bind (fwd_kindHitsT (hlate _ _ _ _) he he') fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (fwd_deadlineT tys O fd _ _ _ _) fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ => ?_
    refine fwd_bind (fwd_kindHitsT (fwd_pred2T _ fq tr tr) he he') fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    exact fwd_bind (fwd_deadlineT tys O fd _ _ _ _) fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ => fwd_ok trivial

/-- A deadline's questions at two asks of a step whose events are not empty have terms, or the same gap, at both: they
read the deadline's codes on the step's events, and the codes have terms on every event or none. -/
theorem fwd_deadlineQuestions {n : Nat} (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (inp : SymInput L v lf n)
    {a a' : StepAsk L v lf inp.stepKind} (he : ∀ fo, a'.t.out.finish? = some fo → fo.events ≠ [])
    (he' : ∀ fo, a.t.out.finish? = some fo → fo.events ≠ []) :
    Fwd (fun _ _ => True) (deadlineQuestions L senv deadline dc inp a') (deadlineQuestions L senv deadline dc inp a) := by
  unfold deadlineQuestions
  refine fwd_bind_same fun _ => ?_
  exact fwd_bind (fwd_deadlineGoalT _ _ _ _ _ _ _ _ he he' _)
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ => fwd_ok trivial

theorem kindHitsT_nil {k : StepKind}
    (pred : Term (L.sort v.event) → Except EncodeGap (Term .bool × Term .bool)) {out : StepOut L v lf k}
    (hn : ∀ fo, out.finish? = some fo → fo.events = []) : ∃ r, kindHitsT pred out = .ok r := by
  unfold kindHitsT
  cases hf : out.finish? with
  | none => exact ⟨_, rfl⟩
  | some fo => simp only [hn fo hf, slotHitsT]; exact ⟨_, rfl⟩

theorem deadlineGoalT_ok_nil {fa : HandlerDef L [v.event] Ty.bool} {fq : HandlerDef L [v.event, v.event] Ty.bool}
    (fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))) (within : Int)
    (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {n : Nat}
    (S : SymState L v) (inp : SymInput L v lf n) {out out' : StepOut L v lf inp.stepKind}
    (hn : ∀ fo, out.finish? = some fo → fo.events = []) (tr : Term (L.sort v.event))
    (h : ∃ r, deadlineGoalT L fa fq fd within tys O S inp out' tr = .ok r) :
    ∃ r, deadlineGoalT L fa fq fd within tys O S inp out tr = .ok r := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨⟨o1, o2⟩, k1⟩ := kindHitsT_nil (lateOpenAt L fa fq fd within tys O out
    (match out.finish? with | some fo => fo.settle.terms.done.data | none => S.data) (inp.nowAfter S)) hn
  obtain ⟨⟨a1, a2⟩, k2⟩ := kindHitsT_nil (pred2T tys.event fq tr) hn
  unfold deadlineGoalT at hr ⊢
  have hk := StepOut.finish?_isSome out' out
  cases h' : out'.finish? <;> cases hf : out.finish? <;>
    simp only [h', hf, Option.isSome_none, Option.isSome_some, reduceCtorEq] at hk hr k1 ⊢
  · exact ⟨_, rfl⟩
  · obtain ⟨_, -, hr⟩ := bind_ok.1 hr
    obtain ⟨⟨_, _, _⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨_, -, hr⟩ := bind_ok.1 hr
    obtain ⟨⟨_, _, _⟩, h2, -⟩ := bind_ok.1 hr
    obtain ⟨⟨_, _, _⟩, h3, -⟩ := fwd_ok_of (fwd_deadlineT tys O fd _ ‹FinishOut L v lf›.settle.terms.done.data tr tr) h2
    simp only [k1, h1, k2, h3, bind, Except.bind]
    exact ⟨_, rfl⟩

/-- A deadline's questions have terms at a step's ask wherever they have them at another ask of the step whose events
are not empty; where the first ask's events are empty, the codes read on them are read on none. -/
theorem deadlineQuestions_ok {n : Nat} (deadline : DeadlineV T Nat v.data v.event)
    (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (inp : SymInput L v lf n)
    {a a' : StepAsk L v lf inp.stepKind} (he : ∀ fo, a'.t.out.finish? = some fo → fo.events ≠ [])
    (h : ∃ p, deadlineQuestions L senv deadline dc inp a' = .ok p) : ∃ p, deadlineQuestions L senv deadline dc inp a = .ok p := by
  by_cases hn : ∀ fo, a.t.out.finish? = some fo → fo.events = []
  · obtain ⟨p, hp⟩ := h
    unfold deadlineQuestions at hp ⊢
    obtain ⟨srt, hsrt, hp⟩ := bind_ok.1 hp
    obtain ⟨⟨_, _, _⟩, hg, -⟩ := bind_ok.1 hp
    obtain ⟨⟨_, _, _⟩, hg'⟩ := deadlineGoalT_ok_nil _ _ _ _ _ inp hn _ ⟨_, hg⟩
    simp only [hsrt, hg', bind, Except.bind]
    exact ⟨_, rfl⟩
  · have he' : ∀ fo, a.t.out.finish? = some fo → fo.events ≠ [] := by
      intro fo hfo hnil
      exact hn fun fo' hfo' => by rw [hfo] at hfo'; cases hfo'; exact hnil
    obtain ⟨p, hp⟩ := h
    obtain ⟨p', hp', -⟩ := fwd_ok_of (fwd_deadlineQuestions deadline dc inp he he') hp
    exact ⟨p', hp'⟩

theorem stepStub_events (rep : Encoded (FinishOut L v lf)) :
    ∀ live fin now fresh pending o, ((stepStub L v rep).finish live fin now fresh pending o).out.events ≠ [] := by
  intro _ _ _ _ _ _
  simp [stepStub]

theorem kindGapsWith_stub {inp : SymInput L v lf senv.nT}
    (h : kindGapsWith L P v senv coded (stepStub L v (finishRep L P v senv)) inp = []) :
    kindGaps L P v senv coded inp = [] := by
  unfold kindGapsWith at h
  split at h
  · cases h
  · rename_i a' ha'
    obtain ⟨a, ha, -⟩ := fwd_ok_of (stepAskWith_fwd _ (stepParts L P v senv) inp) ha'
    have hev : ∀ fo, a'.t.out.finish? = some fo → fo.events ≠ [] := by
      rw [← stepAskWith_t ha']
      exact encodeStepWith_finish (Q := fun fo => fo.events ≠ []) (stepStub_events _) _ inp
    unfold kindGaps kindGapsWith
    rw [ha]
    simp only
    split
    · rename_i hat
      simp only [hat, ite_true, List.filterMap_eq_nil_iff] at h ⊢
      intro ⟨d, dc⟩ hd
      have hd' := h ⟨d, dc⟩ hd
      cases hq : deadlineQuestions L senv d dc inp a' with
      | error => rw [hq] at hd'; cases hd'
      | ok q =>
        obtain ⟨q', hq'⟩ := deadlineQuestions_ok d dc inp hev ⟨q, hq⟩
        rw [hq']
    · rfl

theorem kindGapsFast_eq (inp : SymInput L v lf senv.nT) :
    kindGapsFast L P v senv coded (stepStub L v (finishRep L P v senv)) inp =
      kindGaps L P v senv coded inp := by
  have hpl := stepAskWith_fwd (coded := coded) (stepStub L v (finishRep L P v senv)) (stepParts L P v senv) inp
  unfold kindGapsFast
  split
  · rename_i h
    exact (kindGapsWith_stub h).symm
  · rename_i i r h
    unfold kindGapsWith at h
    split at h
    · rename_i r' hr'
      simp only [List.cons.injEq, Prod.mk.injEq, GapAt.step.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hr'] at hpl
      unfold kindGaps kindGapsWith
      rw [hpl]
    · exfalso
      split at h
      · have hm : (GapAt.step i, r) ∈ senv.code.deadlines.toSigma.filterMap _ := h ▸ List.mem_singleton_self _
        obtain ⟨⟨d, dc⟩, -, hq⟩ := List.mem_filterMap.1 hm
        dsimp only at hq
        split at hq <;> simp at hq
      · cases h
  · rfl

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {coded : StateCoded L lf}
  {steps : Nat}

theorem mapM_need_ok {α : Type} {w : Ty → EncodeGap} {f : Ty → Option α} :
    (tys : List Ty) → (∀ t ∈ tys, (f t).isSome) → ∃ xs, tys.mapM (fun t => need (w t) (f t)) = .ok xs
  | [], _ => ⟨[], rfl⟩
  | t :: tys, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h t List.mem_cons_self)
    obtain ⟨xs, hxs⟩ := mapM_need_ok (w := w) tys fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨x :: xs, ?_⟩
    rw [List.mapM_cons, hxs, hx]
    rfl

/-- Under `runFree`, search's run has no gap: its constants are the selector and the input kinds' terms, whose sorts
`runFree` checks. -/
theorem runGaps_free (hr : runFree L P v senv = true) : runGaps L P v senv steps = [] := by
  simp only [runFree, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨hi, hr⟩ := hr
  have hs := unrollSteps_tys_all (senv := senv) (Q := fun t => (L.sort? t).isSome = true) hi
    (fun _ p hp c t ht => by
      obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hp
      rw [SymInput.tys_same (PickKind.inputs_same hf c 0)] at ht
      exact hr k hk f (PickKind.inputs_mono hf) t ht)
    (List.replicate steps none) senv.init.1 [] 0 0
  obtain ⟨vars, hvars⟩ := mapM_need_ok (w := lacks T) _ hs
  unfold runGaps unrollBase
  simp only [extendBase, initBase, List.flatMap_nil, List.length_nil]
  rw [hvars]
  rfl

/-- `gaps` is `gapsFast`: the stand-ins find the same gaps (`kindGapsFast_eq`), and search's run has none where
`gapsFast` leaves it out (`runGaps_free`). -/
theorem gapsFast_eq : gapsFast L P v senv coded steps = gaps L P v senv coded steps := by
  have hk : (stepInputs (L := L) v lf senv.nT (stateWidth v)).flatMap
      (kindGapsFast L P v senv coded (stepStub L v (finishRep L P v senv))) =
      (stepInputs (L := L) v lf senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded) :=
    congrArg (fun g => List.flatMap g _) (funext kindGapsFast_eq)
  unfold gapsFast gaps
  dsimp only
  rw [hk]
  split
  · rename_i h
    rw [runGaps_free h]
  · rfl

end

end Tazuna.Smt
