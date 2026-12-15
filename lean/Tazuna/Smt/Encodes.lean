import Tazuna.Smt.Boundary
import Tazuna.Smt.DeadlineStepThm
import Tazuna.Smt.Cube

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

/-- Where an encoding that prove or search builds has no terms: an input kind's step, a deadline's questions at an
input kind, or search's run of the scope's steps (at an input kind, or from the
initial state). -/
inductive GapAt (L : Layout) (v : ServiceV T) (n : Nat) where
  | step (inp : SymInput L v (shapes v) n)
  | deadline (deadline : String) (inp : SymInput L v (shapes v) n)
  | run (inp : Option (SymInput L v (shapes v) n))

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (senv : ServiceEnv L P v (shapes v)) (coded : StateCoded L v)
  (steps : Nat)

/-- Every encoding of the service that prove and search build has terms: each input kind's step (prove's questions,
and search's dead kinds), each deadline's questions at each kind prove asks, and search's run of `steps` steps, which holds every shorter run (`Encodes.runAt`) and every cube of
one (`extendBase_gaps`, `breakAfter_gaps`). -/
structure Encodes : Prop where
  asks : ∀ inp ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L P v senv coded inp = .ok a
  deadlines : ∀ deadline ∈ v.deadlines, ∀ inp ∈ proveInputs (L := L) v (shapes v) senv.nT (stateWidth v), ∀ a,
    stepAsk L P v senv coded inp = .ok a → ∃ p, deadlineQuestions L senv deadline inp a = .ok p
  run : ∃ B, unrollBase L P v senv (List.replicate steps none) = .ok B ∧ B.gaps = []

/-- `kindGaps` with the step's parts `parts` (`stepAskWith`). -/
def kindGapsWith (parts : StepParts L v) (inp : SymInput L v (shapes v) senv.nT) :
    List (GapAt L v senv.nT × EncodeGap) :=
  match stepAskWith L P v senv parts coded inp with
  | .error r => [(.step inp, r)]
  | .ok a =>
    if inp.atFirst then
      v.deadlines.filterMap fun deadline => match deadlineQuestions L senv deadline inp a with
        | .error r => some (.deadline deadline.name inp, r)
        | .ok _ => none
    else []

def kindGaps (inp : SymInput L v (shapes v) senv.nT) : List (GapAt L v senv.nT × EncodeGap) :=
  kindGapsWith L P v senv coded (stepParts L P v senv) inp

/-- The service's second half at stand-in terms: whether it has terms does not depend on them
(`finishLike_encodeFinish`). -/
def finishRep : Except EncodeGap (Encoded (FinishOut L v (shapes v))) := do
  let fin ← ServiceCode.of L v
  let S : SymState L v (shapes v) := SymState.vars (L := L) 0
  (stepParts L P v senv).finish none fin S.now S.fresh S.pending ⟨S.data, S.machines, S.nextId, [], [], .int 0, []⟩

/-- The service's events at stand-in terms, one event: whether they have terms depends neither on the terms nor on how
many events there are, once there is one (`encodeEvents_ok_one`). -/
def eventsRep : Except EncodeGap (EventsOut L v (shapes v) × Term .bool) := do
  let fin ← ServiceCode.of L v
  let S : SymState L v (shapes v) := SymState.vars (L := L) 0
  (stepParts L P v senv).events fin S.now [(tt, .var 0, ())] S.data S.machines S.nextId (.int 0)

/-- Parts that return `events` for any non-empty events (`encodeEvents_ok_one`), and `rep` with one event for its events
as the second half, so that a deadline's questions read their codes on one event (`fwd_deadlineQuestions`). -/
def stepStub (events : Except EncodeGap (EventsOut L v (shapes v) × Term .bool))
    (rep : Except EncodeGap (Encoded (FinishOut L v (shapes v)))) : StepParts L v :=
  ⟨fun _ _ S data xs n q => if S.isEmpty then pure (⟨data, xs, n, [], [], q, []⟩, tt) else events,
    fun _ _ _ _ _ _ => rep.map fun r => ⟨{ r.out with events := [(tt, .var 0, ())] }, r.cond⟩⟩

def runGaps : List (GapAt L v senv.nT × EncodeGap) :=
  match unrollBase L P v senv (List.replicate steps none) with
  | .error r => [(.run none, r)]
  | .ok B => B.gaps.map fun (inp, r) => (.run (some inp), r)

/-- The encodings of `Encodes` that have no terms, each with where it is: none exactly where `Encodes` holds
(`encodes_of_gaps`). -/
def gaps : List (GapAt L v senv.nT × EncodeGap) :=
  (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded) ++
    runGaps L P v senv steps

/-- Whether search's run of the service adds no gap to its input kinds' steps (`runGaps_repeat`): a run's step encodes
an input kind's step as that kind's question does, from another state with its terms at other constants, which leaves
its gap as it is (`encodeStep_like`), so the run adds a gap only at the initial state, the selector's sort, each kind's
input checks and sorts, and the steps of queries, which ask no question. -/
def runFree : Bool :=
  (initState L v).isSome && (L.sort? .int).isSome && (PickKind.all v).all fun k =>
    (k.inputs (L := L) (shapes v) senv.nT true).all fun f =>
      ((f 0).validT L (.int 0)).isOk && ((f 0).wf L).isSome && (f 0).tys.all (L.sort? · |>.isSome) &&
        (k.writes || (encodeStep L P v senv (SymState.vars 0) (f 0)).isOk)

/-- `kindGaps` from the step's stand-in `stub` (`stepStub`): the stand-in's gap of the step itself is the step's
(`stepAskWith_fwd`), and none is none (`kindGapsWith_stub`); a deadline's gap is computed as `kindGaps` computes it,
since the step's own events may be empty where the stand-in has one (`kindGapsFast_eq`). -/
def kindGapsFast (stub : StepParts L v) (inp : SymInput L v (shapes v) senv.nT) : List (GapAt L v senv.nT × EncodeGap) :=
  match kindGapsWith L P v senv coded stub inp with
  | [] => []
  | [(.step _, r)] => [(.step inp, r)]
  | _ => kindGaps L P v senv coded inp

/-- `gaps`, each input kind's step from its stand-in (`kindGapsFast`), and without search's run where `runFree` shows
its gaps repeat the steps' (`gapsFast_covers`). -/
def gapsFast : List (GapAt L v senv.nT × EncodeGap) :=
  let stub := stepStub L v (eventsRep L P v senv) (finishRep L P v senv)
  (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGapsFast L P v senv coded stub) ++
    if runFree L P v senv then [] else runGaps L P v senv steps

theorem encodes_of_gaps (h : gaps L P v senv coded steps = []) : Encodes L P v senv coded steps := by
  simp only [gaps, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨hk, hr⟩ := h
  refine ⟨fun inp hinp => ?_, fun deadline hdeadline inp hinp a ha => ?_, ?_⟩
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
    have := this deadline hdeadline
    split at this
    · cases this
    · exact ⟨_, by assumption⟩
  · unfold runGaps at hr
    split at hr
    · cases hr
    · exact ⟨_, by assumption, List.map_eq_nil_iff.1 hr⟩

end

def okOf {ε α : Type} (x : Except ε α) (h : ∃ a, x = .ok a) : {a // x = .ok a} :=
  match x, h with
  | .ok a, _ => ⟨a, rfl⟩
  | .error _, h => absurd h (by rintro ⟨_, ⟨⟩⟩)

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {senv : ServiceEnv L P v (shapes v)} {coded : StateCoded L v}
  {steps : Nat}

theorem unrollBase_prefix {fs1 fs2 : List (Option (PickKind v))} {B : UnrollBase L v senv.nT}
    (h : unrollBase L P v senv (fs1 ++ fs2) = .ok B) (hg : B.gaps = []) :
    ∃ B1, unrollBase L P v senv fs1 = .ok B1 ∧ B1.gaps = [] := by
  simp only [unrollBase] at h ⊢
  obtain ⟨B0, h0, h⟩ := bind_ok.1 h
  rw [h0]
  simp only [bind, Except.bind]
  simp only [extendBase] at h ⊢
  obtain ⟨vars, hvars, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [unrollSteps_append, UnrollPart.append, List.mapM_append] at hvars
  simp only [List.append_eq_nil_iff] at hg
  rw [unrollSteps_append] at hg
  simp only [UnrollPart.append, List.append_eq_nil_iff] at hg
  generalize e : (unrollSteps L P v senv B0.last (B0.steps.flatMap (·.shows)) B0.steps.length B0.tys.length fs1).tys.mapM
    (fun ty => need (lacks ty) (L.sort? ty)) = r at hvars
  cases r with
  | error _ => cases hvars
  | ok vs =>
    refine ⟨_, rfl, ?_⟩
    simp only [hg.1, hg.2.1, List.append_nil]

theorem Encodes.runAt (h : Encodes L P v senv coded steps) {d : Nat} (hd : d ≤ steps) :
    ∃ B, unrollBase L P v senv (List.replicate d none) = .ok B ∧ B.gaps = [] := by
  obtain ⟨B, hB, hg⟩ := h.run
  rw [show steps = d + (steps - d) by omega, ← List.replicate_append_replicate] at hB
  exact unrollBase_prefix hB hg

theorem Encodes.gaps_at (h : Encodes L P v senv coded steps) {d : Nat} (hd : d ≤ steps) {B : UnrollBase L v senv.nT}
    (hB : unrollBase L P v senv (List.replicate d none) = .ok B) : B.gaps = [] := by
  obtain ⟨B', hB', hg⟩ := h.runAt hd
  rw [hB] at hB'
  cases hB'
  exact hg

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {senv : ServiceEnv L P v (shapes v)} {coded : StateCoded L v}

theorem StepOut.finish?_isSome {shs : List (PendingShape T v.event)} {k : StepKind} (o o' : StepOut L v shs k) :
    o.finish?.isSome = o'.finish?.isSome := by
  cases o <;> cases o' <;> rfl

/-- What every second half of `parts` returns holds of the second half a step's out holds. -/
theorem encodeStepWith_finish {parts : StepParts L v} {Q : FinishOut L v (shapes v) → Prop}
    (hQ : ∀ live fin now fresh pending o r, parts.finish live fin now fresh pending o = .ok r → Q r.out)
    {S : SymState L v (shapes v)} {inp : SymInput L v (shapes v) senv.nT} {t : EncodedStep L v inp.stepKind}
    (h : encodeStepWith L P v senv parts S inp = .ok t) : ∀ fo, t.out.finish? = some fo → Q fo := by
  unfold encodeStepWith at h
  obtain ⟨fin, -, h⟩ := bind_ok.1 h
  intro fo hfo
  cases inp with
  | command i caller payload =>
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨⟨o, c⟩, ho, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    cases hfo
    unfold encodeCommandWith at ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨⟨fo, cf⟩, hr, ho⟩ := bind_ok.1 ho
    cases pure_ok.1 ho
    exact hQ _ _ _ _ _ _ _ hr
  | query i caller payload =>
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    cases hfo
  | response k j to value =>
    obtain ⟨⟨o, c⟩, ho, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    cases hfo
    unfold encodeResponseWith at ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨⟨fo, cf⟩, hr, ho⟩ := bind_ok.1 ho
    cases pure_ok.1 ho
    exact hQ _ _ _ _ _ _ _ hr
  | unmatched => cases pure_ok.1 h; cases hfo
  | event i value =>
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨⟨o, c⟩, ho, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    cases hfo
    unfold encodeEventWith at ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨⟨fo, cf⟩, hr, ho⟩ := bind_ok.1 ho
    cases pure_ok.1 ho
    exact hQ _ _ _ _ _ _ _ hr
  | clock advance =>
    obtain ⟨⟨o, c⟩, ho, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    cases hfo
    unfold encodeClockWith at ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨⟨fo, cf⟩, hr, ho⟩ := bind_ok.1 ho
    cases pure_ok.1 ho
    exact hQ _ _ _ _ _ _ _ hr
  | timer j key =>
    obtain ⟨⟨o, c⟩, ho, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    cases hfo
    unfold encodeClockWith at ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨_, -, ho⟩ := bind_ok.1 ho
    obtain ⟨⟨fo, cf⟩, hr, ho⟩ := bind_ok.1 ho
    cases pure_ok.1 ho
    exact hQ _ _ _ _ _ _ _ hr

theorem stepAskWith_t {parts : StepParts L v} {inp : SymInput L v (shapes v) senv.nT} {a : StepAsk L v inp.stepKind}
    (h : stepAskWith L P v senv parts coded inp = .ok a) :
    encodeStepWith L P v senv parts (SymState.vars 0) inp = .ok a.t := by
  unfold stepAskWith at h
  obtain ⟨t, ht, h⟩ := bind_ok.1 h
  repeat (obtain ⟨_, -, h⟩ := bind_ok.1 h)
  cases pure_ok.1 h
  exact ht

theorem stepAskWith_fwd {parts parts' : StepParts L v} (hpl : PartsLike parts parts')
    (inp : SymInput L v (shapes v) senv.nT) :
    Fwd (fun _ _ => True) (stepAskWith L P v senv parts coded inp) (stepAskWith L P v senv parts' coded inp) := by
  unfold stepAskWith
  have hx : Fwd (fun (t t' : EncodedStep L v inp.stepKind) => t.service = t'.service)
      (encodeStepWith L P v senv parts (SymState.vars 0) inp)
      (encodeStepWith L P v senv parts' (SymState.vars 0) inp) := by
    cases h1 : encodeStepWith L P v senv parts (SymState.vars 0) inp with
    | error =>
      have h := encodeStepWith_like P senv hpl (S := SymState.vars 0) (S' := SymState.vars 0) (SymInput.same_refl inp)
      rw [h1] at h
      exact h
    | ok t =>
      obtain ⟨t', h2, -⟩ := fwd_ok_of (encodeStepWith_like P senv hpl (SymInput.same_refl inp)) h1
      exact ⟨t', h2, Except.ok.inj ((encodeStepWith_service h1).symm.trans (encodeStepWith_service h2))⟩
  refine fwd_bind hx fun t t' hs => ?_
  rw [hs]
  exact fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_bind_same fun ⟨_, _⟩ => fwd_bind_same fun ⟨_, _⟩ =>
    fwd_bind_same fun _ => fwd_ok trivial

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

theorem fwd_kindHitsT {shs : List (PendingShape T v.event)} {k : StepKind}
    {p q : Term (L.sort v.event) → Except EncodeGap (Term .bool × Term .bool)}
    (hp : ∀ x y, Fwd (fun _ _ => True) (p x) (q y)) {out out' : StepOut L v shs k}
    (he : ∀ fo, out'.finish? = some fo → fo.events ≠ []) (he' : ∀ fo, out.finish? = some fo → fo.events ≠ []) :
    Fwd (fun _ _ => True) (kindHitsT p out') (kindHitsT q out) := by
  unfold kindHitsT
  have hk := StepOut.finish?_isSome out' out
  cases h' : out'.finish? <;> cases h : out.finish? <;>
    simp only [h, h', Option.isSome_none, Option.isSome_some, reduceCtorEq] at hk
  · exact fwd_ok trivial
  · exact fwd_bind (fwd_slotHitsT hp _ _ (he _ h') (he' _ h)) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_predT {e : Ty} (he : e.termCoded = true) {f : Code L (Ty.fn [e] Ty.bool)} (hf : Like _ f f)
    (x y : Term (L.sort e)) : Fwd (fun _ _ => True) (predT he f x) (predT he f y) := by
  unfold predT
  exact fwd_bind (hf _ _ ⟨like_ofSorted, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_pred2T {e : Ty} (he : e.termCoded = true) {f : Code L (Ty.fn [e, e] Ty.bool)} (hf : Like _ f f)
    (tr tr' x y : Term (L.sort e)) : Fwd (fun _ _ => True) (pred2T he f tr x) (pred2T he f tr' y) := by
  unfold pred2T
  exact fwd_bind (hf _ _ ⟨like_ofSorted, like_ofSorted, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_deadlineT (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    {fd : Code L (Ty.fn [v.data, v.event] (Ty.option (.point .ms)))} (hfd : Like _ fd fd)
    (data data' : Term (L.sort v.data)) (tr tr' : Term (L.sort v.event)) :
    Fwd (fun _ _ => True) (deadlineT L tys O fd data tr) (deadlineT L tys O fd data' tr') := by
  unfold deadlineT
  exact fwd_bind (hfd _ _ ⟨like_ofSorted, like_ofSorted, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial

theorem fwd_deadlineGoalT {fa : Code L (Ty.fn [v.event] Ty.bool)} {fq : Code L (Ty.fn [v.event, v.event] Ty.bool)}
    {fd : Code L (Ty.fn [v.data, v.event] (Ty.option (.point .ms)))} (hfa : Like _ fa fa) (hfq : Like _ fq fq)
    (hfd : Like _ fd fd) (within : Int) (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    {shs : List (PendingShape T v.event)} {n : Nat} (S : SymState L v (shapes v)) (inp : SymInput L v shs n)
    {out out' : StepOut L v shs inp.stepKind} (he : ∀ fo, out'.finish? = some fo → fo.events ≠ [])
    (he' : ∀ fo, out.finish? = some fo → fo.events ≠ []) (tr : Term (L.sort v.event)) :
    Fwd (fun _ _ => True) (deadlineGoalT L fa fq fd within tys O S inp out' tr)
      (deadlineGoalT L fa fq fd within tys O S inp out tr) := by
  have hlate : ∀ data data' now now' x y, Fwd (fun _ _ => True)
      (lateOpenAt L fa fq fd within tys O out' data' now' x) (lateOpenAt L fa fq fd within tys O out data now y) := by
    intro data data' now now' x y
    unfold lateOpenAt
    exact fwd_bind (fwd_predT _ hfa x y) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind (fwd_kindHitsT (fwd_pred2T _ hfq x y) he he') fun ⟨_, _⟩ ⟨_, _⟩ _ =>
        fwd_bind (fwd_deadlineT tys O hfd _ _ x y) fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ => fwd_ok trivial
  unfold deadlineGoalT
  have hk := StepOut.finish?_isSome out' out
  cases h' : out'.finish? <;> cases h : out.finish? <;>
    simp only [h, h', Option.isSome_none, Option.isSome_some, reduceCtorEq] at hk
  · exact fwd_ok trivial
  · refine fwd_bind (fwd_kindHitsT (hlate _ _ _ _) he he') fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (fwd_deadlineT tys O hfd _ _ _ _) fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ => ?_
    refine fwd_bind (fwd_kindHitsT (fwd_pred2T _ hfq tr tr) he he') fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    exact fwd_bind (fwd_deadlineT tys O hfd _ _ _ _) fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ => fwd_ok trivial

/-- A deadline's questions at two asks of a step whose events are not empty have terms, or the same gap, at both: they
read the deadline's codes on the step's events, and the codes have terms on every event or none. -/
theorem fwd_deadlineQuestions {n : Nat} (deadline : DeadlineV T Nat v.data v.event) (inp : SymInput L v (shapes v) n)
    {a a' : StepAsk L v inp.stepKind} (he : ∀ fo, a'.t.out.finish? = some fo → fo.events ≠ [])
    (he' : ∀ fo, a.t.out.finish? = some fo → fo.events ≠ []) :
    Fwd (fun _ _ => True) (deadlineQuestions L senv deadline inp a') (deadlineQuestions L senv deadline inp a) := by
  unfold deadlineQuestions
  refine fwd_bind_eq fun ⟨fa, _⟩ hfa => ?_
  refine fwd_bind_eq fun ⟨fq, _⟩ hfq => ?_
  refine fwd_bind_eq fun ⟨fd, _⟩ hfd => ?_
  refine fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_bind_same fun _ => ?_
  refine fwd_bind (fwd_deadlineGoalT (closure_self _ hfa) (closure_self _ hfq) (closure_self _ hfd) _ _ _ _ _ he he' _)
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ _ => ?_
  exact fwd_bind_same fun _ => fwd_ok trivial

theorem kindHitsT_nil {shs : List (PendingShape T v.event)} {k : StepKind}
    (pred : Term (L.sort v.event) → Except EncodeGap (Term .bool × Term .bool)) {out : StepOut L v shs k}
    (hn : ∀ fo, out.finish? = some fo → fo.events = []) : ∃ r, kindHitsT pred out = .ok r := by
  unfold kindHitsT
  cases hf : out.finish? with
  | none => exact ⟨_, rfl⟩
  | some fo => simp only [hn fo hf, slotHitsT]; exact ⟨_, rfl⟩

theorem deadlineGoalT_ok_nil {fa : Code L (Ty.fn [v.event] Ty.bool)} {fq : Code L (Ty.fn [v.event, v.event] Ty.bool)}
    {fd : Code L (Ty.fn [v.data, v.event] (Ty.option (.point .ms)))} (hfd : Like _ fd fd) (within : Int)
    (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {shs : List (PendingShape T v.event)} {n : Nat}
    (S : SymState L v (shapes v)) (inp : SymInput L v shs n) {out out' : StepOut L v shs inp.stepKind}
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
    obtain ⟨⟨_, _, _⟩, h3, -⟩ := fwd_ok_of (fwd_deadlineT tys O hfd _ ‹FinishOut L v shs›.settle.terms.done.data tr tr) h2
    simp only [k1, h1, k2, h3, bind, Except.bind]
    exact ⟨_, rfl⟩

/-- A deadline's questions have terms at a step's ask wherever they have them at another ask of the step whose events
are not empty; where the first ask's events are empty, the codes read on them are read on none. -/
theorem deadlineQuestions_ok {n : Nat} (deadline : DeadlineV T Nat v.data v.event) (inp : SymInput L v (shapes v) n)
    {a a' : StepAsk L v inp.stepKind} (he : ∀ fo, a'.t.out.finish? = some fo → fo.events ≠ [])
    (h : ∃ p, deadlineQuestions L senv deadline inp a' = .ok p) : ∃ p, deadlineQuestions L senv deadline inp a = .ok p := by
  by_cases hn : ∀ fo, a.t.out.finish? = some fo → fo.events = []
  · obtain ⟨p, hp⟩ := h
    unfold deadlineQuestions at hp ⊢
    obtain ⟨⟨fa, ca⟩, hfa, hp⟩ := bind_ok.1 hp
    obtain ⟨⟨fq, cq⟩, hfq, hp⟩ := bind_ok.1 hp
    obtain ⟨⟨fd, cd⟩, hfd, hp⟩ := bind_ok.1 hp
    obtain ⟨twf, htwf, hp⟩ := bind_ok.1 hp
    obtain ⟨srt, hsrt, hp⟩ := bind_ok.1 hp
    obtain ⟨tm, htm, hp⟩ := bind_ok.1 hp
    obtain ⟨⟨_, _, _⟩, hg, hp⟩ := bind_ok.1 hp
    obtain ⟨fits, hfits, -⟩ := bind_ok.1 hp
    obtain ⟨⟨_, _, _⟩, hg'⟩ := deadlineGoalT_ok_nil (closure_self _ hfd) _ _ _ _ inp hn _ ⟨_, hg⟩
    simp only [hfa, hfq, hfd, htwf, hsrt, htm, hg', hfits, bind, Except.bind]
    exact ⟨_, rfl⟩
  · have he' : ∀ fo, a.t.out.finish? = some fo → fo.events ≠ [] := by
      intro fo hfo hnil
      exact hn fun fo' hfo' => by rw [hfo] at hfo'; cases hfo'; exact hnil
    obtain ⟨p, hp⟩ := h
    obtain ⟨p', hp', -⟩ := fwd_ok_of (fwd_deadlineQuestions deadline inp he he') hp
    exact ⟨p', hp'⟩

/-- The events of one slot with the gap `e` have it with more slots after the first. -/
theorem encodeEvents_cons_error (shs : List (PendingShape T v.event)) (senv : ServiceEnv L P v shs)
    (apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)) (now : Term .int) (s : Slot [L.sort v.event])
    (S : List (Slot [L.sort v.event])) (data : Term (L.sort v.data))
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (n q : Term .int) {e : EncodeGap}
    (h : encodeEvents L v shs senv apply now [s] data xs n q = .error e) :
    encodeEvents L v shs senv apply now (s :: S) data xs n q = .error e := by
  obtain ⟨f, y, ⟨⟩⟩ := s
  simp only [encodeEvents, bind, Except.bind, pure, Except.pure] at h ⊢
  repeat' split at h
  all_goals simp_all

theorem fwd_encodeEvents_cons (shs : List (PendingShape T v.event)) (senv : ServiceEnv L P v shs)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply) (now now' : Term .int)
    (s s' : Slot [L.sort v.event]) (S : List (Slot [L.sort v.event]))
    (hS : ∀ data xs n q, ∃ r, encodeEvents L v shs senv apply now' S data xs n q = .ok r)
    (data data' : Term (L.sort v.data)) (xs xs' : PerMachine (fun m => Term (L.sort m.table)) v.machines)
    (n n' q q' : Term .int) :
    Fwd (fun _ _ => True) (encodeEvents L v shs senv apply now [s] data xs n q)
      (encodeEvents L v shs senv apply now' (s' :: S) data' xs' n' q') := by
  obtain ⟨f, y, ⟨⟩⟩ := s
  obtain ⟨f', y', ⟨⟩⟩ := s'
  simp only [encodeEvents, applyContextT]
  refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => ?_
  refine fwd_bind (happ _ _ ⟨trivial, like_ofSorted, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeMachines _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeStarts _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ => ?_
  refine fwd_bind (fwd_encodeReactions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ _ => ?_
  obtain ⟨r, hr⟩ := hS _ _ _ _
  rw [hr]
  exact fwd_ok trivial

/-- The events of a step have terms for any events, as many as they are, wherever they have them for one. -/
theorem encodeEvents_ok_one (shs : List (PendingShape T v.event)) (senv : ServiceEnv L P v shs)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : Like _ apply apply) {now : Term .int}
    {x : Slot [L.sort v.event]} {data : Term (L.sort v.data)} {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines}
    {n q : Term .int} (h : ∃ r, encodeEvents L v shs senv apply now [x] data xs n q = .ok r) (now' : Term .int) :
    (S : List (Slot [L.sort v.event])) → ∀ data' xs' n' q', ∃ r, encodeEvents L v shs senv apply now' S data' xs' n' q' = .ok r
  | [], _, _, _, _ => ⟨_, rfl⟩
  | s :: S, data', xs', n', q' => by
    obtain ⟨r, hr⟩ := h
    obtain ⟨r', hr', -⟩ := fwd_ok_of (fwd_encodeEvents_cons shs senv happ now now' x s S
      (encodeEvents_ok_one shs senv happ ⟨r, hr⟩ now' S) data data' xs xs' n n' q q') hr
    exact ⟨r', hr'⟩

theorem stepStub_like : PartsLike (stepStub L v (eventsRep L P v senv) (finishRep L P v senv)) (stepParts L P v senv) := by
  intro fin hfin
  refine ⟨fun now now' S S' hl data data' xs xs' n n' q q' => ?_, ?_⟩
  · simp only [stepStub]
    cases S with
    | nil =>
      cases S' with
      | nil => exact fwd_ok trivial
      | cons => simp at hl
    | cons s S =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      cases he : eventsRep L P v senv with
      | error =>
        simp only [eventsRep, hfin, bind, Except.bind] at he
        cases S' with
        | nil => simp at hl
        | cons s' S' =>
          exact encodeEvents_cons_error _ _ _ _ _ _ _ _ _ _
            (fwd_error (fwd_encodeEvents (shapes v) senv (serviceCode_like hfin).1 _ now' [(tt, .var 0, ())] [s'] rfl _ data' _ xs' _ n' _ q')
              he)
      | ok r =>
        simp only [eventsRep] at he
        obtain ⟨fin0, hfin0, he⟩ := bind_ok.1 he
        rw [hfin] at hfin0
        cases hfin0
        obtain ⟨r', hr'⟩ := encodeEvents_ok_one (shapes v) senv (serviceCode_like hfin).1 ⟨_, he⟩ now' S' data' xs' n' q'
        exact ⟨r', hr', trivial⟩
  intro live live' now now' fresh fresh' pending pending' o o'
  simp only [stepStub]
  cases hr : finishRep L P v senv with
  | error =>
    simp only [finishRep, hfin, bind, Except.bind] at hr
    exact fwd_error (finishLike_encodeFinish P none live' _ senv (serviceCode_like hfin) _ _ _ _ _ _ _ _) hr
  | ok r =>
    simp only [finishRep] at hr
    obtain ⟨fin0, hfin0, hr⟩ := bind_ok.1 hr
    rw [hfin] at hfin0
    cases hfin0
    obtain ⟨b, hb, -⟩ := fwd_ok_of (finishLike_encodeFinish P none live' _ senv (serviceCode_like hfin) _ _ _ _ _ _ _ _) hr
    exact ⟨b, hb, trivial⟩

theorem stepStub_events (events : Except EncodeGap (EventsOut L v (shapes v) × Term .bool))
    (rep : Except EncodeGap (Encoded (FinishOut L v (shapes v)))) :
    ∀ live fin now fresh pending o r, (stepStub L v events rep).finish live fin now fresh pending o = .ok r →
      r.out.events ≠ [] := by
  intro _ _ _ _ _ _ r h
  simp only [stepStub] at h
  cases rep with
  | error => cases h
  | ok r0 => cases h; simp

theorem kindGapsWith_stub {inp : SymInput L v (shapes v) senv.nT}
    (h : kindGapsWith L P v senv coded (stepStub L v (eventsRep L P v senv) (finishRep L P v senv)) inp = []) :
    kindGaps L P v senv coded inp = [] := by
  unfold kindGapsWith at h
  split at h
  · cases h
  · rename_i a' ha'
    obtain ⟨a, ha, -⟩ := fwd_ok_of (stepAskWith_fwd stepStub_like inp) ha'
    have hev := encodeStepWith_finish (Q := fun fo => fo.events ≠ []) (stepStub_events _ _) (stepAskWith_t ha')
    unfold kindGaps kindGapsWith
    rw [ha]
    simp only
    split
    · rename_i hat
      simp only [hat, ite_true, List.filterMap_eq_nil_iff] at h ⊢
      intro d hd
      have hd' := h d hd
      cases hq : deadlineQuestions L senv d inp a' with
      | error => rw [hq] at hd'; cases hd'
      | ok q =>
        obtain ⟨q', hq'⟩ := deadlineQuestions_ok d inp hev ⟨q, hq⟩
        rw [hq']
    · rfl

theorem kindGapsFast_eq (inp : SymInput L v (shapes v) senv.nT) :
    kindGapsFast L P v senv coded (stepStub L v (eventsRep L P v senv) (finishRep L P v senv)) inp =
      kindGaps L P v senv coded inp := by
  have hpl := stepAskWith_fwd (coded := coded) (stepStub_like (P := P) (senv := senv)) inp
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
      · have hm : (GapAt.step i, r) ∈ v.deadlines.filterMap _ := h ▸ List.mem_singleton_self _
        obtain ⟨d, -, hq⟩ := List.mem_filterMap.1 hm
        split at hq <;> cases hq
      · cases h
  · rfl

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {senv : ServiceEnv L P v (shapes v)} {coded : StateCoded L v}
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

/-- Every input kind's step of a run, from any state with its terms at any constants, has terms or a gap that `Q`
holds of. -/
private abbrev KindsIn (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (senv : ServiceEnv L P v (shapes v))
    (Q : EncodeGap → Prop) : Prop :=
  ∀ k ∈ PickKind.all v, ∀ f ∈ k.inputs (L := L) (shapes v) senv.nT true, ∀ b S, ∀ goal shown sel,
    (∀ x, unrollKind L P v senv goal S shown sel (f b) = .error x → Q x.2) ∧ ∀ t ∈ (f b).tys, (L.sort? t).isSome

theorem unrollOne_in {Q : EncodeGap → Prop} (hk : KindsIn L P v senv Q) (hi : (L.sort? .int).isSome)
    {goal : StepGoal L v senv.nT} (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id)))
    (i b : Nat) (p : Option (PickKind v)) :
    (∀ x ∈ (unrollOne L P v senv goal S shown i b p).gaps, Q x.2) ∧
      ∀ t ∈ (unrollOne L P v senv goal S shown i b p).tys, (L.sort? t).isSome := by
  have mem : ∀ inp ∈ (placeKinds (unrollKinds (L := L) v (shapes v) senv.nT (i != 0)) (b + 1)).1,
      ∃ k ∈ PickKind.all v, ∃ f ∈ k.inputs (L := L) (shapes v) senv.nT true, ∃ b', inp = f b' := by
    intro inp hinp
    obtain ⟨q, hq, b', rfl⟩ := mem_placeKinds _ _ inp hinp
    obtain ⟨k, hk, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
    exact ⟨k, hk, f, PickKind.inputs_mono hf, b', rfl⟩
  refine ⟨fun x hx => ?_, fun t ht => ?_⟩
  · simp only [unrollOne] at hx
    obtain ⟨r, hr, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨inp, hinp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨k, hkm, f, hf, b', rfl⟩ := mem inp (List.mem_filter.1 hinp).1
    split at hx
    · rename_i he
      cases hx
      exact (hk k hkm f hf b' S goal shown (.var b)).1 _ he
    · cases hx
  · simp only [unrollOne, List.mem_append, List.mem_singleton, List.mem_flatMap] at ht
    rcases ht with rfl | ⟨inp, hinp, ht⟩
    · exact hi
    · obtain ⟨k, hkm, f, hf, b', rfl⟩ := mem inp hinp
      exact (hk k hkm f hf b' S .taken [] (.var 0)).2 t ht

theorem unrollSteps_in {Q : EncodeGap → Prop} (hk : KindsIn L P v senv Q) (hi : (L.sort? .int).isSome) :
    (fs : List (Option (PickKind v))) → (S : SymState L v (shapes v)) → (shown : List (Term .bool × Term (L.sort .id))) →
    (i b : Nat) → (∀ x ∈ (unrollSteps L P v senv S shown i b fs).gaps, Q x.2) ∧
      ∀ t ∈ (unrollSteps L P v senv S shown i b fs).tys, (L.sort? t).isSome
  | [], _, _, _, _ => ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩
  | p :: fs, S, shown, i, b => by
    have h1 := unrollOne_in hk hi (goal := .taken) S shown i b p
    have h2 := unrollSteps_in hk hi fs (unrollOne L P v senv .taken S shown i b p).step.after
      (shown ++ (unrollOne L P v senv .taken S shown i b p).step.shows) (i + 1)
      (unrollOne L P v senv .taken S shown i b p).next
    simp only [unrollSteps, List.mem_append]
    exact ⟨fun x hx => hx.elim (h1.1 x) (h2.1 x), fun t ht => ht.elim (h1.2 t) (h2.2 t)⟩

/-- Under `runFree`, each gap of search's run is the gap of an input kind's step that `kindGaps` already has: a run's
step encodes the kind's step from another state with its terms at other constants, which leaves its gap as it is
(`encodeStep_like`). -/
theorem runGaps_repeat (hr : runFree L P v senv = true) : ∀ x ∈ runGaps L P v senv steps,
    ∃ y ∈ (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded), y.2 = x.2 := by
  simp only [runFree, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨⟨hinit, hi⟩, hr⟩ := hr
  have hks : KindsIn L P v senv fun r =>
      ∃ y ∈ (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded), y.2 = r := by
    intro k hkm f hf b S goal shown sel
    obtain ⟨⟨⟨hv, hw⟩, htys⟩, he⟩ := hr k hkm f hf
    have hs := PickKind.inputs_same hf 0 b
    obtain ⟨c, hc⟩ : ∃ c, (f 0).validT L (.int 0) = .ok c := by
      revert hv; cases (f 0).validT L (.int 0) <;> simp [Except.isOk, Except.toBool]
    obtain ⟨c', hc'⟩ := validT_like hs _ S.fresh hc
    obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.1 (wf_like hs hw)
    refine ⟨fun x hx => ?_, fun t' ht' => ?_⟩
    · unfold unrollKind at hx
      rw [hc'] at hx
      simp only [need, hw'] at hx
      cases ht : encodeStep L P v senv S (f b) with
      | ok t => rw [ht] at hx; cases hx
      | error r =>
        rw [ht] at hx
        cases hx
        rcases hwr : k.writes with _ | _
        · rw [hwr, Bool.false_or] at he
          obtain ⟨t, ht0⟩ : ∃ t, encodeStep L P v senv (SymState.vars 0) (f 0) = .ok t := by
            revert he; cases encodeStep L P v senv (SymState.vars 0) (f 0) <;> simp [Except.isOk, Except.toBool]
          obtain ⟨t', ht', -⟩ := fwd_ok_of (encodeStep_like P senv (S' := S) hs) ht0
          rw [ht] at ht'
          cases ht'
        · have hin : f (stateWidth v) ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v) :=
            List.mem_flatMap.2 ⟨k, List.mem_filter.2 ⟨hkm, hwr⟩, List.mem_map.2 ⟨f, hf, rfl⟩⟩
          have hq := encodeStep_like P senv (S := S) (S' := SymState.vars 0) (PickKind.inputs_same hf b (stateWidth v))
          rw [ht] at hq
          refine ⟨(.step (f (stateWidth v)), r), List.mem_flatMap.2 ⟨_, hin, ?_⟩, rfl⟩
          have hq' : encodeStepWith L P v senv (stepParts L P v senv) (SymState.vars 0) (f (stateWidth v)) = .error r := hq
          unfold kindGaps kindGapsWith stepAskWith
          dsimp only
          rw [hq']
          exact List.mem_singleton_self _
    · rw [← SymInput.tys_same hs] at ht'
      exact htys t' ht'
  obtain ⟨S0, hS0⟩ := Option.isSome_iff_exists.1 hinit
  have hf := unrollSteps_in hks hi (List.replicate steps none) S0 [] 0 0
  obtain ⟨vars, hvars⟩ := mapM_need_ok (w := lacks) _ hf.2
  have h0 : initBase L P v senv = .ok ⟨senv.datatypes, [], [], [], [], [], S0⟩ := by
    simp only [initBase, hS0]; rfl
  unfold runGaps unrollBase
  rw [h0]
  simp only [bind, Except.bind, extendBase, List.flatMap_nil, List.length_nil]
  rw [hvars]
  intro x hx
  simp only [pure, Except.pure, List.nil_append, List.mem_map] at hx
  obtain ⟨⟨inp, r⟩, hm, rfl⟩ := hx
  exact hf.1 _ hm

/-- `gaps` is `gapsFast` and gaps that each repeat the gap of an entry of `gapsFast`: the run's, which `gapsFast` leaves
out under `runFree` (`runGaps_repeat`). -/
theorem gapsFast_covers : ∃ rest, gaps L P v senv coded steps = gapsFast L P v senv coded steps ++ rest ∧
    ∀ x ∈ rest, ∃ y ∈ gapsFast L P v senv coded steps, y.2 = x.2 := by
  have hk : (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap
      (kindGapsFast L P v senv coded (stepStub L v (eventsRep L P v senv) (finishRep L P v senv))) =
      (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)).flatMap (kindGaps L P v senv coded) :=
    congrArg (fun g => List.flatMap g _) (funext kindGapsFast_eq)
  unfold gapsFast gaps
  dsimp only
  rw [hk]
  split
  · rename_i h
    refine ⟨runGaps L P v senv steps, by simp, fun x hx => ?_⟩
    obtain ⟨y, hy, he⟩ := runGaps_repeat (coded := coded) h x hx
    exact ⟨y, by simp [hy], he⟩
  · exact ⟨[], by simp, fun _ h => nomatch h⟩

theorem gapsFast_nil (h : gapsFast L P v senv coded steps = []) : gaps L P v senv coded steps = [] := by
  obtain ⟨rest, he, hr⟩ := gapsFast_covers (L := L) (P := P) (v := v) (senv := senv) (coded := coded) (steps := steps)
  rw [he, h, List.nil_append]
  exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    obtain ⟨y, hy, -⟩ := hr x hx
    rw [h] at hy
    cases hy
end

end Tazuna.Smt
