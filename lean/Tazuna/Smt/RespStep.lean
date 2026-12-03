import Tazuna.Smt.SearchGoal
import Tazuna.Smt.Reached
import Tazuna.Smt.Boundary
import Tazuna.Semantics.Response


/-! A response proved by induction over steps (Lamport, "Real Time is Really Simple", sec 3.3): the response names the
deadline the records keep for each trigger (`deadline`), and prove asks of each input kind one question whether its
step, from a state of the right shape whose invariants hold, does one of three things:

* applies a trigger that no event of the same step answers and whose deadline, after the step, is missing or later
  than the step's time plus `within` (the trigger opens an item in time);
* closes the item of a trigger `tr`, whose deadline was `d` before the step, with no event of the step answering
  `tr`, or leaves it open with a deadline later than `d` (an open item waits for its answer, and its deadline never
  moves later);
* is a timely clock line that moves the time past `d` while the item of `tr` is open with the deadline `d` (the
  clock cannot pass a deadline that waits; `Step.Stays`, as `ResponseV.Keeps.clock` reads it). A timely clock line
  keeps the time or comes to each waiting timer's deadline plus its machine's firing bound at the latest
  (`Step.timely`); the step refuses any other, so it moves no time.

`tr` is a free variable after the state's and the input's: a question speaks of every trigger value at once. The
last two are asked only where every machine's `instances` fits at the records, so the instance shape holds in full; a
step within the bounds leaves records where it does (`Ended.fits`), and they are needed only after the trigger's step.
Where every kind's question has no model, no run on valid inputs violates the response, whatever its length
(`response_scoped`, `response_holds`). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-! The terms a response question reads of a step: its events against a predicate, and the timely-clock term. -/

section
variable {v : ServiceV} {n : Nat}

variable {L : Layout} in
/-- A response function's code applied to the event term `ev`: whether it holds, and its condition. -/
def predT {e : Ty} (he : e.termCoded = true) (f : Code L (Ty.fn [e] Ty.bool)) (ev : TTerm (L.sort e)) :
    Except EncodeGap (Term × Term) := do
  let (b, c) ← f (Code.ofSorted e ev he, ())
  pure (b.raw, c)

/-- Over event slots: whether some occupied slot's event satisfies `pred`, and the condition that `pred`'s terms are
exact at every occupied slot. -/
def slotHitsT {s : SmtSort} (pred : TTerm s → Except EncodeGap (Term × Term)) : List (Slot [s]) → Except EncodeGap (Term × Term)
  | [] => pure (ffRaw, ttRaw)
  | (f, x, ()) :: S => do
    let (t, c) ← pred x
    let (h, k) ← slotHitsT pred S
    pure (.or (andTRaw f.raw t) h, andTRaw (.or (.not f.raw) c) k)

/-- Over the events a step of the kind applies, where it reaches its end: `slotHitsT` of its end's event slots. A kind
with no end applies none. -/
def kindHitsT {L : Layout} {shs : List (PendingShape v.event)} (pred : TTerm (L.sort v.event) → Except EncodeGap (Term × Term)) {k : StepKind} (out : StepOut L v shs k) : Except EncodeGap (Term × Term) :=
  match out.finish? with
  | some fo => do
    let (h, c) ← slotHitsT pred fo.events
    pure (andTRaw out.reached h, .or (.not out.reached) c)
  | none => pure (ffRaw, ttRaw)

section
variable (L : Layout)

/-- A clock line at `time` from `S` is timely (`timelyT`), where every `due` fits. Other kinds ask nothing. -/
def kindTimelyT (mes : PerMachine (MachineEnv L) v.machines) (S : SymState L v (shapes v)) :
    SymInput L v (shapes v) n → Except EncodeGap Term
  | .clock time _ => do
    let (tmss, ct) ← timersAll L v.machines mes S.machines S.records.raw
    pure (andTRaw ct (timelyT S.now.raw time.raw (lateAll L v.machines mes tmss time)))
  | _ => pure ttRaw

end

variable {L : Layout} in
/-- A response's `then` code applied to the trigger term `tr` and the event term `ev`: whether it holds, and its
condition. -/
def pred2T {e : Ty} (he : e.termCoded = true) (f : Code L (Ty.fn [e, e] Ty.bool)) (tr ev : TTerm (L.sort e)) :
    Except EncodeGap (Term × Term) := do
  let (b, c) ← f (Code.ofSorted e tr he, Code.ofSorted e ev he, ())
  pure (b.raw, c)

end


/-! The response question. -/

section
variable (L : Layout) {v : ServiceV}

/-- The response's `deadline` code applied to the records term `records` and the trigger term `tr`: whether it gives a
deadline, the deadline, and its condition. -/
def deadlineT (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    (fd : Code L (Ty.fn [v.records, v.event] (Ty.option (.point .ms)))) (records : TTerm (L.sort v.records))
    (tr : TTerm (L.sort v.event)) : Except EncodeGap (Term × Term × Term) := do
  let (o, c) ← fd (Code.ofSorted v.records records tys.records, Code.ofSorted v.event tr tys.event, ())
  let ot := Code.term (Ty.option (.point .ms)) o
  pure (.is O.d 0 ot, .sel O.d 0 0 ot, c)

variable {L} in
/-- Where a step of the kind ends accepted: it reaches its end, its cascade does not fault, and the invariants hold
after it. A kind with no end is never accepted with events. -/
def acceptedT {shs : List (PendingShape v.event)} {k : StepKind} (out : StepOut L v shs k) : Term :=
  match out.finish? with
  | some fo => andTRaw out.reached (andTRaw (.not fo.settle.faultT)
      (andTRaw (allTRaw (fo.invariants.map (·.2))) (allTRaw (fo.checks.toList.map instHoldT))))
  | none => ffRaw

/-- The time after an accepted step of the kind: a clock line's, else the state's. -/
def SymInput.nowAfter {L : Layout} {shs : List (PendingShape v.event)} {n : Nat} (S : SymState L v (shapes v)) : SymInput L v shs n → Term
  | .clock time _ => time.raw
  | _ => S.now.raw

section
variable (fa : Code L (Ty.fn [v.event] Ty.bool)) (fq : Code L (Ty.fn [v.event, v.event] Ty.bool))
  (fd : Code L (Ty.fn [v.records, v.event] (Ty.option (.point .ms)))) (within : Int)

/-- The event term `ev` of the step is a trigger that no event of the step answers and whose deadline after the step
is missing or past `now + within`, with its condition. -/
def lateOpenAt {shs : List (PendingShape v.event)} (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {k : StepKind} (out : StepOut L v shs k)
    (records : TTerm (L.sort v.records)) (now : Term) (ev : TTerm (L.sort v.event)) : Except EncodeGap (Term × Term) := do
  let (o, co) ← predT tys.event fa ev
  let (an, can) ← kindHitsT (pred2T tys.event fq ev) out
  let (has, dl, cd) ← deadlineT L tys O fd records ev
  pure (andTRaw o (andTRaw (.not an) (.not (andTRaw has (.le dl (.add now (.int within)))))), andTRaw co (andTRaw can cd))

/-- The response's goal for one input kind's step from `S` on `inp`, with the trigger variable `tr`, in two parts:
the step opens a trigger late; the step closes or delays the item of `tr`, or is a timely clock line that moves the
time past its deadline (not `Step.Stays`), which the step takes. Both read only accepted steps. The last term is the condition that the
response's functions are exact there. -/
def respGoalT (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {shs : List (PendingShape v.event)} {n : Nat}
    (S : SymState L v (shapes v)) (inp : SymInput L v shs n) (out : StepOut L v shs inp.stepKind)
    (tr : TTerm (L.sort v.event)) : Except EncodeGap (Term × Term × Term) := do
  match out.finish? with
  | none => pure (ffRaw, ffRaw, ttRaw)
  | some fo =>
    let records' := fo.settle.terms.done.records
    let now' := inp.nowAfter S
    let acc := acceptedT out
    let (opens, co) ← kindHitsT (lateOpenAt L fa fq fd within tys O out records' now') out
    let (has, d, c1) ← deadlineT L tys O fd S.records tr
    let (an, can) ← kindHitsT (pred2T tys.event fq tr) out
    let (has', d', c2) ← deadlineT L tys O fd records' tr
    let moved := andTRaw has (andTRaw (.not an) (.not (andTRaw has' (.le d' d))))
    let past := match inp with
      | .clock time _ => andTRaw has (andTRaw (.lt d time.raw) (.not (.eq time.raw S.now.raw)))
      | _ => ffRaw
    pure (andTRaw acc opens, andTRaw acc (.or moved past), andTRaw co (andTRaw c1 (andTRaw can c2)))

end

/-- The trigger variable of an input kind's response question: the first after the state's and the input's. -/
def trigVar {L : Layout} {shs : List (PendingShape v.event)} {n : Nat} (inp : SymInput L v shs n) : Nat :=
  stateWidth v + inp.tys.length

/-- The script with one more variable after `q`'s, of the type `ty` at the sort `srt`, whose well-formedness `wf` the
context asserts. -/
def TypedScript.addVar (q : TypedScript) (ty : Ty) (srt : SmtSort) (wf : Term) : TypedScript :=
  { q with tys := q.tys ++ [ty], vars := q.vars ++ [srt], context := q.context ++ [wf] }

/-- An input kind's two response questions, about a step from a state of the right shape whose invariants hold, within
the side conditions and the step's condition, a clock line being timely, and a trigger `tr`. The bound question: the
response's codes miss their slots, or an accepted step's events, the records around it or the trigger make one of
its functions miss them. The target question: within them, the step breaks the response as `respGoalT` reads it. The
second part of the goal is asked only where every machine's `instances` fits at the records, so the instance shape
holds there in full: a state after a step within the bounds has it, and the part is needed only after the step that
applies the trigger. -/
def respQuestions {n : Nat} (senv : ServiceEnv L v (shapes v)) (resp : ResponseV v.records v.event) (inp : SymInput L v (shapes v) n) (a : StepAsk L v inp.stepKind) :
    Except EncodeGap (TypedScript × TypedScript) := do
  let (fa, ca) ← resp.after.code L
  let (fq, cq) ← resp.then_.code L
  let (fd, cd) ← resp.deadline.code L
  let tr : TTerm (L.sort v.event) := .var (trigVar inp)
  let twf ← need (lacksData v.event) (wfT L v.event tr)
  let srt ← need (lacks v.event) (L.srt? v.event)
  let S : SymState L v (shapes v) := SymState.vars (L := L) 0
  let tm ← kindTimelyT L senv.machines S inp
  let (gOpen, gKeep, c) ← respGoalT L fa fq fd (resp.withinNat : Int) senv.tys senv.optMs S inp a.t.out tr
  let fits ← instFitsT L senv.tys.records v.machines S.records
  let codes := andTRaw ca (andTRaw cq cd)
  pure ((a.ask (andTRaw tm (.or (.not codes) (andTRaw (acceptedT a.t.out) (.not c))))).addVar v.event srt twf,
    (a.ask (andTRaw tm (andTRaw codes (andTRaw c (.or gOpen (andTRaw fits gKeep)))))).addVar v.event srt twf)

end
end Tazuna.Smt
