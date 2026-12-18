import Tazuna.Smt.SearchGoal
import Tazuna.Smt.Reached
import Tazuna.Smt.Boundary
import Tazuna.Semantics.Deadline


namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {v : ServiceV T} {n : Nat}

variable {L : Layout} {P : List (AnySite T)} in
def predT {e : Ty} (he : e.termCoded = true) (f : HandlerDef L [e] Ty.bool) (ev : Term (L.sort e)) :
    Term .bool × Term .bool :=
  f.call (Code.ofSorted e ev he, ())

def slotHitsT {s : SmtSort} (pred : Term s → Term .bool × Term .bool) : List (Slot [s]) → Term .bool × Term .bool
  | [] => (ff, tt)
  | (f, x, ()) :: S =>
    let (t, c) := pred x
    let (h, k) := slotHitsT pred S
    (.or (andT f t) h, andT (.or (.not f) c) k)

def kindHitsT {L : Layout} {lf : LayoutFacts v} (pred : Term (L.sort v.event) → Term .bool × Term .bool) {k : StepKind} (out : StepOut L v lf k) : Term .bool × Term .bool :=
  match out.finish? with
  | some fo =>
    let (h, c) := slotHitsT pred fo.events
    (andT out.reached h, .or (.not out.reached) c)
  | none => (ff, tt)

section
variable (L : Layout) {P : List (AnySite T)}

def kindTimelyT {lf : LayoutFacts v} (mes : PerMachine (MachineEnv L) v.machines) (S : SymState L v) :
    SymInput L v lf n → Term .bool
  | .clock advance =>
    let (tmss, ct) := timersAll L v.machines mes S.machines S.data
    let time := Term.share (.add S.now advance)
    andT ct (timelyT S.now time (lateAll L v.machines tmss time))
  | _ => tt

end

variable {L : Layout} {P : List (AnySite T)} in
def pred2T {e : Ty} (he : e.termCoded = true) (f : HandlerDef L [e, e] Ty.bool) (tr ev : Term (L.sort e)) :
    Term .bool × Term .bool :=
  f.call (Code.ofSorted e tr he, Code.ofSorted e ev he, ())

end


section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

def deadlineT (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    (fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))) (data : Term (L.sort v.data))
    (tr : Term (L.sort v.event)) : Term .bool × Term .int × Term .bool :=
  let (o, c) := fd.callOpen (Code.ofSorted v.data data tys.data, Code.ofSorted v.event tr tys.event, ())
  let (has, dl) := Term.caseK (s := .int) O.d 0 0 (O.view o)
  (Term.share has, Term.share dl, c)

variable {L} in
def acceptedT {lf : LayoutFacts v} {k : StepKind} (out : StepOut L v lf k) : Term .bool :=
  match out.finish? with
  | some fo => andT out.reached (andT (.not fo.settle.faultT)
      (andT (allT (fo.invariants.map (·.2))) (allT (fo.checks.toList.map instHoldT))))
  | none => ff

def SymInput.nowAfter {L : Layout} {lf : LayoutFacts v} {n : Nat} (S : SymState L v) : SymInput L v lf n → Term .int
  | .clock advance => .share (.add S.now advance)
  | _ => S.now

section
variable (fa : HandlerDef L [v.event] Ty.bool) (fq : HandlerDef L [v.event, v.event] Ty.bool)
  (fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))) (within : Int)

def lateOpenAt {lf : LayoutFacts v} (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {k : StepKind} (out : StepOut L v lf k)
    (data : Term (L.sort v.data)) (now : Term .int) (ev : Term (L.sort v.event)) : Term .bool × Term .bool :=
  let (o, co) := predT tys.event fa ev
  let (an, can) := kindHitsT (pred2T tys.event fq ev) out
  let (has, dl, cd) := deadlineT L tys O fd data ev
  (andT o (andT (.not an) (.not (andT has (.le dl (.add now (.int within)))))), andT co (andT can cd))

def deadlineGoalT (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {lf : LayoutFacts v} {n : Nat}
    (S : SymState L v) (inp : SymInput L v lf n) (out : StepOut L v lf inp.stepKind)
    (tr : Term (L.sort v.event)) : Term .bool × Term .bool × Term .bool :=
  match out.finish? with
  | none => (ff, ff, tt)
  | some fo =>
    let data' := fo.settle.terms.done.data
    let now' := inp.nowAfter S
    let acc := acceptedT out
    let (opens, co) := kindHitsT (lateOpenAt L fa fq fd within tys O out data' now') out
    let (has, d, c1) := deadlineT L tys O fd S.data tr
    let (an, can) := kindHitsT (pred2T tys.event fq tr) out
    let (has', d', c2) := deadlineT L tys O fd data' tr
    let moved := andT has (andT (.not an) (.not (andT has' (.le d' d))))
    let past := match inp with
      | .clock _ => andT has (andT (.lt d now') (.not (.eq now' S.now)))
      | _ => ff
    (andT acc opens, andT acc (.or moved past), andT co (andT c1 (andT can c2)))

end

def trigVar {L : Layout} {lf : LayoutFacts v} {n : Nat} (inp : SymInput L v lf n) : Nat :=
  stateWidth v + inp.tys.length

/-- The question with one more variable, of type `ty` and sort `srt`, and `wf` added to its context. -/
def TypedScript.addVar (q : TypedScript) (ty : Ty) (srt : SmtSort) (wf : Term .bool) : TypedScript :=
  { q with tys := q.tys ++ [ty], vars := q.vars ++ [srt], asked := Thunk.mk fun _ => q.asked.get.add [wf] [] }

theorem TypedScript.addVar_trees (q : TypedScript) (ty : Ty) (srt : SmtSort) (wf : Term .bool) :
    (q.addVar ty srt wf).context = q.context ++ [wf.strip] ∧ (q.addVar ty srt wf).asserts = q.asserts := by
  have h := Asked.add_trees q.asked.get [wf] []
  simp only [List.map_cons, List.map_nil, List.append_nil] at h
  exact h

def deadlineQuestions {lf : LayoutFacts v} {n : Nat} (senv : ServiceEnv L P v lf) (deadline : DeadlineV T Nat v.data v.event) (dc : DeadlineCode L senv.tys.data senv.tys.event deadline) (inp : SymInput L v lf n) (a : StepAsk L v lf inp.stepKind) :
    TypedScript × TypedScript :=
  let fa := dc.after.1
  let fq := dc.then_.1
  let fd := dc.at_.1
  let tr : Term (L.sort v.event) := .var (trigVar inp)
  let twf := atomsOf senv.inputs.trigger .wf tr
  let srt := senv.inputs.trigger.sort
  let S : SymState L v := SymState.vars (L := L) 0
  let tm := kindTimelyT L senv.machines S inp
  let (gOpen, gKeep, c) := deadlineGoalT L fa fq fd (deadline.within : Int) senv.tys senv.optMs S inp a.t.out tr
  let fits := instFitsT L senv.tys.data v.machines senv.machines S.data
  let codes := andT fa.fits (andT fq.fits fd.fits)
  ((a.ask (andT tm (.or (.not codes) (andT (acceptedT a.t.out) (.not c))))).addVar v.event srt twf,
    (a.ask (andT tm (andT codes (andT c (.or gOpen (andT fits gKeep)))))).addVar v.event srt twf)

end
end Tazuna.Smt
