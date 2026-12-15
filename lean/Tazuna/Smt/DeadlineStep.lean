import Tazuna.Smt.SearchGoal
import Tazuna.Smt.Reached
import Tazuna.Smt.Boundary
import Tazuna.Semantics.Deadline


namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable {v : ServiceV T} {n : Nat}

variable {L : Layout} {P : List (AnySite T)} in
def predT {e : Ty} (he : e.termCoded = true) (f : Code L (Ty.fn [e] Ty.bool)) (ev : Term (L.sort e)) :
    Except EncodeGap (Term .bool × Term .bool) := do
  let (b, c) ← f (Code.ofSorted e ev he, ())
  pure (b, c)

def slotHitsT {s : SmtSort} (pred : Term s → Except EncodeGap (Term .bool × Term .bool)) : List (Slot [s]) → Except EncodeGap (Term .bool × Term .bool)
  | [] => pure (ff, tt)
  | (f, x, ()) :: S => do
    let (t, c) ← pred x
    let (h, k) ← slotHitsT pred S
    pure (.or (andT f t) h, andT (.or (.not f) c) k)

def kindHitsT {L : Layout} {shs : List (PendingShape T v.event)} (pred : Term (L.sort v.event) → Except EncodeGap (Term .bool × Term .bool)) {k : StepKind} (out : StepOut L v shs k) : Except EncodeGap (Term .bool × Term .bool) :=
  match out.finish? with
  | some fo => do
    let (h, c) ← slotHitsT pred fo.events
    pure (andT out.reached h, .or (.not out.reached) c)
  | none => pure (ff, tt)

section
variable (L : Layout) {P : List (AnySite T)}

def kindTimelyT (mes : PerMachine (MachineEnv L) v.machines) (S : SymState L v (shapes v)) :
    SymInput L v (shapes v) n → Except EncodeGap (Term .bool)
  | .clock advance => do
    let (tmss, ct) ← timersAll L v.machines mes S.machines S.data
    let time := Term.share (.add S.now advance)
    pure (andT ct (timelyT S.now time (lateAll L v.machines mes tmss time)))
  | _ => pure tt

end

variable {L : Layout} {P : List (AnySite T)} in
def pred2T {e : Ty} (he : e.termCoded = true) (f : Code L (Ty.fn [e, e] Ty.bool)) (tr ev : Term (L.sort e)) :
    Except EncodeGap (Term .bool × Term .bool) := do
  let (b, c) ← f (Code.ofSorted e tr he, Code.ofSorted e ev he, ())
  pure (b, c)

end


section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

def deadlineT (tys : TermTys v) (O : Found L (Ty.option (.point .ms)))
    (fd : Code L (Ty.fn [v.data, v.event] (Ty.option (.point .ms)))) (data : Term (L.sort v.data))
    (tr : Term (L.sort v.event)) : Except EncodeGap (Term .bool × Term .int × Term .bool) := do
  let (o, c) ← fd (Code.ofSorted v.data data tys.data, Code.ofSorted v.event tr tys.event, ())
  let ot := O.view o
  pure (.is O.d 0 ot, .sel O.d 0 0 ot, c)

variable {L} in
def acceptedT {shs : List (PendingShape T v.event)} {k : StepKind} (out : StepOut L v shs k) : Term .bool :=
  match out.finish? with
  | some fo => andT out.reached (andT (.not fo.settle.faultT)
      (andT (allT (fo.invariants.map (·.2))) (allT (fo.checks.toList.map instHoldT))))
  | none => ff

def SymInput.nowAfter {L : Layout} {shs : List (PendingShape T v.event)} {n : Nat} (S : SymState L v (shapes v)) : SymInput L v shs n → Term .int
  | .clock advance => .share (.add S.now advance)
  | _ => S.now

section
variable (fa : Code L (Ty.fn [v.event] Ty.bool)) (fq : Code L (Ty.fn [v.event, v.event] Ty.bool))
  (fd : Code L (Ty.fn [v.data, v.event] (Ty.option (.point .ms)))) (within : Int)

def lateOpenAt {shs : List (PendingShape T v.event)} (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {k : StepKind} (out : StepOut L v shs k)
    (data : Term (L.sort v.data)) (now : Term .int) (ev : Term (L.sort v.event)) : Except EncodeGap (Term .bool × Term .bool) := do
  let (o, co) ← predT tys.event fa ev
  let (an, can) ← kindHitsT (pred2T tys.event fq ev) out
  let (has, dl, cd) ← deadlineT L tys O fd data ev
  pure (andT o (andT (.not an) (.not (andT has (.le dl (.add now (.int within)))))), andT co (andT can cd))

def deadlineGoalT (tys : TermTys v) (O : Found L (Ty.option (.point .ms))) {shs : List (PendingShape T v.event)} {n : Nat}
    (S : SymState L v (shapes v)) (inp : SymInput L v shs n) (out : StepOut L v shs inp.stepKind)
    (tr : Term (L.sort v.event)) : Except EncodeGap (Term .bool × Term .bool × Term .bool) := do
  match out.finish? with
  | none => pure (ff, ff, tt)
  | some fo =>
    let data' := fo.settle.terms.done.data
    let now' := inp.nowAfter S
    let acc := acceptedT out
    let (opens, co) ← kindHitsT (lateOpenAt L fa fq fd within tys O out data' now') out
    let (has, d, c1) ← deadlineT L tys O fd S.data tr
    let (an, can) ← kindHitsT (pred2T tys.event fq tr) out
    let (has', d', c2) ← deadlineT L tys O fd data' tr
    let moved := andT has (andT (.not an) (.not (andT has' (.le d' d))))
    let past := match inp with
      | .clock _ => andT has (andT (.lt d now') (.not (.eq now' S.now)))
      | _ => ff
    pure (andT acc opens, andT acc (.or moved past), andT co (andT c1 (andT can c2)))

end

def trigVar {L : Layout} {shs : List (PendingShape T v.event)} {n : Nat} (inp : SymInput L v shs n) : Nat :=
  stateWidth v + inp.tys.length

def TypedScript.addVar (q : TypedScript) (ty : Ty) (srt : SmtSort) (wf : Term .bool) : TypedScript :=
  { q with tys := q.tys ++ [ty], vars := q.vars ++ [srt], context := q.context ++ [wf] }

def deadlineQuestions {n : Nat} (senv : ServiceEnv L P v (shapes v)) (deadline : DeadlineV T Nat v.data v.event) (inp : SymInput L v (shapes v) n) (a : StepAsk L v inp.stepKind) :
    Except EncodeGap (TypedScript × TypedScript) := do
  let (fa, ca) ← deadline.after.code L
  let (fq, cq) ← deadline.then_.code L
  let (fd, cd) ← deadline.at_.code L
  let tr : Term (L.sort v.event) := .var (trigVar inp)
  let twf ← need (lacksType v.event) (atomsT L .wf v.event tr)
  let srt ← need (lacks v.event) (L.sort? v.event)
  let S : SymState L v (shapes v) := SymState.vars (L := L) 0
  let tm ← kindTimelyT L senv.machines S inp
  let (gOpen, gKeep, c) ← deadlineGoalT L fa fq fd (deadline.within : Int) senv.tys senv.optMs S inp a.t.out tr
  let fits ← instFitsT L senv.tys.data v.machines S.data
  let codes := andT ca (andT cq cd)
  pure ((a.ask (andT tm (.or (.not codes) (andT (acceptedT a.t.out) (.not c))))).addVar v.event srt twf,
    (a.ask (andT tm (andT codes (andT c (.or gOpen (andT fits gKeep)))))).addVar v.event srt twf)

end
end Tazuna.Smt
