import Tazuna.Semantics.StepExamples
import Tazuna.Semantics.Deadline
import Tazuna.Semantics.Run
import Tazuna.Semantics.TargetsCover

namespace Tazuna.Ir.RunExamples

open StepExamples

def noDeadline : Fun T (Ty.fn [Ty.int, Ty.int] (Ty.option (.point .ms))) :=
  .closed (.lam (.ctor (vs := [⟨"Some", [⟨none, .point .ms⟩]⟩, ⟨"None", []⟩]) ⟨1, by simp⟩ .nil default))

def deadline (a b : Int) : DeadlineV T Nat .int .int :=
  { name := "r", after := .closed (.lam (.bin (.eq rfl) (.var .here) (.int a) default)),
    then_ := .closed (.lam (.bin (.eq rfl) (.var (.there .here)) (.int b) default)), within := 10,
    at_ := noDeadline, place := default }

def deadlineNext : DeadlineV T Nat .int .int :=
  { name := "r", after := .closed (.lam (.bin (.eq rfl) (.var .here) (.var .here) default)),
    then_ := .closed (.lam (.bin (.eq rfl) (.var (.there .here)) (.bin .add (.var .here) (.int 1) default) default)), within := 10,
    at_ := noDeadline, place := default }

def at_ (t : Int) (evs : List Int) : Moment .int := ⟨t, evs⟩

#guard !(deadline 1 2).violated [at_ 0 [2, 1], at_ 50 []]
#guard !(deadline 1 2).violated [at_ 0 [1], at_ 10 []]
#guard (deadline 1 2).violated [at_ 0 [1], at_ 11 []]
#guard !(deadline 1 2).violated [at_ 0 [1], at_ 5 [2], at_ 20 []]
#guard (deadline 1 2).violated [at_ 0 [1], at_ 20 [2]]
#guard !(deadline 1 2).violated [at_ 0 [1], at_ 3 []]
#guard (deadline 1 2).violated [at_ 0 [1], at_ 5 [2], at_ 6 [1], at_ 17 []]
#guard !deadlineNext.violated [at_ 0 [1], at_ 5 [2], at_ 15 [3]]
#guard deadlineNext.violated [at_ 0 [1], at_ 5 [2], at_ 16 []]
#guard deadlineNext.violated [at_ 0 [1, 5], at_ 5 [2], at_ 11 []]
#guard !deadlineNext.violated [at_ 0 [1, 5], at_ 5 [2, 6], at_ 11 []]

#guard (deadline 5 99).violatedBy s0 [cmd 1 5, .clock 11]
#guard !(deadline 5 99).violatedBy s0 [cmd 1 5, .clock 10]
#guard Step.timely (after s0 [cmd 1 5, cmd 1 1]) 12
#guard !Step.timely (after s0 [cmd 1 5, cmd 1 1]) 13
def overdue : State svc := { after s0 [cmd 1 5, cmd 1 1] with now := 20 }
#guard Step.timelyAt overdue ring
#guard summary overdue ring == "accepted"
#guard summary overdue (wait 1) == "notEnabled timerLate"
#guard summary (after overdue [ring]) (wait 10) == "accepted"
def lax : ServiceV T := { svc with machines := [{ watch with timers := watch.timers.map ({ · with lateness := .unbounded }) }] }
instance runnable_lax : Runnable lax := Runnable.of_requests (by
    intro m hm key st data now req heff
    obtain rfl := List.mem_singleton.1 hm
    exact watch_ok rfl (fun _ => by
      simp [pingE, ExprAt.eval, ExprsAt.eval, Prim.den, ReqOk, ExternalRequestV.ownerIn, Step.requestOwner,
        Step.requestDeclaredBy, lax, svc]
      rfl) key st data now req heff)
  (by intro x hx; cases hx)
#guard StepExamples.last lax [.command ⟨0, by decide⟩ (1 : Int) (5 : Int), .command ⟨0, by decide⟩ (1 : Int) (1 : Int),
  .clock 100] == "accepted"

def rules : RuleNames := fun n => if n == "add" then ["small"] else []

def targetTexts : List BehaviorTarget := targets [] svc rules

#guard targetTexts == [.accepted "add", .rejected "add" none, .invalidCallers .command "add",
  .invalidRules .command "add" "small", .resolved "total", .invalidCallers .query "total", .event none,
  .request "mail" "ping"]

def covered (xs : List (Input svc)) (x : Input svc) : Bool :=
  (classes svc x (step svc (after s0 xs) x)).all fun c => targetTexts.contains c

#guard (classes svc (cmd 1 500) (step svc s0 (cmd 1 500))) == [.invalidRules .command "add" "small"]
#guard covered [] (cmd 2 5) && covered [] (cmd 1 0) && covered [] (cmd 1 5)
#guard (classes svc ring (step svc (after s0 [cmd 1 5, cmd 1 1, wait 10]) ring)) ==
  [.request "mail" "ping"]

end Tazuna.Ir.RunExamples
