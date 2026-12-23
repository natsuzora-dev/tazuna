import Tazuna.Semantics.StepExamples
import Tazuna.Semantics.Deadline
import Tazuna.Semantics.Run
import Tazuna.Semantics.TargetsCover

namespace Tazuna.Ir.RunExamples

open StepExamples

variable [Contents]

def deadline (after : Fun T (Ty.fn [Ty.int] Ty.bool)) (then_ : Fun T (Ty.fn [Ty.int, Ty.int] Ty.bool)) : DeadlineV T Nat .int .int :=
  { name := "r", after, then_, within := 10, at_ := closed 26, ref := default }

def oneTwo : DeadlineV T Nat .int .int := deadline (closed 27) (closed 30)

def fiveNinetyNine : DeadlineV T Nat .int .int := deadline (closed 28) (closed 31)

def deadlineNext : DeadlineV T Nat .int .int := deadline (closed 29) (closed 32)

def at_ (t : Int) (evs : List Int) : Moment T .int := ⟨t, evs⟩

#guard holds <| !oneTwo.violated [at_ 0 [2, 1], at_ 50 []]
#guard holds <| !oneTwo.violated [at_ 0 [1], at_ 10 []]
#guard holds <| oneTwo.violated [at_ 0 [1], at_ 11 []]
#guard holds <| !oneTwo.violated [at_ 0 [1], at_ 5 [2], at_ 20 []]
#guard holds <| oneTwo.violated [at_ 0 [1], at_ 20 [2]]
#guard holds <| !oneTwo.violated [at_ 0 [1], at_ 3 []]
#guard holds <| oneTwo.violated [at_ 0 [1], at_ 5 [2], at_ 6 [1], at_ 17 []]
#guard holds <| !deadlineNext.violated [at_ 0 [1], at_ 5 [2], at_ 15 [3]]
#guard holds <| deadlineNext.violated [at_ 0 [1], at_ 5 [2], at_ 16 []]
#guard holds <| deadlineNext.violated [at_ 0 [1, 5], at_ 5 [2], at_ 11 []]
#guard holds <| !deadlineNext.violated [at_ 0 [1, 5], at_ 5 [2, 6], at_ 11 []]

#guard holds <| fiveNinetyNine.violatedBy s0 [cmd 1 5, .clock 11]
#guard holds <| !fiveNinetyNine.violatedBy s0 [cmd 1 5, .clock 10]
#guard holds <| Step.timely (after s0 [cmd 1 5, cmd 1 1]) 12
#guard holds <| !Step.timely (after s0 [cmd 1 5, cmd 1 1]) 13
def overdue : State svc := { after s0 [cmd 1 5, cmd 1 1] with now := 20 }
#guard holds <| Step.timelyAt overdue ring
#guard holds <| summary overdue ring == "accepted"
#guard holds <| summary overdue (wait 1) == "notEnabled timerLate"
#guard holds <| summary (after overdue [ring]) (wait 10) == "accepted"
def lax : ServiceV T := { svc with machines := [{ watch with timers := watch.timers.map ({ · with lateness := .unbounded }) }] }
instance runnable_lax : Runnable lax := Runnable.of_requests (by
    intro m hm key st data now req heff
    obtain rfl := List.mem_singleton.1 hm
    exact watch_ok rfl (fun _ => by
      simp [pingE, ExprAt.eval, ExprsAt.eval, Prim.den, ReqOk, ExternalRequestV.ownerIn, Step.requestOwner,
        Step.requestDeclaredBy, lax, svc]
      rfl) key st data now req heff)
  (by intro x hx; cases hx)
#guard holds <| StepExamples.last lax [.command ⟨0, Nat.succ_pos _⟩ (1 : Int) (5 : Int), .command ⟨0, Nat.succ_pos _⟩ (1 : Int) (1 : Int),
  .clock 100] == "accepted"

def rules : RuleNames := fun n => if n == "add" then ["small"] else []

def targetTexts : List BehaviorTarget := targets T.sites svc rules

#guard holds <| targetTexts == [.accepted "add", .rejected "add" none, .invalidCallers .command "add",
  .invalidRules .command "add" "small", .resolved "total", .invalidCallers .query "total", .event none,
  .request "mail" "ping"]

def covered (xs : List (Input svc)) (x : Input svc) : Bool :=
  (classes svc x (step svc (after s0 xs) x)).all fun c => targetTexts.contains c

#guard holds <| (classes svc (cmd 1 500) (step svc s0 (cmd 1 500))) == [.invalidRules .command "add" "small"]
#guard holds <| covered [] (cmd 2 5) && covered [] (cmd 1 0) && covered [] (cmd 1 5)
#guard holds <| (classes svc ring (step svc (after s0 [cmd 1 5, cmd 1 1, wait 10]) ring)) ==
  [.request "mail" "ping"]

end Tazuna.Ir.RunExamples
