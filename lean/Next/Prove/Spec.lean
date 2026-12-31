import Next.Prove.Sound
import Next.Questions.Word

/-! **What the answers about a spec say of the spec.** -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Meaning Tazuna.Questions

variable {spec : Spec} {trust : Trust spec}

/-- The question ended as `proved`, whatever the solver said on the way, as long as it says `unsat` only of a
script that no model satisfies. -/
def Proved (q : Questions.Question) : Prop :=
  ∃ limits cost, (prove limits q.us q.premises q.goal).Gives (.proved, cost)

theorem Proved.is_true {q : Questions.Question} (hn : q.us.Named) (h : Proved q) : q.True := fun e he hp => by
  obtain ⟨_, _, h⟩ := h
  exact proved_runs_true hn h e he hp

/-- **All proved.** Where no service breaks anything as it starts, and every question that is asked ends as
`proved`, those about each service and those about each company outside, the spec is right. -/
theorem all_proved (start : ∀ i : Fin spec.services.length, brokenStart spec.services[i] = [])
    (services : ∀ i, ∀ q, q ∈ askedOf spec trust i → Proved q) (outside : ∀ q, q ∈ wordsOf spec → Proved q) :
    Right spec :=
  right_of_asked start
    (fun i q hq => (services i q hq).is_true (questions_named q (List.mem_filter.1 hq).1))
    fun q hq => (outside q hq).is_true (by
      obtain ⟨x, _, hq⟩ := List.mem_flatMap.1 hq
      exact words_named q hq)

/-- And so nothing is broken in any run of all services together: see `together`. -/
theorem nothing_breaks (start : ∀ i : Fin spec.services.length, brokenStart spec.services[i] = [])
    (services : ∀ i, ∀ q, q ∈ askedOf spec trust i → Proved q) (outside : ∀ q, q ∈ wordsOf spec → Proved q)
    {w : World spec} (run : w.Reached) {e : Event spec} (can : w.can e) (promise : externalsPromise w e)
    (i : Fin spec.services.length) : broken spec.services[i] (w.view i) (e.seenBy w i) = [] :=
  (together (all_proved start services outside) run).2.1 e can promise i

/-- **A rule of a service is settled**: it is not broken as the service starts, and every question about it
ended as `proved`. -/
def Settled (spec : Spec) (trust : Trust spec) (i : Fin spec.services.length) (t : Target) : Prop :=
  t ∉ brokenStart spec.services[i] ∧ ∀ q, q ∈ askedOf spec trust i → q.target = t → Proved q

theorem Settled.closed {i : Fin spec.services.length} {t : Target} (h : Settled spec trust i t) :
    ¬ Open spec trust i t := by
  rintro (hs | ⟨q, hq, ht, hn⟩)
  · exact h.1 hs
  · exact hn (true_of_asked hq fun ha => (h.2 q ha ht).is_true (questions_named q hq))

/-- **Some open.** Take any services that rest on no other service than each other. As long as none of them
has broken a rule that is not settled, none of them has broken any rule at all: each settled rule holds up to
the first step that breaks one that is not. Nothing is asked of the services beside them, and of the
companies outside only that they keep their word, not that they can. -/
theorem settled_until {these : Fin spec.services.length → Prop}
    (closed : ∀ i j, these i → trust.service i j = true → j ≠ i → these j) {w : World spec}
    (run : Without (fun i t => these i ∧ ¬ Settled spec trust i t) w) : Without (fun i _ => these i) w :=
  until_open closed (run.mono fun _ _ h => ⟨h.1, fun hs => hs.closed h.2⟩)

/-- The step itself: where a step of such a run breaks a rule of one of them, it breaks one that is not
settled, in the same step. -/
theorem settled_step {these : Fin spec.services.length → Prop}
    (closed : ∀ i j, these i → trust.service i j = true → j ≠ i → these j) {w : World spec}
    (run : Without (fun i _ => these i) w) {e : Event spec} (can : w.can e) (promise : externalsPromise w e)
    {i : Fin spec.services.length} (hi : these i) {t : Target}
    (ht : t ∈ broken spec.services[i] (w.view i) (e.seenBy w i)) :
    ∃ j u, these j ∧ u ∈ broken spec.services[j] (w.view j) (e.seenBy w j) ∧ ¬ Settled spec trust j u :=
  Classical.byContradiction fun no => open_step closed run can promise
    (fun j u hu hj ho => no ⟨j, u, hj, hu, fun hs => hs.closed ho⟩) hi t ht

/-- A question that ended as `open` is not true: the state shown is one with all that is given, and there the
rule does not hold after the move. -/
theorem open_not_true {q : Questions.Question} {e : Env Run q.us.tys} (h : Breaks q.us q.premises q.goal e) :
    ¬ q.True := h.not_true

end Tazuna.Prove
