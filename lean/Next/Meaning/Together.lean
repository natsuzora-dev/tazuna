import Next.Meaning.Kept

/-! **The services joined.** Each service was shown right alone, against others who are anyone that keeps
their word. Here all of them run at once, and nothing is broken: the one theorem that lets a spec be
checked one service at a time. -/

namespace Tazuna.Meaning

open Tazuna.Core

/-- The whole: what all can see, and what each service has. -/
structure World (spec : Spec) extends Shared spec.topics where
  own : Fin spec.services.length → Own spec.topics

variable {spec : Spec}

/-- The world as one service has it: nobody else's data, events or arrivals. -/
def World.view (w : World spec) (s : Fin spec.services.length) : View spec.topics := ⟨w.toShared, w.own s⟩

/-- One step of the whole: one party acts, or one millisecond goes by. -/
inductive Event (spec : Spec) where
  | act (s : Fin spec.services.length) (a : Act spec.services[s])
  | external (x : Fin spec.externals.length) (messages : List (spec.topics.One × Val))
  | clock

namespace World

/-- The clock waits for every service. -/
def can (w : World spec) : Event spec → Prop
  | .act s a => a.can (w.view s) = true
  | .external x messages => canSay spec.externals[x].toParty w.toShared messages = true
  | .clock => ∀ s, mayWait spec.services[s] (w.view s) 1 = true

def after (w : World spec) : Event spec → World spec
  | .act s a =>
      { toShared := w.toShared.say (a.says (w.view s))
        own := fun t => if t = s then a.own (w.view s) else w.own t }
  | .external _ messages => { w with toShared := w.toShared.say messages }
  | .clock => { w with toShared := w.toShared.wait 1 }

end World

/-- **What is assumed of the companies outside**: they keep their promises as they speak. -/
def externalsPromise (w : World spec) : Event spec → Prop
  | .external x messages => brokenBySaying spec.externals[x].toParty w.toShared messages = []
  | _ => True

/-- They meet the deadlines that the clock leaves behind. -/
def externalsMeet (w : World spec) : Event spec → Prop
  | .clock => ∀ x : Fin spec.externals.length, missed spec.externals[x].toParty w.toShared 1 = []
  | _ => True

/-- The worlds a run leads to while the companies outside keep their word. Of the services nothing is
assumed. -/
inductive World.Reached : World spec → Prop where
  | start (now : Int) :
      World.Reached { now, step := 0, sent := [], own := fun s => (Meaning.start spec.services[s] now).toOwn }
  | step {w : World spec} {e : Event spec} : World.Reached w → w.can e → externalsPromise w e →
      externalsMeet w e → World.Reached (w.after e)

/-- A step of the whole, as one service sees it. -/
def Event.seenBy (w : World spec) (s : Fin spec.services.length) : Event spec → Move spec.services[s]
  | .act t a => if h : t = s then .own (h ▸ a) else .other spec.services[t].party (a.says (w.view t))
  | .external x messages => .other spec.externals[x].toParty messages
  | .clock => .clock

/-- **What has to be shown of a spec**, one party at a time. The questions of a spec show it; nothing else
is asked. -/
structure Right (spec : Spec) : Prop where
  services : ∀ s : Fin spec.services.length, RightAlone spec.services[s] (spec.others s)
  externals : ∀ x, x ∈ spec.externals → CanKeepWord x.toParty spec.outside spec.parties

/-- A step of the whole changes what a service has as the step it sees does. -/
theorem seen_after (w : World spec) (s : Fin spec.services.length) (e : Event spec) :
    (w.after e).view s = after (w.view s) (e.seenBy w s) := by
  cases e with
  | act t a =>
    by_cases h : t = s
    · subst h; simp [World.after, World.view, Event.seenBy, after]
    · simp [World.after, World.view, Event.seenBy, after, h, Ne.symm h]
  | external => rfl
  | clock => rfl

private theorem mem_others {s t : Fin spec.services.length} (h : t ≠ s) :
    spec.services[t].party ∈ spec.others s :=
  List.mem_append_left _ (List.mem_map.2 ⟨t, by simp [h], rfl⟩)

private theorem external_mem (s : Fin spec.services.length) (x : Fin spec.externals.length) :
    spec.externals[x].toParty ∈ spec.others s :=
  List.mem_append_right _ (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)

/-- What an own act does not break, its promises are among. -/
private theorem kept_of_own {s : Service spec.topics} {v : View spec.topics} {a : Act s}
    (h : broken s v (.own a) = []) : brokenBySaying s.party v.toShared (a.says v) = [] := by
  simp only [broken, List.append_eq_nil_iff] at h; exact h.2.1.1

private theorem met_of_clock {s : Service spec.topics} {v : View spec.topics}
    (h : broken s v .clock = []) : missed s.party v.toShared 1 = [] := by
  simp only [broken, brokenByWaiting, List.append_eq_nil_iff] at h; exact h.2.1

private theorem brokenNow_nil {s : Service spec.topics} {v : View spec.topics} {m : Move s}
    (h : broken s v m = []) : brokenNow s (after v m) = [] := by
  cases m with
  | own a => exact (List.append_eq_nil_iff.1 h).1
  | other p ms => exact h
  | clock => exact (List.append_eq_nil_iff.1 h).1

/-- One step of the whole is a step that each service may expect of the others. -/
private theorem seen_next (right : ∀ s : Fin spec.services.length, RightAlone spec.services[s] (spec.others s))
    {w : World spec} (hw : ∀ s, Reached spec.services[s] (spec.others s) (w.view s)) {e : Event spec}
    (can : w.can e) (promise : externalsPromise w e) (s : Fin spec.services.length) :
    Next spec.services[s] (spec.others s) (w.view s) (e.seenBy w s) := by
  cases e with
  | act t a =>
    have mine : Next spec.services[t] (spec.others t) (w.view t) (.own a) := ⟨can, trivial, trivial⟩
    by_cases h : t = s
    · subst h; simpa [Event.seenBy] using mine
    · have hk := kept_of_own ((right t).step _ _ (hw t) mine)
      simp only [Event.seenBy, h, ↓reduceDIte]
      exact ⟨says_canSay (hw t).fits can, mem_others h, hk⟩
  | external x ms => exact ⟨can, external_mem s x, promise⟩
  | clock => exact ⟨can s, trivial, trivial⟩

/-- As the clock leaves an instant, every service meets what falls due in it. Each is asked by the state
before the clock moves, so none rests on another's deadline of the same instant. -/
private theorem services_meet
    (right : ∀ s : Fin spec.services.length, RightAlone spec.services[s] (spec.others s))
    {w : World spec} (hw : ∀ s, Reached spec.services[s] (spec.others s) (w.view s))
    (can : w.can .clock) (s : Fin spec.services.length) :
    missed spec.services[s].party w.toShared 1 = [] :=
  met_of_clock (v := w.view s) ((right s).step (w.view s) .clock (hw s)
    (seen_next right hw (e := .clock) can trivial s))

private theorem meets_all
    (right : ∀ s : Fin spec.services.length, RightAlone spec.services[s] (spec.others s))
    {w : World spec} (hw : ∀ s, Reached spec.services[s] (spec.others s) (w.view s))
    (can : w.can .clock) (meet : externalsMeet w .clock) :
    ∀ p, p ∈ spec.parties → missed p w.toShared 1 = [] := fun p hp => by
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp <;>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  · exact services_meet right hw can ⟨i, hi⟩
  · exact meet ⟨i, hi⟩

private theorem others_sub (s : Fin spec.services.length) : ∀ p, p ∈ spec.others s → p ∈ spec.parties :=
  fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hp
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    · exact List.mem_append_right _ hp

/-- In a world that a run leads to, each service is in a state that its own runs lead to. -/
theorem seen_reached (right : ∀ s : Fin spec.services.length, RightAlone spec.services[s] (spec.others s))
    {w : World spec} (h : w.Reached) : ∀ s, Reached spec.services[s] (spec.others s) (w.view s) := by
  induction h with
  | start now => exact fun s => .start now
  | @step w e _ can promise meet ih =>
    intro s
    rw [seen_after]
    have next := seen_next right ih can promise
    refine .step (ih s) (next s) ?_
    cases e with
    | act t a => by_cases h : t = s <;> simp [Event.seenBy, h, othersMeet]
    | external => trivial
    | clock => exact fun p hp => meets_all right ih can meet p (others_sub s p hp)

/-- And what all can see is what a run of parties that keep their word leads to. -/
theorem shared_reached (right : ∀ s : Fin spec.services.length, RightAlone spec.services[s] (spec.others s))
    {w : World spec} (h : w.Reached) : SharedReached spec.parties w.toShared := by
  induction h with
  | start now => exact .start now
  | @step w e hw can promise meet ih =>
    have seen := seen_reached right hw
    have party : ∀ t : Fin spec.services.length, spec.services[t].party ∈ spec.parties := fun t =>
      List.mem_append_left _ (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    have outside : ∀ x : Fin spec.externals.length, spec.externals[x].toParty ∈ spec.parties := fun x =>
      List.mem_append_right _ (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    cases e with
    | act t a =>
      have says := says_canSay (seen t).fits (a := a) can
      have kept := kept_of_own ((right t).step _ (.own a) (seen t) ⟨can, trivial, trivial⟩)
      exact SharedReached.say (sh := w.toShared) ih (party t) says kept
    | external x ms => exact .say ih (outside x) can promise
    | clock => exact .clock ih (meets_all right seen can meet)

/-- **Nothing is broken in the whole.** Take any run of all services together in which the companies
outside keep their word. If each service is right alone, then no service breaks a promise, an `ensures`,
an `always` or a deadline in any step of it, and each company outside can always meet what it owes.

In the last step too the companies are only asked to keep their promises: that they miss a deadline in
the same instant excuses nobody. -/
theorem together (right : Right spec) {w : World spec} (run : w.Reached) :
    (∀ s : Fin spec.services.length, brokenNow spec.services[s] (w.view s) = []) ∧
    (∀ e, w.can e → externalsPromise w e →
      ∀ s : Fin spec.services.length, broken spec.services[s] (w.view s) (e.seenBy w s) = []) ∧
    (∀ x, x ∈ spec.externals → CanMeet x.toParty spec.outside w.toShared) := by
  have seen := seen_reached right.services run
  have steps : ∀ {w : World spec}, w.Reached → ∀ e, w.can e → externalsPromise w e →
      ∀ s : Fin spec.services.length, broken spec.services[s] (w.view s) (e.seenBy w s) = [] :=
    fun h e can promise s => (right.services s).step _ _ (seen_reached right.services h s)
      (seen_next right.services (seen_reached right.services h) can promise s)
  refine ⟨fun s => ?_, steps run, fun x hx => right.externals x hx _ (shared_reached right.services run)⟩
  cases run with
  | start now => exact (right.services s).start now
  | @step w e hw can promise _ =>
    rw [seen_after]
    exact brokenNow_nil (steps hw e can promise s)

end Tazuna.Meaning
