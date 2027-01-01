import Tazuna.Meaning.Kept

/-! All services of a spec at once, and what each party breaks in a step of the whole. `Without` is what every
verdict about a spec speaks of: the worlds of the runs in which some rules were not broken. -/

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

/-- A step of the whole, as one service sees it. -/
def Event.seenBy (w : World spec) (s : Fin spec.services.length) : Event spec → Move spec.services[s]
  | .act t a => if h : t = s then .own (h ▸ a) else .other spec.services[t].party (a.says (w.view t))
  | .external x messages => .other spec.externals[x].toParty messages
  | .clock => .clock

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

/-! ## What a run breaks -/

/-- A party of a spec, by its place there. -/
inductive Who where
  | service (i : Nat)
  | outside (x : Nat)
  deriving DecidableEq, Repr, Hashable

/-- A rule of a party of the spec. -/
structure RuleOf where
  who : Who
  target : Target
  deriving DecidableEq, Repr

/-- Of a company outside. -/
def RuleOf.Outside (r : RuleOf) : Prop := ∃ x, r.who = .outside x

/-- It is judged as a message leaves. -/
def RuleOf.IsPromise (r : RuleOf) : Prop := ∃ topic rule, r.target = .promise topic rule

/-- What a party breaks as the whole starts. -/
def brokenAtStart (spec : Spec) (now : Int) : RuleOf → Prop
  | ⟨.service i, t⟩ => ∃ h : i < spec.services.length, t ∈ brokenNow spec.services[i] (start spec.services[i] now)
  | ⟨.outside _, _⟩ => False

/-- What a party breaks in a step of the whole: a company outside a promise as it speaks, and a deadline as
the clock leaves the instant. -/
def brokenIn (w : World spec) (e : Event spec) : RuleOf → Prop
  | ⟨.service i, t⟩ => ∃ h : i < spec.services.length, t ∈ broken spec.services[i] (w.view ⟨i, h⟩) (e.seenBy w ⟨i, h⟩)
  | ⟨.outside x, t⟩ => ∃ h : x < spec.externals.length, match e with
    | .external y ms => y = ⟨x, h⟩ ∧ t ∈ brokenBySaying spec.externals[x].toParty w.toShared ms
    | .clock => t ∈ missed spec.externals[x].toParty w.toShared 1
    | .act .. => False

/-- **The worlds of the runs in which none of these rules was broken.** Of all other rules, of services and
of companies outside, nothing is assumed: they may have been broken. -/
inductive Without (these : RuleOf → Prop) : World spec → Prop where
  | start (now : Int) : (∀ r, these r → ¬ brokenAtStart spec now r) →
      Without these { now, step := 0, sent := [], own := fun s => (start spec.services[s] now).toOwn }
  | step {w : World spec} {e : Event spec} : Without these w → w.can e →
      (∀ r, these r → ¬ brokenIn w e r) → Without these (w.after e)

/-- Of fewer rules less is said. -/
theorem Without.mono {these those : RuleOf → Prop} (sub : ∀ r, those r → these r) {w : World spec}
    (h : Without these w) : Without those w := by
  induction h with
  | start now hn => exact .start now fun r hr => hn r (sub r hr)
  | step _ can hn ih => exact .step ih can fun r hr => hn r (sub r hr)

/-- The worlds of the runs in which nothing was broken. -/
abbrev World.Unbroken (w : World spec) : Prop := Without (fun _ => True) w

/-- What is in a world is of its type, whatever was broken. -/
theorem world_fits {these : RuleOf → Prop} {w : World spec} (h : Without these w) :
    ∀ i : Fin spec.services.length, Fits spec.services[i] (w.view i) := by
  induction h with
  | start now => exact fun i => start_fits _ now
  | @step w e _ can _ ih => exact fun i => by rw [seen_after]; exact after_fits (ih i) (seen_can ih can i)
where
  seen_can {w : World spec} (fits : ∀ i : Fin spec.services.length, Fits spec.services[i] (w.view i))
      {e : Event spec} (hc : w.can e) (i : Fin spec.services.length) :
      Meaning.can (w.view i) (e.seenBy w i) = true := by
    cases e with
    | act t a =>
      by_cases h : t = i
      · subst h; simpa [Event.seenBy] using (show Meaning.can (w.view t) (.own a) = true from hc)
      · simp only [Event.seenBy, h, ↓reduceDIte]; exact says_canSay (fits t) hc
    | external x ms => exact hc
    | clock => exact hc i

end Tazuna.Meaning
