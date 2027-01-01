import Tazuna.Questions.Cover
import Tazuna.Questions.Rules

/-! **The questions of a spec are enough.** Of rules whose questions are true `hold_together` says that they
hold in all runs of the whole, and `alone_kept` that they hold in those of a service among others that are anyone
who keeps their word. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

/-! ## One service -/

section

variable {ts : Topics} {kept : RuleOf → Prop} {s : Service ts} {around : Around ts} {v : View ts}

/-- **A step breaks no rule whose questions are all true**, where it was not broken before and none of the
rules was that those questions take as given. -/
theorem step_kept (known : Known kept s around v) {m : Move s} (hc : can v m = true)
    (fair : Fair kept around.others v m) {t : Target} (was : t ∉ brokenNow s v)
    (shown : AllTrue kept (questions s around) t) : t ∉ broken s v m := by
  have part : ∀ {qs : List Question}, (∀ q, q ∈ qs → q ∈ questions s around) → AllTrue kept qs t := shown.of_sub
  cases m with
  | own a =>
    cases a with
    | command i ask =>
      exact command_kept known hc was (part fun q h => by
        simp only [questions, List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inl (.inl ⟨i, List.mem_finRange _, h⟩))))
    | arrival i key =>
      exact hear_kept known hc (part fun q h => by
        simp only [questions, List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inl (.inr ⟨i, List.mem_finRange _, h⟩))))
    | timer f key =>
      exact fire_kept known hc (part fun q h => by
        simp only [questions, List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inr ⟨f, List.mem_finRange _, h⟩)))
  | other p ms =>
    obtain ⟨q, hq, rfl, keeps⟩ := fair
    exact other_kept known hq hc keeps was (part fun x h => by
      simp only [questions, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨q, hq, h⟩))
  | clock =>
    exact tick_kept known hc was (part fun x h => List.mem_append_right _ h)

/-- What is broken at a start is broken at the start that was run. -/
theorem start_sub (now : Int) : ∀ t, t ∈ brokenNow s (start s now) → t ∈ brokenStart s := fun t ht => by
  rcases List.mem_append.1 ht with ht | ht
  · exact List.mem_append_left _ ht
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    obtain ⟨hi, hl⟩ := List.mem_filter.1 hi
    refine List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, ?_⟩, rfl⟩)
    unfold lastFirings at hl
    unfold isLimited
    cases hd : i.lateBy with
    | noLimit => simp [hd] at hl
    | atMost n =>
      rw [hd] at hl
      cases hrows : dueRows i (start s 0).data with
      | nil =>
        change (!((dueRows i (start s 0).data).map _).all _) = true at hl
        rw [hrows] at hl; cases hl
      | cons => rfl

/-- **One service.** Rules of it that are not broken at its start, and whose questions are true where only these
rules are given, are never broken in a run of the service alone while the others keep promises and deadlines.
Who the others are is not asked: it need not be what is written of them. -/
theorem alone_kept (shown : ∀ t, kept ⟨around.me, t⟩ → t ∉ brokenStart s ∧ AllTrue kept (questions s around) t)
    (h : Reached s (around.others.map (·.party)) v) :
    Known kept s around v ∧ ∀ m, Next s (around.others.map (·.party)) v m → ∀ t, kept ⟨around.me, t⟩ → t ∉ broken s v m := by
  have fair : ∀ {v m}, Next s (around.others.map (·.party)) v m → Fair kept around.others v m := fun {v m} next => by
    cases m with
    | other p ms =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 next.byOthers
      refine ⟨q, hq, rfl, fun t _ ht => ?_⟩
      have : brokenBySaying q.party v.toShared ms = [] := next.promised
      rw [this] at ht; cases ht
    | _ => trivial
  have never : ∀ {v}, Known kept s around v → ∀ m, Next s (around.others.map (·.party)) v m →
      ∀ t, kept ⟨around.me, t⟩ → t ∉ broken s v m := fun known _ next t ht =>
    step_kept known next.can (fair next) (known.now t ht) (shown t ht).2
  suffices known : Known kept s around v from ⟨known, never known⟩
  induction h with
  | start now => exact known_start now fun t ht hb => (shown t ht).1 (start_sub now t hb)
  | @step v m _ next meets ih =>
    refine ih.step next.can (fair next) ?_ (never ih m next)
    cases m with
    | clock =>
      intro q hq t _ ht
      have : missed q.party v.toShared 1 = [] := meets _ (List.mem_map.2 ⟨q, hq, rfl⟩)
      rw [this] at ht; cases ht
    | _ => trivial

end

/-! ## The whole -/

variable {spec : Spec}

theorem questions_who {spec : Spec} {i : Fin spec.services.length} :
    ∀ q, q ∈ questionsOf spec i → q.rule.who = .service i := fun q hq => by
  have acts : ∀ {leaf : List Ty → Type} {a : Input spec.services[i] leaf} {what labels stated},
      ∀ q, q ∈ a.questions (Questions.around spec i) what labels stated → q.rule.who = .service i := fun q hq => by
    obtain ⟨g, _, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq; rfl
  simp only [questionsOf, questions, List.mem_append, List.mem_flatMap] at hq
  rcases hq with (((⟨c, _, hq⟩ | ⟨h, _, hq⟩) | ⟨f, _, hq⟩) | ⟨p, _, hq⟩) | hq
  · exact acts q hq
  · exact acts q hq
  · exact acts q hq
  · unfold other at hq
    dsimp only at hq; split at hq
    · cases hq
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 hq; rfl
  · rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨d, _, rfl⟩ := List.mem_map.1 hq <;> rfl

theorem outsidePeers_parties : (outsidePeers spec).map (·.party) = spec.outside := by
  rw [outsidePeers, List.map_map]
  exact List.ext_getElem (by simp [Spec.outside]) fun n h1 h2 => by simp [Spec.outside]

theorem everyone_parties : (everyone spec).map (·.party) = spec.parties := by
  rw [everyone, List.map_append, outsidePeers_parties, List.map_map, Spec.parties]
  exact congrArg (· ++ _) (List.ext_getElem (by simp) fun n h1 h2 => by simp)

theorem around_others (i : Fin spec.services.length) : (around spec i).others.map (·.party) = spec.others i := by
  rw [around, List.map_append, List.map_map, outsidePeers_parties, Spec.others]; rfl

/-! ### What the parties say, and what falls due -/

section

variable {these : RuleOf → Prop}

private theorem seen_self (w : World spec) (j : Fin spec.services.length) (a : Act spec.services[j]) :
    (Event.act j a).seenBy w j = .own a := by simp [Event.seenBy]

/-- A promise that a service breaks as it acts is one that it breaks in this step. -/
private theorem says_broken {w : World spec} {j : Fin spec.services.length} {a : Act spec.services[j]} {t : Target}
    (h : t ∈ brokenBySaying spec.services[j].party w.toShared (a.says (w.view j))) :
    brokenIn w (.act j a) ⟨.service j, t⟩ := by
  refine ⟨j.isLt, ?_⟩
  change t ∈ broken spec.services[j] (w.view j) ((Event.act j a).seenBy w j)
  rw [seen_self]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))

/-- A deadline that a party misses as the clock goes on is one that it breaks in this step. -/
private theorem missed_broken {w : World spec} {q : Peer spec.topics}
    (hq : (∃ j : Fin spec.services.length, q = ⟨spec.services[j].party, .service j⟩) ∨ q ∈ outsidePeers spec) {t : Target}
    (h : t ∈ missed q.party w.toShared 1) : brokenIn w .clock ⟨q.who, t⟩ := by
  rcases hq with ⟨j, rfl⟩ | hq
  · exact ⟨j.isLt, List.mem_append_right _ (List.mem_append_left _ h)⟩
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hq; exact ⟨x.isLt, h⟩

private theorem mem_around {i : Fin spec.services.length} {q : Peer spec.topics} (h : q ∈ (around spec i).others) :
    (∃ j : Fin spec.services.length, q = ⟨spec.services[j].party, .service j⟩) ∨ q ∈ outsidePeers spec := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; exact .inl ⟨j, rfl⟩
  · exact .inr h

/-- A step in which nobody breaks one of these promises is one that the service may expect. -/
private theorem seen_fair {w : World spec} {e : Event spec} {i : Fin spec.services.length}
    (promises : ∀ r, these r → brokenIn w e r → r.IsPromise → r.who = .service i) :
    Fair these (around spec i).others (w.view i) (e.seenBy w i) := by
  have named : ∀ {p : Party spec.topics} {ms} {t : Target}, t ∈ brokenBySaying p w.toShared ms →
      ∃ topic rule, t = .promise topic rule := fun h => by
    simp only [brokenBySaying, brokenPromises, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ⟨_, _, rfl⟩
  cases e with
  | act j a =>
    by_cases h : j = i
    · simp [Event.seenBy, h, Fair]
    · simp only [Event.seenBy, h, ↓reduceDIte]
      refine ⟨⟨spec.services[j].party, .service j⟩, List.mem_append_left _ (List.mem_map.2 ⟨j, by simp [h], rfl⟩), rfl,
        fun t ht hb => h ?_⟩
      have := promises _ ht (says_broken hb) (named hb)
      exact Fin.ext (Who.service.inj this)
  | external x ms =>
    refine ⟨⟨spec.externals[x].toParty, .outside x⟩, List.mem_append_right _ (List.mem_map.2 ⟨x, List.mem_finRange _, rfl⟩),
      rfl, fun t ht hb => ?_⟩
    have := promises _ ht ⟨x.isLt, rfl, hb⟩ (named hb)
    cases this
  | clock => trivial

private theorem seen_meets {w : World spec} {e : Event spec} {i : Fin spec.services.length}
    (none : ∀ r, these r → ¬ brokenIn w e r) : Meets these (around spec i).others (w.view i) (e.seenBy w i) := by
  cases e with
  | act t a => by_cases h : t = i <;> simp [Event.seenBy, h, Meets]
  | external => trivial
  | clock => exact fun q hq t ht hm => none _ ht (missed_broken (mem_around hq) hm)

/-- What the questions of each service take as given of these rules, where none of them was broken. -/
private theorem all_known {w : World spec} (h : Without these w) : ∀ i : Fin spec.services.length,
    Known these spec.services[i] (around spec i) (w.view i) := by
  induction h with
  | start now hn => exact fun i => known_start now fun t ht hb => hn _ ht ⟨i.isLt, hb⟩
  | @step w e hw can hn ih =>
    intro i
    rw [seen_after]
    exact (ih i).step (world_fits.seen_can (world_fits hw) can i)
      (seen_fair fun r hr hb _ => absurd hb (hn r hr)) (seen_meets hn) fun t ht hb => hn _ ht ⟨i.isLt, hb⟩

/-- **What a rule of a service has to show for itself**, where only these rules are given: it is not broken as
the service starts, and all questions about it are true. -/
def ShownBy (spec : Spec) (these : RuleOf → Prop) (r : RuleOf) : Prop :=
  ¬ r.Outside ∧ ∀ i : Fin spec.services.length, r.who = .service i →
    r.target ∉ brokenStart spec.services[i] ∧ AllTrue these (questionsOf spec i) r.target

/-- **One step.** Take rules of which each is assumed or is shown by the others of them. Where none was broken
yet, a step breaks one that is not assumed only if it breaks an assumed promise too: that a deadline is
missed as the clock goes on excuses nobody in that step. -/
theorem holds_in_step {assumed : RuleOf → Prop} (shown : ∀ r, these r → assumed r ∨ ShownBy spec these r)
    {w : World spec} (h : Without these w) {e : Event spec} (can : w.can e)
    (promises : ∀ r, assumed r → r.IsPromise → ¬ brokenIn w e r)
    {r : RuleOf} (hr : these r) (ha : ¬ assumed r) : ¬ brokenIn w e r := by
  have known := all_known h
  have can' := world_fits.seen_can (world_fits h) can
  /- a service is judged by what the others say, and they each by what they say themselves -/
  have one : ∀ {r}, these r → ¬ assumed r → (∀ i : Fin spec.services.length, r.who = .service i →
      Fair these (around spec i).others (w.view i) (e.seenBy w i)) → ¬ brokenIn w e r := fun {r} hr ha fair hb => by
    obtain ⟨hx, hs⟩ := (shown r hr).resolve_left ha
    obtain ⟨who, t⟩ := r
    cases who with
    | outside x => exact hx ⟨x, rfl⟩
    | service i =>
      obtain ⟨hi, hb⟩ := hb
      exact step_kept (known ⟨i, hi⟩) (can' ⟨i, hi⟩) (fair ⟨i, hi⟩ rfl) ((known ⟨i, hi⟩).now t hr)
        (hs ⟨i, hi⟩ rfl).2 hb
  refine one hr ha fun i _ => seen_fair fun r hr hb hp => ?_
  refine Classical.byContradiction fun hi => ?_
  have ha : ¬ assumed r := fun ha => promises r ha hp hb
  refine one hr ha (fun j hj => ?_) hb
  /- whoever broke a promise in this step is the one that acted -/
  obtain ⟨who, t⟩ := r
  obtain rfl : who = .service j := hj
  obtain ⟨topic, rule, rfl⟩ : ∃ topic rule, t = .promise topic rule := hp
  obtain ⟨_, hb⟩ := hb
  have never : ∀ v, .promise topic rule ∉ brokenNow spec.services[j] v := fun v h => by
    rcases List.mem_append.1 h with h | h <;> obtain ⟨_, _, h⟩ := List.mem_map.1 h <;> cases h
  cases e with
  | act k a =>
    by_cases h : k = j
    · subst h; rw [seen_self]; trivial
    · simp only [Event.seenBy, Fin.getElem_fin, h, ↓reduceDIte] at hb
      exact absurd hb (never _)
  | external x ms => exact absurd hb (never _)
  | clock => trivial

/-- **What holds, and of what.** Take rules of any parties, of which each is assumed or is shown by the others
of them: all its questions are true where only these rules are given. In a run in which none of the assumed
ones is broken, none of them is, whatever happens to all other rules of the spec. -/
theorem hold_together {assumed : RuleOf → Prop} (shown : ∀ r, these r → assumed r ∨ ShownBy spec these r)
    {w : World spec} (h : Without assumed w) : Without these w := by
  induction h with
  | start now hn =>
    refine .start now fun r hr hb => (shown r hr).elim (fun ha => hn r ha hb) fun ⟨_, hs⟩ => ?_
    obtain ⟨who, t⟩ := r
    cases who with
    | outside => exact hb
    | service i =>
      obtain ⟨hi, hb⟩ := hb
      exact (hs ⟨i, hi⟩ rfl).1 (start_sub now t hb)
  | step _ can hn ih =>
    exact .step ih can fun r hr hb => (Classical.em (assumed r)).elim (fun ha => hn r ha hb) fun ha =>
      holds_in_step shown ih can (fun r ha _ => hn r ha) hr ha hb

/-- What all can see, in such a run, for whoever stands among the parties of the spec. -/
theorem all_shared {w : World spec} (h : Without these w) {peers : List (Peer spec.topics)}
    (spoken : ∀ q, q ∈ peers ↔ (∃ j : Fin spec.services.length, q = ⟨spec.services[j].party, .service j⟩) ∨
      q ∈ outsidePeers spec) : SharedKnown these peers w.toShared := by
  induction h with
  | start now => exact .start _ now
  | @step w e hw can hn ih =>
    cases e with
    | act j a =>
      exact ih.say ((spoken _).2 (.inl ⟨j, rfl⟩)) (says_canSay (world_fits hw j) can) fun t ht hb =>
        hn _ ht (says_broken hb)
    | external x ms =>
      exact ih.say (q := ⟨spec.externals[x].toParty, .outside x⟩)
        ((spoken _).2 (.inr (List.mem_map.2 ⟨x, List.mem_finRange _, rfl⟩))) can fun t ht hb =>
          hn _ ht ⟨x.isLt, rfl, hb⟩
    | clock => exact ih.wait fun q hq t ht hb => hn _ ht (missed_broken ((spoken q).1 hq) hb)

end

end Tazuna.Questions
