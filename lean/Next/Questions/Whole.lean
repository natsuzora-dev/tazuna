import Next.Questions.Near
import Next.Questions.Cover

/-! **The questions of a spec are enough.** Where all of a service are true it is right alone, and so the
whole is right by `together`. Where some are not, `hold_together` says what still holds, and of what. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

/-! ## One service -/

section

variable {ts : Topics} {kept : RuleOf → Prop} {s : Service ts} {around : Around ts} {v : View ts}

/-- **A step breaks no rule whose questions are all true**, where it was not broken before and none of the
rules was that those questions take as given. -/
theorem step_kept (known : Known kept s around v) {m : Move s} (hc : can v m = true)
    (fair : Fair kept around.others v m) {t : Target} (was : t ∉ brokenNow s v)
    (shown : Shown kept (questions s around) t) : t ∉ broken s v m := by
  have part : ∀ {qs : List Question}, (∀ q, q ∈ qs → q ∈ questions s around) → Shown kept qs t := shown.of_sub
  cases m with
  | own a =>
    cases a with
    | command i ask =>
      exact command_kept known hc was (part fun q h => by
        simp only [questions, List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inl (.inl ⟨_, List.getElem_mem _, h⟩))))
    | hear i key =>
      exact hear_kept known hc (part fun q h => by
        simp only [questions, List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inl (.inr ⟨_, List.getElem_mem _, h⟩))))
    | fire f key =>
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

theorem start_nil (h : brokenStart s = []) (now : Int) : brokenNow s (start s now) = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun t ht => by have := start_sub now t ht; rw [h] at this; cases this

end

/-- **One service.** Where it breaks nothing as it starts and all its questions are true, it is right alone. -/
theorem service_kept {ts : Topics} {s : Service ts} {around : Around ts} (start : brokenStart s = [])
    (all : ∀ q, q ∈ questions s around → q.True) : RightAlone s (around.others.map (·.party)) := by
  let every : RuleOf → Prop := fun _ => _root_.True
  have fair : ∀ {v m}, Next s (around.others.map (·.party)) v m → Fair every around.others v m := fun {v m} next => by
    cases m with
    | other p ms =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 next.byOthers
      refine ⟨q, hq, rfl, fun t _ ht => ?_⟩
      have : brokenBySaying q.party v.toShared ms = [] := next.promised
      rw [this] at ht; cases ht
    | _ => trivial
  have nothing : ∀ {v m}, Known every s around v → Next s (around.others.map (·.party)) v m → broken s v m = [] :=
    fun known next => List.eq_nil_iff_forall_not_mem.2 fun t =>
      step_kept known next.can (fair next) (known.now t trivial) fun q hq _ e he hp =>
        all q hq e he fun p hm => hp p hm fun _ _ => trivial
  have known : ∀ {v}, Reached s (around.others.map (·.party)) v → Known every s around v := fun h => by
    induction h with
    | start now => exact known_start now fun t _ ht => by rw [start_nil start now] at ht; cases ht
    | @step v m _ next meets ih =>
      refine ih.step next.can (fair next) ?_ fun t _ ht => by rw [nothing ih next] at ht; cases ht
      cases m with
      | clock =>
        intro q hq t _ ht
        have : missed q.party v.toShared 1 = [] := meets _ (List.mem_map.2 ⟨q, hq, rfl⟩)
        rw [this] at ht; cases ht
      | _ => trivial
  exact ⟨start_nil start, fun v m h next => nothing (known h) next⟩

/-! ## The whole -/

variable {spec : Spec}

/-- A service, among the others. -/
def around (spec : Spec) (i : Fin spec.services.length) : Around spec.topics where
  me := .service i
  others := ((List.finRange spec.services.length).filter (· != i)).map (fun (j : Fin _) => ⟨spec.services[j].party, .service j⟩) ++
    outsidePeers spec
  near := nearOf spec i

/-- Every question of one service of the spec. -/
def questionsOf (spec : Spec) (i : Fin spec.services.length) : List Question :=
  questions spec.services[i] (around spec i)

theorem outsidePeers_parties : (outsidePeers spec).map (·.party) = spec.outside := by
  rw [outsidePeers, List.map_map]
  exact List.ext_getElem (by simp [Spec.outside]) fun n h1 h2 => by simp [Spec.outside]

theorem around_others (i : Fin spec.services.length) : (around spec i).others.map (·.party) = spec.others i := by
  rw [around, List.map_append, List.map_map, outsidePeers_parties, Spec.others]; rfl

/-! ### What a run breaks -/

/-- What a party breaks as the whole starts. -/
def brokenAtStart (spec : Spec) (now : Int) : RuleOf → Prop
  | ⟨.service i, t⟩ => ∃ h : i < spec.services.length, t ∈ brokenNow spec.services[i] (Meaning.start spec.services[i] now)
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
      Without these { now, step := 0, sent := [], own := fun s => (Meaning.start spec.services[s] now).toOwn }
  | step {w : World spec} {e : Event spec} : Without these w → w.can e →
      (∀ r, these r → ¬ brokenIn w e r) → Without these (w.after e)

/-- Of fewer rules less is said. -/
theorem Without.mono {these those : RuleOf → Prop} (sub : ∀ r, those r → these r) {w : World spec}
    (h : Without these w) : Without those w := by
  induction h with
  | start now hn => exact .start now fun r hr => hn r (sub r hr)
  | step _ can hn ih => exact .step ih can fun r hr => hn r (sub r hr)

/-- A run in which the companies outside keep their word is one in which none of their rules was broken. -/
theorem without_of_reached {these : RuleOf → Prop} (outside : ∀ r, these r → ∃ x, r.who = .outside x)
    {w : World spec} (h : w.Reached) : Without these w := by
  induction h with
  | start now =>
    refine .start now fun r hr => ?_
    obtain ⟨_, _⟩ := r
    obtain ⟨x, rfl⟩ := outside _ hr
    exact id
  | @step w e _ can promise meet ih =>
    refine .step ih can fun r hr => ?_
    obtain ⟨_, t⟩ := r
    obtain ⟨x, rfl⟩ := outside _ hr
    rintro ⟨h, hb⟩
    cases e with
    | act => exact hb
    | external y ms =>
      obtain ⟨rfl, hb⟩ := hb
      have promise : brokenBySaying spec.externals[x].toParty w.toShared ms = [] := promise
      rw [promise] at hb; cases hb
    | clock =>
      have meet : missed spec.externals[x].toParty w.toShared 1 = [] := meet ⟨x, h⟩
      change t ∈ missed spec.externals[x].toParty w.toShared 1 at hb
      rw [meet] at hb; cases hb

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
    (promises : ∀ r, these r → brokenIn w e r → (∃ topic rule, r.target = .promise topic rule) → r.who = .service i) :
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
  (∀ x, r.who ≠ .outside x) ∧ ∀ i : Fin spec.services.length, r.who = .service i →
    r.target ∉ brokenStart spec.services[i] ∧ Shown these (questionsOf spec i) r.target

/-- **One step.** Take rules of which each is assumed or is shown by the others of them. Where none was broken
yet, a step breaks one that is not assumed only if it breaks an assumed promise too: that a deadline is
missed as the clock goes on excuses nobody in that step. -/
theorem holds_in_step {assumed : RuleOf → Prop} (shown : ∀ r, these r → assumed r ∨ ShownBy spec these r)
    {w : World spec} (h : Without these w) {e : Event spec} (can : w.can e)
    (promises : ∀ r, assumed r → (∃ topic rule, r.target = .promise topic rule) → ¬ brokenIn w e r)
    {r : RuleOf} (hr : these r) (ha : ¬ assumed r) : ¬ brokenIn w e r := by
  have known := all_known h
  have can' := world_fits.seen_can (world_fits h) can
  /- a service is judged by what the others say, and they each by what they say themselves -/
  have one : ∀ {r}, these r → ¬ assumed r → (∀ i : Fin spec.services.length, r.who = .service i →
      Fair these (around spec i).others (w.view i) (e.seenBy w i)) → ¬ brokenIn w e r := fun {r} hr ha fair hb => by
    obtain ⟨hx, hs⟩ := (shown r hr).resolve_left ha
    obtain ⟨who, t⟩ := r
    cases who with
    | outside x => exact hx x rfl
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

/-- **A spec whose questions are all true is right**, where each company outside can keep its word. -/
theorem right_of_questions
    (start : ∀ i : Fin spec.services.length, brokenStart spec.services[i] = [])
    (all : ∀ i, ∀ q, q ∈ questionsOf spec i → q.True)
    (externals : ∀ x, x ∈ spec.externals → CanKeepWord x.toParty spec.outside spec.parties) : Right spec where
  services i := around_others i ▸ service_kept (start i) (all i)
  externals := externals

end Tazuna.Questions
