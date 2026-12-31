import Next.Questions.Cover

/-! **The questions of a spec are enough.** Where all of a service are true it is right alone, and so the
whole is right by `together`. Where some are not, `until_open` says what still holds. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

/-! ## One service -/

section

variable {ts : Topics} {s : Service ts} {others : List (Peer ts)} {v : View ts}

/-- **A step breaks no rule whose questions are all true**, from a state in which nothing was broken. -/
theorem step_kept (known : Known s (withSelf s others) v) {m : Move s} (hc : can v m = true)
    (fair : Fair others v m) {t : Target} (shown : Shown (questions s others) t) : t ∉ broken s v m := by
  have part : ∀ {qs : List Question}, (∀ q, q ∈ qs → q ∈ questions s others) → Shown qs t := shown.of_sub
  cases m with
  | own a =>
    cases a with
    | command i ask =>
      exact command_kept known hc (part fun q h => by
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
    obtain ⟨q, hq, rfl, kept⟩ := fair
    exact other_kept known hq hc kept (part fun x h => by
      simp only [questions, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨q, hq, h⟩))
  | clock =>
    exact tick_kept known hc (part fun x h => List.mem_append_right _ h)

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

/-- **One service.** Where it breaks nothing as it starts and all its questions are true, it is right alone,
whomever of the others the questions take at their word: `RightAlone` takes them all. -/
theorem service_kept {ts : Topics} {s : Service ts} {peers : List (Peer ts)} (start : brokenStart s = [])
    (all : ∀ q, q ∈ questions s peers → q.True) : RightAlone s (peers.map (·.party)) := by
  have fair : ∀ {v m}, Next s (peers.map (·.party)) v m → Fair peers v m := fun {v m} next => by
    cases m with
    | other p ms =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 next.byOthers
      exact ⟨q, hq, rfl, fun _ => next.promised⟩
    | _ => trivial
  have nothing : ∀ {v m}, Known s (withSelf s peers) v → Next s (peers.map (·.party)) v m → broken s v m = [] :=
    fun known next => List.eq_nil_iff_forall_not_mem.2 fun t =>
      step_kept known next.can (fair next) fun q hq _ => all q hq
  have known : ∀ {v}, Reached s (peers.map (·.party)) v → Known s (withSelf s peers) v := fun h => by
    induction h with
    | start now => exact known_start now (start_nil start now)
    | @step v m _ next meets ih =>
      refine ih.step next.can (fair next) ?_ (nothing ih next)
      cases m with
      | clock => exact fun q hq _ => meets _ (List.mem_map.2 ⟨q, hq, rfl⟩)
      | _ => trivial
  exact ⟨start_nil start, fun v m h next => nothing (known h) next⟩

/-! ## The whole -/

variable {spec : Spec}

/-- Whose word the questions of each service take: of which services, and of which companies outside. Any
choice is sound. Less makes a verdict rest on less; too little leaves a rule open. -/
structure Trust (spec : Spec) where
  service : Fin spec.services.length → Fin spec.services.length → Bool
  external : Fin spec.services.length → Fin spec.externals.length → Bool

def Trust.all (spec : Spec) : Trust spec := ⟨fun _ _ => true, fun _ _ => true⟩

/-- The others of a service, each with whether its word is taken. -/
def peersOf (spec : Spec) (trust : Trust spec) (i : Fin spec.services.length) : List (Peer spec.topics) :=
  ((List.finRange spec.services.length).filter (· != i)).map
      (fun j => ⟨spec.services[j].party, trust.service i j⟩) ++
    (List.finRange spec.externals.length).map fun x => ⟨spec.externals[x].toParty, trust.external i x⟩

/-- Every question of one service of the spec. -/
def questionsOf (spec : Spec) (trust : Trust spec) (i : Fin spec.services.length) : List Question :=
  questions spec.services[i] (peersOf spec trust i)

theorem peersOf_others {trust : Trust spec} (i : Fin spec.services.length) :
    (peersOf spec trust i).map (·.party) = spec.others i := by
  have : (List.finRange spec.externals.length).map (fun x => spec.externals[x].toParty) = spec.outside :=
    List.ext_getElem (by simp [Spec.outside]) fun n h1 h2 => by simp [Spec.outside]
  rw [peersOf, List.map_append, List.map_map, List.map_map, Spec.others, ← this]; rfl

/-- **A rule of a service that is still open**: it is broken at a start, or not all its questions are true. -/
def Open (spec : Spec) (trust : Trust spec) (i : Fin spec.services.length) (t : Target) : Prop :=
  t ∈ brokenStart spec.services[i] ∨ ∃ q, q ∈ questionsOf spec trust i ∧ q.target = t ∧ ¬ q.True

theorem shown_of_closed {trust : Trust spec} {i : Fin spec.services.length} {t : Target}
    (h : ¬ Open spec trust i t) : Shown (questionsOf spec trust i) t := fun q hq ht =>
  Classical.byContradiction fun hn => h (.inr ⟨q, hq, ht, hn⟩)

/-- The worlds that a run leads to in which the companies outside keep their word and no service ever broke
one of `these` rules. -/
inductive Without (these : Fin spec.services.length → Target → Prop) : World spec → Prop where
  | start (now : Int) : (∀ i, ∀ t, t ∈ brokenNow spec.services[i] (Meaning.start spec.services[i] now) → ¬ these i t) →
      Without these { now, step := 0, sent := [], own := fun s => (Meaning.start spec.services[s] now).toOwn }
  | step {w : World spec} {e : Event spec} : Without these w → w.can e → externalsPromise w e →
      externalsMeet w e →
      (∀ i, ∀ t, t ∈ broken spec.services[i] (w.view i) (e.seenBy w i) → ¬ these i t) → Without these (w.after e)

/-- Of fewer rules less is said. -/
theorem Without.mono {these those : Fin spec.services.length → Target → Prop}
    (sub : ∀ i t, those i t → these i t) {w : World spec} (h : Without these w) : Without those w := by
  induction h with
  | start now hn => exact .start now fun i t ht hs => hn i t ht (sub i t hs)
  | step _ can promise meet hn ih => exact .step ih can promise meet fun i t ht hs => hn i t ht (sub i t hs)

/-- What is in a world is of its type, whatever was broken. -/
theorem world_fits {these : Fin spec.services.length → Target → Prop} {w : World spec} (h : Without these w) :
    ∀ i : Fin spec.services.length, Fits spec.services[i] (w.view i) := by
  induction h with
  | start now => exact fun i => start_fits _ now
  | @step w e _ can _ _ _ ih => exact fun i => by rw [seen_after]; exact after_fits (ih i) (seen_can ih can i)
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

section

variable {trust : Trust spec} {these : Fin spec.services.length → Prop}

private theorem mem_peers {i j : Fin spec.services.length} (h : j ≠ i) :
    ⟨spec.services[j].party, trust.service i j⟩ ∈ peersOf spec trust i :=
  List.mem_append_left _ (List.mem_map.2 ⟨j, by simp [h], rfl⟩)

private theorem outside_mem {i : Fin spec.services.length} (x : Fin spec.externals.length) :
    ⟨spec.externals[x].toParty, trust.external i x⟩ ∈ peersOf spec trust i :=
  List.mem_append_right _ (List.mem_map.2 ⟨x, List.mem_finRange _, rfl⟩)

/-- A step in which nobody whose word is taken breaks a promise is one that the service may expect. -/
private theorem seen_fair {w : World spec} {e : Event spec} (promise : externalsPromise w e)
    {i : Fin spec.services.length}
    (kept : ∀ j a, e = .act j a → j ≠ i → trust.service i j = true →
      brokenBySaying spec.services[j].party w.toShared (a.says (w.view j)) = []) :
    Fair (peersOf spec trust i) (w.view i) (e.seenBy w i) := by
  cases e with
  | act t a =>
    by_cases h : t = i
    · simp [Event.seenBy, h, Fair]
    · simp only [Event.seenBy, h, ↓reduceDIte]
      exact ⟨_, mem_peers h, rfl, fun hk => kept t a rfl h hk⟩
  | external x ms => exact ⟨_, outside_mem x, rfl, fun _ => promise⟩
  | clock => trivial

private theorem says_of_own {s : Service spec.topics} {v : View spec.topics} {a : Act s} {t : Target}
    (h : t ∈ brokenBySaying s.party v.toShared (a.says v)) : t ∈ broken s v (.own a) :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))

private theorem seen_self (w : World spec) (j : Fin spec.services.length) (a : Act spec.services[j]) :
    (Event.act j a).seenBy w j = .own a := by simp [Event.seenBy]

private theorem met_of_wait {s : Service spec.topics} {v : View spec.topics} {t : Target}
    (h : t ∈ missed s.party v.toShared 1) : t ∈ broken s v .clock :=
  List.mem_append_right _ (List.mem_append_left _ h)

/-- Every service of the set knows what its questions take as given, where nothing of the set was broken. -/
private theorem all_known (closed : ∀ i j, these i → trust.service i j = true → j ≠ i → these j) {w : World spec}
    (h : Without (fun i _ => these i) w) : ∀ i, these i →
      Known spec.services[i] (withSelf spec.services[i] (peersOf spec trust i)) (w.view i) := by
  have none : ∀ {l : List Target} {i}, these i → (∀ t, t ∈ l → ¬ these i) → l = [] := fun hi h =>
    List.eq_nil_iff_forall_not_mem.2 fun t ht => h t ht hi
  induction h with
  | start now hn => exact fun i hi => known_start now (none hi (hn i))
  | @step w e hw can promise meet hn ih =>
    intro i hi
    rw [seen_after]
    refine (ih i hi).step (world_fits.seen_can (world_fits hw) can i) (seen_fair promise fun j a he hj hk => ?_) ?_
      (none hi (hn i))
    · subst he
      have hn := hn j
      rw [seen_self] at hn
      exact none (closed i j hi hk hj) fun t ht => hn t (says_of_own ht)
    · cases e with
      | act t a => by_cases h : t = i <;> simp [Event.seenBy, h, Meets]
      | external => trivial
      | clock =>
        intro q hq hk
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
          have hj : j ≠ i := by simpa using hj
          exact none (closed i j hi hk hj) fun t ht => hn j t (met_of_wait ht)
        · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hq
          exact meet x

/-- **One step.** Where nothing of these services was broken yet, and the step breaks no open rule of
theirs, it breaks none. -/
theorem open_step (closed : ∀ i j, these i → trust.service i j = true → j ≠ i → these j) {w : World spec}
    (h : Without (fun i _ => these i) w) {e : Event spec} (can : w.can e) (promise : externalsPromise w e)
    (hn : ∀ j, ∀ t, t ∈ broken spec.services[j] (w.view j) (e.seenBy w j) → these j → ¬ Open spec trust j t)
    {i : Fin spec.services.length} (hi : these i) :
    ∀ t, t ∉ broken spec.services[i] (w.view i) (e.seenBy w i) := by
  intro t ht
  have known := all_known closed h
  have can' := world_fits.seen_can (world_fits h) can
  /- first whoever acts, by itself -/
  have own : ∀ j a, e = .act j a → these j → ∀ t, t ∉ broken spec.services[j] (w.view j) (.own a) :=
    fun j a he hj t' ht' => by
      subst he
      have hn := hn j
      rw [seen_self] at hn
      exact step_kept (known j hj) (m := .own a) can trivial (shown_of_closed fun ho => hn t' ht' hj ho) ht'
  refine step_kept (known i hi) (can' i) (seen_fair promise fun j a he hj hk => ?_)
    (shown_of_closed fun ho => hn i t ht hi ho) ht
  exact List.eq_nil_iff_forall_not_mem.2 fun t ht => own j a he (closed i j hi hk hj) t (says_of_own ht)

/-- **What holds while some rules are open.** Take any services that take only each other's word. In a run in
which none of them breaks one of its open rules, none of them breaks any rule. So up to the first step in
which an open rule is broken, every rule that is closed holds. -/
theorem until_open (closed : ∀ i j, these i → trust.service i j = true → j ≠ i → these j) {w : World spec}
    (h : Without (fun i t => these i ∧ Open spec trust i t) w) : Without (fun i _ => these i) w := by
  induction h with
  | start now hn => exact .start now fun i t ht hi => hn i t ht ⟨hi, .inl (start_sub now t ht)⟩
  | step _ can promise meet hn ih =>
    exact .step ih can promise meet fun i t ht hi =>
      open_step closed ih can promise (fun j u hu hj ho => hn j u hu ⟨hj, ho⟩) hi t ht

end

/-- **A spec whose questions are all true is right**, where each company outside can keep its word. -/
theorem right_of_questions {trust : Trust spec}
    (start : ∀ i : Fin spec.services.length, brokenStart spec.services[i] = [])
    (all : ∀ i, ∀ q, q ∈ questionsOf spec trust i → q.True)
    (externals : ∀ x, x ∈ spec.externals → CanKeepWord x.toParty spec.outside spec.parties) : Right spec where
  services i := peersOf_others (trust := trust) i ▸ service_kept (start i) (all i)
  externals := externals

end Tazuna.Questions
