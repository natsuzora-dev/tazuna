import Next.Meaning.Goes
import Next.Meaning.Together

/-! **Time never stops in the whole.** That nothing is broken in any run would say little if the runs all
ended at some instant: from any world, finitely many acts lead to one where the clock may go on and the
companies outside owe nothing. First each service does what it must, then each company settles what it owes. No
service has to hear in the same instant what a company says, so that holds up nobody. -/

namespace Tazuna.Meaning

open Tazuna.Core

variable {spec : Spec}

private abbrev waits (w : World spec) (t : Fin spec.services.length) : Prop :=
  mayWait spec.services[t] (w.view t) 1 = true

/-- What others say holds up no service in the instant they say it. -/
private theorem waits_said {ts : Topics} {s : Service ts} (hd : Delays s) {v : View ts}
    {ms : List (ts.One × Val)} (h : mayWait s v 1 = true) :
    mayWait s { v with toShared := v.toShared.say ms } 1 = true := by
  have all := List.all_eq_true.1 h
  refine List.all_eq_true.2 fun x hx => ?_
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    have old := fun y (hy : y ∈ lastArrivals i v) =>
      all y (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, hy⟩))
    have := hd i hi
    unfold lastArrivals at hx old
    generalize i.lateBy = late at hx old this
    cases late with
    | noLimit => cases hx
    | atMost m =>
      have : m ≠ 0 := fun h0 => this (by rw [h0])
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨he, hp⟩ := List.mem_filter.1 he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
        refine decide_eq_true ?_
        show v.now + 1 ≤ v.now + (m : Int)
        omega
      · exact old _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, hp⟩, rfl⟩)
  · exact all x (List.mem_append_right _ hx)

/-- What a service does while the clock stands holds up no other. -/
private theorem waits_act (delays : ∀ t : Fin spec.services.length, Delays spec.services[t]) {w : World spec}
    {s : Fin spec.services.length} (a : Act spec.services[s]) {t : Fin spec.services.length} (ht : t ≠ s)
    (h : waits w t) : waits (w.after (.act s a)) t := by
  unfold waits
  rw [seen_after]
  simp only [Event.seenBy, Ne.symm ht, ↓reduceDIte]
  exact waits_said (delays t) h

/-- What time needs of the runs in which nothing was broken: a step breaks nothing of a service, unless a
company outside breaks a promise in it; and whenever a deadline of a company is due, the company can meet it. -/
structure Endless (spec : Spec) : Prop where
  keeps : ∀ {w : World spec}, w.Unbroken → ∀ e, w.can e → (∀ r, r.Outside → r.IsPromise → ¬ brokenIn w e r) →
    ∀ r, ¬ r.Outside → ¬ brokenIn w e r
  meets : ∀ {w : World spec}, w.Unbroken → ∀ x, x ∈ spec.externals → ∀ d, d ∈ x.deadlines →
    CanMeet x.toParty spec.outside w.toShared d

private theorem Endless.step (endless : Endless spec) {w : World spec} (r : w.Unbroken) {e : Event spec}
    (hc : w.can e) (none : ∀ r : RuleOf, r.Outside → ¬ brokenIn w e r) : ∀ r, True → ¬ brokenIn w e r := fun q _ =>
  (Classical.em q.Outside).elim (none q) (endless.keeps r e hc (fun q ho _ => none q ho) q)

private theorem Endless.act (endless : Endless spec) {w : World spec} (r : w.Unbroken)
    {s : Fin spec.services.length} {a : Act spec.services[s]} (hc : w.can (.act s a)) :
    ∀ r, True → ¬ brokenIn w (.act s a) r := endless.step r hc (by
  rintro ⟨_, t⟩ ⟨x, rfl⟩ ⟨_, hb⟩; exact hb)

private theorem services_done (endless : Endless spec)
    (delays : ∀ t : Fin spec.services.length, Delays spec.services[t]) :
    ∀ (todo : List (Fin spec.services.length)) {w : World spec}, w.Unbroken →
      ∃ w' : World spec, w'.Unbroken ∧ w'.now = w.now ∧ ∀ t, t ∈ todo → waits w' t
  | [], w, r => ⟨w, r, rfl, nofun⟩
  | s :: todo, w, r => by
      obtain ⟨w₁, r₁, h₁, done⟩ := services_done endless delays todo r
      have seen : ∀ (w : World spec) (a : Act spec.services[s]), (w.after (.act s a)).view s = after (w.view s) (.own a) :=
        fun w a => by rw [seen_after]; simp [Event.seenBy]
      let I : View spec.topics → Prop := fun v => ∃ w : World spec, w.view s = v ∧ w.Unbroken ∧ ∀ t, t ∈ todo → t ≠ s → waits w t
      have moves : Moves spec.services[s] I :=
        { fits := fun _ ⟨w, hv, r, _⟩ => hv ▸ world_fits r s
          act := fun _ a ⟨w, hv, r, done⟩ hc => by
            subst hv
            exact ⟨w.after (.act s a), seen w a, .step (e := .act s a) r hc (endless.act r hc),
              fun t ht hs => waits_act delays a hs (done t ht hs)⟩
          goes := fun _ j k ⟨w, hv, r, _⟩ hc hl => by
            subst hv
            refine Classical.byContradiction fun hg => ?_
            refine endless.act r (a := .fire j k) hc ⟨.service s, .timeStands⟩ trivial ⟨s.isLt, ?_⟩
            have : (Event.act s (.fire j k)).seenBy w s = .own (.fire j k) := by simp [Event.seenBy]
            change _ ∈ broken spec.services[s] (w.view s) ((Event.act s (.fire j k)).seenBy w s)
            rw [this]
            refine List.mem_append_right _ (List.mem_append_right _ ?_)
            simp only [brokenTime, hl, Bool.not_true, Bool.false_or, hg]
            exact List.mem_singleton.2 rfl }
      obtain ⟨u, ⟨w₂, rfl, r₂, others⟩, h₂, hc⟩ := time_goes_on moves (delays s) (v := w₁.view s)
        ⟨w₁, rfl, r₁, fun t ht _ => done t ht⟩
      refine ⟨w₂, r₂, Eq.trans h₂ h₁, fun t ht => ?_⟩
      by_cases h : t = s
      · subst h; exact hc
      · exact others t ((List.mem_cons.1 ht).resolve_left h) h

/-- As the clock leaves this instant the companies outside miss no deadline. -/
private def Met (w : World spec) : Prop := ∀ x : Fin spec.externals.length, missed spec.externals[x].toParty w.toShared 1 = []

/-- What the companies outside still owe in this instant is all in this list. -/
private def OwedIn (w : World spec) (l : List (Deadline spec.topics × Timed)) : Prop :=
  ∀ x, x ∈ spec.externals → ∀ d, d ∈ x.deadlines → ∀ e, e ∈ unmetOf d w.toShared 1 → (d, e) ∈ l

private theorem outside_done (endless : Endless spec)
    (delays : ∀ t : Fin spec.services.length, Delays spec.services[t]) : ∀ (n : Nat)
    (l : List (Deadline spec.topics × Timed)) {w : World spec}, l.length = n → w.Unbroken → OwedIn w l →
    (∀ t, waits w t) → ∃ w' : World spec, w'.Unbroken ∧ w'.now = w.now ∧ (∀ t, waits w' t) ∧ Met w' := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l w hl r owed ready
    by_cases meet : Met w
    · exact ⟨w, r, rfl, ready, meet⟩
    · obtain ⟨x, hx⟩ := Classical.not_forall.1 meet
      obtain ⟨_, hx⟩ := List.exists_mem_of_ne_nil _ hx
      obtain ⟨d, hd, _⟩ := List.mem_map.1 hx
      obtain ⟨hd, he⟩ := List.mem_filter.1 hd
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (unmetOf d w.toShared 1) fun h => by simp [h] at he
      have hmem : spec.externals[x] ∈ spec.externals := List.getElem_mem _
      obtain ⟨ms, hc, hp, settled, no_new⟩ :=
        endless.meets r _ hmem d hd e he
      have owed' : OwedIn (w.after (.external x ms)) (l.filter (· ≠ (d, e))) := by
        intro y hy d' hd' e' he'
        refine List.mem_filter.2 ⟨owed y hy d' hd' e' (no_new _ (List.mem_map.2 ⟨y, hy, rfl⟩) d' hd' e' he'),
          decide_eq_true fun h => ?_⟩
        cases h
        exact settled he'
      have less : (l.filter (· ≠ (d, e))).length < n := hl ▸
        List.length_filter_lt_length_iff_exists.2 ⟨(d, e), owed _ hmem d hd e he, by simp⟩
      have r' : (w.after (.external x ms)).Unbroken := .step (e := .external x ms) r hc (endless.step r hc (by
        rintro ⟨_, t⟩ ⟨y, rfl⟩ ⟨_, rfl, hb⟩; exact List.not_mem_nil (Eq.subst (motive := (t ∈ ·)) hp hb)))
      have ready' : ∀ t, waits (w.after (.external x ms)) t := fun t => waits_said (v := w.view t) (delays t) (ready t)
      exact ih _ less _ (w := w.after (.external x ms)) rfl r' owed' ready'

/-- **From any such world the clock can be made to go on**, in the same instant, and nothing is broken as it does. -/
theorem time_never_stops (endless : Endless spec)
    (delays : ∀ t : Fin spec.services.length, Delays spec.services[t]) {w : World spec} (r : w.Unbroken) :
    ∃ w' : World spec, w'.Unbroken ∧ w'.now = w.now ∧ w'.can .clock ∧ ∀ r, ¬ brokenIn w' .clock r := by
  obtain ⟨w₁, r₁, h₁, ready⟩ := services_done endless delays (List.finRange _) r
  obtain ⟨w₂, r₂, h₂, ready, meet⟩ := outside_done endless delays _
    (spec.externals.flatMap fun x => x.deadlines.flatMap fun d => (unmetOf d w₁.toShared 1).map (d, ·)) rfl r₁
    (fun x hx d hd e he => List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨d, hd, List.mem_map.2 ⟨e, he, rfl⟩⟩⟩)
    fun t => ready t (List.mem_finRange t)
  refine ⟨w₂, r₂, h₂.trans h₁, ready, fun r => endless.step r₂ (e := .clock) ready (fun r ho hb => ?_) r trivial⟩
  obtain ⟨_, t⟩ := r
  obtain ⟨x, rfl⟩ := ho
  obtain ⟨hx, hb⟩ := hb
  exact List.not_mem_nil (Eq.subst (motive := (t ∈ ·)) (meet ⟨x, hx⟩) hb)

end Tazuna.Meaning
