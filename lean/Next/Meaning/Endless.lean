import Next.Meaning.Goes
import Next.Meaning.Together

/-! **Time never stops in the whole.** `together` says that nothing is broken in any run. It would say
little if the runs all ended at some instant: from any world, finitely many acts lead to one where the
clock may go on and the companies outside owe nothing. First each service does what it must, then each
company settles what it owes. No service has to hear in the same instant what a company says,
so that holds up nobody. -/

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

/-- What a service does while the clock stands, done in the whole. -/
private theorem in_whole (delays : ∀ t : Fin spec.services.length, Delays spec.services[t])
    {s : Fin spec.services.length} {v u : View spec.topics} (h : Acts spec.services[s] v u) :
    ∀ {w : World spec}, w.Reached → w.view s = v → ∃ w' : World spec, w'.Reached ∧ w'.view s = u ∧
      w'.now = w.now ∧ ∀ t, t ≠ s → waits w t → waits w' t := by
  induction h with
  | none => exact fun {w} r hv => ⟨w, r, hv, rfl, fun _ _ h => h⟩
  | @act v u a hc _ ih =>
    intro w r hv
    subst hv
    have seen : (w.after (.act s a)).view s = after (w.view s) (.own a) := by
      rw [seen_after]; simp [Event.seenBy]
    obtain ⟨w', r', hu, hn, others⟩ := ih (.step (e := .act s a) r hc trivial trivial) seen
    refine ⟨w', r', hu, hn, fun t ht h => others t ht ?_⟩
    unfold waits
    rw [seen_after]
    simp only [Event.seenBy, Ne.symm ht, ↓reduceDIte]
    exact waits_said (delays t) h

private theorem services_done (right : Right spec)
    (delays : ∀ t : Fin spec.services.length, Delays spec.services[t]) :
    ∀ (todo : List (Fin spec.services.length)) {w : World spec}, w.Reached →
      ∃ w' : World spec, w'.Reached ∧ w'.now = w.now ∧ ∀ t, t ∈ todo → waits w' t
  | [], w, r => ⟨w, r, rfl, nofun⟩
  | s :: todo, w, r => by
      obtain ⟨w₁, r₁, h₁, done⟩ := services_done right delays todo r
      obtain ⟨u, hu, hc⟩ := time_goes_on (right.services s) (delays s) (seen_reached right.services r₁ s)
      obtain ⟨w₂, r₂, hv, h₂, others⟩ := in_whole delays hu r₁ rfl
      refine ⟨w₂, r₂, h₂.trans h₁, fun t ht => ?_⟩
      by_cases h : t = s
      · subst h; unfold waits; rw [hv]; exact hc
      · exact others t h (done t ((List.mem_cons.1 ht).resolve_left h))

/-- What the companies outside still owe in this instant is all in this list. -/
private def OwedIn (w : World spec) (l : List (Deadline spec.topics × Timed)) : Prop :=
  ∀ x, x ∈ spec.externals → ∀ d, d ∈ x.deadlines → ∀ e, e ∈ unmetOf d w.toShared 1 → (d, e) ∈ l

private theorem outside_done (right : Right spec)
    (delays : ∀ t : Fin spec.services.length, Delays spec.services[t]) : ∀ (n : Nat)
    (l : List (Deadline spec.topics × Timed)) {w : World spec}, l.length = n → w.Reached → OwedIn w l →
    (∀ t, waits w t) → ∃ w' : World spec, w'.Reached ∧ w'.now = w.now ∧ (∀ t, waits w' t) ∧
      externalsMeet w' .clock := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l w hl r owed ready
    by_cases meet : externalsMeet w .clock
    · exact ⟨w, r, rfl, ready, meet⟩
    · obtain ⟨x, hx⟩ := Classical.not_forall.1 meet
      obtain ⟨_, hx⟩ := List.exists_mem_of_ne_nil _ hx
      obtain ⟨d, hd, _⟩ := List.mem_map.1 hx
      obtain ⟨hd, he⟩ := List.mem_filter.1 hd
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (unmetOf d w.toShared 1) fun h => by simp [h] at he
      have hmem : spec.externals[x] ∈ spec.externals := List.getElem_mem _
      obtain ⟨ms, hc, hp, settled, no_new⟩ :=
        right.externals _ hmem _ (shared_reached right.services r) d hd e he
      have owed' : OwedIn (w.after (.external x ms)) (l.filter (· ≠ (d, e))) := by
        intro y hy d' hd' e' he'
        refine List.mem_filter.2 ⟨owed y hy d' hd' e' (no_new _ (List.mem_map.2 ⟨y, hy, rfl⟩) d' hd' e' he'),
          decide_eq_true fun h => ?_⟩
        cases h
        exact settled he'
      have less : (l.filter (· ≠ (d, e))).length < n := hl ▸
        List.length_filter_lt_length_iff_exists.2 ⟨(d, e), owed _ hmem d hd e he, by simp⟩
      have r' : (w.after (.external x ms)).Reached := .step (e := .external x ms) r hc hp trivial
      have ready' : ∀ t, waits (w.after (.external x ms)) t := fun t => waits_said (v := w.view t) (delays t) (ready t)
      exact ih _ less _ (w := w.after (.external x ms)) rfl r' owed' ready'

/-- **From any world of a run the clock can be made to go on**, in the same instant, with all kept. -/
theorem time_never_stops (right : Right spec)
    (delays : ∀ t : Fin spec.services.length, Delays spec.services[t]) {w : World spec} (r : w.Reached) :
    ∃ w' : World spec, w'.Reached ∧ w'.now = w.now ∧ w'.can .clock ∧ externalsMeet w' .clock := by
  obtain ⟨w₁, r₁, h₁, ready⟩ := services_done right delays (List.finRange _) r
  obtain ⟨w₂, r₂, h₂, ready, meet⟩ := outside_done right delays _
    (spec.externals.flatMap fun x => x.deadlines.flatMap fun d => (unmetOf d w₁.toShared 1).map (d, ·)) rfl r₁
    (fun x hx d hd e he => List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨d, hd, List.mem_map.2 ⟨e, he, rfl⟩⟩⟩)
    fun t => ready t (List.mem_finRange t)
  exact ⟨w₂, r₂, h₂.trans h₁, ready, meet⟩

end Tazuna.Meaning
