import Tazuna.Meaning.Kept

/-! A clock line of a trace says that an hour went by, and the meaning speaks of one millisecond at a
time. Doing them at once is the same, the deadlines passed on the way included, so how a recorder cuts
time into lines changes nothing. -/

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics} {s : Service ts} {v : View ts}

theorem wait_wait (v : View ts) (m n : Nat) : (v.wait m).wait n = v.wait (m + n) := by
  simp [View.wait, Shared.wait, Int.add_assoc]

/-- The clock may go on by `n` where at each millisecond on the way it may go on by one. -/
theorem mayWait_iff {n : Nat} :
    mayWait s v n = true ∧ 0 < n ↔ (∀ k, k < n → can (v.wait k) (.clock (s := s)) = true) ∧ 0 < n := by
  refine and_congr_left fun hn => ?_
  have same : ∀ k, can (v.wait k) (.clock (s := s)) = (s.hears.flatMap (lastArrivals · v) ++
      s.timers.flatMap (lastFirings · v.data)).all (v.now + k + 1 ≤ ·) := fun _ => rfl
  simp only [same]
  unfold mayWait
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h k hk x hx; have := h x hx; omega
  · intro h x hx; have := h (n - 1) (by omega) x hx; omega

private theorem unmet_split {m past : Ty} {due : Term [m, .instant] (.opt .instant)}
    {done : Term [m, past] .bool} {after : List Timed} {p : Val} {now : Int} {n : Nat} :
    (unmet due done after p now n).isEmpty = false ↔
      ∃ k, k < n ∧ (unmet due done after p (now + k) 1).isEmpty = false := by
  have some_iff : ∀ {l : List Timed}, l.isEmpty = false ↔ ∃ e, e ∈ l := fun {l} => by cases l <;> simp
  simp only [some_iff, unmet, List.mem_filter, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, ⟨t, ht, hl, hr⟩, hd⟩
    exact ⟨(t - now).toNat, by omega, e, he, ⟨t, ht, by omega, by omega⟩, hd⟩
  · rintro ⟨k, hk, e, he, ⟨t, ht, hl, hr⟩, hd⟩
    exact ⟨e, he, ⟨t, ht, by omega, by omega⟩, hd⟩

/-- A deadline is missed on the way where it is missed in one of its instants. -/
theorem missed_iff {p : Party ts} {sh : Shared ts} {n : Nat} {x : Target} :
    x ∈ missed p sh n ↔ ∃ k, k < n ∧ x ∈ missed p (sh.wait k) 1 := by
  simp only [missed, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨d, ⟨hd, h⟩, rfl⟩
    obtain ⟨k, hk, h⟩ := unmet_split.1 h
    exact ⟨k, hk, d, ⟨hd, h⟩, rfl⟩
  · rintro ⟨k, hk, d, ⟨hd, h⟩, rfl⟩
    exact ⟨d, ⟨hd, unmet_split.2 ⟨k, hk, h⟩⟩, rfl⟩

theorem missedOwn_iff {n : Nat} {x : Target} :
    x ∈ missedOwn s v n ↔ ∃ k, k < n ∧ x ∈ missedOwn s (v.wait k) 1 := by
  simp only [missedOwn, missedAmong, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨d, ⟨hd, h⟩, rfl⟩
    obtain ⟨k, hk, h⟩ := unmet_split.1 h
    exact ⟨k, hk, d, ⟨hd, h⟩, rfl⟩
  · rintro ⟨k, hk, d, ⟨hd, h⟩, rfl⟩
    exact ⟨d, ⟨hd, unmet_split.2 ⟨k, hk, h⟩⟩, rfl⟩

/-- Where the clock may go on, what holds of a state holds on the way: `always` has no clock, and no row
is too late that the clock waits for. -/
private theorem now_same {k n : Nat} (h : mayWait s v n = true) (hk : k ≤ n) :
    brokenNow s (v.wait k) = (fail s.always (v.data, v.ownPast, ())).map .always := by
  have none : tooLate s (v.wait k) = [] := by
    simp only [tooLate, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false,
      List.all_eq_true, decide_eq_true_eq]
    intro t ht x hx
    have := List.all_eq_true.1 h x (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, hx⟩))
    simp only [decide_eq_true_eq] at this
    show v.now + (k : Int) ≤ x
    omega
  unfold brokenNow
  rw [none, List.append_nil]; rfl

/-- **`n` milliseconds at once are `n` times one.** What is broken in them is what is broken in one of
them. -/
theorem waiting_at_once {n : Nat} (hn : 0 < n) (h : mayWait s v n = true) {x : Target} :
    x ∈ brokenByWaiting s v n ↔ ∃ k, k < n ∧ x ∈ broken s (v.wait k) .clock := by
  have now : ∀ k, k ≤ n → brokenNow s (v.wait k) = (fail s.always (v.data, v.ownPast, ())).map .always :=
    fun _ => now_same h
  simp only [broken, brokenByWaiting, wait_wait, List.mem_append, missed_iff (n := n), missedOwn_iff (n := n)]
  constructor
  · rintro (hx | ⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
    · exact ⟨0, hn, .inl (by rw [now _ (by omega)]; rwa [now _ (Nat.le_refl _)] at hx)⟩
    · exact ⟨k, hk, .inr (.inl hx)⟩
    · exact ⟨k, hk, .inr (.inr hx)⟩
  · rintro ⟨k, hk, hx | hx | hx⟩
    · exact .inl (by rw [now _ (Nat.le_refl _)]; rwa [now _ (by omega)] at hx)
    · exact .inr (.inl ⟨k, hk, hx⟩)
    · exact .inr (.inr ⟨k, hk, hx⟩)

/-- A run of the service may do the same: the others are asked for each deadline on the way. -/
theorem Reached.wait {others : List (Party ts)} {n : Nat} (r : Reached s others v)
    (h : mayWait s v n = true) (meet : ∀ p, p ∈ others → missed p v.toShared n = []) :
    Reached s others (v.wait n) := by
  induction n with
  | zero => simpa [View.wait, Shared.wait] using r
  | succ n ih =>
    have all := List.all_eq_true.1 h
    simp only [decide_eq_true_eq] at all
    have before := ih (List.all_eq_true.2 fun x hx => by
      have := all x hx; simp only [decide_eq_true_eq]; omega) fun p hp =>
      List.eq_nil_iff_forall_not_mem.2 fun x hx => by
        obtain ⟨k, hk, hx⟩ := missed_iff.1 hx
        have := missed_iff.2 ⟨k, Nat.lt_succ_of_lt hk, hx⟩
        rw [meet p hp] at this; cases this
    have next : Next s others (v.wait n) .clock :=
      ⟨List.all_eq_true.2 fun x hx => by
        have := all x hx
        rw [decide_eq_true_eq]
        show v.now + (n : Int) + 1 ≤ x
        omega, trivial, trivial⟩
    rw [← wait_wait]
    exact .step before next fun p hp => List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have := missed_iff.2 ⟨n, Nat.lt_succ_self n, hx⟩
      rw [meet p hp] at this; cases this

end Tazuna.Meaning
