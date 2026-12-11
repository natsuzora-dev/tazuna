import Tazuna.Semantics.Run

/-! A deadline is judged per
step: a `then` event in the same step as its trigger counts, whatever their order inside the step, since that order is
the semantics' canonical one and a verdict resting on it would rest on an order the spec does not write. -/

namespace Tazuna.Ir

structure Moment (e : Ty) where
  time : Int
  events : List e.den0

def Result.moment {v : ServiceV} (r : Result v) : Moment v.event := ⟨r.state.now, r.events⟩

def Step.optionInt : (Ty.option (.point .ms)).den0 → Option Int
  | .inl (d, ()) => some (show Int from d)
  | .inr _ => none

namespace DeadlineV

variable {r e : Ty} (deadline : DeadlineV r e)

def opens (ev : e.den0) : Bool := Ty.toBool (deadline.after.fn (ev, ()))

def meets (trigger : e.den0) (m : Moment e) : Bool := m.events.any fun ev => Ty.toBool (deadline.then_.fn (trigger, ev, ()))

def Violated (ms : List (Moment e)) : Prop :=
  ∃ i j trigger, ∃ (hij : i < j) (hj : j < ms.length), trigger ∈ ms[i].events ∧ deadline.opens trigger = true ∧
    ms[j].time > ms[i].time + (deadline.withinNat : Int) ∧ ∀ m (_ : i ≤ m) (hm : m < j), deadline.meets trigger ms[m] = false

def late (trigger : e.den0) (t0 : Int) : List (Moment e) → Bool
  | [] => false
  | m :: ms => decide (m.time > t0 + (deadline.withinNat : Int)) || (!deadline.meets trigger m && late trigger t0 ms)

def violated : List (Moment e) → Bool
  | [] => false
  | m :: ms => m.events.any (fun ev => deadline.opens ev && !deadline.meets ev m && deadline.late ev m.time ms) || violated ms

theorem late_iff (trigger : e.den0) (t0 : Int) : (ms : List (Moment e)) → (deadline.late trigger t0 ms = true ↔
    ∃ j, ∃ (hj : j < ms.length), ms[j].time > t0 + (deadline.withinNat : Int) ∧
      ∀ m (hm : m < j), deadline.meets trigger ms[m] = false)
  | [] => by simp [late]
  | m :: ms => by
    simp only [late, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', late_iff trigger t0 ms]
    constructor
    · rintro (h | ⟨hq, j, hj, ht, hm⟩)
      · exact ⟨0, by simp, h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · refine ⟨j + 1, by simpa using hj, ht, fun k hk => ?_⟩
        cases k with
        | zero => exact hq
        | succ k => exact hm k (by omega)
    · rintro ⟨j, hj, ht, hm⟩
      cases j with
      | zero => exact .inl ht
      | succ j => exact .inr ⟨hm 0 (by omega), j, by simpa using hj, ht, fun k hk => hm (k + 1) (by omega)⟩

theorem violated_iff : (ms : List (Moment e)) → (deadline.violated ms = true ↔ deadline.Violated ms)
  | [] => by simp [violated, Violated]
  | m :: ms => by
    simp only [violated, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', violated_iff ms,
      late_iff]
    constructor
    · rintro (⟨ev, hev, ⟨hp, hq⟩, j, hj, ht, hm⟩ | ⟨i, j, ev, hij, hj, hev, hp, ht, hm⟩)
      · refine ⟨0, j + 1, ev, by omega, by simpa using hj, hev, hp, ht, fun k _ hk => ?_⟩
        cases k with
        | zero => exact hq
        | succ k => exact hm k (by omega)
      · exact ⟨i + 1, j + 1, ev, by omega, by simpa using hj, hev, hp, ht, fun k hk hkj => by
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          exact hm k (by omega) (by omega)⟩
    · rintro ⟨i, j, ev, hij, hj, hev, hp, ht, hm⟩
      cases i with
      | zero =>
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact .inl ⟨ev, hev, ⟨hp, hm 0 (Nat.le_refl _) hij⟩, j, by simpa using hj, ht,
          fun k hk => hm (k + 1) (by omega) (by omega)⟩
      | succ i =>
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact .inr ⟨i, j, ev, by omega, by simpa using hj, hev, hp, ht, fun k hk hkj => hm (k + 1) (by omega) (by omega)⟩

/-- The deadline the records keep for the trigger, as `deadline` gives it: none once the trigger waits no more. -/
def deadlineAt (records : r.den0) (tr : e.den0) : Option Int := Step.optionInt (deadline.at_.fn (records, tr, ()))

end DeadlineV

section
variable {v : ServiceV} (T : List TypeDecl) (deadline : DeadlineV v.records v.event) (F : v.records.den0 → Prop)
  (G : v.event.den0 → Prop)

inductive DeadlineV.Part where
  | opensLate
  | movesLater
  | passes
deriving DecidableEq

def DeadlineV.Part.waiting : DeadlineV.Part → Bool
  | .opensLate => false
  | .movesLater | .passes => true

def DeadlineV.broken [Runnable v] (s : State v) (x : Input v) (tr : v.event.den0) : DeadlineV.Part → Bool
  | .opensLate => (step v s x).events.any fun ev => deadline.opens ev && !deadline.meets ev (step v s x).moment &&
      match deadline.deadlineAt (step v s x).state.records ev with
      | some d => decide (d > (step v s x).state.now + (deadline.withinNat : Int))
      | none => true
  | .movesLater => match deadline.deadlineAt s.records tr with
      | some d => !deadline.meets tr (step v s x).moment &&
        match deadline.deadlineAt (step v s x).state.records tr with
        | some d' => decide (d' > d)
        | none => true
      | none => false
  | .passes => match deadline.deadlineAt s.records tr with
      | some d => !decide (Step.Stays s.now (step v s x).state.now d)
      | none => false

def DeadlineV.breaks [Runnable v] (s : State v) (x : Input v) (tr : v.event.den0) : List DeadlineV.Part :=
  [.opensLate, .movesLater, .passes].filter (deadline.broken s x tr)

theorem DeadlineV.breaks_quiet [Runnable v] {s : State v} {x : Input v} (tr : v.event.den0) (he : (step v s x).events = [])
    (hr : (step v s x).state.records = s.records) (hn : (step v s x).state.now = s.now) :
    deadline.breaks s x tr = [] := by
  simp only [DeadlineV.breaks, List.filter_eq_nil_iff, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl)
  · simp [DeadlineV.broken, he]
  all_goals simp only [DeadlineV.broken, hr, hn]; split <;> simp

structure DeadlineV.Keeps [Runnable v] (s : State v) (x : Input v) : Prop where
  events : ∀ ev ∈ (step v s x).events, G ev
  breaks : ∀ tr, G tr → ∀ p ∈ deadline.breaks s x tr, p.waiting = true ∧ ¬ F s.records
  fits : F s.records ∨ (step v s x).events ≠ [] → F (step v s x).state.records

variable {T deadline F G} in
theorem DeadlineV.Keeps.unbroken [Runnable v] {s : State v} {x : Input v} (hk : deadline.Keeps F G s x) {tr : v.event.den0}
    (hG : G tr) (hF : F s.records) (p : DeadlineV.Part) : deadline.broken s x tr p = false := by
  cases h : deadline.broken s x tr p
  · rfl
  · exact absurd hF (hk.breaks tr hG p (by simp [DeadlineV.breaks, h]; cases p <;> simp)).2

variable {T deadline F G} in
theorem DeadlineV.Keeps.opens [Runnable v] {s : State v} {x : Input v} (hk : deadline.Keeps F G s x) {ev : v.event.den0}
    (hev : ev ∈ (step v s x).events) : deadline.broken s x ev .opensLate = false := by
  cases h : deadline.broken s x ev .opensLate
  · rfl
  · cases (hk.breaks ev (hk.events ev hev) .opensLate (by simp [DeadlineV.breaks, h])).1

theorem moments_cons [Runnable v] (s : State v) (x : Input v) (xs : List (Input v)) :
    (run v s (x :: xs)).2.map Result.moment =
      (step v s x).moment :: (run v (step v s x).state xs).2.map Result.moment := rfl

theorem late_false [Runnable v] (tr : v.event.den0) (hG : G tr) (t0 : Int) : (xs : List (Input v)) → (s : State v) →
    Step.EachStep (deadline.Keeps F G) s xs → F s.records → ∀ d, deadline.deadlineAt s.records tr = some d →
    d ≤ t0 + (deadline.withinNat : Int) → s.now ≤ t0 + (deadline.withinNat : Int) →
    deadline.late tr t0 ((run v s xs).2.map Result.moment) = false
  | [], _, _, _, _, _, _, _ => rfl
  | x :: xs, s, ⟨hk, hks⟩, hF, d, hd, hdt, hst => by
    rw [moments_cons]
    have hpass := hk.unbroken hG hF .passes
    simp only [DeadlineV.broken, hd, Bool.not_eq_false', decide_eq_true_eq] at hpass
    have htime : (step v s x).state.now ≤ t0 + (deadline.withinNat : Int) := by
      rcases hpass with h | h <;> omega
    simp only [DeadlineV.late, Result.moment, Bool.or_eq_false_iff]
    refine ⟨by simp; omega, ?_⟩
    cases ha : deadline.meets tr (step v s x).moment with
    | true => simp [Result.moment] at ha ⊢; simp [ha]
    | false =>
      have hmv := hk.unbroken hG hF .movesLater
      simp only [DeadlineV.broken, hd, ha, Bool.not_false, Bool.true_and] at hmv
      obtain ⟨d', hd', hle⟩ : ∃ d', deadline.deadlineAt (step v s x).state.records tr = some d' ∧ d' ≤ d := by
        revert hmv
        cases deadline.deadlineAt (step v s x).state.records tr <;> simp
      have := late_false tr hG t0 xs _ hks (hk.fits (.inl hF)) d' hd' (by omega) htime
      simp [Result.moment] at ha ⊢; simp [this]

theorem not_violated [Runnable v] : (xs : List (Input v)) → (s : State v) → Step.EachStep (deadline.Keeps F G) s xs →
    ¬ deadline.Violated ((run v s xs).2.map Result.moment)
  | [], _, _ => by rw [← deadline.violated_iff]; simp [run, DeadlineV.violated]
  | x :: xs, s, ⟨hk, hks⟩ => by
    rw [← deadline.violated_iff, moments_cons]
    simp only [DeadlineV.violated, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      not_or, not_exists, not_and]
    refine ⟨fun ev hev ⟨hop, han⟩ => ?_, by rw [deadline.violated_iff]; exact not_violated xs _ hks⟩
    have hG := hk.events ev hev
    have hop' := List.any_eq_false.1 (hk.opens hev) ev hev
    simp only [hop, han, Bool.not_false, Bool.true_and] at hop'
    obtain ⟨d, hd, hle⟩ : ∃ d, deadline.deadlineAt (step v s x).state.records ev = some d ∧
        d ≤ (step v s x).state.now + (deadline.withinNat : Int) := by
      revert hop'
      cases deadline.deadlineAt (step v s x).state.records ev <;> simp
    have hF := hk.fits (.inr (List.ne_nil_of_mem hev))
    have := late_false deadline F G ev hG (step v s x).state.now xs _ hks hF d hd hle (by omega)
    simp [Result.moment, this]

end

def DeadlineV.violatedBy {v : ServiceV} [Runnable v] (deadline : DeadlineV v.records v.event) (s : State v)
    (xs : List (Input v)) : Bool :=
  deadline.violated ((run v s xs).2.map Result.moment)

end Tazuna.Ir
