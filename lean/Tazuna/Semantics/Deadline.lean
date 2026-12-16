import Tazuna.Semantics.Run

/-! A deadline is judged per
step: a `then` event in the same step as its trigger counts, whatever their order inside the step, since that order is
the semantics' canonical one and a verdict resting on it would rest on an order the spec does not write. -/

namespace Tazuna.Ir

variable {T : List TypeDecl}

structure Moment (T : List TypeDecl) (e : Ty) where
  time : Int
  events : List (e.den0 T)

def Stepped.moment {v : ServiceV T} (r : Stepped v) : Moment T v.event := ⟨r.state.now, r.events⟩

def Step.optionInt : (Ty.option (.point .ms)).den0 T → Option Int
  | .inl (d, ()) => some (show Int from d)
  | .inr _ => none

namespace DeadlineV

variable {d e : Ty} (deadline : DeadlineV T Nat d e)

def opens (ev : e.den0 T) : Bool := Ty.toBool (deadline.after.fn (ev, ()))

def meets (trigger : e.den0 T) (m : Moment T e) : Bool := m.events.any fun ev => Ty.toBool (deadline.then_.fn (trigger, ev, ()))

def Violated (ms : List (Moment T e)) : Prop :=
  ∃ i j trigger, ∃ (hij : i < j) (hj : j < ms.length), trigger ∈ ms[i].events ∧ deadline.opens trigger = true ∧
    ms[j].time > ms[i].time + (deadline.within : Int) ∧ ∀ m (_ : i ≤ m) (hm : m < j), deadline.meets trigger ms[m] = false

def late (trigger : e.den0 T) (t0 : Int) : List (Moment T e) → Bool
  | [] => false
  | m :: ms => decide (m.time > t0 + (deadline.within : Int)) || (!deadline.meets trigger m && late trigger t0 ms)

def violated : List (Moment T e) → Bool
  | [] => false
  | m :: ms => m.events.any (fun ev => deadline.opens ev && !deadline.meets ev m && deadline.late ev m.time ms) || violated ms

theorem late_iff (trigger : e.den0 T) (t0 : Int) : (ms : List (Moment T e)) → (deadline.late trigger t0 ms = true ↔
    ∃ j, ∃ (hj : j < ms.length), ms[j].time > t0 + (deadline.within : Int) ∧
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

theorem violated_iff : (ms : List (Moment T e)) → (deadline.violated ms = true ↔ deadline.Violated ms)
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

/-- The due time the data keeps for the trigger, as `deadline` gives it: none once the trigger waits no more. -/
def dueTime (data : d.den0 T) (tr : e.den0 T) : Option Int := Step.optionInt (deadline.at_.fn (data, tr, ()))

end DeadlineV

section
variable {v : ServiceV T} (deadline : DeadlineV T Nat v.data v.event) (F : v.data.den0 T → Prop)
  (G : v.event.den0 T → Prop)

inductive DeadlineV.Part where
  | opensLate
  | movesLater
  | passes
deriving DecidableEq

def DeadlineV.Part.waiting : DeadlineV.Part → Bool
  | .opensLate => false
  | .movesLater | .passes => true

def DeadlineV.broken [Runnable v] (s : State v) (x : Input v) (tr : v.event.den0 T) : DeadlineV.Part → Bool
  | .opensLate => (step v s x).events.any fun ev => deadline.opens ev && !deadline.meets ev (step v s x).moment &&
      match deadline.dueTime (step v s x).state.data ev with
      | some d => decide (d > (step v s x).state.now + (deadline.within : Int))
      | none => true
  | .movesLater => match deadline.dueTime s.data tr with
      | some d => !deadline.meets tr (step v s x).moment &&
        match deadline.dueTime (step v s x).state.data tr with
        | some d' => decide (d' > d)
        | none => true
      | none => false
  | .passes => match deadline.dueTime s.data tr with
      | some d => !decide (Step.Stays s.now (step v s x).state.now d)
      | none => false

def DeadlineV.breaks [Runnable v] (s : State v) (x : Input v) (tr : v.event.den0 T) : List DeadlineV.Part :=
  [.opensLate, .movesLater, .passes].filter (deadline.broken s x tr)

theorem DeadlineV.breaks_quiet [Runnable v] {s : State v} {x : Input v} (tr : v.event.den0 T) (he : (step v s x).events = [])
    (hr : (step v s x).state.data = s.data) (hn : (step v s x).state.now = s.now) :
    deadline.breaks s x tr = [] := by
  simp only [DeadlineV.breaks, List.filter_eq_nil_iff, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl)
  · simp [DeadlineV.broken, he]
  all_goals simp only [DeadlineV.broken, hr, hn]; split <;> simp

structure DeadlineV.Keeps [Runnable v] (s : State v) (x : Input v) : Prop where
  events : ∀ ev ∈ (step v s x).events, G ev
  breaks : ∀ tr, G tr → ∀ p ∈ deadline.breaks s x tr, p.waiting = true ∧ ¬ F s.data
  fits : F s.data ∨ (step v s x).events ≠ [] → F (step v s x).state.data

variable {deadline F G} in
theorem DeadlineV.Keeps.unbroken [Runnable v] {s : State v} {x : Input v} (hk : deadline.Keeps F G s x) {tr : v.event.den0 T}
    (hG : G tr) (hF : F s.data) (p : DeadlineV.Part) : deadline.broken s x tr p = false := by
  cases h : deadline.broken s x tr p
  · rfl
  · exact absurd hF (hk.breaks tr hG p (by simp [DeadlineV.breaks, h]; cases p <;> simp)).2

variable {deadline F G} in
theorem DeadlineV.Keeps.opens [Runnable v] {s : State v} {x : Input v} (hk : deadline.Keeps F G s x) {ev : v.event.den0 T}
    (hev : ev ∈ (step v s x).events) : deadline.broken s x ev .opensLate = false := by
  cases h : deadline.broken s x ev .opensLate
  · rfl
  · cases (hk.breaks ev (hk.events ev hev) .opensLate (by simp [DeadlineV.breaks, h])).1

theorem moments_cons [Runnable v] (s : State v) (x : Input v) (xs : List (Input v)) :
    (run v s (x :: xs)).2.map Stepped.moment =
      (step v s x).moment :: (run v (step v s x).state xs).2.map Stepped.moment := rfl

theorem late_false [Runnable v] (tr : v.event.den0 T) (hG : G tr) (t0 : Int) : (xs : List (Input v)) → (s : State v) →
    Step.EachStep (deadline.Keeps F G) s xs → F s.data → ∀ d, deadline.dueTime s.data tr = some d →
    d ≤ t0 + (deadline.within : Int) → s.now ≤ t0 + (deadline.within : Int) →
    deadline.late tr t0 ((run v s xs).2.map Stepped.moment) = false
  | [], _, _, _, _, _, _, _ => rfl
  | x :: xs, s, ⟨hk, hks⟩, hF, d, hd, hdt, hst => by
    rw [moments_cons]
    have hpass := hk.unbroken hG hF .passes
    simp only [DeadlineV.broken, hd, Bool.not_eq_false', decide_eq_true_eq] at hpass
    have htime : (step v s x).state.now ≤ t0 + (deadline.within : Int) := by
      rcases hpass with h | h <;> omega
    simp only [DeadlineV.late, Stepped.moment, Bool.or_eq_false_iff]
    refine ⟨by simp; omega, ?_⟩
    cases ha : deadline.meets tr (step v s x).moment with
    | true => simp [Stepped.moment] at ha ⊢; simp [ha]
    | false =>
      have hmv := hk.unbroken hG hF .movesLater
      simp only [DeadlineV.broken, hd, ha, Bool.not_false, Bool.true_and] at hmv
      obtain ⟨d', hd', hle⟩ : ∃ d', deadline.dueTime (step v s x).state.data tr = some d' ∧ d' ≤ d := by
        revert hmv
        cases deadline.dueTime (step v s x).state.data tr <;> simp
      have := late_false tr hG t0 xs _ hks (hk.fits (.inl hF)) d' hd' (by omega) htime
      simp [Stepped.moment] at ha ⊢; simp [this]

theorem not_violated [Runnable v] : (xs : List (Input v)) → (s : State v) → Step.EachStep (deadline.Keeps F G) s xs →
    ¬ deadline.Violated ((run v s xs).2.map Stepped.moment)
  | [], _, _ => by rw [← deadline.violated_iff]; simp [run, DeadlineV.violated]
  | x :: xs, s, ⟨hk, hks⟩ => by
    rw [← deadline.violated_iff, moments_cons]
    simp only [DeadlineV.violated, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      not_or, not_exists, not_and]
    refine ⟨fun ev hev ⟨hop, han⟩ => ?_, by rw [deadline.violated_iff]; exact not_violated xs _ hks⟩
    have hG := hk.events ev hev
    have hop' := List.any_eq_false.1 (hk.opens hev) ev hev
    simp only [hop, han, Bool.not_false, Bool.true_and] at hop'
    obtain ⟨d, hd, hle⟩ : ∃ d, deadline.dueTime (step v s x).state.data ev = some d ∧
        d ≤ (step v s x).state.now + (deadline.within : Int) := by
      revert hop'
      cases deadline.dueTime (step v s x).state.data ev <;> simp
    have hF := hk.fits (.inr (List.ne_nil_of_mem hev))
    have := late_false deadline F G ev hG (step v s x).state.now xs _ hks hF d hd hle (by omega)
    simp [Stepped.moment, this]

end

def DeadlineV.violatedBy {v : ServiceV T} [Runnable v] (deadline : DeadlineV T Nat v.data v.event) (s : State v)
    (xs : List (Input v)) : Bool :=
  deadline.violated ((run v s xs).2.map Stepped.moment)

end Tazuna.Ir
