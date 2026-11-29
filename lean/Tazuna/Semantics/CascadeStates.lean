import Tazuna.Semantics.Step

/-! The steps in progress a step's cascade passes in the semantics' order: where the cascade starts (`begins`, read
off `step`'s branches as `Begins` is), and each step in progress `settle` reaches from there. explore checks two
waiting own effects of a commute target at each of them, reading them off the one run of the step (`stepStates`,
which is `step` with them, `stepStates_eq`). -/

namespace Tazuna.Ir.Step

variable (T : List TypeDecl) {v : ServiceV}

/-- Where a step from `s` on `x` starts its cascade (`Begins`), or none where it starts none: an accepted command, a
matched answer whose `ensures` holds, an event, or a clock line not before the state's time whose timer is due, each
where its events apply without a fault. -/
def begins (s : State v) : Input v → Option (Acc v)
  | .command i caller input =>
    match execCommand T { state := s } (v.commands.get i) (outside caller) input with
    | .ok (.accepted a) => some a
    | _ => none
  | .query .. => none
  | .answer to ⟨t, value⟩ =>
    match s.pending.find? (·.id == to) with
    | none => none
    | some p => match Ty.same t (answerTy p.request.output p.request.rejection) with
      | none => none
      | some ⟨h⟩ => match broken (p.request.holds (h ▸ value)) with
        | _ :: _ => none
        | [] => (applyEvents T { state := { s with pending := s.pending.filter (·.id != to) } }
            (p.request.onAnswer.fn (h ▸ value, ()))).toOption
  | .event i value => (applyEvents T { state := s } [(v.subscribes.get i).wrap.fn (value, ())]).toOption
  | .clock time t =>
    if time < s.now then none else
    match fire { s with now := time } t with
    | none => none
    | some (s', effs) => (start { state := s' } effs).toOption

theorem begins_spec {s : State v} {x : Input v} {a : Acc v} (h : begins T s x = some a) : Begins T s x a := by
  cases x with
  | command i caller input =>
    simp only [begins] at h
    split at h
    · cases h; exact .command i caller input a (by assumption)
    · cases h
  | query => simp [begins] at h
  | answer to w =>
    obtain ⟨t, value⟩ := w
    simp only [begins] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i he _
        split at h
        · cases h
        · rename_i hb
          cases ha : applyEvents T { state := { s with pending := s.pending.filter (·.id != to) } }
            (p.request.onAnswer.fn (he ▸ value, ())) with
          | error => rw [ha] at h; cases h
          | ok a' =>
            rw [ha] at h
            cases h
            exact .answer to value p he _ hp hb ha
  | event i value =>
    simp only [begins] at h
    cases ha : applyEvents T { state := s } [(v.subscribes.get i).wrap.fn (value, ())] with
    | error => rw [ha] at h; cases h
    | ok a' => rw [ha] at h; cases h; exact .event i value _ ha
  | clock time t =>
    simp only [begins] at h
    split at h
    · cases h
    · rename_i hnow
      split at h
      · cases h
      · rename_i s' effs hf
        cases ha : start { state := s' } effs with
        | error => rw [ha] at h; cases h
        | ok a' => rw [ha] at h; cases h; exact .clock time t s' effs _ hnow hf ha

/-- The steps in progress the cascade passes from `a` in the semantics' order: `a`, then after each internal step
the one it reaches, until no own effect waits, the fuel ends or an internal step faults. -/
def cascadeStates : Nat → Acc v → List (Acc v)
  | fuel, a => a :: match a.own, fuel with
    | [], _ | _ :: _, 0 => []
    | eff :: rest, f + 1 => match runOwn T { a with own := rest } eff with
      | .ok b => cascadeStates f b
      | .error _ => []

/-- `settle` that also gives the steps in progress it passes (`cascadeStates`), so one run of the cascade serves the
step and explore's check of it. -/
def settleStates : Nat → Acc v → List (Acc v) × Except Fault (Acc v)
  | fuel, a => match a.own, fuel with
    | [], _ => ([a], .ok a)
    | _ :: _, 0 => ([a], .error .cascadeLimit)
    | eff :: rest, f + 1 => match runOwn T { a with own := rest } eff with
      | .ok b => let r := settleStates f b; (a :: r.1, r.2)
      | .error e => ([a], .error e)

theorem settleStates_eq (fuel : Nat) (a : Acc v) :
    settleStates T fuel a = (cascadeStates T fuel a, settle T fuel a) := by
  induction fuel generalizing a with
  | zero => unfold settleStates cascadeStates settle; cases a.own <;> rfl
  | succ f ih =>
    unfold settleStates cascadeStates settle
    cases a.own with
    | nil => rfl
    | cons eff rest =>
      simp only
      cases runOwn T { a with own := rest } eff with
      | ok b => simp [ih, bind, Except.bind]
      | error e => rfl

/-- `finish` that also gives the steps in progress the cascade passes. -/
def finishStates (s0 : State v) (a : Except Fault (Acc v)) (outcome : Outcome) : Result v × List (Acc v) :=
  match a with
  | .error f => (⟨s0, .fault f, [], []⟩, [])
  | .ok a =>
    let r := settleStates T v.cascadeNat a
    (match r.2 with
      | .error f => ⟨s0, .fault f, [], []⟩
      | .ok a => match invariants a.state with
        | b :: bs => ⟨s0, .fault (.invariant (b :: bs)), [], []⟩
        | [] => ⟨a.state, outcome, a.events, a.out⟩, r.1)

theorem finishStates_eq (s0 : State v) (a : Except Fault (Acc v)) (outcome : Outcome) :
    finishStates T s0 a outcome = (finish T s0 a outcome, a.toOption.elim [] (cascadeStates T v.cascadeNat)) := by
  cases a with
  | error f => rfl
  | ok a => simp only [finishStates, finish, settleStates_eq]; rfl

/-- `step` that also gives the steps in progress its cascade passes, from where it starts (`begins`). -/
def stepStates (s : State v) : Input v → Result v × List (Acc v)
  | .command i caller input =>
    let c := v.commands.get i
    let s' := { s with fresh := s.fresh + 1 }
    match execCommand T { state := s } c (outside caller) input with
    | .ok (.accepted a) => finishStates T s' (.ok a) .accepted
    | _ => (step T v s (.command i caller input), [])
  | .answer to ⟨t, value⟩ =>
    match s.pending.find? (·.id == to) with
    | none => (step T v s (.answer to ⟨t, value⟩), [])
    | some p => match Ty.same t (answerTy p.request.output p.request.rejection) with
      | none => (step T v s (.answer to ⟨t, value⟩), [])
      | some ⟨h⟩ => match broken (p.request.holds (h ▸ value)) with
        | _ :: _ => (step T v s (.answer to ⟨t, value⟩), [])
        | [] =>
          let s' := { s with pending := s.pending.filter (·.id != to) }
          finishStates T s (applyEvents T { state := s' } (p.request.onAnswer.fn (h ▸ value, ()))) .accepted
  | .event i value => finishStates T s (applyEvents T { state := s } [(v.subscribes.get i).wrap.fn (value, ())]) .accepted
  | .clock time t =>
    if time < s.now then (step T v s (.clock time t), []) else
    match fire { s with now := time } t with
    | none => (step T v s (.clock time t), [])
    | some (s', effs) => finishStates T s (start { state := s' } effs) .accepted
  | x => (step T v s x, [])

theorem stepStates_eq (s : State v) (x : Input v) :
    stepStates T s x = (step T v s x, (begins T s x).elim [] (cascadeStates T v.cascadeNat)) := by
  cases x with
  | command i caller input =>
    simp only [stepStates, step, begins]
    split <;> simp_all [finishStates_eq, Except.toOption]
  | query => rfl
  | answer to w =>
    obtain ⟨t, value⟩ := w
    simp only [stepStates, step, begins]
    cases hp : s.pending.find? (·.id == to) with
    | none => rfl
    | some p =>
      simp only
      cases hs : Ty.same t (answerTy p.request.output p.request.rejection) with
      | none => rfl
      | some h =>
        obtain ⟨h⟩ := h
        simp only
        cases hb : broken (p.request.holds (h ▸ value)) with
        | cons => rfl
        | nil => simp only; rw [finishStates_eq]
  | event i value => simp only [stepStates, step, begins]; rw [finishStates_eq]
  | clock time t =>
    simp only [stepStates, step, begins]
    split
    · rfl
    · cases hf : fire { s with now := time } t with
      | none => rfl
      | some y => obtain ⟨s', effs⟩ := y; simp only; rw [finishStates_eq]

end Tazuna.Ir.Step
