import Tazuna.Semantics.StepRen

/-! The steps in progress a step's cascade passes in the semantics' order: where the cascade starts (`begins`, read
off `step`'s branches as `Begins` is), and each step in progress `settle` reaches from there. explore checks two
waiting own effects of a commute target at each of them, reading them off the one run of the step (`stepStates`,
which is `step` with them, `stepStates_eq`). Related states on related inputs pass related steps in progress
(`begins_ren`, `cascadeStates_ren`). -/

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

section Ren
variable {T} {R : Ren}

theorem toOption_ren {x x' : Except Fault (Acc v)} (h : ExRen R x x') : Option.Rel (AccRen R) x.toOption x'.toOption := by
  match x, x', h with
  | .error _, .error _, _ => exact .none
  | .ok _, .ok _, h => exact .some h

variable (ho : Ordered T v) (hmo : R.ctr.Mono)
include ho hmo

/-- Related states on related inputs start related cascades, or none on both sides (`step_ren`). -/
theorem begins_ren {s s' : State v} (hs : StateRen R s s') {x x' : Input v} (hx : Input.Ren R x x') :
    Option.Rel (AccRen R) (begins T s x) (begins T s' x') := by
  cases hx with
  | command i hc hi =>
    have he := execCommand_ren ho hmo (AccRen.ofState hs) (List.get_mem _ _) (rel0_outside hc) hi
    simp only [begins]
    revert he
    generalize execCommand T _ _ _ _ = y
    generalize execCommand T _ _ _ _ = y'
    intro he
    match y, y', he with
    | .error _, .error _, _ | .ok (.invalid _), .ok (.invalid _), _ | .ok (.rejected _ _), .ok (.rejected _ _), _ =>
      exact .none
    | .ok (.accepted _), .ok (.accepted _), hb => exact .some hb
  | query => exact .none
  | @answer to to' w w' hto hw =>
    cases hw with
    | @mk t x x' hx =>
      have hf := forall2_find? (p := (·.id == to)) (q := (·.id == to')) (fun _ _ h => PBij.rel_beq h.1 hto) hs.2.2.1
      simp only [begins]
      revert hf
      generalize s.pending.find? _ = a
      generalize s'.pending.find? _ = b
      intro hf
      cases hf with
      | none => exact .none
      | @some p p' hp =>
        obtain ⟨pid, psnd, pext, preq⟩ := p
        obtain ⟨pid', psnd', pext', preq'⟩ := p'
        obtain ⟨-, -, -, hrq⟩ := hp
        cases hrq with
        | @mk name input output rejection value value' holds holds' onAnswer onAnswer' hval hholds hon =>
          dsimp only
          cases Ty.same t (answerTy output rejection) with
          | none => exact .none
          | some e =>
            obtain ⟨e⟩ := e
            subst e
            dsimp only
            have hb : broken (RequestV.holds ⟨name, input, output, rejection, value, holds, onAnswer⟩ x) =
                broken (RequestV.holds ⟨name, input, output, rejection, value', holds', onAnswer'⟩ x') := by
              unfold RequestV.holds
              cases hholds with
              | none => rfl
              | some hh => exact broken_rel (hh.fn (value, x, ()) (value', x', ()) ⟨hval, hx, trivial⟩)
            rw [hb]
            cases broken (RequestV.holds ⟨name, input, output, rejection, value', holds', onAnswer'⟩ x') with
            | cons r rs => exact .none
            | nil =>
              dsimp only
              obtain ⟨hrec, hmach, hpend, hnow, hfr, hn⟩ := hs
              refine toOption_ren (applyEvents_ren ho hmo (hon.fn (x, ()) (x', ()) ⟨hx, trivial⟩)
                (AccRen.ofState (s := { s with pending := s.pending.filter (·.id != to) })
                  (s' := { s' with pending := s'.pending.filter (·.id != to') }) ⟨hrec, hmach, ?_, hnow, hfr, hn⟩))
              exact forall2_filter (fun _ _ h => by simp only [bne, PBij.rel_beq h.1 hto]) hpend
  | @event i y y' hx =>
    simp only [begins]
    exact toOption_ren (applyEvents_ren ho hmo (evs := [_]) (evs' := [_])
      ⟨((ho.equi.self R.ctr).subscribes _ (List.get_mem _ _)).fn (y, ()) (y', ()) ⟨hx, trivial⟩, trivial⟩
      (AccRen.ofState hs))
  | @clock t t' tm tm' ht htm =>
    simp only [begins]
    have hlt := (PBij.point_ms_iff ht hs.2.2.2.1).2.2
    by_cases h : t < s.now
    · have h' : t' < s'.now := hlt.1 h
      simp only [h, h', ↓reduceIte]
      exact .none
    · have h' : ¬ t' < s'.now := fun h' => h (hlt.2 h')
      simp only [h, h', ↓reduceIte]
      have hf := fire_ren ho (s := { s with now := t }) (s' := { s' with now := t' })
        ⟨hs.1, hs.2.1, hs.2.2.1, ht, hs.2.2.2.2⟩ htm
      revert hf
      generalize fire _ _ = p
      generalize fire _ _ = q
      intro hf
      cases hf with
      | none => exact .none
      | some h => exact toOption_ren (start_ren h.2 (AccRen.ofState h.1))

/-- Related steps in progress pass related steps in progress, one for one. -/
theorem cascadeStates_ren : (fuel : Nat) → {a a' : Acc v} → AccRen R a a' →
    Forall2 (AccRen R) (cascadeStates T fuel a) (cascadeStates T fuel a')
  | fuel, a, a', ha => by
    have hown := ha.2.2.2
    unfold cascadeStates
    refine ⟨ha, ?_⟩
    match h1 : a.own, h2 : a'.own, fuel, hown with
    | [], [], _, _ => trivial
    | _ :: _, _ :: _, 0, _ => trivial
    | eff :: rest, eff' :: rest', f + 1, ⟨he, hr⟩ =>
      dsimp only
      obtain ⟨hst, hevs, hout, -⟩ := ha
      have hb := runOwn_ren ho hmo (a := { a with own := rest }) (a' := { a' with own := rest' }) ⟨hst, hevs, hout, hr⟩ he
      revert hb
      generalize runOwn T { a with own := rest } eff = y
      generalize runOwn T { a' with own := rest' } eff' = y'
      intro hb
      match y, y', hb with
      | .error _, .error _, _ => trivial
      | .ok _, .ok _, hb => exact cascadeStates_ren f hb
    | [], _ :: _, _, h | _ :: _, [], _, h => exact h.elim

end Ren

end Tazuna.Ir.Step
