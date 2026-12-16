import Tazuna.Semantics.Step

namespace Tazuna.Ir

variable {T : TypeTable}

namespace Step

variable {d e : Ty}

def fired (m : MachineV T d e) (data : d.den0 T) (now : Int) (i : Instance m) : Instance m × List (Requester T × RequestV T e) :=
  match timerOf data i with
  | some (_, target) => enter m data now i.key target
  | none => (i, [])

def dueAt {m : MachineV T d e} (data : d.den0 T) (now : Int) (i : Instance m) : Bool :=
  match timerOf data i with
  | some (due, _) => decide (due ≤ now)
  | none => false

def hitsKey (m : MachineV T d e) (data : d.den0 T) (now : Int) (k : m.key.den0 T) (i : Instance m) : Bool :=
  Ty.eqWith Dsl.base T m.key k i.key && dueAt data now i

theorem fired_key (m : MachineV T d e) (data : d.den0 T) (now : Int) (i : Instance m) :
    (fired m data now i).1.key = i.key := by
  unfold fired; split <;> rfl

theorem fireKey_cons_hit {m : MachineV T d e} {data : d.den0 T} {now : Int} {k : m.key.den0 T} {i : Instance m}
    (is : List (Instance m)) (h : hitsKey m data now k i = true) :
    fireKey m data now k (i :: is) = some ((fired m data now i).1 :: is, (fired m data now i).2) := by
  unfold hitsKey dueAt at h
  unfold fireKey fired
  simp only [Bool.and_eq_true] at h
  simp only [h.1, ↓reduceIte]
  revert h
  cases timerOf data i with
  | none => simp
  | some p => obtain ⟨due, tg⟩ := p; simp +contextual

theorem fireKey_some {m : MachineV T d e} {data : d.den0 T} {now : Int} {k : m.key.den0 T} :
    {insts : List (Instance m)} → {x : List (Instance m) × List (Requester T × RequestV T e)} →
    fireKey m data now k insts = some x →
    x.1.map (·.key) = insts.map (·.key) ∧ (∃ k st, x.2 = (enter m data now k st).2) ∧
      ∀ i ∈ x.1, i ∈ insts ∨ ∃ j ∈ insts, i = (fired m data now j).1
  | [], _, h => nomatch h
  | i :: is, x, h => by
    unfold fireKey at h
    split at h
    · split at h
      · next due tg htm =>
        split at h
        · cases h
          have hf : fired m data now i = enter m data now i.key tg := by unfold fired; rw [htm]
          refine ⟨by simp [enter], ⟨_, _, rfl⟩, ?_⟩
          intro j hj
          simp only [List.mem_cons] at hj
          rcases hj with rfl | hj
          · exact .inr ⟨i, List.mem_cons_self, by rw [hf]⟩
          · exact .inl (List.mem_cons_of_mem _ hj)
        · cases h
      · cases h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h3, h4⟩ := fireKey_some hy
      refine ⟨by simp [h1], h3, fun j hj => ?_⟩
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact .inl List.mem_cons_self
      · rcases h4 j hj with h | ⟨j', hj', he⟩
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr ⟨j', List.mem_cons_of_mem _ hj', he⟩

section
theorem keyEq_trans {t : Ty} (ho : t.comparable T = true) {x y z : t.den0 T} (h1 : (Ty.semWith Dsl.base T t).2 x y = true)
    (h2 : (Ty.semWith Dsl.base T t).2 y z = false) : (Ty.semWith Dsl.base T t).2 x z = false := by
  rw [Ty.erl_iff t ho] at h1
  cases h : (Ty.semWith Dsl.base T t).2 x z
  · rfl
  · rw [Ty.erl_iff t ho, h1, ← Ty.erl_iff t ho] at h
    rw [h] at h2; cases h2

theorem fireKey_eq (m : MachineV T d e) (ho : m.key.comparable T = true) (data : d.den0 T) (now : Int) (k : m.key.den0 T) :
    (insts : List (Instance m)) → insts.Pairwise (fun a b => (Ty.semWith Dsl.base T m.key).2 a.key b.key = false) →
    fireKey m data now k insts =
      if insts.any (hitsKey m data now k) then
        some (insts.map fun i => if hitsKey m data now k i then (fired m data now i).1 else i,
          insts.flatMap fun i => if hitsKey m data now k i then (fired m data now i).2 else [])
      else none
  | [], _ => rfl
  | i :: is, hu => by
    rw [List.pairwise_cons] at hu
    by_cases hk : (Ty.semWith Dsl.base T m.key).2 k i.key = true
    · have hno : ∀ j ∈ is, hitsKey m data now k j = false := fun j hj => by
        simp [hitsKey, Ty.eqWith_eq, keyEq_trans ho hk (hu.1 j hj)]
      have hmap : is.map (fun j => if hitsKey m data now k j then (fired m data now j).1 else j) = is := by
        conv => rhs; rw [← List.map_id is]
        exact List.map_congr_left fun j hj => by simp [hno j hj]
      have hfl : (is.flatMap fun j => if hitsKey m data now k j then (fired m data now j).2 else []) = [] :=
        List.flatMap_eq_nil_iff.2 fun j hj => by simp [hno j hj]
      have hany : is.any (hitsKey m data now k) = false := by simpa using hno
      by_cases hh : hitsKey m data now k i = true
      · rw [fireKey_cons_hit is hh]
        simp [hh, hmap, hfl]
      · have hh' : hitsKey m data now k i = false := by simpa using hh
        simp only [List.any_cons, hh', hany, Bool.or_false, Bool.false_eq_true, ite_false]
        unfold fireKey
        simp only [Ty.eqWith_eq, hk, ↓reduceIte]
        unfold hitsKey dueAt at hh'
        simp only [Ty.eqWith_eq, hk, Bool.true_and] at hh'
        revert hh'
        cases timerOf data i with
        | none => simp
        | some p => obtain ⟨due, tg⟩ := p; simp +contextual
    · have hk' : (Ty.semWith Dsl.base T m.key).2 k i.key = false := by simpa using hk
      have hh : hitsKey m data now k i = false := by simp [hitsKey, Ty.eqWith_eq, hk']
      unfold fireKey
      simp only [Ty.eqWith_eq, hk', Bool.false_eq_true, ↓reduceIte]
      rw [fireKey_eq m ho data now k is hu.2]
      simp only [List.any_cons, hh, Bool.false_or, List.map_cons, Bool.false_eq_true, ite_false, List.flatMap_cons,
        List.nil_append]
      split <;> rfl

end

/-- A machine's part of a timer line's firing, given the key the line names of it, if any: the instance of that key
fires (`fireKey`), and a machine the line does not name stays. -/
def fireOne (m : MachineV T d e) (data : d.den0 T) (now : Int) :
    Option (m.key.den0 T) → Instances m → Option (Instances m × List (Requester T × RequestV T e))
  | none, insts => some (insts, [])
  | some k, insts => fireIn m data now k insts

theorem fireIn_val (m : MachineV T d e) (data : d.den0 T) (now : Int) (k : m.key.den0 T) (insts : Instances m) :
    (fireIn m data now k insts).map (fun x => (x.1.1, x.2)) = fireKey m data now k insts.1 := by
  unfold fireIn
  rw [Option.map_map]
  conv => rhs; rw [← Option.attach_map_subtype_val (fireKey m data now k insts.1)]
  rfl

theorem fireIn_some {m : MachineV T d e} {data : d.den0 T} {now : Int} {k : m.key.den0 T} {insts : Instances m}
    {x : Instances m × List (Requester T × RequestV T e)} (h : fireIn m data now k insts = some x) :
    fireKey m data now k insts.1 = some (x.1.1, x.2) := by
  rw [← fireIn_val, h]; rfl

def TimerAt.split {m : MachineV T d e} {ms : List (MachineV T d e)} :
    Option (TimerAt (m :: ms)) → Option (m.key.den0 T) × Option (TimerAt ms)
  | none => (none, none)
  | some ⟨⟨0, _⟩, k⟩ => (some k, none)
  | some ⟨⟨j + 1, h⟩, k⟩ => (none, some ⟨⟨j, Nat.lt_of_succ_lt_succ h⟩, k⟩)

/-- A clock step's firing on the machines alone: none fires where it names no timer. -/
def fireOpt (data : d.den0 T) (now : Int) {ms : List (MachineV T d e)} :
    Option (TimerAt ms) → Machines ms → Option (Machines ms × List (Requester T × RequestV T e))
  | none, sms => some (sms, [])
  | some t, sms => fireAt data now t.machine t.key sms

theorem fire_eq {v : ServiceV T} (s : State v) (t : Option (TimerRef v)) :
    fire s t = (fireOpt s.data s.now t s.machines).map fun x => ({ s with machines := x.1 }, x.2) := by
  cases t <;> rfl

theorem fireOpt_cons (data : d.den0 T) (now : Int) {m : MachineV T d e} {ms : List (MachineV T d e)}
    (t : Option (TimerAt (m :: ms))) (insts : Instances m) (rest : Machines ms) :
    fireOpt data now t (.cons insts rest) = (fireOne m data now (TimerAt.split t).1 insts).bind fun x =>
      (fireOpt data now (TimerAt.split t).2 rest).map fun y => (.cons x.1 y.1, x.2 ++ y.2) := by
  match t with
  | none => rfl
  | some ⟨⟨0, _⟩, k⟩ =>
    show Option.map _ (fireIn m data now k insts) = (fireIn m data now k insts).bind _
    cases fireIn m data now k insts <;> simp [TimerAt.split, fireOpt]
  | some ⟨⟨j + 1, _⟩, k⟩ =>
    simp only [fireOpt, fireAt, TimerAt.split, fireOne, Option.bind_some, List.nil_append]

def firesOpt (m : MachineV T d e) (data : d.den0 T) (now : Int) : Option (m.key.den0 T) → Instance m → Bool
  | none, _ => false
  | some k, i => hitsKey m data now k i

theorem firesOpt_due {m : MachineV T d e} {data : d.den0 T} {now : Int} {k? : Option (m.key.den0 T)} {i : Instance m}
    (h : firesOpt m data now k? i = true) : dueAt data now i = true := by
  cases k? with
  | none => cases h
  | some k =>
    simp only [firesOpt, hitsKey, Bool.and_eq_true] at h
    exact h.2

theorem fireOne_eq (m : MachineV T d e) (ho : m.key.comparable T = true) (data : d.den0 T) (now : Int)
    (k? : Option (m.key.den0 T)) (insts : Instances m)
    (hu : insts.1.Pairwise (fun a b => (Ty.semWith Dsl.base T m.key).2 a.key b.key = false)) :
    (fireOne m data now k? insts).map (fun x => (x.1.1, x.2)) =
      if k?.isNone || insts.1.any (firesOpt m data now k?) then
        some (insts.1.map fun i => if firesOpt m data now k? i then (fired m data now i).1 else i,
          insts.1.flatMap fun i => if firesOpt m data now k? i then (fired m data now i).2 else [])
      else none := by
  cases k? with
  | none =>
    have hmap : (insts.1.map fun i => if firesOpt m data now none i then (fired m data now i).1 else i) =
        insts.1 := by
      conv => rhs; rw [← List.map_id insts.1]
      exact List.map_congr_left fun i _ => by simp [firesOpt]
    simp [fireOne, firesOpt]
  | some k =>
    simp only [fireOne, Option.isNone_some, Bool.false_or, fireIn_val]
    exact fireKey_eq m ho data now k insts.1 hu

theorem fireAt_some (data : d.den0 T) (now : Int) : {ms : List (MachineV T d e)} → (j : Fin ms.length) →
    (k : (ms.get j).key.den0 T) → (sms : Machines ms) → {x : Machines ms × List (Requester T × RequestV T e)} →
    fireAt data now j k sms = some x →
    (∀ sm' ∈ x.1.toSigma, ∃ sm ∈ sms.toSigma, sm' = sm ∨ ∃ k y, fireIn sm.1 data now k sm.2 = some y ∧
      sm' = ⟨sm.1, y.1⟩) ∧ ∃ sm ∈ sms.toSigma, ∃ k st, x.2 = (enter sm.1 data now k st).2
  | [], j, _, _, _, _ => j.elim0
  | _ :: _, ⟨0, _⟩, k, .cons insts rest, x, h => by
    simp only [fireAt, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨-, ⟨k', st, a3⟩, -⟩ := fireKey_some (fireIn_some ha)
    refine ⟨fun sm' hsm' => ?_, ⟨_, List.mem_cons_self, k', st, a3⟩⟩
    simp only [PerMachine.toSigma_cons, List.mem_cons] at hsm'
    rcases hsm' with rfl | hsm'
    · exact ⟨_, List.mem_cons_self, .inr ⟨k, a, ha, rfl⟩⟩
    · exact ⟨sm', List.mem_cons_of_mem _ hsm', .inl rfl⟩
  | _ :: ms, ⟨j + 1, h⟩, k, .cons insts rest, x, hx => by
    simp only [fireAt, Option.map_eq_some_iff] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨h1, sm, hsm, he⟩ := fireAt_some data now ⟨j, Nat.lt_of_succ_lt_succ h⟩ k rest hb
    refine ⟨fun sm' hsm' => ?_, ⟨sm, List.mem_cons_of_mem _ hsm, he⟩⟩
    simp only [PerMachine.toSigma_cons, List.mem_cons] at hsm'
    rcases hsm' with rfl | hsm'
    · exact ⟨_, List.mem_cons_self, .inl rfl⟩
    · obtain ⟨sm, hsm, he⟩ := h1 sm' hsm'
      exact ⟨sm, List.mem_cons_of_mem _ hsm, he⟩

theorem fireKey_untimed {m : MachineV T d e} (hm : m.timers = Option.none) (data : d.den0 T) (now : Int)
    (k : m.key.den0 T) : (insts : List (Instance m)) → fireKey m data now k insts = Option.none
  | [] => rfl
  | i :: is => by
    have hnone : timerOf data i = Option.none := by
      simp only [timerOf, MachineV.timerAt, MachineV.timerFn, hm, timerVal]
    simp only [fireKey, hnone, fireKey_untimed hm data now k is, Option.map_none]
    split <;> rfl

theorem fireAt_untimed (data : d.den0 T) (now : Int) : {ms : List (MachineV T d e)} → (j : Fin ms.length) →
    (ms.get j).timers = Option.none → (k : (ms.get j).key.den0 T) → (sms : Machines ms) →
    fireAt data now j k sms = Option.none
  | [], j, _, _, _ => j.elim0
  | m :: _, ⟨0, _⟩, hm, k, .cons insts rest => by
    have hm' : m.timers = Option.none := hm
    show Option.map _ (fireIn m data now k insts) = _
    have : fireIn m data now k insts = Option.none := by
      unfold fireIn; rw [Option.map_eq_none_iff, Option.attach_eq_none_iff]; exact fireKey_untimed hm' data now k _
    rw [this]
    rfl
  | _ :: ms, ⟨j + 1, h⟩, hm, k, .cons insts rest => by
    simp only [fireAt, fireAt_untimed data now ⟨j, Nat.lt_of_succ_lt_succ h⟩ hm k rest, Option.map_none]

def Machines.get {due e : Ty} : {ms : List (MachineV T due e)} → Machines ms → (j : Fin ms.length) → List (Instance (ms.get j))
  | _, .cons insts _, ⟨0, _⟩ => insts.1
  | _, .cons _ rest, ⟨j + 1, h⟩ => Machines.get rest ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- The last times in bound of the timers a clock line to `time` would fire late past their machine's bound, at the data: of
each machine that fires at most `b` late, the timers due at `time - (b + 1)`. A machine with no bound has none. -/
def lates (data : d.den0 T) (machines : List (MachineState T d e)) (time : Int) : List Int :=
  machines.flatMap fun ⟨m, insts⟩ => match m.bound with
    | some b => insts.1.filterMap fun i =>
      (timerOf data i).bind fun (due, _) => if due ≤ time - (b + 1) then some due else none
    | none => []

theorem fire_state {v : ServiceV T} {s : State v} {t : Option (TimerRef v)} {s' : State v}
    {reqs : List (Requester T × RequestV T v.event)} (h : fire s t = some (s', reqs)) : s' = { s with machines := s'.machines } := by
  rw [fire_eq] at h
  obtain ⟨x, -, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  rfl

theorem mem_fire_effs {v : ServiceV T} {s : State v} {t : Option (TimerRef v)} {r : State v × List (Requester T × RequestV T v.event)}
    (h : fire s t = some r) :
      r.2 = [] ∨ ∃ sm ∈ s.machines.toSigma, ∃ k st, r.2 = (enter sm.1 s.data s.now k st).2 := by
  match t, h with
  | none, h => cases h; exact .inl rfl
  | some t, h =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr (fireAt_some s.data s.now _ _ s.machines hx).2

theorem mem_fire_eff {v : ServiceV T} {s : State v} {t : Option (TimerRef v)} {r : State v × List (Requester T × RequestV T v.event)}
    (h : fire s t = some r) : ∀ x ∈ r.2, ∃ sm ∈ s.machines.toSigma, ∃ k st, x ∈ (enter sm.1 s.data s.now k st).2 := by
  intro x hx
  rcases mem_fire_effs h with h0 | ⟨sm, hsm, k, st, he⟩
  · rw [h0] at hx; cases hx
  · exact ⟨sm, hsm, k, st, he ▸ hx⟩

theorem fire_untimed {v : ServiceV T} (s : State v) (t : TimerRef v) (hm : (v.machines.get t.machine).timers = Option.none) :
    fire s (some t) = Option.none := by
  simp only [fire, fireAt_untimed _ _ t.machine hm, Option.map_none]

theorem step_untimed {v : ServiceV T} [Runnable v] (s : State v) (t : TimerRef v)
    (hm : (v.machines.get t.machine).timers = Option.none) :
    step v s (.timer t) = ⟨s, .halted (.notEnabled .timerNotDue), [], []⟩ :=
  step_timerNotDue (fire_untimed _ t hm)

end Step

end Tazuna.Ir
