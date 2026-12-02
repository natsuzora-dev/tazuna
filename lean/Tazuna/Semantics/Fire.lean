import Tazuna.Semantics.Step

/-! What a clock line's firing does, in the form a table encoding reads. A machine's instances are kept in key order
with no key twice, so the instance a clock line names is the only one with its key: it fires where its timer is due
(`fireKey_eq`), a condition on each instance that a table, whose slots have no order, can state slot by slot. -/

namespace Tazuna.Ir

namespace Step

variable {r e : Ty}

/-- An instance whose timer fires: it enters the state its timer names. -/
def fired (m : MachineV r e) (records : r.den0) (now : Int) (i : Instance m) : Instance m × List (Requester × EffectV e) :=
  match timerOf records i with
  | some (_, target) => enter m records now i.key target
  | none => (i, [])

/-- Whether the instance's timer is due at `now`. -/
def dueAt {m : MachineV r e} (records : r.den0) (now : Int) (i : Instance m) : Bool :=
  match timerOf records i with
  | some (d, _) => decide (d ≤ now)
  | none => false

/-- Whether the instance has the key `k` and a timer due at `now`. -/
def hitsKey (m : MachineV r e) (records : r.den0) (now : Int) (k : m.key.den0) (i : Instance m) : Bool :=
  (Ty.semWith Dsl.base m.key).2 k i.key && dueAt records now i

theorem fired_key (m : MachineV r e) (records : r.den0) (now : Int) (i : Instance m) :
    (fired m records now i).1.key = i.key := by
  unfold fired; split <;> rfl

theorem fireKey_cons_hit {m : MachineV r e} {records : r.den0} {now : Int} {k : m.key.den0} {i : Instance m}
    (is : List (Instance m)) (h : hitsKey m records now k i = true) :
    fireKey m records now k (i :: is) = some ((fired m records now i).1 :: is, (fired m records now i).2) := by
  unfold hitsKey dueAt at h
  unfold fireKey fired
  simp only [Bool.and_eq_true] at h
  simp only [h.1, ↓reduceIte]
  revert h
  cases timerOf records i with
  | none => simp
  | some p => obtain ⟨d, tg⟩ := p; simp +contextual

/-- What a firing leaves of a machine: its instances in the same key order, and the effects one instance entering a
state starts. -/
theorem fireKey_some {m : MachineV r e} {records : r.den0} {now : Int} {k : m.key.den0} :
    {insts : List (Instance m)} → {x : List (Instance m) × List (Requester × EffectV e)} →
    fireKey m records now k insts = some x →
    x.1.map (·.key) = insts.map (·.key) ∧ (∃ k st, x.2 = (enter m records now k st).2) ∧
      ∀ i ∈ x.1, i ∈ insts ∨ ∃ j ∈ insts, i = (fired m records now j).1
  | [], _, h => nomatch h
  | i :: is, x, h => by
    unfold fireKey at h
    split at h
    · split at h
      · next d tg htm =>
        split at h
        · cases h
          have hf : fired m records now i = enter m records now i.key tg := by unfold fired; rw [htm]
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
variable (T : List TypeDecl)

theorem keyEq_trans {t : Ty} (ho : t.ordered T = true) {x y z : t.den0} (h1 : (Ty.semWith Dsl.base t).2 x y = true)
    (h2 : (Ty.semWith Dsl.base t).2 y z = false) : (Ty.semWith Dsl.base t).2 x z = false := by
  rw [Ty.erl_iff T t ho] at h1
  cases h : (Ty.semWith Dsl.base t).2 x z
  · rfl
  · rw [Ty.erl_iff T t ho, h1, ← Ty.erl_iff T t ho] at h
    rw [h] at h2; cases h2

/-- On instances with no key twice, the instance a clock line names is the only one with its key: the firing is
some exactly where an instance has that key and a timer due, and then that instance alone fires. -/
theorem fireKey_eq (m : MachineV r e) (ho : m.key.ordered T = true) (records : r.den0) (now : Int) (k : m.key.den0) :
    (insts : List (Instance m)) → insts.Pairwise (fun a b => (Ty.semWith Dsl.base m.key).2 a.key b.key = false) →
    fireKey m records now k insts =
      if insts.any (hitsKey m records now k) then
        some (insts.map fun i => if hitsKey m records now k i then (fired m records now i).1 else i,
          insts.flatMap fun i => if hitsKey m records now k i then (fired m records now i).2 else [])
      else none
  | [], _ => rfl
  | i :: is, hu => by
    rw [List.pairwise_cons] at hu
    by_cases hk : (Ty.semWith Dsl.base m.key).2 k i.key = true
    · have hno : ∀ j ∈ is, hitsKey m records now k j = false := fun j hj => by
        simp [hitsKey, keyEq_trans T ho hk (hu.1 j hj)]
      have hmap : is.map (fun j => if hitsKey m records now k j then (fired m records now j).1 else j) = is := by
        conv => rhs; rw [← List.map_id is]
        exact List.map_congr_left fun j hj => by simp [hno j hj]
      have hfl : (is.flatMap fun j => if hitsKey m records now k j then (fired m records now j).2 else []) = [] :=
        List.flatMap_eq_nil_iff.2 fun j hj => by simp [hno j hj]
      have hany : is.any (hitsKey m records now k) = false := by simpa using hno
      by_cases hh : hitsKey m records now k i = true
      · rw [fireKey_cons_hit is hh]
        simp [hh, hmap, hfl]
      · have hh' : hitsKey m records now k i = false := by simpa using hh
        simp only [List.any_cons, hh', hany, Bool.or_false, Bool.false_eq_true, ite_false]
        unfold fireKey
        simp only [hk, ↓reduceIte]
        unfold hitsKey dueAt at hh'
        simp only [hk, Bool.true_and] at hh'
        revert hh'
        cases timerOf records i with
        | none => simp
        | some p => obtain ⟨d, tg⟩ := p; simp +contextual
    · have hk' : (Ty.semWith Dsl.base m.key).2 k i.key = false := by simpa using hk
      have hh : hitsKey m records now k i = false := by simp [hitsKey, hk']
      unfold fireKey
      simp only [hk', Bool.false_eq_true, ↓reduceIte]
      rw [fireKey_eq m ho records now k is hu.2]
      simp only [List.any_cons, hh, Bool.false_or, List.map_cons, Bool.false_eq_true, ite_false, List.flatMap_cons,
        List.nil_append]
      split <;> rfl

end

/-- Whether the instance fires when its machine is given the key `k?`: it has that key and a timer due. -/
def firesOpt (m : MachineV r e) (records : r.den0) (now : Int) : Option m.key.den0 → Instance m → Bool
  | none, _ => false
  | some k, i => hitsKey m records now k i

theorem firesOpt_due {m : MachineV r e} {records : r.den0} {now : Int} {k? : Option m.key.den0} {i : Instance m}
    (h : firesOpt m records now k? i = true) : dueAt records now i = true := by
  cases k? with
  | none => cases h
  | some k =>
    simp only [firesOpt, hitsKey, Bool.and_eq_true] at h
    exact h.2

/-- On instances with no key twice, a machine's part of a clock line's firing, slot by slot: some exactly where it is
given no key or an instance fires, and then each instance that fires enters its timer's state. -/
theorem fireOne_eq (T : List TypeDecl) (m : MachineV r e) (ho : m.key.ordered T = true) (records : r.den0) (now : Int)
    (k? : Option m.key.den0) (insts : List (Instance m))
    (hu : insts.Pairwise (fun a b => (Ty.semWith Dsl.base m.key).2 a.key b.key = false)) :
    fireOne m records now k? insts =
      if k?.isNone || insts.any (firesOpt m records now k?) then
        some (insts.map fun i => if firesOpt m records now k? i then (fired m records now i).1 else i,
          insts.flatMap fun i => if firesOpt m records now k? i then (fired m records now i).2 else [])
      else none := by
  cases k? with
  | none =>
    have hmap : (insts.map fun i => if firesOpt m records now none i then (fired m records now i).1 else i) = insts := by
      conv => rhs; rw [← List.map_id insts]
      exact List.map_congr_left fun i _ => by simp [firesOpt]
    simp [fireOne, firesOpt]
  | some k =>
    simp only [fireOne, Option.isNone_some, Bool.false_or]
    exact fireKey_eq T m ho records now k insts hu

/-- No machine fires on a clock line that names no timer. -/
theorem fireSel_none (records : r.den0) (now : Int) : {ms : List (MachineV r e)} → (sms : Machines ms) →
    fireSel records now (Selection.none ms) sms = some (sms, [])
  | _, .nil => rfl
  | _, .cons insts rest => by
    have ih := fireSel_none records now rest
    simp only [Selection.none, PerMachine.ofFn] at ih ⊢
    simp [fireSel, fireOne, ih]

/-- At most one machine fires on a clock line. -/
def Selection.One {r e : Ty} : {ms : List (MachineV r e)} → Selection ms → Prop
  | _, .nil => True
  | _, .cons Option.none ks => Selection.One ks
  | _, .cons (some _) ks => ks = Selection.none _

theorem Selection.one_none : {ms : List (MachineV r e)} → (Selection.none ms).One
  | [] => trivial
  | _ :: ms => Selection.one_none (ms := ms)

theorem Selection.one_at : (ms : List (MachineV r e)) → (j : Fin ms.length) → (k : (ms.get j).key.den0) → (Selection.at j k).One
  | [], j, _ => j.elim0
  | _ :: _, ⟨0, _⟩, _ => by simp [Selection.at, Selection.One]
  | _ :: ms, ⟨j + 1, h⟩, k => by
    simp only [Selection.at, Selection.One]
    exact Selection.one_at ms ⟨j, Nat.lt_of_succ_lt_succ h⟩ k

theorem TimerRef.sel_one {v : ServiceV} : (t : Option (TimerRef v)) → (TimerRef.sel t).One
  | Option.none => Selection.one_none
  | some t => Selection.one_at _ t.machine t.key

/-- What a clock line's firing leaves: each machine either as it was or after its named instance fires, and the
effects of at most one instance entering a state. -/
theorem fireSel_some (records : r.den0) (now : Int) : {ms : List (MachineV r e)} → (sel : Selection ms) → sel.One →
    (sms : Machines ms) → {x : Machines ms × List (Requester × EffectV e)} → fireSel records now sel sms = some x →
    (∀ sm' ∈ x.1.toSigma, ∃ sm ∈ sms.toSigma, sm' = sm ∨ ∃ k y, fireKey sm.1 records now k sm.2 = some y ∧
      sm' = ⟨sm.1, y.1⟩) ∧ (x.2 = [] ∨ ∃ sm ∈ sms.toSigma, ∃ k st, x.2 = (enter sm.1 records now k st).2)
  | _, .nil, _, .nil, x, h => by cases h; simp
  | _, .cons k ks, hone, .cons insts rest, x, h => by
    simp only [fireSel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    cases k with
    | none =>
      simp only [fireOne, Option.some.injEq] at ha
      subst ha
      obtain ⟨h1, h3⟩ := fireSel_some records now ks hone rest hb
      refine ⟨fun sm' hsm' => ?_, ?_⟩
      · simp only [PerMachine.toSigma_cons, List.mem_cons] at hsm'
        rcases hsm' with rfl | hsm'
        · exact ⟨_, List.mem_cons_self, .inl rfl⟩
        · obtain ⟨sm, hsm, he⟩ := h1 sm' hsm'
          exact ⟨sm, List.mem_cons_of_mem _ hsm, he⟩
      · simp only [List.nil_append]
        rcases h3 with h3 | ⟨sm, hsm, he⟩
        · exact .inl h3
        · exact .inr ⟨sm, List.mem_cons_of_mem _ hsm, he⟩
    | some k =>
      have hks : ks = Selection.none _ := hone
      subst hks
      rw [fireSel_none] at hb
      cases hb
      simp only [fireOne] at ha
      obtain ⟨-, ⟨k', st, a3⟩, -⟩ := fireKey_some ha
      refine ⟨fun sm' hsm' => ?_, .inr ⟨_, List.mem_cons_self, k', st, by simpa using a3⟩⟩
      simp only [PerMachine.toSigma_cons, List.mem_cons] at hsm'
      rcases hsm' with rfl | hsm'
      · exact ⟨_, List.mem_cons_self, .inr ⟨k, a, ha, rfl⟩⟩
      · exact ⟨sm', List.mem_cons_of_mem _ hsm', .inl rfl⟩

/-- A machine without a timer fires no instance. -/
theorem fireKey_untimed {m : MachineV r e} (hm : m.timers = Option.none) (records : r.den0) (now : Int)
    (k : m.key.den0) : (insts : List (Instance m)) → fireKey m records now k insts = Option.none
  | [] => rfl
  | i :: is => by
    have hnone : timerOf records i = Option.none := by
      simp only [timerOf, MachineV.timerAt, MachineV.timerFn, hm, timerVal]
    simp only [fireKey, hnone, fireKey_untimed hm records now k is, Option.map_none]
    split <;> rfl

/-- A clock line naming an instance of a machine without a timer fires nothing. -/
theorem fireSel_untimed (records : r.den0) (now : Int) : {ms : List (MachineV r e)} → (j : Fin ms.length) →
    (ms.get j).timers = Option.none → (k : (ms.get j).key.den0) → (sms : Machines ms) →
    fireSel records now (Selection.at j k) sms = Option.none
  | [], j, _, _, _ => j.elim0
  | m :: _, ⟨0, _⟩, hm, k, .cons insts rest => by
    have hm' : m.timers = Option.none := hm
    simp only [Selection.at, fireSel, fireOne]
    rw [fireKey_untimed hm' records now k insts]
    rfl
  | _ :: ms, ⟨j + 1, h⟩, hm, k, .cons insts rest => by
    simp only [Selection.at, fireSel, fireOne, Option.bind_some]
    rw [fireSel_untimed records now ⟨j, Nat.lt_of_succ_lt_succ h⟩ hm k rest]
    rfl

def Machines.get {r e : Ty} : {ms : List (MachineV r e)} → Machines ms → (j : Fin ms.length) → List (Instance (ms.get j))
  | _, .cons insts _, ⟨0, _⟩ => insts
  | _, .cons _ rest, ⟨j + 1, h⟩ => Machines.get rest ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- The deadlines of the timers a clock line to `time` would fire late past their machine's bound, at the records: of
each machine that fires at most `b` late, the timers due at `time - (b + 1)`. A machine with no bound has none. -/
def lates (records : r.den0) (machines : List (MachineState r e)) (time : Int) : List Int :=
  machines.flatMap fun ⟨m, insts⟩ => match m.bound with
    | some b => insts.filterMap fun i =>
      (timerOf records i).bind fun (d, _) => if d ≤ time - (b + 1) then some d else none
    | none => []

/-- A clock line's firing changes only the machines. -/
theorem fire_state {v : ServiceV} {s : State v} {t : Option (TimerRef v)} {s' : State v}
    {effs : List (Requester × EffectV v.event)} (h : fire s t = some (s', effs)) : s' = { s with machines := s'.machines } := by
  obtain ⟨x, -, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  rfl

/-- A clock line's firing starts the effects of at most one instance entering a state. -/
theorem mem_fire_effs {v : ServiceV} {s : State v} {t : Option (TimerRef v)} {r : State v × List (Requester × EffectV v.event)}
    (h : fire s t = some r) :
      r.2 = [] ∨ ∃ sm ∈ s.machines.toSigma, ∃ k st, r.2 = (enter sm.1 s.records s.now k st).2 := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (fireSel_some s.records s.now _ (TimerRef.sel_one t) s.machines hx).2

/-- Every effect a clock line's firing starts is one an instance entering a state starts. -/
theorem mem_fire_eff {v : ServiceV} {s : State v} {t : Option (TimerRef v)} {r : State v × List (Requester × EffectV v.event)}
    (h : fire s t = some r) : ∀ x ∈ r.2, ∃ sm ∈ s.machines.toSigma, ∃ k st, x ∈ (enter sm.1 s.records s.now k st).2 := by
  intro x hx
  rcases mem_fire_effs h with h0 | ⟨sm, hsm, k, st, he⟩
  · rw [h0] at hx; cases hx
  · exact ⟨sm, hsm, k, st, he ▸ hx⟩

theorem fire_untimed {v : ServiceV} (s : State v) (t : TimerRef v) (hm : (v.machines.get t.machine).timers = Option.none) :
    fire s (some t) = Option.none := by
  simp only [fire, TimerRef.sel, fireSel_untimed _ _ t.machine hm, Option.map_none]

/-- A clock line naming an instance of a machine without a timer is refused and leaves the state as it was. -/
theorem step_untimed (T : List TypeDecl) {v : ServiceV} (s : State v) (time : Int) (t : TimerRef v)
    (hm : (v.machines.get t.machine).timers = Option.none) :
    ∃ w, step T v s (.clock time (some t)) = ⟨s, .refused w, [], []⟩ := by
  cases hcr : clockRefusal s time with
  | some why => exact ⟨why, step_clockRefused T hcr⟩
  | none => exact ⟨_, step_timerNotDue T hcr (fire_untimed _ t hm)⟩

end Step

end Tazuna.Ir
