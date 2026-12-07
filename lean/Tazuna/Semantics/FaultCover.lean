import Tazuna.Semantics.FaultTarget
import Tazuna.Semantics.StepReorder

namespace Tazuna.Ir

open Step

/-- Whether the callers include `Own`: the command or query's type is then `Sendable`, the only kind that
`send_command` and `send_query` take, so an own effect can ask it. -/
def ownIn {c : Ty} (callers : List (Ty.origin c).den0) : Bool :=
  callers.any fun
    | .inr _ => true
    | .inl _ => false

/-- Every target a fault of the service can break, in a fixed order, each once: each rule name of its invariants
and of its machines' invariants, each rule name of each command's `ensures`, the
cascade bound, and each command or query whose callers include `Own`. -/
def faultTargetsOf (v : ServiceV) : List FaultTarget :=
  dedupBy (· == ·) <|
    (v.invariants.ruleNames.map (.invariant none ·)) ++
    (v.machines.flatMap fun m => m.invariants.ruleNames.map (.invariant (some m.name) ·)) ++
    (v.commands.flatMap fun c => c.ensures.ruleNames.map (.ensures c.name ·)) ++ [.cascade] ++
    (v.commands.filterMap fun c => if ownIn c.callers then some (.effect c.name) else none) ++
    (v.queries.filterMap fun q => if ownIn q.callers then some (.effect q.name) else none)

section
variable {v : ServiceV}

def AtomFrom (v : ServiceV) : FaultTarget → Prop
  | .invariant none r => ∃ x, r ∈ broken (v.invariants.fn x)
  | .invariant (some m) r => ∃ mm ∈ v.machines, mm.name = m ∧ ∃ x, r ∈ broken (mm.invariants.fn x)
  | .ensures c r => ∃ x ∈ v.commands, x.name = c ∧ ∃ y, r ∈ broken (x.ensures.fn y)
  | .cascade | .effect _ => True

def FaultFrom (v : ServiceV) (f : Fault) : Prop := ∀ a ∈ f.atoms, AtomFrom v a

def ErrFrom (v : ServiceV) {α : Type} (e : Except Fault α) : Prop := ∀ f, e = .error f → FaultFrom v f

theorem errFrom_ok {α : Type} (a : α) : ErrFrom v (.ok a : Except Fault α) := fun _ h => nomatch h

theorem errFrom_bind {α β : Type} {x : Except Fault α} {k : α → Except Fault β} (hx : ErrFrom v x)
    (hk : ∀ a, x = .ok a → ErrFrom v (k a)) : ErrFrom v (x >>= k) := by
  intro f hf
  cases hxe : x with
  | error e =>
    rw [hxe] at hf
    cases hf
    exact hx _ hxe
  | ok a =>
    rw [hxe] at hf
    exact hk a hxe f hf

theorem effect_from (n : String) (w : Unaccepted) : FaultFrom v (.invalidEffect n w) := by
  intro a ha
  simp only [Fault.atoms, List.mem_singleton] at ha
  subst ha
  simp [AtomFrom]

theorem errFrom_foldlM {α β : Type} (step : α → β → Except Fault α) (hs : ∀ a b, ErrFrom v (step a b)) :
    (bs : List β) → (a : α) → ErrFrom v (bs.foldlM step a)
  | [], a => errFrom_ok a
  | b :: bs, a => by
    simp only [List.foldlM_cons]
    exact errFrom_bind (hs a b) fun a' _ => errFrom_foldlM step hs bs a'

variable (T : List TypeDecl)

theorem start_from (a : Step.Acc v) (effs : List (Requester × EffectV v.event)) : ErrFrom v (Step.start a effs) := by
  unfold Step.start
  refine errFrom_foldlM _ (fun a se => ?_) effs a
  obtain ⟨snd, eff⟩ := se
  cases eff with
  | request r =>
    simp only
    split
    · intro f hf; cases hf; exact effect_from _ _
    · exact errFrom_ok _
  | own => exact errFrom_ok _

theorem applyEvents_from (a : Step.Acc v) (evs : List v.event.den0) : ErrFrom v (Step.applyEvents a evs) := by
  unfold Step.applyEvents
  exact errFrom_foldlM _ (fun a ev => start_from _ _) evs a

theorem execCommand_from (a : Step.Acc v) (x : CommandV v.records v.event v.caller) (hx : x ∈ v.commands)
    (caller : (Ty.origin v.caller).den0) (input : x.input.den0) :
    ErrFrom v (Step.execCommand a x caller input) := by
  unfold Step.execCommand
  split
  · exact errFrom_ok _
  · dsimp only
    split
    · rename_i cx
      refine errFrom_bind (applyEvents_from _ _) fun a' _ => ?_
      split
      · rename_i n ns hb
        intro f hf
        cases hf
        intro t ht
        simp only [Fault.atoms, List.mem_map] at ht
        obtain ⟨r, hr, rfl⟩ := ht
        exact ⟨x, hx, rfl, _, hb ▸ hr⟩
      · exact errFrom_ok _
    · exact errFrom_ok _

theorem runQuery_from (a : Step.Acc v) (x : QueryV v.records v.caller) (caller : (Ty.origin v.caller).den0)
    (input : x.input.den0) (onAnswer : Fun (Ty.fn [x.output] (.list v.event))) :
    ErrFrom v (Step.runQuery a x caller input onAnswer) := by
  unfold Step.runQuery
  split
  · intro f hf; cases hf; exact effect_from _ _
  · exact applyEvents_from _ _

theorem runOwn_from (a : Step.Acc v) (eff : OwnEffectV v.event) : ErrFrom v (Step.runOwn a eff) := by
  cases eff with
  | command name c i j value onAnswer =>
    unfold Step.runOwn
    dsimp only
    generalize Ty.same c v.caller = oc
    generalize Step.ownCommand (v := v) name i j = ox
    cases oc with
    | none => intro f hf; cases hf; exact effect_from _ _
    | some hcp =>
      cases ox with
      | none => intro f hf; cases hf; exact effect_from _ _
      | some x =>
        obtain ⟨hcp⟩ := hcp
        obtain ⟨x, hmem, hi, hj⟩ := x
        subst hcp hi hj
        unfold Step.runCommand
        refine errFrom_bind (execCommand_from _ _ hmem _ _) fun r _ => ?_
        cases r with
        | invalid w => intro f hf; cases hf; exact effect_from _ _
        | accepted a' => exact applyEvents_from _ _
        | rejected a' j' => exact applyEvents_from _ _
  | query name c i o value onAnswer =>
    unfold Step.runOwn
    dsimp only
    generalize Ty.same c v.caller = oc
    generalize Step.ownQuery (v := v) name i o = ox
    cases oc with
    | none => intro f hf; cases hf; exact effect_from _ _
    | some hcp =>
      cases ox with
      | none => intro f hf; cases hf; exact effect_from _ _
      | some x =>
        obtain ⟨hcp⟩ := hcp
        obtain ⟨x, -, hi, ho⟩ := x
        subst hcp hi ho
        exact runQuery_from _ _ _ _ _

theorem settle_from : (fuel : Nat) → (a : Step.Acc v) → ErrFrom v (Step.settle fuel a)
  | fuel, a => by
    rw [Step.settle.eq_def]
    split
    · exact errFrom_ok _
    · intro f hf; cases hf; intro t ht; simp only [Fault.atoms, List.mem_singleton] at ht; subst ht; simp [AtomFrom]
    · exact errFrom_bind (runOwn_from _ _) fun a' _ => settle_from _ a'

theorem invariants_from (s : State v) : ∀ b ∈ Step.invariants s, AtomFrom v (.invariant b.machine b.rule) := by
  intro b hb
  simp only [Step.invariants, List.mem_append, List.mem_map, List.mem_flatMap] at hb
  rcases hb with ⟨r, hr, rfl⟩ | ⟨⟨m, insts⟩, hm, r, hr, rfl⟩
  · exact ⟨_, hr⟩
  · obtain ⟨i, -, hi⟩ := hr
    have hmv : m ∈ v.machines := by
      have := List.mem_map_of_mem (f := (·.1)) hm
      rwa [PerMachine.toSigma_fst] at this
    exact ⟨m, hmv, rfl, _, hi⟩

theorem finish_from (s0 : State v) (x : Except Fault (Step.Acc v)) (hx : ErrFrom v x) :
    ∀ f, (Step.finish s0 x).outcome = .halted (.fault f) → FaultFrom v f := by
  intro f hf
  unfold Step.finish Step.ended at hf
  cases hs : x >>= Step.settle v.cascadeNat with
  | error e =>
    rw [hs] at hf
    obtain rfl : e = f := by simpa using hf
    exact errFrom_bind hx (fun a _ => settle_from _ a) e hs
  | ok a =>
    rw [hs] at hf
    simp only at hf
    cases hinv : Step.invariants a.state with
    | nil => rw [hinv] at hf; cases hf
    | cons b bs =>
      rw [hinv] at hf
      cases hf
      intro t ht
      simp only [Fault.atoms, List.mem_map] at ht
      obtain ⟨b', hb', rfl⟩ := ht
      exact invariants_from _ b' (hinv ▸ hb')

theorem step_from (s : State v) (x : Input v) :
    ∀ f, (step v s x).outcome = .halted (.fault f) → FaultFrom v f := by
  refine Step.step_cases (fun r hb f hf => ?_) (fun a hb => finish_from _ a ?_)
  · have h := Step.done_inv hb
    cases x with
    | command i caller input =>
      obtain ⟨w, rfl, -⟩ | ⟨b, j, rfl, -⟩ | ⟨f', rfl, he⟩ := h <;> cases hf
      exact execCommand_from _ _ (List.get_mem _ _) _ _ f he
    | query => obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := h <;> cases hf
    | answer to w =>
      obtain ⟨t, value⟩ := w
      obtain ⟨rfl, -⟩ | ⟨p, e, rs, -, -, -, rfl⟩ := h <;> cases hf
    | event => exact h.elim
    | clock => obtain ⟨why, -, rfl⟩ | ⟨-, -, rfl⟩ := h <;> cases hf
  · have hc := Step.cascade_inv hb
    cases x with
    | command => obtain ⟨b, rfl, -⟩ := hc; exact errFrom_ok _
    | query => exact hc.elim
    | answer to w =>
      obtain ⟨t, value⟩ := w
      obtain ⟨p, e, -, -, rfl⟩ := hc
      exact applyEvents_from _ _
    | event => obtain rfl := hc; exact applyEvents_from _ _
    | clock => obtain ⟨s', effs, -, -, rfl⟩ := hc; exact start_from _ _

end

theorem faultTargets_literal {v : ServiceV} (hl : v.literalRules = true) (s : State v)
    (x : Input v) (f : Fault) (hf : (step v s x).outcome = .halted (.fault f)) :
    ∀ a ∈ f.atoms, a ∈ faultTargetsOf v ∨ ∃ n, a = .effect n := by
  intro a ha
  have hfrom := step_from s x f hf a ha
  simp only [ServiceV.literalRules, Bool.and_eq_true, List.all_eq_true] at hl
  obtain ⟨⟨⟨hi, hm⟩, hc⟩, -⟩ := hl
  have mem : ∀ g, g ∈ (v.invariants.ruleNames.map (.invariant none ·)) ++
      (v.machines.flatMap fun m => m.invariants.ruleNames.map (.invariant (some m.name) ·)) ++
      (v.commands.flatMap fun c => c.ensures.ruleNames.map (.ensures c.name ·)) ++ [.cascade] ++
      (v.commands.filterMap fun c => if ownIn c.callers then some (.effect c.name) else none) ++
      (v.queries.filterMap fun q => if ownIn q.callers then some (.effect q.name) else none) →
      g ∈ faultTargetsOf v := fun g hg => (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 hg
  match a, hfrom with
  | .invariant none r, ⟨y, hy⟩ =>
    exact .inl (mem _ (by
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem (Fun.ruleNames_listed v.invariants hi y r hy))))))))
  | .invariant (some m) r, ⟨mm, hmm, hname, y, hy⟩ =>
    subst hname
    exact .inl (mem _ (by
      simp only [List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inr ⟨mm, hmm, List.mem_map_of_mem
        (Fun.ruleNames_listed mm.invariants (hm mm hmm) y r hy)⟩))))))
  | .ensures c r, ⟨cx, hcx, hname, y, hy⟩ =>
    subst hname
    exact .inl (mem _ (by
      simp only [List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inr ⟨cx, hcx, List.mem_map_of_mem
        (Fun.ruleNames_listed cx.ensures (hc cx hcx).2 y r hy)⟩)))))
  | .cascade, _ => exact .inl (mem _ (by simp))
  | .effect n, _ => exact .inr ⟨n, rfl⟩

end Tazuna.Ir
