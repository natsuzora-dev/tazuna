import Tazuna.Semantics.FaultTarget
import Tazuna.Semantics.StepReorder

namespace Tazuna.Ir

variable {T : List TypeDecl}

open Step

/-- Every target a fault of the service can break, in a fixed order, each once: each rule name of its invariants
and of its machines' invariants, each rule name of each command's and own command's `ensures`, the
cascade limit, and each own command and own query. -/
def faultTargetsOf (v : ServiceV T) : List FaultTarget :=
  dedupBy (· == ·) <|
    ((RuleV.names v.invariants).map (.invariant none ·)) ++
    (v.machines.flatMap fun m => (RuleV.names m.invariants).map (.invariant (some m.name) ·)) ++
    (v.commands.flatMap fun c => (RuleV.names c.ensures).map (.ensures c.name ·)) ++
    (v.ownCommands.flatMap fun c => (RuleV.names c.ensures).map (.ensures c.name ·)) ++ [.cascade] ++
    v.ownCommands.map (.ownRequest ·.name) ++ v.ownQueries.map (.ownRequest ·.name)

section
variable {v : ServiceV T}

def AtomFrom (v : ServiceV T) : FaultTarget → Prop
  | .invariant none r => ∃ x, r ∈ broken (rulesAt v.invariants x)
  | .invariant (some m) r => ∃ mm ∈ v.machines, mm.name = m ∧ ∃ x, r ∈ broken (rulesAt mm.invariants x)
  | .ensures c r => (∃ x ∈ v.commands, x.name = c ∧ ∃ y, r ∈ broken (rulesAt x.ensures y)) ∨
      ∃ x ∈ v.ownCommands, x.name = c ∧ ∃ y, r ∈ broken (rulesAt x.ensures y)
  | .cascade | .ownRequest _ => True

def FaultFrom (v : ServiceV T) (f : Fault) : Prop := ∀ a ∈ f.atoms, AtomFrom v a

def ErrFrom (v : ServiceV T) {α : Type} (e : Except Fault α) : Prop := ∀ f, e = .error f → FaultFrom v f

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

theorem ownRequest_from (n : String) (rs : List String) : FaultFrom v (.invalidOwnRequest n rs) := by
  intro a ha
  simp only [Fault.atoms, List.mem_singleton] at ha
  subst ha
  simp [AtomFrom]

theorem execCommand_from [Runnable v] {side : Side} (a : Step.Acc v) (x : CommandEntry T v.data v.event side)
    (hx : ∀ r y, r ∈ broken (rulesAt x.ensures y) → AtomFrom v (.ensures x.name r))
    (cx : (side.commandContext v.data x.payload).den0 T) :
    ErrFrom v (Step.execCommand a x cx) := by
  unfold Step.execCommand
  dsimp only
  split
  · split
    · rename_i n ns hb
      intro f hf
      cases hf
      intro t ht
      simp only [Fault.atoms, List.mem_map] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      exact hx r _ (hb ▸ hr)
    · exact errFrom_ok _
  · exact errFrom_ok _

theorem runQuery_from [Runnable v] (a : Step.Acc v) (x : OwnQueryV T v.data)
    (payload : x.payload.den0 T) (onResponse : Fun T (Ty.fn [x.result] (.list v.event))) :
    ErrFrom v (Step.runQuery a x payload onResponse) := by
  unfold Step.runQuery
  split
  · intro f hf; cases hf; exact ownRequest_from _ _
  · exact errFrom_ok _

theorem runOwn_from [Runnable v] (a : Step.Acc v) (req : OwnSend v) : ErrFrom v (Step.runOwn a req) := by
  obtain ⟨req, he⟩ := req
  cases req with
  | command name i j value onResponse =>
    dsimp only [Step.runOwn]
    generalize (Step.ownCommand (v := v) name i j).get he = y
    obtain ⟨x, hmem, hi, hj⟩ := y
    subst hi hj
    unfold Step.runCommand
    split
    · intro f hf; cases hf; exact ownRequest_from _ _
    refine errFrom_bind (execCommand_from _ _ (fun r y hr => .inr ⟨x, hmem, rfl, y, hr⟩) _) fun r _ => ?_
    cases r with
    | accepted a' => exact errFrom_ok _
    | rejected a' j' => exact errFrom_ok _
  | query name i o value onResponse =>
    dsimp only [Step.runOwn]
    generalize (Step.ownQuery (v := v) name i o).get he = y
    obtain ⟨x, -, hi, ho⟩ := y
    subst hi ho
    exact runQuery_from _ _ _ _

theorem settle_from [Runnable v] : (fuel : Nat) → (a : Step.Acc v) → ErrFrom v (Step.settle fuel a)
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

theorem finish_from [Runnable v] (s0 : State v) (x : Step.Acc v) :
    ∀ f, (Step.finish s0 x).outcome = .halted (.fault f) → FaultFrom v f := by
  intro f hf
  unfold Step.finish Step.ended at hf
  cases hs : Step.settle v.cascadeLimit x with
  | error e =>
    rw [hs] at hf
    obtain rfl : e = f := by simpa using hf
    exact settle_from _ x e hs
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

theorem step_from [Runnable v] (s : State v) (x : Input v) :
    ∀ f, (step v s x).outcome = .halted (.fault f) → FaultFrom v f := by
  refine Step.step_cases (fun r hb f hf => ?_) (fun a hb => finish_from _ a)
  · have h := Step.done_inv hb
    cases x with
    | command i caller payload =>
      obtain ⟨w, rfl, -⟩ | ⟨b, j, rfl, -⟩ | ⟨f', rfl, -, he⟩ := h <;> cases hf
      exact execCommand_from _ _ (fun r y hr => .inl ⟨_, List.get_mem _ _, rfl, y, hr⟩) _ f he
    | query => obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := h <;> cases hf
    | response to w =>
      obtain ⟨t, value⟩ := w
      obtain ⟨rfl, -⟩ | ⟨p, e, rs, -, -, -, rfl⟩ := h <;> cases hf
    | event => exact h.elim
    | clock | timer => obtain ⟨-, rfl⟩ | ⟨-, -, rfl⟩ := h <;> cases hf
end

theorem faultTargets_cover {v : ServiceV T} [Runnable v] (s : State v)
    (x : Input v) (f : Fault) (hf : (step v s x).outcome = .halted (.fault f)) :
    ∀ a ∈ f.atoms, a ∈ faultTargetsOf v ∨ ∃ n, a = .ownRequest n := by
  intro a ha
  have hfrom := step_from s x f hf a ha
  have mem : ∀ g, g ∈ ((RuleV.names v.invariants).map (.invariant none ·)) ++
      (v.machines.flatMap fun m => (RuleV.names m.invariants).map (.invariant (some m.name) ·)) ++
      (v.commands.flatMap fun c => (RuleV.names c.ensures).map (.ensures c.name ·)) ++
      (v.ownCommands.flatMap fun c => (RuleV.names c.ensures).map (.ensures c.name ·)) ++ [.cascade] ++
      v.ownCommands.map (.ownRequest ·.name) ++ v.ownQueries.map (.ownRequest ·.name) →
      g ∈ faultTargetsOf v := fun g hg => (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 hg
  match a, hfrom with
  | .invariant none r, ⟨y, hy⟩ =>
    exact .inl (mem _ (by
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem (broken_rulesAt v.invariants y r hy)))))))))
  | .invariant (some m) r, ⟨mm, hmm, hname, y, hy⟩ =>
    subst hname
    exact .inl (mem _ (by
      simp only [List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inl (.inr ⟨mm, hmm, List.mem_map_of_mem
        (broken_rulesAt mm.invariants y r hy)⟩)))))))
  | .ensures c r, .inl ⟨cx, hcx, hname, y, hy⟩ =>
    subst hname
    exact .inl (mem _ (by
      simp only [List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inr ⟨cx, hcx, List.mem_map_of_mem
        (broken_rulesAt cx.ensures y r hy)⟩))))))
  | .ensures c r, .inr ⟨cx, hcx, hname, y, hy⟩ =>
    subst hname
    exact .inl (mem _ (by
      simp only [List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inr ⟨cx, hcx, List.mem_map_of_mem
        (broken_rulesAt cx.ensures y r hy)⟩)))))
  | .cascade, _ => exact .inl (mem _ (by simp))
  | .ownRequest n, _ => exact .inr ⟨n, rfl⟩

end Tazuna.Ir
