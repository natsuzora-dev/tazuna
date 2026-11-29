import Tazuna.Semantics.FaultTarget
import Tazuna.Semantics.StepRename

/-! The targets a fault breaks, read off a service's declarations (`faultTargetsOf`), and the theorem that they miss no
rule a step can break (`faultTargets_cover`), the fault analogue of `targets_cover`: every rule a fault names is a
service or machine invariant's or a command's `ensures` rule, so its owner is declared and its name is a literal the
source writes or the source computes one; and every fault the cascade bound or an own effect makes is named by the
cascade target or by the effect's name. The effect names are the handles the service's sends name (`sentHandles`),
which check reads off the source: an own effect whose handle the source passes as a value names no listed effect. -/

namespace Tazuna.Ir

open Step

/-- Every target a fault of the service can break, in a fixed order, each once: each rule name of its invariants
and of its machines' invariants (none for a name the code computes), each rule name of each command's `ensures`, the
cascade bound, and each own command or query its sends can name. -/
def faultTargetsOf (v : ServiceV) : List FaultTarget :=
  dedupBy (· == ·) <|
    (v.invariants.ruleNames.map (.invariant none ·)) ++
    (v.machines.flatMap fun m => m.invariants.ruleNames.map (.invariant (some m.name) ·)) ++
    (v.commands.flatMap fun c => c.ensures.ruleNames.map (.ensures c.name ·)) ++ [.cascade] ++
    (v.sentHandles.filterMap fun h => if h.kind == "command" || h.kind == "query" then h.name.map .effect else none)

/-- Every rule a function of any arity returning rules breaks is named by a literal its source writes, or the source
computes a name. -/
theorem Fun.ruleNames_listedN {ps : List Ty} (f : Fun (.fn ps Ty.rules)) (xs : (Ty.tuple ps).den0) :
    ∀ n ∈ broken (f.fn xs), some n ∈ f.ruleNames ∨ none ∈ f.ruleNames := by
  have hps : (Ty.tuple ps).isData = true := by
    have := f.ht; simp only [Ty.isData, Bool.and_eq_true] at this; simpa [Ty.isData] using this.1
  intro n hn
  have e := Fun.fn_app f hps rfl xs
  erw [e] at hn
  exact Expr.lamRuleNames_listedN f.defs f.defs.eval _ f.body rfl _ n hn

section
variable {v : ServiceV}

/-- Where a rule a fault names comes from: a rule the service's or a declared machine's invariants break, or a rule a
declared command's `ensures` breaks; the cascade bound and an effect's acceptance need nothing. -/
def AtomFrom (v : ServiceV) : FaultTarget → Prop
  | .invariant none (some r) => ∃ x, r ∈ broken (v.invariants.fn x)
  | .invariant (some m) (some r) => ∃ mm ∈ v.machines, mm.name = m ∧ ∃ x, r ∈ broken (mm.invariants.fn x)
  | .ensures c (some r) => ∃ x ∈ v.commands, x.name = c ∧ ∃ y, r ∈ broken (x.ensures.fn y)
  | .cascade | .effect _ => True
  | _ => False

/-- Every rule the fault names comes from a declaration. -/
def FaultFrom (v : ServiceV) (f : Fault) : Prop := ∀ a ∈ f.atoms, AtomFrom v a

/-- Every error of the computation is a fault whose rules come from declarations. -/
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

theorem start_from (a : Step.Acc v) (effs : List (Sender × EffectV v.event)) : ErrFrom v (Step.start a effs) := by
  unfold Step.start
  refine errFrom_foldlM _ (fun a se => ?_) effs a
  obtain ⟨snd, eff⟩ := se
  cases eff with
  | request r =>
    simp only
    split
    · intro f hf; cases hf; exact effect_from _ _
    · exact errFrom_ok _
  | command => exact errFrom_ok _
  | query => exact errFrom_ok _

theorem applyEvents_from (a : Step.Acc v) (evs : List v.event.den0) : ErrFrom v (Step.applyEvents T a evs) := by
  unfold Step.applyEvents
  exact errFrom_foldlM _ (fun a ev => start_from _ _) evs a

theorem execCommand_from (a : Step.Acc v) (x : CommandV v.records v.event v.caller) (hx : x ∈ v.commands)
    (caller : (Ty.origin v.caller).den0) (input : x.input.den0) :
    ErrFrom v (Step.execCommand T a x caller input) := by
  unfold Step.execCommand
  split
  · exact errFrom_ok _
  · dsimp only
    split
    · rename_i cx
      refine errFrom_bind (applyEvents_from T _ _) fun a' _ => ?_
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
    ErrFrom v (Step.runQuery T a x caller input onAnswer) := by
  unfold Step.runQuery
  split
  · intro f hf; cases hf; exact effect_from _ _
  · exact applyEvents_from T _ _

theorem runOwn_from (a : Step.Acc v) (eff : OwnEffectV v.event) : ErrFrom v (Step.runOwn T a eff) := by
  cases eff with
  | command name c i j value onAnswer =>
    unfold Step.runOwn
    dsimp only
    generalize Ty.same c v.caller = oc
    generalize hox : Step.ownCommand (v := v) name i j = ox
    cases oc with
    | none => intro f hf; cases hf; exact effect_from _ _
    | some hcp =>
      cases ox with
      | none => intro f hf; cases hf; exact effect_from _ _
      | some x =>
        obtain ⟨hcp⟩ := hcp
        have hmem := Step.ownCommand_mem hox
        obtain ⟨x, hi, hj⟩ := x
        subst hcp hi hj
        unfold Step.runCommand
        refine errFrom_bind (execCommand_from T _ _ hmem _ _) fun r _ => ?_
        cases r with
        | invalid w => intro f hf; cases hf; exact effect_from _ _
        | accepted a' => exact applyEvents_from T _ _
        | rejected a' j' => exact applyEvents_from T _ _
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
        obtain ⟨x, hi, ho⟩ := x
        subst hcp hi ho
        exact runQuery_from T _ _ _ _ _

theorem settle_from : (fuel : Nat) → (a : Step.Acc v) → ErrFrom v (Step.settle T fuel a)
  | fuel, a => by
    unfold Step.settle
    split
    · exact errFrom_ok _
    · intro f hf; cases hf; intro t ht; simp only [Fault.atoms, List.mem_singleton] at ht; subst ht; simp [AtomFrom]
    · exact errFrom_bind (runOwn_from T _ _) fun a' _ => settle_from _ a'

theorem invariants_from (s : State v) : ∀ b ∈ Step.invariants s, AtomFrom v (.invariant b.machine (some b.rule)) := by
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
    ∀ f, (Step.finish T s0 x .accepted).outcome = .fault f → FaultFrom v f := by
  intro f hf
  unfold Step.finish at hf
  cases hs : x >>= Step.settle T v.cascadeNat with
  | error e =>
    rw [hs] at hf
    obtain rfl : e = f := by simpa using hf
    exact errFrom_bind hx (fun a _ => settle_from T _ a) e hs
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

/-- Every rule a step's fault names comes from a declaration of the service. -/
theorem step_from (s : State v) (x : Input v) :
    ∀ f, (step T v s x).outcome = .fault f → FaultFrom v f := by
  intro f hf
  cases x with
  | command i caller input =>
    simp only [step] at hf
    cases he : Step.execCommand T { state := s } (v.commands.get i) (Step.outside caller) input with
    | error e =>
      rw [he] at hf
      obtain rfl : e = f := by simpa using hf
      exact execCommand_from T _ _ (List.get_mem _ _) _ _ e he
    | ok r =>
      rw [he] at hf
      cases r with
      | invalid w => cases hf
      | rejected a j => cases hf
      | accepted a => exact finish_from T _ _ (errFrom_ok _) f hf
  | query i caller input =>
    simp only [step] at hf
    split at hf <;> cases hf
  | answer to w =>
    obtain ⟨t, value⟩ := w
    simp only [step] at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
      · split at hf
        · cases hf
        · exact finish_from T _ _ (applyEvents_from T _ _) f hf
  | event i value =>
    exact finish_from T _ _ (applyEvents_from T _ _) f hf
  | clock time t =>
    simp only [step] at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
      · exact finish_from T _ _ (start_from _ _) f hf

end

/-- T4's targets miss no rule: every rule a step's fault names, and the cascade bound, is met by a target of
`faultTargetsOf`; an own effect's acceptance is met where its name is one the service's sends name. -/
theorem faultTargets_cover (T : List TypeDecl) {v : ServiceV} (s : State v) (x : Input v) (f : Fault)
    (hf : (step T v s x).outcome = .fault f) :
    ∀ a ∈ f.atoms, (∃ g ∈ faultTargetsOf v, g.meets a = true) ∨ ∃ n, a = .effect n := by
  intro a ha
  have hfrom := step_from T s x f hf a ha
  have mem : ∀ g, g ∈ (v.invariants.ruleNames.map (.invariant none ·)) ++
      (v.machines.flatMap fun m => m.invariants.ruleNames.map (.invariant (some m.name) ·)) ++
      (v.commands.flatMap fun c => c.ensures.ruleNames.map (.ensures c.name ·)) ++ [.cascade] ++
      (v.sentHandles.filterMap fun h => if h.kind == "command" || h.kind == "query" then h.name.map .effect else none) →
      g ∈ faultTargetsOf v := fun g hg => (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 hg
  -- A literal rule name `r` or a computed one meets the atom of `r`.
  have pick : ∀ (names : List (Option String)) (mk : Option String → FaultTarget) (r : String),
      (some r ∈ names ∨ none ∈ names) → (∀ o, mk o ∈ names.map mk → mk o ∈ faultTargetsOf v) →
      (∀ o, o = some r ∨ o = none → (mk o).meets (mk (some r)) = true) →
      ∃ g ∈ faultTargetsOf v, g.meets (mk (some r)) = true := by
    intro names mk r hn hin hm
    rcases hn with hn | hn
    · exact ⟨_, hin _ (List.mem_map_of_mem hn), hm _ (.inl rfl)⟩
    · exact ⟨_, hin _ (List.mem_map_of_mem hn), hm _ (.inr rfl)⟩
  match a, hfrom with
  | .invariant none (some r), ⟨y, hy⟩ =>
    refine .inl (pick _ (.invariant none) r (Fun.ruleNames_listedN v.invariants y r hy)
      (fun o ho => mem _ (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl ho))))) ?_)
    intro o ho; rcases ho with rfl | rfl <;> simp [FaultTarget.meets]
  | .invariant (some m) (some r), ⟨mm, hmm, hname, y, hy⟩ =>
    subst hname
    refine .inl (pick _ (.invariant (some mm.name)) r (Fun.ruleNames_listedN mm.invariants y r hy)
      (fun o ho => mem _ (by
        simp only [List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inl (.inr ⟨mm, hmm, ho⟩))))) ?_)
    intro o ho; rcases ho with rfl | rfl <;> simp [FaultTarget.meets]
  | .ensures c (some r), ⟨cx, hcx, hname, y, hy⟩ =>
    subst hname
    refine .inl (pick _ (.ensures cx.name) r (Fun.ruleNames_listedN cx.ensures y r hy)
      (fun o ho => mem _ (by
        simp only [List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inr ⟨cx, hcx, ho⟩)))) ?_)
    intro o ho; rcases ho with rfl | rfl <;> simp [FaultTarget.meets]
  | .cascade, _ => exact .inl ⟨.cascade, mem _ (by simp), rfl⟩
  | .effect n, _ => exact .inr ⟨n, rfl⟩

end Tazuna.Ir
