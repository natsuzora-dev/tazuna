import Tazuna.Semantics.Checked
import Tazuna.Semantics.FaultCover
import Tazuna.Semantics.Emits

namespace Tazuna.Ir

variable {T : TypeTable}

open Step

/-- The invalid targets of a command or query listing `callers`, whose outside callers are of the type `c`: an origin
it does not list unless every outside caller is listed (`coversOutside`), then each rule name. -/
def invalidTargets (rules : RuleNames) (of : RequestKind) (request : String) (c : Ty) (callers : List (c.den0 T)) :
    List BehaviorTarget :=
  (if coversOutside c callers then [] else [.invalidCallers of request]) ++ (rules request).map (.invalidRules of request)

/-- Every target of the service, in a fixed order: per command its accepted target, a rejected target per
constructor of its rejection type and its invalid targets; per query its resolved target and its invalid targets; an
event per variant a step can write (`writtenVariants`); a request per external command or query some requester can send
(`shapes`), once however many requesters can. Targets are responses to request lines, so a request only the service
sends has none. -/
def targets (P : List (AnySite T)) (v : ServiceV T) (rules : RuleNames) : List BehaviorTarget :=
  (v.commands.flatMap fun x =>
    .accepted x.name :: (variantsOf T x.rejection).map (.rejected x.name) ++
      invalidTargets rules .command x.name v.caller x.callers.1) ++
  (v.queries.flatMap fun q => .resolved q.name :: invalidTargets rules .query q.name v.caller q.callers.1) ++
  (writtenVariants P v).map .event ++
  dedupBy (· == ·) ((shapes v).map fun sh => .request sh.external sh.name)

theorem invalidCaller_covered {rules : RuleNames} {of : RequestKind} {name : String} {c : Ty} {callers : List (c.den0 T)}
    {x : c.den0 T} (hany : callers.any ((Ty.semWith Dsl.base T c).2 x) = false) :
    .invalidCallers of name ∈ invalidTargets rules of name c callers := by
  have hc : coversOutside c callers = false := by
    cases hcv : coversOutside c callers
    · rfl
    · rw [coversOutside_sound c hcv x] at hany; cases hany
  simp [invalidTargets, hc]

theorem invalidRule_covered {rules : RuleNames} {of : RequestKind} {name n : String} {c : Ty} {callers : List (c.den0 T)}
    (hn : n ∈ rules name) :
    .invalidRules of name n ∈ invalidTargets rules of name c callers := by
  simp only [invalidTargets]
  exact List.mem_append_right _ (List.mem_map.2 ⟨n, hn, rfl⟩)

theorem classes_covered {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T} [Runnable v]
    (hP : SitesUnique P) (hv : v.Reach P W) {rules : RuleNames} (hr : RulesListed v rules) {s : State v}
    (hs : Step.PendingInv P s)
    (x : Input v) : ∀ c ∈ classes v x (step v s x), c ∈ targets P v rules := by
  intro c hc
  simp only [classes, List.mem_append, List.mem_map] at hc
  rcases hc with (hc | ⟨ev, hev, rfl⟩) | ⟨o, ho, rfl⟩
  · cases x with
    | command i caller payload =>
      obtain ⟨hinv, hrej⟩ := step_command_outcome s i caller payload
      have inCmd : ∀ g, g ∈ (BehaviorTarget.accepted (v.commands.get i).name ::
            (variantsOf T (v.commands.get i).rejection).map (.rejected (v.commands.get i).name)) ++
          invalidTargets rules .command (v.commands.get i).name v.caller (v.commands.get i).callers.1 → g ∈ targets P v rules :=
        fun g hg => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨_, List.get_mem _ _, hg⟩)))
      cases ho : (step v s (.command i caller payload)).outcome with
      | accepted =>
        rw [ho] at hc
        simp only [responseClasses, List.mem_singleton] at hc
        subst hc
        exact inCmd _ (List.mem_append_left _ List.mem_cons_self)
      | halted h =>
        cases h with
        | rejected w =>
          rw [ho] at hc
          simp only [responseClasses, List.mem_singleton] at hc
          subst hc
          obtain ⟨cx, j, rfl, hd⟩ := hrej w ho
          refine inCmd _ (List.mem_append_left _ ?_)
          exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, variantOf_mem _ j, rfl⟩)
        | invalid w =>
          rw [ho] at hc
          have had := hinv w ho
          cases w with
          | callers =>
            simp only [responseClasses, List.mem_singleton] at hc
            subst hc
            exact inCmd _ (List.mem_append_right _ (invalidCaller_covered (rules := rules) (admit_callers had)))
          | rules rs =>
            simp only [responseClasses] at hc
            obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
            obtain ⟨-, rfl⟩ := admit_rules had
            exact inCmd _ (List.mem_append_right _ (invalidRule_covered (hr.1 i payload n hn)))
        | resolved _ | notEnabled _ | fault _ => rw [ho] at hc; simp [responseClasses] at hc
    | query i caller payload =>
      have inQ : ∀ g, g ∈ BehaviorTarget.resolved (v.queries.get i).name ::
          invalidTargets rules .query (v.queries.get i).name v.caller (v.queries.get i).callers.1 →
          g ∈ targets P v rules := fun g hg =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨_, List.get_mem _ _, hg⟩)))
      cases ho : (step v s (.query i caller payload)).outcome with
      | accepted => rw [ho] at hc; simp [responseClasses] at hc
      | halted h =>
        cases h with
        | resolved _ =>
          rw [ho] at hc
          simp only [responseClasses, List.mem_singleton] at hc
          subst hc
          exact inQ _ List.mem_cons_self
        | invalid w =>
          rw [ho] at hc
          have had := step_query_outcome s i caller payload w ho
          cases w with
          | callers =>
            simp only [responseClasses, List.mem_singleton] at hc
            subst hc
            exact inQ _ (List.mem_cons_of_mem _ (invalidCaller_covered (rules := rules) (admit_callers had)))
          | rules rs =>
            simp only [responseClasses] at hc
            obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
            obtain ⟨-, rfl⟩ := admit_rules had
            exact inQ _ (List.mem_cons_of_mem _ (invalidRule_covered (hr.2 i payload n hn)))
        | rejected _ | notEnabled _ | fault _ => rw [ho] at hc; simp [responseClasses] at hc
    | response _ _ | event _ _ | clock _ | timer _ => simp [responseClasses] at hc
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, step_written hP hv hs x ev hev, rfl⟩))
  · obtain ⟨p, hp, rfl⟩ := Step.step_outsWait s x o ho
    obtain ⟨y, hy⟩ := (step_inv hP hv s hs x).shaped p hp
    obtain ⟨sh, hsh, hx, hn⟩ := pendingOf_shape (shapes v) p.id y
    rw [hy] at hx hn
    have hl : BehaviorTarget.request sh.external sh.name = .request p.line.external p.line.name := by
      simp [Step.Pending.line, hx, hn]
    rw [← hl]
    exact List.mem_append_right _ ((mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_map.2 ⟨sh, hsh, rfl⟩))

theorem targets_cover {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T} [Runnable v]
    (chk : Ir.Checked P W v) {s : State v} (hs : Step.PendingInv P s) (x : Input v) :
    ∀ c ∈ classes v x (step v s x), c ∈ targets P v (ruleNamesOf v) :=
  classes_covered chk.sites chk.reach (rulesListed_ofIr v) hs x

end Tazuna.Ir
