import Next.Meaning.Name
import Next.Questions.Word

/-! All that is asked about a spec, and about which rules. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

/-- Every rule that is asked about, in the order of the spec. -/
def rulesOf (spec : Spec) : List RuleOf :=
  ((List.finRange spec.services.length).flatMap fun (i : Fin _) =>
    let s := spec.services[i]
    let targets : List Target := s.always.map (.always ·.name) ++
      s.commands.flatMap (fun c => c.ensures.map (.ensures c.name ·.name)) ++
      s.outputs.flatMap (fun o => o.promises.map (.promise (spec.topics.get o.topic).name ·.name)) ++
      s.deadlines.map (.deadline ·.name) ++ s.ownDeadlines.map (.deadline ·.name) ++
      (s.timers.filter fun t => isLimited t).map (.rowTooLate ·.name) ++
      if s.timers.any fun t => isLimited t then [.timeStands] else []
    targets.map (⟨.service i, ·⟩)) ++
  (List.finRange spec.externals.length).flatMap fun (x : Fin _) =>
    spec.externals[x].toParty.deadlines.map fun d => ⟨.outside x, .deadline d.name⟩

/-- What it is called. Of a company outside, `prove` asks only whether it can keep its deadlines. -/
def RuleOf.parts (spec : Spec) (r : RuleOf) : Parts := match r.who, r.target with
  | .service i, t => (spec.services[i]?).elim [] (ruleOf · t)
  | .outside x, .deadline d => (spec.externals[x]?).elim [] (canKeep ·.name d)
  | .outside x, t => (spec.externals[x]?).elim [] (ruleOfParty ·.toParty t)

theorem questions_who {spec : Spec} {i : Fin spec.services.length} :
    ∀ q, q ∈ questionsOf spec i → q.rule.who = .service i := fun q hq => by
  have acts : ∀ {leaf : List Ty → Type} {a : Acts spec.services[i] leaf} {labels stated},
      ∀ q, q ∈ a.questions (Questions.around spec i) labels stated → q.rule.who = .service i := fun q hq => by
    obtain ⟨g, _, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq; rfl
  simp only [questionsOf, questions, List.mem_append, List.mem_flatMap] at hq
  rcases hq with (((⟨c, _, hq⟩ | ⟨h, _, hq⟩) | ⟨f, _, hq⟩) | ⟨p, _, hq⟩) | hq
  · exact acts q hq
  · exact acts q hq
  · exact acts q hq
  · unfold other at hq
    dsimp only at hq; split at hq
    · cases hq
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 hq; rfl
  · rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨d, _, rfl⟩ := List.mem_map.1 hq <;> rfl

/-- Every question of the spec. -/
def allOf (spec : Spec) : List Question :=
  (List.finRange spec.services.length).flatMap (questionsOf spec) ++ wordsOf spec

end Tazuna.Questions
