import Tazuna.Meaning.Name
import Tazuna.Questions.Company
import Tazuna.Questions.Service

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
def _root_.Tazuna.Meaning.RuleOf.parts (spec : Spec) (r : RuleOf) : Parts := match r.who, r.target with
  | .service i, t => (spec.services[i]?).elim [] (ruleOf · t)
  | .outside x, .deadline d => (spec.externals[x]?).elim [] (canKeep ·.name d)
  | .outside x, t => (spec.externals[x]?).elim [] (ruleOfParty ·.toParty t)

/-- Every question of one service of the spec. -/
def questionsOf (spec : Spec) (i : Fin spec.services.length) : List Question :=
  questions spec.services[i] (around spec i)

/-- The questions about every company outside of the spec. -/
def wordsOf (spec : Spec) : List Question :=
  (outsidePeers spec).flatMap fun x => wordQuestions x spec.outside (everyone spec)

/-- Every question of the spec. -/
def allOf (spec : Spec) : List Question :=
  (List.finRange spec.services.length).flatMap (questionsOf spec) ++ wordsOf spec

end Tazuna.Questions
