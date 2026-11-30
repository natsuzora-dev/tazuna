import Tazuna.Semantics.Checked
import Tazuna.Semantics.FaultCover

/-! The targets explore, search and prove aim at miss nothing a checked service's step can show or break. Check's
computedRuleName rule (`Checked.literalRules`) is what lets them read every rule name off the source. -/

namespace Tazuna.Ir

/-- The behavior targets miss no class: every class of out line a step from a state the step invariant holds of shows is
aimed at by one of the targets explore and search make from the checked IR (`ruleNamesOf`, `rejectionsOf`). -/
theorem targets_cover (T : List TypeDecl) {P : List AnySite} {E : List AnyEffectSite} {v : ServiceV}
    (chk : Ir.Checked P E T v) {s : State v} (hs : Step.Inv P s) (x : Input v) :
    ∀ c ∈ classes T v x (step T v s x), ∃ g ∈ targets T v (ruleNamesOf v), g.covers c = true :=
  classes_covered T chk.reach (rulesListed_ofIr v chk.literalRules) hs x

/-- T4's targets miss no rule: every rule a step's fault names, and the cascade bound, is met by a target of
`faultTargetsOf`; an own effect's acceptance is met where its name is one the service's sends name. -/
theorem faultTargets_cover (T : List TypeDecl) {P : List AnySite} {E : List AnyEffectSite} {v : ServiceV}
    (chk : Ir.Checked P E T v) (s : State v) (x : Input v) (f : Fault) (hf : (step T v s x).outcome = .fault f) :
    ∀ a ∈ f.atoms, (∃ g ∈ faultTargetsOf v, g.meets a = true) ∨ ∃ n, a = .effect n :=
  faultTargets_literal T chk.literalRules s x f hf

end Tazuna.Ir
