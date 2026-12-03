import Tazuna.Semantics.Checked
import Tazuna.Semantics.FaultCover

/-! The targets explore, search and prove aim at miss no class a checked service's step can show, and no rule or cascade
bound its fault can break. Check's computedRuleName rule (`Checked.literalRules`) is what lets them read every rule name
off the source. An own effect's acceptance is a target only where check read the effect's handle off the source's
sends, which no theorem shows it always can, so explore reports a fault that no target meets as an engine bug. -/

namespace Tazuna.Ir

/-- The behavior targets miss no class: every class of out line a step on a routed input (`Input.Routed`) from a state
the step invariant holds of shows is aimed at by one of the targets explore and search make from the checked IR
(`ruleNamesOf`, `rejectionsOf`). -/
theorem targets_cover (T : List TypeDecl) {P : List AnySite} {v : ServiceV}
    (chk : Ir.Checked P T v) {s : State v} (hs : Step.PendingInv P s) (x : Input v) (hx : x.Routed = true) :
    ∀ c ∈ classes T v x (step T v s x), c ∈ targets T v (ruleNamesOf v) :=
  classes_covered T chk.sites chk.reach (rulesListed_ofIr v chk.literalRules) hs x hx

/-- The fault targets miss no rule: every rule a step's fault names, and the cascade bound, is met by a target of
`faultTargetsOf`. Of an own effect's acceptance (`.effect n`) the theorem says nothing. -/
theorem faultTargets_cover (T : List TypeDecl) {P : List AnySite} {v : ServiceV}
    (chk : Ir.Checked P T v) (s : State v) (x : Input v) (f : Fault)
    (hf : (step T v s x).outcome = .halted (.fault f)) :
    ∀ a ∈ f.atoms, a ∈ faultTargetsOf v ∨ ∃ n, a = .effect n :=
  faultTargets_literal T chk.literalRules s x f hf

end Tazuna.Ir
