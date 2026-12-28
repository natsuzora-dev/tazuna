import Tazuna.Semantics.Rules

namespace Tazuna.Ir

def Program.namedIds (T : Program) (spec : T.Global (.fn [] Ty.spec)) : List Str :=
  (((T.outsideNames spec).filterMap id).mergeSort (·.1 ≤ ·.1)).eraseDups

def Program.spans (T : Program) (spec : T.Global (.fn [] Ty.spec)) : List Int :=
  (((T.specPrimUses spec fun p => p.spanUnit.isSome || p == .durationAdd).filterMap fun
    | .call .durationAdd [.span l, .span r] _ => some (l + r)
    | .call p (.lit (.int n) :: _) _ => p.spanUnit.map (n * ·)
    | _ => none).mergeSort (· ≤ ·)).eraseDups

end Tazuna.Ir
